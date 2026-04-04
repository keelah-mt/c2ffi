/*  -*- c++ -*-

    c2ffi
    Copyright (C) 2013  Ryan Pavlik

    This file is part of c2ffi.

    c2ffi is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 2 of the License, or
    (at your option) any later version.

    c2ffi is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with c2ffi.  If not, see <http://www.gnu.org/licenses/>.
*/

#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>

#include <clang/Frontend/CompilerInstance.h>
#include <clang/Lex/LiteralSupport.h>
#include <clang/Lex/MacroInfo.h>
#include <clang/Lex/Preprocessor.h>
#include <clang/Lex/Token.h>
#include <llvm/ADT/FloatingPointMode.h>

#include "c2ffi.h"
#include "c2ffi/macros.h"

typedef std::set<std::string>              StringSet;
typedef std::map<std::string, std::string> RedefMap;

enum best_guess {
    tok_invalid = 0,
    tok_ok      = 1,
    tok_char,
    tok_int,
    tok_unsigned,
    tok_long_long,
    tok_unsigned_long_long,
    tok_float,
    tok_string,
    tok_wide_string
};

static best_guess macro_type(
    clang::CompilerInstance& ci,
    clang::Preprocessor&     pp,
    const char*              macro_name,
    const clang::MacroInfo*  mi,
    StringSet*               seen = NULL);

static best_guess num_type(clang::CompilerInstance& ci, const clang::Token& t)
{
    llvm::StringRef sr(t.getLiteralData(), t.getLength());
    clang::NumericLiteralParser
        parser(sr, t.getLocation(), ci.getSourceManager(), ci.getLangOpts(), ci.getTarget(), ci.getDiagnostics());

    if(parser.isIntegerLiteral()) {
        if(parser.isUnsigned)
            if(parser.isLongLong)
                return tok_unsigned_long_long;
            else
                return tok_unsigned;
        else if(parser.isLongLong)
            return tok_long_long;
        else
            return tok_int;
    }
    if(parser.isFloatingLiteral()) return tok_float;

    return tok_invalid;
}

static best_guess tok_type(
    clang::CompilerInstance& ci,
    clang::Preprocessor&     pp,
    const char*              macro_name,
    const clang::Token&      t,
    StringSet*               seen)
{
    using namespace clang;
    tok::TokenKind k = t.getKind();

    if(k == tok::identifier) {
        IdentifierInfo* ii = t.getIdentifierInfo();
        if(ii && !seen->count(ii->getNameStart()))
            return macro_type(ci, pp, ii->getNameStart(), pp.getMacroInfo(ii), seen);
    }
    return tok_ok;
}

static best_guess macro_type(
    clang::CompilerInstance& ci,
    clang::Preprocessor&     pp,
    const char*              macro_name,
    const clang::MacroInfo*  mi,
    StringSet*               seen)
{
    if(!mi || mi->getNumTokens() == 0) return tok_invalid;
    best_guess result = tok_invalid, guess = tok_invalid;

    bool owns_seen = (seen == NULL);
    if(owns_seen) seen = new StringSet;
    seen->insert(macro_name);

    for(auto && t : mi->tokens()) {
        if(t.isLiteral()) {
            if(t.getKind() == clang::tok::numeric_constant)
                guess = num_type(ci, t);
            else if(t.getKind() == clang::tok::string_literal)
                guess = tok_string;
            else if(t.getKind() == clang::tok::wide_string_literal)
                guess = tok_wide_string;
            else if(
                t.getKind() == clang::tok::char_constant || t.getKind() == clang::tok::wide_char_constant
                || t.getKind() == clang::tok::utf16_char_constant || t.getKind() == clang::tok::utf32_char_constant)
                guess = tok_unsigned_long_long;
            else {
                result = tok_invalid;
                goto end;
            }

            if(guess > result) result = guess;
        } else {
            guess = tok_type(ci, pp, macro_name, t, seen);
            if(guess == tok_invalid) {
                result = guess;
                goto end;
            }
            if(guess > result) result = guess;
        }
    }

end:
    if(owns_seen) delete seen;

    return result;
}

static std::string macro_to_string(const clang::Preprocessor& pp, const clang::MacroInfo* mi)
{
    std::stringstream ss;

    for(auto&& t : mi->tokens()) {
        if(t.getFlags() & clang::Token::LeadingSpace) ss << " ";

        ss << pp.getSpelling(t);
    }

    return ss.str();
}

static void output_redef(
    const char*             name,
    const best_guess        type,
    std::ostream&           os)
{
    using namespace c2ffi;

    if (type == tok_ok || type == tok_invalid) {
        std::cerr << "Cannot output macro const redef: " << name << ", bad tok: " << type << std::endl;
        return;
    }

    os << "const ";

    switch(type) {
        case tok_unsigned_long_long: os << "unsigned long long"; break;
        case tok_long_long: os << "long long"; break;
        case tok_unsigned: os << "unsigned long"; break;
        case tok_int: os << "long"; break;
        case tok_float: os << "double"; break;
        case tok_wide_string: os << "__WCHAR_TYPE__*"; break;
        case tok_string:
        case tok_char:
        os << "char*"; break;
        default: break; // just to get rid of the warning
    }

    os << " __c2ffi_" << name << " = " << name << ";" << std::endl;
}

static c2ffi::Type* guess_to_type(
    const clang::CompilerInstance& ci,
    const char*              macro_name,
    const clang::MacroInfo*  mi,
    best_guess guess,
    bool &is_string,
    std::string &value
) {
    using namespace c2ffi;
    using namespace clang;

    Preprocessor&  pp = ci.getPreprocessor();
    is_string = false;

    if (mi->getNumTokens() != 1) {
        std::cerr << "Error: macro '" << macro_name << "' is an expression, conversion failed." << std::endl;
        return nullptr;
    }

    const Token &t = *mi->tokens_begin();
    if (guess == tok_string || guess == tok_wide_string) {
        is_string = true;
        StringLiteralParser slp(mi->tokens(), pp);
        if (slp.hadError) return nullptr;
        value = slp.GetString().str();
    } else {
        std::string spelling = pp.getSpelling(t);

        if (t.getKind() == tok::numeric_constant) {
            NumericLiteralParser parser(
                spelling,
                t.getLocation(),
                ci.getSourceManager(),
                ci.getLangOpts(),
                ci.getTarget(),
                ci.getDiagnostics()
            );

            if (parser.hadError) return nullptr;

            if (parser.isIntegerLiteral()) {
                llvm::APSInt val(64, parser.isUnsigned);
                parser.GetIntegerValue(val);
                llvm::SmallString<32> tmp;
                val.toString(tmp, 10, val.isSigned());
                value = std::string(tmp.str());
            } else {
                llvm::APFloat fval(0.0);
                parser.GetFloatValue(fval, llvm::RoundingMode::NearestTiesToEven);
                value = std::to_string(fval.convertToDouble());
            }
        } else if (t.getKind() == tok::char_constant || t.getKind() == tok::wide_char_constant ||
                   t.getKind() == tok::utf16_char_constant || t.getKind() == tok::utf32_char_constant) {
            CharLiteralParser parser(spelling.c_str(), spelling.c_str() + spelling.size(),
                                     t.getLocation(), pp, t.getKind());
            if (parser.hadError()) return nullptr;

            llvm::APSInt val(64, true);
            val = parser.getValue();
            llvm::SmallString<32> tmp;
            val.toString(tmp, 10, val.isSigned());
            value = std::string(tmp.str());
        } else {
            std::cerr << "Error: macro '" << macro_name
                      << "' is not a simple numeric or character literal." << std::endl;
            return nullptr;
        }
    }

    const ASTContext& ctx = ci.getASTContext();

    switch (guess) {
        case tok_unsigned_long_long:
            return new BasicType(ci, ctx.UnsignedLongLongTy.getTypePtr(), ":unsigned-long-long");
        case tok_long_long:
            return new BasicType(ci, ctx.LongLongTy.getTypePtr(), ":long-long");
        case tok_unsigned:
            return new BasicType(ci, ctx.UnsignedLongTy.getTypePtr(), ":unsigned-long");
        case tok_int:
            return new BasicType(ci, ctx.LongTy.getTypePtr(), ":long");
        case tok_float:
            return new BasicType(ci, ctx.DoubleTy.getTypePtr(), ":double");
        case tok_string:
            return new c2ffi::PointerType(
                ci,
                ctx.getPointerType(ctx.CharTy).getTypePtr(),
                new BasicType(ci, ctx.CharTy.getTypePtr(),
                ":char"));
        case tok_wide_string:
            return new c2ffi::PointerType(
                ci,
                ctx.getPointerType(ctx.WCharTy).getTypePtr(),
                new BasicType(ci, ctx.WCharTy.getTypePtr(),
                ":wchar_t"));
        case tok_ok: // These are not actual types to be represented
        case tok_invalid:
        default:
            return nullptr;
    }
}

static void write_const_decl(const clang::CompilerInstance &ci, const clang::MacroInfo* mi, c2ffi::OutputDriver& od, const char* name, best_guess type) {
    bool is_string = false;
    std::string value = "";

    c2ffi::Type* t = guess_to_type(ci, name, mi, type, is_string, value);
    if (t != nullptr) {
        od.write_between(); // in theory requires a check in JSON output, but since this should be used after the main output, it should be safe
        c2ffi::VarDecl vd(name, t, value, false, is_string);
        od.write(vd);
    }
}

void c2ffi::process_macros(clang::CompilerInstance& ci, std::ostream& os, const config& config)
{
    using namespace c2ffi;

    clang::SourceManager& sm = ci.getSourceManager();
    clang::Preprocessor&  pp = ci.getPreprocessor();

    for(clang::Preprocessor::macro_iterator i = pp.macro_begin(); i != pp.macro_end(); i++) {
        const clang::MacroInfo*     mi   = i->getSecond().getLatest()->getMacroInfo();
        const clang::SourceLocation sl   = mi->getDefinitionLoc();
        std::string                 loc  = sl.printToString(sm);
        const char*                 name = (*i).first->getNameStart();

        if(mi->isBuiltinMacro() || loc.substr(0, 10) == "<built-in>") {
        } else if(mi->isFunctionLike()) {
        } else if(best_guess type = macro_type(ci, pp, name, mi)) {
            if (config.with_macro_defs) {
                os << std::endl << "/* " << loc << " */" << std::endl;
                os << "#define " << name << " " << macro_to_string(pp, mi) << std::endl;
            }
            output_redef(name, type, os);
        }
    }
}

void c2ffi::process_macros_const_decl(clang::CompilerInstance &ci, OutputDriver& od)
{
    using namespace c2ffi;

    clang::SourceManager& sm = ci.getSourceManager();
    clang::Preprocessor&  pp = ci.getPreprocessor();

    for(clang::Preprocessor::macro_iterator i = pp.macro_begin(); i != pp.macro_end(); i++) {
        const clang::MacroInfo*     mi   = i->getSecond().getLatest()->getMacroInfo();
        const clang::SourceLocation sl   = mi->getDefinitionLoc();
        std::string                 loc  = sl.printToString(sm);
        const char*                 name = (*i).first->getNameStart();

        if(mi->isBuiltinMacro() || loc.substr(0, 10) == "<built-in>") {
        } else if(mi->isFunctionLike()) {
        } else if(best_guess type = macro_type(ci, pp, name, mi)) {
            if (type != tok_invalid && type != tok_ok) {
                write_const_decl(ci, mi, od, name, type);
            }
        }
    }
}
