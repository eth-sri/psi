// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymarguments;

import ast.declaration : FunctionDef;
import qsym.functional : FunctionSyntax;
import qsymtranslate : Env, Translator;
import std.conv : text;
import std.exception : enforce;

// Apply a translated entry to explicitly typed qsym variables. Internal names
// keep PSI identifiers out of the qsym parser, even for a parameter named pi.
string applyArguments(ref FunctionSyntax syntax, string term, FunctionDef entry,
                      Translator compiler, ref string[string] aliases) {
    Env env;
    bool[string] used;
    foreach (p; entry.params) used[p.getName] = true;
    foreach (name; entry.retNames) used[name] = true;
    string argument(string name, string ty) {
        auto symbol = text("psiQuery", aliases.length, "Arg");
        syntax.declare(symbol ~ ":" ~ ty);
        aliases[symbol] = name;
        return symbol;
    }
    foreach (name; compiler.realParameters()) {
        while (name in used) name ~= "'";
        used[name] = true;
        term = "(" ~ term ~ ")(" ~ argument(name, "ℝ") ~ ")";
    }
    string[] inputs;
    foreach (p; entry.params) {
        auto value = argument(p.getName, compiler.typeName(p.vtype, env));
        inputs ~= value;
        env[p] = value;
    }
    if (!inputs.length) return term;
    auto actual = entry.isTuple && inputs.length == 1 ? "(" ~ inputs[0] ~ ",)" : Translator.pack(inputs);
    return "(" ~ term ~ ")(" ~ actual ~ ")";
}

void checkArguments(ref FunctionSyntax syntax, string[string] aliases) {
    foreach (v; syntax.scalar.variables)
        enforce(v.name in aliases, "unbound scalar in qsym translation: " ~ v.name);
    foreach (v; syntax.functions)
        enforce(v.name in aliases, "unbound function in qsym translation: " ~ v.name);
}

// Rename variables by their IR slots, without substituting into printed text
// or letting output names capture unrelated binders.
FunctionSyntax namedSyntax(FunctionSyntax syntax, string[string] aliases) {
    if (aliases.length) {
        syntax.scalar.variables = syntax.scalar.variables.dup;
        syntax.functions = syntax.functions.dup;
        foreach (ref v; syntax.scalar.variables) v.name = aliases.get(v.name, v.name);
        foreach (ref v; syntax.functions) v.name = aliases.get(v.name, v.name);
    }
    return syntax;
}
