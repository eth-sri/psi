// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymcounters;

mixin template QCounters() {
    import ast.declaration, ast.expression;
    import ast.semantic_ : isPreludeCall;
    import qsym.number : Rational;
    import std.conv : text;

    struct CountedSum {
        Rational low, evidence, mean;
        Rational[] widths;
        string posterior;
    }
    CountedSum countedSum;

    string countedCDF(string axis) {
        return uniformSum(countedSum.low,countedSum.widths,false,axis);
    }

    // Given exactly k of n iid uniforms below a cut, every choice of k
    // positions gives the same law of the sum. Within a fixed choice the
    // draws are independent uniforms on the indicated subintervals.
    // The evidence is the binomial probability, including all choices.
    private string countedUniformSum(FunctionDef entry) {
        auto body = entry.body_.s;
        if (entry.params.length || entry.context || body.length < 5) return null;
        auto loop = cast(RepeatExp)unscopedStatement(body[$-3]);
        auto obs = cast(ObserveExp)unscopedStatement(body[$-2]);
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!loop || !obs || !ret || !ret.e || loop.bdy.s.length != 3) return null;
        auto eq = cast(EqExp)observationOperand(obs.e);
        auto def = cast(DefineExp)unscopedStatement(loop.bdy.s[0]);
        if (!eq || !def) return null;
        auto draw = cast(CallExp)observationOperand(def.e2);
        if (!draw || isPreludeCall(draw) != "uniform") return null;
        auto args = cast(TupleExp)observationOperand(draw.arg);
        if (!args || args.e.length != 2) return null;
        Declaration variable(Expression e) {
            auto id = cast(Identifier)observationOperand(e);
            return id ? id.meaning : null;
        }
        auto sample = variable(def.e1);
        if (!sample) return null;

        // Each accumulator has one additive update. Track its checked
        // input and the declaration that leaves the enclosing block.
        Expression increment(Expression stmt, out Declaration input, out Declaration output) {
            auto assign = cast(AAssignExp)stmt;
            auto id = assign ? cast(Identifier)assign.e1 : null;
            if (!id || !id.meaning) return null;
            input = id.meaning;
            output = destination(id,assign.replacements).mergedInto;
            if (!output) return null;
            if (cast(AddAssignExp)stmt) return assign.e2;
            if (!cast(AssignExp)stmt) return null;
            auto sum = cast(AddExp)observationOperand(assign.e2);
            if (!sum) return null;
            if (variable(sum.e1) is input) return sum.e2;
            if (variable(sum.e2) is input) return sum.e1;
            return null;
        }
        auto first = unscopedStatement(loop.bdy.s[1]), second = unscopedStatement(loop.bdy.s[2]);
        auto branch = cast(IteExp)first;
        auto update = branch ? second : first;
        if (!branch) branch = cast(IteExp)second;
        if (!branch || !branch.then || branch.then.s.length != 1 ||
            (branch.othw && branch.othw.s.length)) return null;
        Declaration sumIn, sumOut, countIn, countOut;
        auto add = increment(update,sumIn,sumOut);
        auto step = increment(unscopedStatement(branch.then.s[0]),countIn,countOut);
        if (!add || !step || variable(add) !is sample || variable(ret.e) !is sumOut) return null;
        // The counter merges first from the conditional, then from the loop.
        countOut = countOut.mergedInto;
        if (!countOut || countOut is sumOut) return null;
        auto target = variable(eq.e1) is countOut ? eq.e2 :
                      variable(eq.e2) is countOut ? eq.e1 : null;
        if (!target) return null;

        Rational[Declaration] constants;
        foreach (stmt; body[0..$-3]) {
            auto init = cast(DefineExp)unscopedStatement(stmt);
            auto id = init ? variable(init.e1) : null;
            Rational value;
            if (!id || !thresholdConstant(init.e2,value,constants)) return null;
            constants[id] = value;
        }
        Rational size;
        if (!thresholdConstant(loop.num,size,constants) || !size.small ||
            size.integer < 1 || size.integer > 12) return null;
        // Exclude mutable variables from the bounds, threshold and step.
        bool take(Declaration input, out Rational value) {
            for (auto d = input; d; d = d.splitFrom) if (auto v = d in constants) {
                value = *v;
                constants.remove(d);
                return true;
            }
            return false;
        }
        Rational offset, start, delta, selected, lo, hi, cut;
        if (!take(sumIn,offset) || !take(countIn,start) ||
            !thresholdConstant(step,delta,constants) || delta <= Rational(0) ||
            !thresholdConstant(target,selected,constants) ||
            !thresholdConstant(args.e[0],lo,constants) ||
            !thresholdConstant(args.e[1],hi,constants) || hi <= lo) return null;
        auto cmp = cast(ABinaryExp)observationOperand(branch.cond);
        bool below = !!cast(LtExp)cmp || !!cast(LeExp)cmp;
        if (!below && !cast(GtExp)cmp && !cast(GeExp)cmp) return null;
        auto bound = cmp.e2;
        if (variable(cmp.e1) !is sample) {
            if (variable(cmp.e2) !is sample) return null;
            below = !below;
            bound = cmp.e1;
        }
        if (!thresholdConstant(bound,cut,constants)) return null;
        if (cut < lo) cut = lo;
        if (cut > hi) cut = hi;
        auto k = (selected-start)/delta;
        if (!k.small || k.integer < 0 || k > size) return reject("ℝ");
        auto n = size.integer, lower = below ? k.integer : n-k.integer;
        CountedSum law;
        law.low = offset + Rational(lower)*lo + Rational(n-lower)*cut;
        law.evidence = Rational(1);
        law.mean = law.low;
        foreach (i; 0L..n) {
            auto width = i < lower ? cut-lo : hi-cut;
            if (width.zero) return reject("ℝ");
            law.widths ~= width;
            law.mean = law.mean + width/Rational(2);
            law.evidence = law.evidence * (width/(hi-lo));
            if (i < lower) law.evidence = law.evidence * Rational(n-i)/Rational(i+1);
            if (law.evidence.words > 64) return null;
        }
        law.posterior = uniformSum(law.low,law.widths);
        if (!law.posterior) return null;
        countedSum = law;
        return law.evidence.one ? law.posterior : text("scaleD((",law.evidence,"),",law.posterior,")");
    }
}
