// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymconvolution;

mixin template QConvolution() {
    import qsymcounters : QCounters;
    mixin QCounters!();
    import qsymconditioning : QConditioning;
    mixin QConditioning!();
    import qsympiecewise : QPiecewise;
    mixin QPiecewise!();
    import qsymchange : QChangeOfVariables;
    mixin QChangeOfVariables!();
    import qsym.number : Rational;
    import qsymknots : BoxKnots, PowerCell;
    BoxKnots smoothKnots;
    Rational smoothVariance;
    import qsymproducts : UniformCuts, UniformProduct, UniformProductLaw, productCDF;
    UniformProductLaw productLaw;
    import qsymcontinuous : ContinuousLaw;
    import samplefrom : Token;
    import std.conv : text;
    import std.array : join;

    // A polynomial moment can be easier to integrate before changing
    // variables. Keep its original pushforward for those queries.
    bool preferPushforward;
    bool hasNormalizedDensity;
    string analyticMean; // only for the matching normalized terminal law
    import qsymnormalproduct : NormalProduct;
    NormalProduct normalProduct;

    // The offsets of independent U(0,width[i]) add to 'low'. The density
    // on [low,high] is the (n-1)st truncated power at low differenced once
    // by each width and divided by (n-1)! times the product of the widths.
    // Collect equal knots before emitting. Explicit compact support keeps the
    // individual integrals finite even when the polynomial tails cancel.
    private static string uniformSum(Rational low, Rational[] widths, bool timesUnit = false,
                                     string cdfAxis = null) {
        if (!cdfAxis && !timesUnit && widths.length == 1)
            return ContinuousLaw(Token.uniform, "(" ~ low.toString ~ ")",
                "(" ~ (low + widths[0]).toString ~ ")").distribution("t");
        BoxKnots grid;
        if (!grid.build(low,widths)) return null;
        return boxLaw(grid,low,timesUnit,cdfAxis);
    }

    private static string boxLaw(BoxKnots grid, Rational low, bool timesUnit, string cdfAxis) {
        auto high = grid.high, denominator = grid.volume;
        foreach (i; 1..grid.order) denominator = denominator * Rational(i);
        // Integrating each truncated power raises its degree by one.
        // Above the final knot the whole CDF is one.
        auto t = cdfAxis ? cdfAxis : "t";
        auto degree = grid.order - 1;
        if (cdfAxis) denominator = denominator * Rational(++degree);
        string[] terms;
        foreach (k; grid.terms) {
            if (k.coefficient.zero || k.position == high) continue;
            auto x = "(" ~ k.position.toString ~ ")";
            if (!timesUnit) {
                auto c = k.coefficient;
                foreach (j; 1..k.derivative+1) c = c/Rational(degree+j);
                terms ~= text("(", c, ")*[", x, "≤",t,"∧",t,"≤(", high, ")]*(",t,"-", x, ")^", degree+k.derivative);
                continue;
            }
            // For S≥0 and U an independent unit uniform, U·S has density
            // ∫[t,high] f_S(s)/s ds. For one or two summands integrate
            // 1/s or (s-x)/s = 1-x/s from max(t,x) to high.
            auto m = k.position.zero ? "t" : "max(t," ~ x ~ ")";
            auto tail = text("log((",high,")/",m,")");
            if (grid.order == 2)
                tail = text("(",high,")-",m,k.position.zero ? "" : "-" ~ x ~ "*" ~ tail);
            terms ~= text("(",k.coefficient,")*(",tail,")");
        }
        auto score = "(" ~ terms.join("+") ~ ")/(" ~ denominator.toString ~ ")";
        if (cdfAxis) return text("(",score,"+[(",high,")<",t,"])");
        if (timesUnit) {
            auto lower = low.zero && grid.order == 1 ? "0<t" : "0≤t";
            score = text("if ",lower,"∧t≤(",high,") then ",score," else 0");
        }
        return "weightD(λ(t:ℝ)." ~ score ~ ",lebesgueD())";
    }

    import qsym.ir : Arena;
    import qsym.functional : FunctionResult;
    // A loop or nested update can hide the linear combination at source
    // level. Read the simplified terminal kernel: each bind must be an
    // independent bounded power density, and the final outcome must be an
    // unconditional successful affine point. Beta reduction at fresh
    // real variables discharges only guards proved total by qsym.
    static string boundBoxSum(Arena arena, FunctionResult law, bool tagged, bool normalize) {
        import qsym.ir : Sort, Term, Op;
        import qsym.binding : BoundOp;
        import qsym.integration : integralAffine;
        auto b = law.bindings;
        auto t = law.reduction.output;
        if (law.exhausted || b is null || b.context(t) != b.empty()) return null;
        Term[] axes;
        PowerCell[] cells;
        while (b.node(t).op == BoundOp.distributionBind) {
            if (axes.length == 6) return null;
            auto bind = b.node(t);
            auto source = b.node(b.at(bind.a));
            auto k = b.node(b.at(bind.b));
            if (k.op != BoundOp.lambda || source.op != BoundOp.distributionWeight ||
                b.node(b.at(source.b)).op != BoundOp.distributionLebesgue) return null;
            if (!axes.length && b.node(b.at(k.a)).op != BoundOp.distributionBind) return null;
            auto density = b.node(b.at(source.a));
            if (density.op != BoundOp.lambda) return null;
            auto x = arena.variable(Sort.real_,cast(uint)axes.length);
            auto input = b.scalar(b.empty(),x);
            auto weight = b.normalize(b.beta(b.at(density.a),input),512,true);
            if (weight.exhausted || b.node(weight.output).op != BoundOp.scalar) return null;
            PowerCell bounds;
            if (!bounds.read(arena,arena.at(b.node(weight.output).data),x)) return null;
            auto after = b.normalize(b.beta(b.at(k.a),input),1024,true);
            if (after.exhausted) return null;
            t = after.output;
            axes ~= x;
            cells ~= bounds;
        }
        if (axes.length < 2) return null;
        foreach (i; 0 .. (tagged ? 2 : 1)) {
            if (b.node(t).op != BoundOp.distributionDirac) return null;
            t = b.at(b.node(t).a);
        }
        if (b.node(t).op != BoundOp.scalar) return null;
        // Each additive term must depend affinely on at most one draw.
        // Combine aliases before taking the absolute widths.
        Rational low;
        auto slopes = new Rational[axes.length];
        uint budget = 128;
        bool collect(Term part) {
            if (!budget) return false;
            --budget;
            if (arena.view(part).op == Op.add)
                return collect(arena.viewChild(part,0)) && collect(arena.viewChild(part,1));
            Rational slope, offset;
            foreach (i,x; axes) if (integralAffine(arena,part,x,slope,offset)) {
                slopes[i] = slopes[i] + slope;
                low = low + offset;
                return true;
            }
            return false;
        }
        if (!collect(arena.at(b.node(t).data))) return null;
        BoxKnots grid;
        if (!grid.build(low,null)) return null;
        foreach (i,s; slopes) if (!cells[i].addTo(grid,s,normalize)) return null;
        return grid.order ? boxLaw(grid,low,false,null) : null;
    }

    // A unit uniform U has -log(U) ~ Exponential(1). The negative log
    // of the product of n independent unit uniforms is therefore Gamma(n,1).
    // Changing variables back leaves (-log u)^(n-1)/(n-1)! on (0,1].
    // Reusing one draw twice gives U² instead, with inverse derivative
    // 1/(2 sqrt u). Keep the singularity at zero outside the active arm.
    private static string uniformProduct(Rational scale, uint count, bool square) {
        if (!square) return UniformProduct(scale,count).kernel;
        auto u = "(t/(" ~ scale.toString ~ "))";
        auto denominator = scale < Rational(0) ? -scale : scale;
        return "weightD(λ(t:ℝ).if 0<" ~ u ~ "∧" ~ u ~ "≤1 then 1/(2*sqrt(" ~ u ~
            "))/(" ~ denominator.toString ~ ") else 0,lebesgueD())";
    }

    // There are no atoms, so strict and weak inequalities agree.
    private static string productComparison(uint count, Rational t, bool below) {
        if (t <= Rational(0)) return below ? "δ(false)" : "δ(true)";
        if (t >= Rational(1)) return below ? "δ(true)" : "δ(false)";
        auto cdf = productCDF(count,text("(",t,")"),text("log((",t.inverse,"))"));
        return comparisonLaw(cdf,below);
    }

    private static string comparisonLaw(string cdf, bool below) {
        return text("addD(scaleD(",cdf,",δ(",below,")),scaleD(1-(",cdf,"),δ(",!below,")))");
    }

    // For independent unit uniforms, sum(w[i]*U[i]^2) ≤ t cuts out a
    // positive orthant of an ellipsoid with radii sqrt(t/w[i]). Only use
    // its volume if no face of the unit cube clips it. Orthant volumes of
    // the unit ball satisfy V(0)=V(1)=1 and V(d)=π*V(d-2)/(2*d).
    private static string ellipsoidComparison(Rational[] weights, Rational t, bool below) {
        if (!weights.length) return null;
        if (weights[0] < Rational(0)) {
            foreach (ref w; weights) w = -w;
            t = -t;
            below = !below;
        }
        auto high = Rational(0);
        foreach (w; weights) {
            if (w <= Rational(0)) return null;
            high = high+w;
            if (high.words > 32) return null;
        }
        if (t <= Rational(0)) return below ? "δ(false)" : "δ(true)";
        if (t >= high) return below ? "δ(true)" : "δ(false)";
        auto radii2 = Rational(1);
        foreach (w; weights) {
            if (w < t) return null;
            radii2 = radii2*(t/w);
            if (radii2.words > 32) return null;
        }
        auto volume = Rational(1);
        for (auto d = weights.length; d >= 2; d -= 2)
            volume = volume/Rational(2*d);
        return comparisonLaw(text("(",volume,")*π^",weights.length/2,"*sqrt((",radii2,"))"),below);
    }

    // Convolving with an independent uniform takes a difference of CDFs.
    // Evaluate each logarithm only inside the support. An outer log is
    // valid when the sum is positive a.s. Its inverse contributes exp(t).
    private static string shiftedCDF(Axis)(Axis axis, Rational scale, Rational shift,
                                           Rational width, bool logarithmic) {
        import core.bitop : popcnt;
        auto y = logarithmic ? "exp(t)" : "t";
        string cdf(Rational endpoint) {
            auto x = text("((",y,"-(",endpoint,"))/(",scale,"))");
            if (axis.expSource) {
                auto a = axis.logLow, b = a + axis.logWidth;
                return text("(if exp((",a,"))<",x," then (if ",x,"<exp((",b,")) then ",
                    "(log(",x,")-(",a,"))/(",axis.logWidth,") else 1) else 0)");
            }
            auto middle = productCDF(popcnt(axis.uniforms),x,"(-log(" ~ x ~ "))");
            return text("(if 0<",x," then (if ",x,"<1 then ",middle," else 1) else 0)");
        }
        auto other = shift+width;
        if (logarithmic && (scale < Rational(0) || shift < Rational(0) || other < Rational(0)))
            return null;
        if ((width < Rational(0)) != (scale < Rational(0))) {
            import std.algorithm : swap;
            swap(shift,other);
        }
        if (width < Rational(0)) width = -width;
        return text("weightD(λ(t:ℝ).",logarithmic ? "exp(t)*" : "",
                    "(",cdf(shift),"-",cdf(other),")/(",width,"),lebesgueD())");
    }

    // A sum of n independent centered Gaussian squares, each scaled to
    // variance v, has Gamma(n/2,2v) law. Evaluate Γ(n/2) by recurrence
    // from Γ(1)=1 or Γ(1/2)=sqrt(π), leaving the origin outside the mask.
    private static string squaredNormals(Rational v, uint n) {
        auto scale = Rational(2) * v;
        auto u = "(t/(" ~ scale.toString ~ "))";
        Rational denominator = scale;
        for (uint j = n; j > 2; j -= 2)
            denominator = denominator * Rational(j-2) / Rational(2);
        auto power = n % 2 ? n/2 : n/2-1;
        auto factor = power ? text("*",u,"^",power) : "";
        if (n % 2) factor ~= "/sqrt(π*" ~ u ~ ")";
        return text("weightD(λ(t:ℝ).if 0<t then exp(-",u,")",factor,
                    "/(",denominator,") else 0,lebesgueD())");
    }

    // Only choose a presentation at the outer PSI return. Replacing a
    // distribution inside a qsym expression could change the evaluation of a
    // partial test, even if both presentations describe the same law.
    private string continuousReturnLaw(FunctionDef entry) {
        import ast.declaration, ast.expression, ast.type;
        import astopt : trace, deferIntegration;
        if (deferIntegration || trace) return null;
        if (!entry.body_.s.length) return null;
        if (entry.ret.isTupleTy) {
            if (auto law = conditionedGaussian(entry)) return law;
            return independentReturnLaw(entry);
        }
        if (isNumericTy(entry.ret) == NumericType.Bool) return independentReturnLaw(entry);
        if (isNumericTy(entry.ret) != NumericType.ℝ) return null;

        if (auto law = countedUniformSum(entry)) return law;
        if (continuousRank(entry))
            return ContinuousLaw(Token.uniform,"0","1").distribution("t");
        if (auto law = independentReturnLaw(entry)) return law;
        if (auto law = conditionedGaussian(entry)) return law;
        auto law = preferPushforward ? null : monotoneUniform(entry);
        if (!law) law = piecewiseReturn(entry);
        if (law && !clippedPosterior.length) hasNormalizedDensity = true;
        return law;
    }

    // Only simple scalar updates are eligible. Compound assignments use
    // the type checker's resolved operation and its recorded destination.
    private bool updateCoordinate(T)(Expression e, ref T[Declaration] values,
                                     bool delegate(Expression, out T) read) {
        import ast.expression;
        if (auto discard = cast(ForgetExp)e) return !discard.val;
        bool bind(Expression left, Expression right, AAssignExp.Replacement[] changes) {
            auto id = cast(Identifier)left;
            T value;
            if (!id || !id.meaning || !read(right,value)) return false;
            values[destination(id,changes)] = value;
            return true;
        }
        if (auto d = cast(DefineExp)e) return bind(d.e1,d.e2,d.replacements);
        if (auto d = cast(AssignExp)e) return bind(d.e1,d.e2,d.replacements);
        if (auto d = cast(AddAssignExp)e) return bind(d.e1,d.operation,d.replacements);
        if (auto d = cast(SubAssignExp)e) return bind(d.e1,d.operation,d.replacements);
        if (auto d = cast(MulAssignExp)e) return bind(d.e1,d.operation,d.replacements);
        return false;
    }

    // Prove that a direct two-argument function is an extremum by its
    // checked body. The comparison and both arms must refer to the exact
    // formal parameters. An optional single assignment can name the result.
    private static string selectionOrder(CallExp call) {
        import ast.declaration, ast.expression, ast.type;
        auto id = cast(Identifier)call.e;
        auto fn = id ? cast(FunctionDef)id.meaning : null;
        if (!fn || fn.context || !fn.isTuple || fn.params.length != 2 ||
            fn.isConstructor || !fn.body_ || !fn.body_.s.length || fn.body_.s.length > 2 ||
            isNumericTy(fn.ret) != NumericType.ℝ) return null;
        foreach (p; fn.params) if (isNumericTy(p.vtype) != NumericType.ℝ) return null;
        auto ret = cast(ReturnExp)unscopedStatement(fn.body_.s[$-1]);
        if (!ret || !ret.e) return null;
        auto value = observationOperand(ret.e);
        if (fn.body_.s.length == 2) {
            auto def = cast(DefineExp)unscopedStatement(fn.body_.s[0]);
            auto lhs = def ? cast(Identifier)def.e1 : null, rhs = cast(Identifier)value;
            if (!lhs || !lhs.meaning || !rhs || !rhs.meaning || !rhs.meaning.isSplitFrom(lhs.meaning))
                return null;
            value = observationOperand(def.e2);
        }
        auto choice = cast(IteExp)value;
        if (!choice || !choice.then || !choice.othw ||
            choice.then.s.length != 1 || choice.othw.s.length != 1) return null;
        auto cmp = cast(ABinaryExp)observationOperand(choice.cond);
        if (!cmp) return null;
        bool less = !!cast(LtExp)cmp || !!cast(LeExp)cmp;
        if (!less && !cast(GtExp)cmp && !cast(GeExp)cmp) return null;
        int index(Expression e) {
            auto arg = cast(Identifier)observationOperand(e);
            if (arg && arg.meaning) foreach (i,p; fn.params)
                if (arg.meaning.isSplitFrom(p)) return cast(int)i;
            return -1;
        }
        auto left = index(cmp.e1), right = index(cmp.e2);
        auto yes = index(choice.then.s[0]), no = index(choice.othw.s[0]);
        if (left+right != 1 || yes+no != 1) return null;
        return (yes == left) == less ? "min" : "max";
    }

    private string independentReturnLaw(FunctionDef entry) {
        import ast.declaration, ast.expression, ast.type;
        import ast.semantic_ : isPreludeCall, isBuiltInCall, BuiltIn;
        import qsymextreme : Extreme;
        import qsymnormal : GaussianSquares;
        import qsymspecial : SpecialLaw;
        import core.bitop : popcnt;
        import std.algorithm : all;
        // Each call adds an independent coordinate. A reference reuses the
        // existing coefficients, so x+x and two independent draws differ.
        // A unit uniform gets one bit. A derived product carries the union
        // of its sources, so overlapping factors cannot pass as independent.
        struct Axis {
            Rational variance; // positive for Gaussian noise
            uint uniforms;
            bool square;
            Rational[] gaussianSquare; // coefficients of a centered linear form
            string closedLaw;
            Extreme extreme;
            SpecialLaw special;
            uint expSource; // exp(U) with U uniform on [logLow,logLow+logWidth]
            Rational logLow, logWidth;
            string closedMean;
            NormalProduct product;
            string moment() {
                return special.kind.length ? special.mean :
                    extreme.active ? extreme.mean : closedMean;
            }
        }
        Axis[] axes;
        static struct Form {
            Rational offset;
            Rational[] coefficients;
            bool constant() { return coefficients.all!(c => c.zero); }
            Rational at(size_t i) { return i < coefficients.length ? coefficients[i] : Rational(0); }
            Form plus(Form b, Rational factor) {
                import std.algorithm : max;
                auto result = Form(offset + factor * b.offset);
                result.coefficients = new Rational[max(coefficients.length, b.coefficients.length)];
                foreach (i, ref c; result.coefficients) c = at(i) + factor * b.at(i);
                return result;
            }
        }
        // A single scaled uniform or product, with no translation.
        bool factors(Form v, out uint mask, out Rational scale) {
            if (!v.offset.zero) return false;
            foreach (i, c; v.coefficients) if (!c.zero) {
                if (mask || !axes[i].uniforms || axes[i].square) return false;
                mask = axes[i].uniforms;
                scale = c;
            }
            return mask != 0;
        }
        // The absolute value of a uniform centered at zero is uniform
        // on [0,half-width]. Retain the underlying draw for alias checks.
        bool centeredUniform(Form v, out uint source, out Rational scale) {
            auto start = v.offset;
            v.offset = Rational(0);
            return !start.zero && factors(v,source,scale) && popcnt(source) == 1 &&
                start+start == -scale;
        }
        // X·Y is a scaled square when the two centered Gaussian forms
        // are proportional. Keep the original coefficients for covariance.
        bool gaussianSquare(Form l, Form r, out Rational scale) {
            if (!l.offset.zero || !r.offset.zero) return false;
            foreach (i, axis; axes) {
                auto x = l.at(i), y = r.at(i);
                if (x.zero && y.zero) continue;
                if (axis.variance.zero || x.zero || y.zero) return false;
                if (scale.zero) scale = y/x;
                else if (y != scale*x) return false;
            }
            return !scale.zero;
        }
        bool appendAxis(ref Form f, Axis axis, Rational scale) {
            if (axes.length >= 128 || scale.words > 32) return false;
            axes ~= axis;
            f.coefficients = f.coefficients.dup;
            f.coefficients.length = axes.length;
            f.coefficients[$-1] = scale;
            return true;
        }

        // Distribute one unit source across an independent affine form.
        // Retain both source IDs in every product, including repeated uses.
        bool distribute(Form lhs, Form rhs, out Form f) {
            uint common;
            Rational scale;
            if (!factors(lhs,common,scale) || popcnt(common) != 1 ||
                (scale*rhs.offset).words > 32) return false;
            foreach (i,c; rhs.coefficients) if (!c.zero) {
                auto axis = axes[i];
                if (axis.square || popcnt(axis.uniforms) != 1 || (axis.uniforms & common)) return false;
            }
            f = Form.init.plus(lhs,rhs.offset);
            foreach (i,c; rhs.coefficients) if (!c.zero)
                if (!appendAxis(f,Axis(Rational(0),common | axes[i].uniforms),scale*c)) return false;
            return true;
        }

        string scaledSum(Form f) {
            import core.bitop : bsf;
            if (!f.offset.zero) return null;
            uint common = uint.max;
            foreach (i,c; f.coefficients) if (!c.zero) {
                auto axis = axes[i];
                if (axis.square || popcnt(axis.uniforms) > 2) return null;
                common &= axis.uniforms;
            }
            if (popcnt(common) != 1) return null;
            Rational low;
            Rational[32] weights;
            foreach (i,c; f.coefficients) if (!c.zero) {
                auto other = axes[i].uniforms & ~common;
                if (!other) low = low+c;
                else weights[bsf(other)] = weights[bsf(other)]+c;
            }
            Rational[] widths;
            foreach (w; weights) {
                if (w.zero) continue;
                if (w < Rational(0)) { low = low+w; w = -w; }
                widths ~= w;
            }
            if (!widths.length || widths.length > 2 || low < Rational(0)) return null;
            auto mean = low/Rational(2);
            foreach (w; widths) mean = mean+w/Rational(4);
            analyticMean = mean.toString;
            return uniformSum(low,widths,true);
        }

        // Admit a single uniform, an affine Gaussian, or a previously
        // collected extremum of the same kind. Source identities survive
        // both assignment and a change of sign.
        bool operand(Form v, bool minimum, out Extreme result) {
            uint normals;
            Rational variance;
            foreach (i,c; v.coefficients) if (!c.zero) {
                if (result.active) return false;
                auto axis = axes[i];
                if (!axis.variance.zero) {
                    if (i >= uint.sizeof*8) return false;
                    normals |= 1u << i;
                    variance = variance + c*c*axis.variance;
                    if (variance.words > 32) return false;
                } else if (normals) return false;
                else if (axis.extreme.active) {
                    if (!v.offset.zero || !c.one || axis.extreme.minimum != minimum) return false;
                    result = axis.extreme;
                } else if (!axis.square && popcnt(axis.uniforms) == 1) {
                    auto a = v.offset, b = a + c;
                    result = a < b ? Extreme.draw(minimum,axis.uniforms,Token.uniform,a,b)
                                   : Extreme.draw(minimum,axis.uniforms,Token.uniform,b,a);
                } else return false;
            }
            if (normals) result = Extreme.draw(minimum,normals,Token.gauss,v.offset,variance);
            return result.active;
        }
        bool compare(Form a, Form b, bool minimum, out Form f) {
            if (a.constant && b.constant) {
                f = (a.offset < b.offset) == minimum ? a : b;
                return true;
            }
            if (a.offset == b.offset && a.plus(b,Rational(-1)).constant) { f = a; return true; }
            Extreme left, right;
            if (a.constant || b.constant) {
                f = a.constant ? b : a;
                return operand(f,minimum,left) && left.neutral(a.constant ? a.offset : b.offset);
            }
            if (!operand(a,minimum,left) || !operand(b,minimum,right) || !left.merge(right)) return false;
            Axis axis;
            axis.extreme = left;
            return appendAxis(f,axis,Rational(1));
        }

        // Compute the covariance matrix of two centered affine forms.
        // Shared noise is included in the cross term, even if one of its
        // coefficients has changed sign or several sources cancel.
        bool centeredPair(Form l, Form r, out Rational xx, out Rational xy, out Rational yy) {
            if (!l.offset.zero || !r.offset.zero) return false;
            foreach (i,axis; axes) {
                auto x = l.at(i), y = r.at(i);
                if (x.zero && y.zero) continue;
                if (axis.variance.zero) return false;
                xx = xx+x*x*axis.variance;
                xy = xy+x*y*axis.variance;
                yy = yy+y*y*axis.variance;
                if (xx.words>64 || xy.words>64 || yy.words>64) return false;
            }
            return true;
        }

        NormalProduct pairedProduct(Form l, Form r) {
            Rational xx,xy,yy;
            if (centeredPair(l,r,xx,xy,yy)) return NormalProduct.normals(xx,xy,yy);
            // A single uniform axis is independent of all Gaussian noises.
            if (!centeredPair(l,Form.init,xx,xy,yy)) {
                if (!centeredPair(r,Form.init,xx,xy,yy)) return NormalProduct.init;
                r = l;
            }
            auto lo = r.offset;
            r.offset = Rational(0);
            uint source;
            Rational width;
            if (!factors(r,source,width) || popcnt(source)!=1) return NormalProduct.init;
            return NormalProduct.uniform(xx,lo,lo+width);
        }

        // X and Y can share Gaussian sources. Subtracting the projection
        // Cov(X,Y)/Var(Y) * Y from X leaves an independent normal, so the
        // quotient is a shifted Cauchy. A nondegenerate Y vanishes on a
        // null set. Keep singular covariance on the general path.
        string quotient(Form numerator, Form denominator, out string moment) {
            if (numerator.constant && denominator.offset.zero) {
                foreach (i,c; denominator.coefficients) if (!c.zero) {
                    if (!denominator.coefficients[i+1..$].all!(x => x.zero)) return null;
                    return axes[i].special.reciprocal(numerator.offset/c,moment);
                }
                return null;
            }
            Rational xx,xy,yy;
            if (centeredPair(numerator,denominator,xx,xy,yy)) {
                auto det = xx*yy-xy*xy;
                if (det <= Rational(0)) return null;
                auto center = xy/yy, scale2 = det/(yy*yy);
                return text("weightD(λ(t:ℝ).sqrt((",scale2,"))/(π*((",scale2,")+(t-(",center,"))^2)),lebesgueD())");
            }

            // For independent centered uniforms integrate |y| over the
            // intersection of the strips |y|≤b and |ty|≤a.
            uint first, second;
            Rational a, b;
            auto x0 = numerator.offset, y0 = denominator.offset;
            numerator.offset = denominator.offset = Rational(0);
            if (!factors(numerator,first,a) || !factors(denominator,second,b) ||
                first == second || popcnt(first) != 1 || popcnt(second) != 1 ||
                x0+x0 != -a || y0+y0 != -b) return null;
            auto scale = a/b;
            if (scale < Rational(0)) scale = -scale;
            return text("weightD(λ(t:ℝ).if abs(t)≤(",scale,") then 1/(",Rational(4)*scale,")",
                        " else (",scale,")/(4*t^2),lebesgueD())");
        }

        Form[Declaration] locals;
        bool lookup(Declaration d, out Form f) {
            for (; d; d = d.splitFrom)
                if (auto v = d in locals) { f = *v; return true; }
            return false;
        }
        uint visits;
        bool[FunctionDef] expanding;
        bool read(Expression e, out Form f) {
            if (++visits > 4096) return false;
            e = observationOperand(e);
            auto t = isNumericTy(e.type);
            if (!t || t > NumericType.ℝ) return false;
            if (auto l = cast(LiteralExp)e) {
                auto value = observedScalar(l, null);
                if (!value.constant) return false;
                f.offset = value.value;
            } else if (auto id = cast(Identifier)e) {
                return lookup(id.meaning,f);
            } else if (auto ann = cast(TypeAnnotationExp)e) {
                return isNumericTy(ann.e.type) <= t && read(ann.e, f);
            } else if (auto neg = cast(UMinusExp)e) {
                Form a;
                if (!read(neg.e, a)) return false;
                f = Form.init.plus(a, Rational(-1));
            } else if (auto call = cast(CallExp)e) {
                // In this fragment the prefix has unit mass and no rejected
                // or erroneous paths. A capitalized query integrates over
                // that entire prefix, including already-bound draws.
                if (isBuiltInCall(call) == BuiltIn.Expectation) {
                    Form argument;
                    if (!read(call.arg,argument) || !argument.offset.zero) return false;
                    foreach (i,c; argument.coefficients) if (!c.zero) {
                        if (!c.one || !argument.coefficients[i+1..$].all!(x => x.zero)) return false;
                        Axis point;
                        point.closedMean = axes[i].moment;
                        if (!point.closedMean) return false;
                        point.closedLaw = "δ((" ~ point.closedMean ~ ":ℝ))";
                        return appendAxis(f,point,Rational(1));
                    }
                    return false;
                }
                auto name = isPreludeCall(call);
                if (!name) name = selectionOrder(call);
                if (!name && !call.isSquare) {
                    // Re-read a closed nullary helper on every invocation.
                    // Reject any other statements that could have effects.
                    auto id = cast(Identifier)call.e;
                    auto fn = id ? cast(FunctionDef)id.meaning : null;
                    auto args = cast(TupleExp)call.arg;
                    if (fn && !fn.context && !fn.capturedDecls.length && !fn.isConstructor &&
                        fn.isTuple && !fn.params.length && args && !args.e.length &&
                        isNumericTy(fn.ret) == NumericType.ℝ && fn.body_ && fn.body_.s.length == 1) {
                        auto ret = cast(ReturnExp)unscopedStatement(fn.body_.s[0]);
                        if (!ret || !ret.e || expanding.length >= 64 || fn in expanding) return false;
                        expanding[fn] = true;
                        scope(exit) expanding.remove(fn);
                        return read(ret.e,f);
                    }
                }
                if (SpecialLaw.arity(name)) {
                    auto tuple = cast(TupleExp)call.arg;
                    Rational[] parameters;
                    foreach (arg; tuple ? tuple.e : [call.arg]) {
                        Form value;
                        if (!read(arg,value) || !value.constant) return false;
                        parameters ~= value.offset;
                    }
                    Axis axis;
                    axis.special = SpecialLaw.checked(name,parameters);
                    return axis.special.kind.length && appendAxis(f,axis,Rational(1));
                }
                if (name == "min" || name == "max") {
                    auto args = cast(TupleExp)call.arg;
                    Form a, b;
                    return args && args.e.length == 2 && read(args.e[0],a) && read(args.e[1],b)
                        && compare(a,b,name == "min",f);
                }
                if (!preferPushforward && name == "exp") {
                    Form arg;
                    if (!read(call.arg,arg)) return false;
                    Axis axis;
                    axis.logLow = arg.offset;
                    arg.offset = Rational(0);
                    if (!factors(arg,axis.expSource,axis.logWidth) || popcnt(axis.expSource) != 1)
                        return false;
                    if (axis.logWidth < Rational(0)) {
                        axis.logLow = axis.logLow + axis.logWidth;
                        axis.logWidth = -axis.logWidth;
                    }
                    return appendAxis(f,axis,Rational(1));
                }
                auto kind = continuousKind(call);
                if (kind != Token.uniform && kind != Token.gauss) return false;
                auto args = cast(TupleExp)call.arg;
                Form a, b;
                if (!args || args.e.length != 2 || !read(args.e[0], a) || !read(args.e[1], b)) return false;
                auto size = kind == Token.uniform ? b.plus(a, Rational(-1)) : b;
                if (size.constant && size.offset.zero) { f = a; return true; }
                if (kind == Token.gauss) {
                    if (!size.constant || size.offset < Rational(0)) return false;
                    f = a;
                    return appendAxis(f, Axis(size.offset), Rational(1));
                }
                if (axes.length >= uint.sizeof*8) return false;
                uint fresh = 1u << axes.length;
                if (size.constant && size.offset > Rational(0)) {
                    // Use -w U for Uniform(-w,0), a useful orientation when
                    // multiplying it by another independent uniform.
                    bool reverse = b.constant && b.offset.zero;
                    f = reverse ? b : a;
                    return appendAxis(f, Axis(Rational(0), fresh), reverse ? -size.offset : size.offset);
                }
                // Uniform(0,X) with X ≥ 0 is X U, including the atom when X = 0.
                uint mask;
                Rational scale;
                if (!a.constant || !a.offset.zero || !factors(b, mask, scale) || scale < Rational(0))
                    return false;
                return appendAxis(f, Axis(Rational(0), mask | fresh), scale);
            } else if (auto op = cast(ABinaryExp)e) {
                Form l, r;
                if (t == NumericType.Bool || !read(op.e1, l) || !read(op.e2, r)) return false;
                if (cast(AddExp)e) f = l.plus(r, Rational(1));
                else if (cast(SubExp)e) f = l.plus(r, Rational(-1));
                else if (cast(MulExp)e && l.constant) f = Form.init.plus(r, l.offset);
                else if (cast(MulExp)e && r.constant) f = Form.init.plus(l, r.offset);
                else if (cast(DivExp)e && r.constant && !r.offset.zero)
                    f = Form.init.plus(l, r.offset.inverse);
                else if (cast(DivExp)e && (!preferPushforward || l.constant)) {
                    Axis axis;
                    axis.closedLaw = quotient(l,r,axis.closedMean);
                    return axis.closedLaw.length && appendAxis(f,axis,Rational(1));
                } else if (cast(MulExp)e || (cast(PowExp)e && r.constant && r.offset == Rational(2))) {
                    if (cast(PowExp)e) r = l;
                    uint a, b;
                    Rational x, y;
                    if (gaussianSquare(l,r,x)) {
                        Axis source;
                        source.gaussianSquare = l.coefficients;
                        return appendAxis(f,source,x);
                    }
                    if (centeredUniform(l,a,x) && centeredUniform(r,b,y) && a == b)
                        return appendAxis(f,Axis(Rational(0),a,true),x*y/Rational(4));
                    if (!factors(l, a, x) || !factors(r, b, y)) {
                        Axis candidate;
                        candidate.product = pairedProduct(l,r);
                        if (candidate.product.active) return appendAxis(f,candidate,Rational(1));
                        return distribute(l,r,f) || distribute(r,l,f);
                    }
                    bool square = a == b && popcnt(a) == 1;
                    if ((a & b) && !square) return false;
                    return appendAxis(f, Axis(Rational(0), a | b, square), x * y);
                } else return false;
            } else return false;
            return f.offset.words <= 32 && f.coefficients.all!(c => c.words <= 32);
        }

        UniformCuts cuts;
        // A comparison may be observed directly or through an immediately
        // preceding local binding. No other read of that binding is modeled.
        bool step(Expression[] statements, ref size_t index) {
            auto stmt = unscopedStatement(statements[index]);
            auto obs = cast(ObserveExp)stmt;
            auto condition = obs ? obs.e : null;
            if (auto def = cast(DefineExp)stmt) if (index+1 < statements.length) {
                auto next = cast(ObserveExp)unscopedStatement(statements[index+1]);
                auto id = cast(Identifier)def.e1;
                auto use = next ? cast(Identifier)observationOperand(next.e) : null;
                if (id && use && use.meaning && destination(id,def.replacements) is use.meaning) {
                    condition = def.e2;
                    ++index;
                }
            }
            if (!condition) return updateCoordinate(stmt,locals,&read);
            auto test = cast(ABinaryExp)observationOperand(condition);
            bool below = !!cast(LeExp)test || !!cast(LtExp)test;
            if (!below && !cast(GeExp)test && !cast(GtExp)test) return false;
            Form l,r;
            if (!read(test.e1,l) || !read(test.e2,r)) return false;
            auto diff = l.plus(r,Rational(-1));
            auto bound = -diff.offset;
            diff.offset = Rational(0);
            uint mask;
            Rational scale;
            return factors(diff,mask,scale) && cuts.observe(mask,bound/scale,below != (scale<Rational(0)));
        }

        // Re-evaluate the assignments with fresh coordinates at each
        // iteration. Only the checker's loop-carried declarations survive
        // the back edge. Apart from source cuts, reject effects, nesting
        // and nonconstant ranges.
        bool iterate(Expression e) {
            CompoundExp block;
            Declaration index;
            long start, end;
            bool bound(Expression x, out long n) {
                Form v;
                if (!read(x,v) || !v.constant || !v.offset.small) return false;
                n = v.offset.integer;
                return n >= 0;
            }
            if (auto repeat = cast(RepeatExp)e) {
                if (!bound(repeat.num,end)) return false;
                block = repeat.bdy;
            } else if (auto loop = cast(ForExp)e) {
                auto range = loop.aggr.isRange;
                if (!range || range.step || range.leftExclusive || !range.rightExclusive ||
                    !bound(range.left,start) || !bound(range.right,end)) return false;
                block = loop.bdy;
                index = loop.loopVar;
            } else return false;
            if (!block.blscope_ || start >= end || end-start > 128) return false;
            auto incoming = locals.dup, outgoing = locals.dup;
            foreach (j; start..end) {
                locals = incoming.dup;
                if (index) locals[index] = Form(Rational(j));
                for (size_t i; i<block.s.length; ++i) if (!step(block.s,i)) return false;
                foreach (d; block.blscope_.splitVars) {
                    foreach (last; block.blscope_.mergedVars) if (last.getId == d.getId) {
                        Form next;
                        if (!lookup(last,next)) return false;
                        incoming[d] = next;
                        outgoing[last.mergedInto] = next;
                    }
                }
            }
            locals = outgoing;
            return true;
        }

        auto body = entry.body_.s;
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!ret || !ret.e) return null;
        body = body[0..$-1];
        ABinaryExp comparison;
        if (isNumericTy(entry.ret) == NumericType.Bool) {
            auto test = observationOperand(ret.e);
            // Accept a directly returned comparison or its final binding.
            if (auto id = cast(Identifier)test) {
                if (!body.length) return null;
                auto d = cast(DefineExp)unscopedStatement(body[$-1]);
                auto name = d ? cast(Identifier)d.e1 : null;
                if (!name || destination(name,d.replacements) !is id.meaning) return null;
                test = observationOperand(d.e2);
                body = body[0..$-1];
            }
            if (!(cast(LeExp)test || cast(LtExp)test || cast(GtExp)test || cast(GeExp)test)) return null;
            comparison = cast(ABinaryExp)test;
        }
        for (size_t i; i<body.length; ++i)
            if (!step(body,i) && !iterate(unscopedStatement(body[i]))) return null;
        auto evidence = cuts.fraction();
        if (evidence.words > 64) return null;
        if (evidence.zero) return reject(typeName(entry.ret,null));
        if (comparison) {
            Form lhs, rhs;
            if (!read(comparison.e1,lhs) || !read(comparison.e2,rhs)) return null;
            auto difference = lhs.plus(rhs,Rational(-1));
            auto threshold = -difference.offset;
            difference.offset = Rational(0);
            uint mask;
            Rational scale;
            bool below = cast(LeExp)comparison || cast(LtExp)comparison;
            if (factors(difference,mask,scale)) {
                scale = scale*cuts.fraction(mask);
                hasNormalizedDensity = evidence.one;
                auto law = productComparison(popcnt(mask),threshold/scale,below != (scale < Rational(0)));
                return evidence.one ? law : text("scaleD((",evidence,"),",law,")");
            }
            if (cuts.observed) return null;
            uint sources;
            Rational[] weights;
            foreach (i,c; difference.coefficients) if (!c.zero) {
                auto axis = axes[i];
                if (!axis.square || (axis.uniforms & sources)) return null;
                sources |= axis.uniforms;
                weights ~= c;
            }
            auto law = ellipsoidComparison(weights,threshold,below);
            if (law.length) hasNormalizedDensity = true;
            return law;
        }
        if (entry.ret.isTupleTy || cuts.observed) {
            auto tuple = cast(TupleExp)observationOperand(ret.e);
            if (!!tuple != !!entry.ret.isTupleTy) return null;
            auto fields = tuple ? tuple.e : [ret.e];
            if (fields.length!=entry.retNames.length || fields.length>8 || (tuple && fields.length<2)) return null;
            uint sources;
            UniformProduct[] outputs;
            foreach (field; fields) {
                uint mask;
                Rational scale;
                Form v;
                if (isNumericTy(field.type)!=NumericType.ℝ || !read(field,v) ||
                    !factors(v,mask,scale) || (sources & mask)) return null;
                sources |= mask;
                outputs ~= UniformProduct(scale*cuts.fraction(mask),popcnt(mask));
            }
            if (!cuts.observed && outputs.all!(x => x.count == 1)) return null;
            productLaw = UniformProductLaw(outputs,evidence);
            hasNormalizedDensity = evidence.one;
            return productLaw.kernel;
        }
        auto transform = cast(CallExp)observationOperand(ret.e);
        auto name = !preferPushforward && transform ? isPreludeCall(transform) : null;
        bool exponential = name == "exp", logarithmic = name == "log";
        auto power = cast(PowExp)observationOperand(ret.e);
        bool radius;
        if (power) {
            auto exponent = observedScalar(power.e2,null);
            radius = exponent.constant && exponent.value+exponent.value == Rational(1);
            // PSI allows negative real bases only at integer exponents.
            // A nonconstant affine form of independent continuous draws
            // hits that countable set with probability zero. Coefficients
            // have already been combined, including repeated reads.
            if (!exponent.constant) {
                auto count = axes.length;
                Form base, y;
                if (read(power.e1,base) && base.constant && base.offset < Rational(0) &&
                    read(power.e2,y) && !y.constant) {
                    bool continuous = true;
                    foreach (i,c; y.coefficients) if (!c.zero) {
                        auto source = axes[i];
                        if (source.variance.zero && (source.square || popcnt(source.uniforms) != 1)) {
                            continuous = false;
                            break;
                        }
                    }
                    if (continuous) {
                        tagged = true;
                        return fault("ℝ");
                    }
                }
                axes.length = count;
            }
        }
        Form result;
        if (!read(exponential || logarithmic ? transform.arg : radius ? power.e1 : ret.e, result) || !axes.length) return null;

        if (!radius && !exponential && !logarithmic) if (auto law = scaledSum(result)) {
            hasNormalizedDensity = true;
            return law;
        }
        auto low = result.offset, variance = Rational(0);
        GaussianSquares squares;
        Rational[] widths;
        foreach (i, c; result.coefficients) {
            if (c.zero) continue;
            auto axis = axes[i];
            if (axis.gaussianSquare.length) {
                squares.rows ~= axis.gaussianSquare;
                squares.weights ~= c;
                continue;
            }
            if (radius) return null;
            if (axis.product.active) {
                // A marginal density is sufficient only when the returned
                // value is an affine image of this single product. Leave
                // source translation and all other projections untouched.
                if (!exponential && !logarithmic && result.coefficients[0..i].all!(x => x.zero) &&
                    result.coefficients[i+1..$].all!(x => x.zero))
                    normalProduct = axis.product.affine(c,result.offset);
                return null;
            }
            bool separate = axis.closedLaw.length || axis.extreme.active || axis.special.kind.length;
            bool hasCDF = axis.expSource || popcnt(axis.uniforms) > 1;
            if (axis.square || hasCDF || separate) {
                if (exponential) return null;
                if (!preferPushforward && hasCDF) {
                    Rational width;
                    foreach (j, w; result.coefficients) if (j != i && !w.zero) {
                        auto u = axes[j];
                        if (!width.zero || u.square || popcnt(u.uniforms) != 1 ||
                            (u.uniforms & (axis.expSource | axis.uniforms))) return null;
                        width = w;
                    }
                    if (!width.zero) {
                        auto law = shiftedCDF(axis,c,result.offset,width,logarithmic);
                        if (law.length) hasNormalizedDensity = true;
                        return law;
                    }
                }
                if (logarithmic || axis.expSource) return null;
                // Only the law of this expression alone is known. It need not
                // be independent of any of the other coordinates.
                if (!result.offset.zero || !result.coefficients[0..i].all!(x => x.zero) ||
                    !result.coefficients[i+1..$].all!(x => x.zero)) return null;
                if (separate) {
                    if (!c.one) return null;
                    hasNormalizedDensity = true;
                    analyticMean = axis.moment;
                    if (axis.special.kind.length) return axis.special.distribution;
                    return axis.extreme.active ? axis.extreme.distribution : axis.closedLaw;
                }
                return uniformProduct(c, popcnt(axis.uniforms), axis.square);
            }
            if (!axis.variance.zero) variance = variance + c*c*axis.variance;
            else if (c < Rational(0)) { low = low + c; widths ~= -c; }
            else widths ~= c;
        }
        if (logarithmic) return null;
        if (squares.rows.length) {
            if (exponential || !low.zero || !variance.zero || widths.length) return null;
            Rational[] variances;
            foreach (axis; axes) variances ~= axis.variance;
            Rational scale;
            uint rank;
            if (!squares.projection(variances,scale,rank)) return null;
            hasNormalizedDensity = true;
            if (radius) return SpecialLaw.normalRadius(scale,rank,analyticMean);
            analyticMean = (scale*Rational(rank)).toString;
            return squaredNormals(scale,rank);
        }
        if (radius) return null;
        if (exponential) {
            if (widths.length || variance.zero) return null;
            auto normal = ContinuousLaw(Token.gauss, "(" ~ low.toString ~ ")",
                "(" ~ variance.toString ~ ")");
            hasNormalizedDensity = true;
            return "weightD(λ(t:ℝ).if 0<t then " ~ normal.weight("log(t)") ~ "/t else 0,lebesgueD())";
        }
        if (variance.zero) {
            if (!widths.length) return "δ((" ~ low.toString ~ ":ℝ))";
            return uniformSum(low, widths);
        }
        if (widths.length) {
            BoxKnots grid;
            if (!grid.build(low,widths) || grid.order*grid.terms.length > 64) return null;
            smoothKnots = grid;
            smoothVariance = variance;
            if (preferPushforward) return null;
            hasNormalizedDensity = true;
            return "weightD(λ(t:ℝ)." ~ grid.normal(variance,"t",false) ~ ",lebesgueD())";
        }
        return ContinuousLaw(Token.gauss, "(" ~ low.toString ~ ")",
            "(" ~ variance.toString ~ ")").distribution("t");
    }
}
