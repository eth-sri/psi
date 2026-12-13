// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymconditioning;

import qsym.number : Rational;
import qsymcontinuous : ContinuousLaw;
import samplefrom : Token;
import std.array : join;
import std.conv : text;
import std.algorithm : all, min, max;

// An affine form in the independent Gaussian draws of a straight-line
// program. A copy shares its source coordinates, a sample gets a fresh one.
struct GaussianForm {
    Rational mean;
    Rational[] row;
    bool constant() { return row.all!(c => c.zero); }
    bool bounded() { return mean.words <= 32 && row.all!(c => c.words <= 32); }
    string expression(string[] names) {
        auto result = text("(",mean,")");
        foreach (j,c; row) if (!c.zero) result ~= text("+(",c,")*",names[j]);
        return "(" ~ result ~ ")";
    }
    GaussianForm plus(GaussianForm rhs, Rational factor) {
        auto result = GaussianForm(mean+factor*rhs.mean);
        result.row = row.dup;
        result.row.length = max(row.length,rhs.row.length);
        foreach (i,c; rhs.row) if (!c.zero) result.row[i] = result.row[i]+factor*c;
        return result;
    }
}

struct GaussianModel {
    Rational[] variances;
    GaussianForm[] residuals;
    Rational[] pivots;
    Rational determinant = Rational(1), distance;

    Rational covariance(GaussianForm a, GaussianForm b) {
        Rational result;
        foreach (i; 0..min(a.row.length,b.row.length))
            if (!a.row[i].zero && !b.row[i].zero)
                result = result + a.row[i]*b.row[i]*variances[i];
        return result;
    }

    // Subtract projections on previous observation residuals. Joint
    // normality makes the remaining orthogonal components independent.
    bool condition(ref GaussianForm f) {
        foreach (i, h; residuals) {
            f = f.plus(h,-covariance(f,h)/pivots[i]);
            if (!f.bounded) return false;
        }
        return true;
    }

    bool observe(GaussianForm f, Rational target) {
        if (residuals.length >= 32 || !condition(f)) return false;
        auto variance = covariance(f,f);
        if (variance <= Rational(0) || variance.words > 32) return false;
        f.mean = f.mean-target;
        determinant = determinant*variance;
        distance = distance+f.mean*f.mean/variance;
        residuals ~= f;
        pivots ~= variance;
        return determinant.words <= 64 && distance.words <= 64;
    }

    // The product of the conditional observation densities is strictly
    // positive. Retain it as the mass of the original PSI computation.
    string evidence() {
        return text("exp((", -distance/Rational(2), "))/sqrt((2*π)^",
                    pivots.length, "*(",determinant,"))");
    }
}

// Orthogonalize the returned coordinates in order. Each independent
// residual gives a one-dimensional conditional density. Their product
// is the joint density, since the triangular change has unit determinant.
struct GaussianJoint {
    private GaussianForm[] predictors;
    private Rational[] variances;
    private Rational[] noise;
    string mass;
    string[] means;

    // For at most three centered normals, expand the indicators as
    // (1+sgn H)/2. Odd terms vanish by symmetry, and each pair contributes
    // the Gaussian sign correlation (2/π) asin ρ.
    private static string orthant(ref GaussianModel model, GaussianForm[] tests) {
        string[] angles;
        foreach (i,x; tests) foreach (y; tests[0..i]) {
            auto cov = model.covariance(x,y);
            if (!cov.zero) angles ~= text("asin((",cov,")/sqrt((",
                model.covariance(x,x)*model.covariance(y,y),")))");
        }
        auto correction = angles.length ? "+2*(" ~ angles.join("+") ~ ")/π" : "";
        return text("((1",correction,")/",1u << tests.length,")");
    }

    bool factor(ref GaussianModel model, GaussianForm[] outputs, GaussianForm[] tests) {
        GaussianForm[] residuals, coordinates, noiseRows;
        foreach (f; outputs) means ~= f.mean.toString;
        foreach (i,f; outputs ~ tests) {
            auto predictor = GaussianForm(f.mean);
            f.mean = Rational(0);
            foreach (j,r; residuals) {
                auto slope = model.covariance(f,r)/variances[j];
                f = f.plus(r,-slope);
                predictor = predictor.plus(coordinates[j],slope);
                if (!f.bounded || !predictor.bounded) return false;
            }
            auto variance = model.covariance(f,f);
            if (variance <= Rational(0) || variance.words > 32) return false;
            if (i >= outputs.length) {
                // Conditional independence given all outputs is essential
                // for a product of CDFs. Independent positive residual noise
                // also proves the comparison covariance is positive definite.
                foreach (u; noiseRows) if (!model.covariance(f,u).zero) return false;
                noiseRows ~= f;
                noise ~= variance;
                predictors ~= predictor;
                continue;
            }
            auto coordinate = GaussianForm.init.plus(predictor,Rational(-1));
            coordinate.row.length = i+1;
            coordinate.row[i] = Rational(1);
            residuals ~= f;
            coordinates ~= coordinate;
            predictors ~= predictor;
            variances ~= variance;
        }
        if (!tests.length) { mass = model.evidence; return true; }
        mass = orthant(model,tests);
        // Integration by parts gives a boundary term per comparison:
        // Cov(X,Hᵢ) times the density of Hᵢ at zero, times the probability
        // of the remaining inequalities conditional on Hᵢ=0.
        foreach (i,h; tests) {
            auto variance = model.covariance(h,h);
            GaussianForm[] rest;
            foreach (j,g; tests) if (i != j)
                rest ~= g.plus(h,-model.covariance(g,h)/variance);
            auto weight = text("*",orthant(model,rest),"/(sqrt((",variance+variance,")*π)*",mass,")");
            foreach (j,f; outputs) {
                auto cov = model.covariance(f,h);
                if (!cov.zero) means[j] ~= text("+(",cov,")",weight);
            }
        }
        return true;
    }

    private ContinuousLaw law(size_t i, string[] names) {
        return ContinuousLaw(Token.gauss,predictors[i].expression(names),text("(",variances[i],")"));
    }

    private string likelihood(string[] names, bool normalize) {
        string[] terms;
        foreach (i,v; noise) {
            auto mean = predictors[means.length+i].expression(names);
            terms ~= text("((1+erf(",mean,"/sqrt((",v+v,"))))/2)");
        }
        return terms.join("*") ~ (normalize ? "/" ~ mass : "");
    }

    string density(string[] names, bool normalize) {
        string[] terms;
        foreach (i,name; names) terms ~= law(i,names).weight(name);
        if (noise.length) terms ~= likelihood(names,normalize);
        else if (!normalize) terms ~= mass;
        return terms.join("*");
    }

    string kernel(bool normalize = true) {
        string[] names;
        foreach (i; 0..means.length) names ~= text("coordinate",i);
        auto term = "δ((" ~ names.join(",") ~ "))";
        if (noise.length) term = "scaleD(" ~ likelihood(names,normalize) ~ "," ~ term ~ ")";
        foreach_reverse (i,name; names)
            term = "bindD(" ~ law(i,names).distribution("t") ~ ",λ(" ~ name ~ ":ℝ)." ~ term ~ ")";
        return term;
    }
}

mixin template QConditioning() {
    import qsymconditioning : GaussianForm, GaussianModel, GaussianJoint;

    string gaussianPosterior;
    GaussianJoint gaussianJoint;

    // Restrict this path to checked affine operations, concrete vector
    // lookups, and literal-bounded loops. A single non-escaping record can
    // carry the state. Its fields use the checker's declaration identities.
    private string conditionedGaussian(FunctionDef entry) {
        import ast.declaration, ast.expression, ast.type;
        import ast.semantic_ : BuiltIn, isBuiltInCall, isPreludeCall;
        if (!containsInScope(entry.body_,(e) => !!cast(CObserveExp)e || !!cast(ObserveExp)e || !!receiverMethod(e)))
            return null;

        GaussianModel model;
        GaussianForm[] comparisons;
        GaussianForm[Declaration] values, fields;
        Rational[][Declaration] vectors;
        Declaration object;
        VarDecl receiver;
        uint visits;

        bool owns(Expression expr) {
            if (receiver) return isReceiver(expr,receiver);
            auto id = cast(Identifier)expr;
            return object && id && id.meaning &&
                (id.meaning is object || id.meaning.isSplitFrom(object));
        }

        bool read(Expression expr, out GaussianForm f) {
            if (++visits > 4096) return false;
            auto e = observationOperand(expr);
            auto t = isNumericTy(e.type);
            if (!t || t > NumericType.ℝ) return false;
            if (auto lit = cast(LiteralExp)e) {
                auto v = observedScalar(lit,null);
                if (!v.constant) return false;
                f.mean = v.value;
            } else if (auto id = cast(Identifier)e) {
                for (auto d = id.meaning; d; d = d.splitFrom)
                    if (auto x = d in values) { f = *x; return true; }
                return false;
            } else if (auto field = cast(FieldExp)e) {
                if (!owns(field.e)) return false;
                auto value = field.f.meaning in fields;
                if (!value) return false;
                f = *value;
            } else if (auto ix = cast(IndexExp)e) {
                auto id = cast(Identifier)ix.e;
                GaussianForm index;
                if (!id || !read(ix.a,index) || !index.constant || !index.mean.small) return false;
                auto j = index.mean.integer;
                auto data = id.meaning in vectors;
                if (!data || j < 0 || cast(ulong)j >= (*data).length) return false;
                f.mean = (*data)[j];
            } else if (auto ann = cast(TypeAnnotationExp)e) {
                return isNumericTy(ann.e.type) <= t && read(ann.e,f);
            } else if (auto neg = cast(UMinusExp)e) {
                GaussianForm a;
                if (!read(neg.e,a)) return false;
                f = GaussianForm.init.plus(a,Rational(-1));
            } else if (auto c = cast(CallExp)e) {
                auto args = cast(TupleExp)c.arg;
                GaussianForm v;
                if (isPreludeCall(c) != "gauss" || !args || args.e.length != 2 ||
                    !read(args.e[0],f) || !read(args.e[1],v) || !v.constant ||
                    v.mean < Rational(0) || model.variances.length >= 64) return false;
                if (!v.mean.zero) {
                    model.variances ~= v.mean;
                    f.row = f.row.dup;
                    f.row.length = model.variances.length;
                    f.row[$-1] = Rational(1);
                }
            } else if (auto op = cast(ABinaryExp)e) {
                GaussianForm l, r;
                if (t == NumericType.Bool || !read(op.e1,l) || !read(op.e2,r)) return false;
                if (cast(AddExp)e) f = l.plus(r,Rational(1));
                else if (cast(SubExp)e) f = l.plus(r,Rational(-1));
                else if (cast(MulExp)e && l.constant) f = GaussianForm.init.plus(r,l.mean);
                else if (cast(MulExp)e && r.constant) f = GaussianForm.init.plus(l,r.mean);
                else if (cast(DivExp)e && r.constant && !r.mean.zero)
                    f = GaussianForm.init.plus(l,r.mean.inverse);
                else return false;
            } else return false;
            return f.bounded;
        }

        bool delegate(Expression) step;
        bool invoke(FunctionDef fd, CallExp c) {
            if (receiver || !fd.body_ || !fd.body_.s.length) return false;
            auto tuple = cast(TupleExp)c.arg;
            auto args = fd.isTuple && tuple ? tuple.e : [c.arg];
            if (args.length != fd.params.length) return false;
            GaussianForm[Declaration] bound;
            foreach (i,p; fd.params) {
                GaussianForm arg;
                if (isNumericTy(p.vtype) != NumericType.ℝ || !read(args[i],arg)) return false;
                bound[p] = arg;
            }
            auto saved = values;
            values = bound;
            receiver = fd.isConstructor ? fd.thisVar : fd.context;
            scope(exit) { values = saved; receiver = null; }
            if (!receiver) return false;
            foreach (s; fd.body_.s[0..$-1]) if (!step(s)) return false;
            auto ret = cast(ReturnExp)unscopedStatement(fd.body_.s[$-1]);
            if (!ret || !ret.e) return false;
            if (fd.isConstructor) return isReceiver(ret.e,receiver);
            auto result = cast(TupleExp)ret.e;
            return result && !result.e.length;
        }

        bool update(Expression lhs, Expression rhs) {
            auto tuple = cast(TupleExp)lhs, args = cast(TupleExp)rhs;
            if (tuple && (!args || args.e.length != tuple.e.length)) return false;
            auto targets = tuple ? tuple.e : [lhs], expressions = tuple ? args.e : [rhs];
            GaussianForm[Declaration] pending;
            foreach (i, target; targets) {
                auto field = cast(FieldExp)target;
                GaussianForm value;
                if (!field || !owns(field.e) || isNumericTy(field.type) != NumericType.ℝ ||
                    !read(expressions[i],value) || field.f.meaning in pending) return false;
                pending[field.f.meaning] = value;
            }
            foreach (d, v; pending) fields[d] = v;
            return true;
        }

        bool iterating;
        step = (Expression stmt) {
            auto e = unscopedStatement(stmt);
            if (auto discard = cast(ForgetExp)e) return !discard.val;
            if (auto obs = cast(CObserveExp)e) {
                GaussianForm h, target;
                return read(obs.var,h) && read(obs.val,target) && target.constant &&
                    model.observe(h,target.mean);
            }
            if (auto obs = cast(ObserveExp)e) {
                auto cmp = cast(ABinaryExp)observationOperand(obs.e);
                if (!cmp || comparisons.length >= 3) return false;
                bool less = !!cast(LtExp)cmp || !!cast(LeExp)cmp;
                if (!less && !cast(GtExp)cmp && !cast(GeExp)cmp) return false;
                GaussianForm x,y;
                if (!read(cmp.e1,x) || !read(cmp.e2,y)) return false;
                auto h = less ? y.plus(x,Rational(-1)) : x.plus(y,Rational(-1));
                if (!h.mean.zero || !h.bounded) return false;
                comparisons ~= h;
                return true;
            }
            if (auto def = cast(DefineExp)e) {
                auto id = cast(Identifier)def.e1;
                if (!id || !id.meaning) return false;
                auto dest = destination(id,def.replacements);
                if (auto vec = cast(VectorExp)def.e2) {
                    if (receiver || iterating || vec.e.length > 128) return false;
                    Rational[] data;
                    foreach (item; vec.e) {
                        GaussianForm itemValue;
                        if (!read(item,itemValue) || !itemValue.constant) return false;
                        data ~= itemValue.mean;
                    }
                    vectors[dest] = data;
                    return true;
                }
                if (auto call = cast(CallExp)def.e2) if (auto name = cast(Identifier)call.e)
                    if (auto ctor = cast(FunctionDef)name.meaning) if (ctor.isConstructor) {
                        if (object || receiver || iterating || !invoke(ctor,call)) return false;
                        object = dest;
                        return true;
                    }
                GaussianForm value;
                if (!read(def.e2,value)) return false;
                values[dest] = value;
                return true;
            }
            if (auto d = cast(AssignExp)e) return update(d.e1,d.e2);
            if (auto d = cast(AddAssignExp)e) return update(d.e1,d.operation);
            if (auto d = cast(SubAssignExp)e) return update(d.e1,d.operation);
            if (auto d = cast(MulAssignExp)e) return update(d.e1,d.operation);
            if (auto method = receiverMethod(e)) {
                auto c = cast(CallExp)e;
                return owns((cast(FieldExp)c.e).e) && invoke(method,c);
            }
            if (auto loop = cast(ForExp)e) {
                auto range = loop.aggr.isRange;
                GaussianForm a, b;
                if (receiver || iterating || !range || range.step || range.leftExclusive ||
                    !range.rightExclusive || !read(range.left,a) || !read(range.right,b) ||
                    !a.constant || !b.constant || !a.mean.small || !b.mean.small) return false;
                auto lo = a.mean.integer, hi = b.mean.integer;
                if (lo < 0 || hi <= lo || hi-lo > 64) return false;
                iterating = true;
                auto saved = values;
                scope(exit) { iterating = false; values = saved; }
                foreach (j; lo..hi) {
                    values = saved.dup;
                    values[loop.loopVar] = GaussianForm(Rational(j));
                    foreach (s; loop.bdy.s) if (!step(s)) return false;
                }
                return true;
            }
            return false;
        };

        auto body = entry.body_.s;
        foreach (s; body[0..$-1]) if (!step(s)) return null;
        // Handle equality observations or inequalities separately.
        if (!model.residuals.length && !comparisons.length) return null;
        if (model.residuals.length && comparisons.length) return null;
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!ret || !ret.e) return null;
        if (auto tuple = cast(TupleExp)observationOperand(ret.e)) {
            if (tuple.e.length < 2 || tuple.e.length > 8 || tuple.e.length != entry.retNames.length)
                return null;
            GaussianForm[] outputs;
            foreach (e; tuple.e) {
                GaussianForm f;
                if (isNumericTy(e.type) != NumericType.ℝ || !read(e,f) || !model.condition(f)) return null;
                outputs ~= f;
            }
            GaussianJoint joint;
            if (!joint.factor(model,outputs,comparisons)) return null;
            gaussianJoint = joint;
            gaussianPosterior = joint.kernel();
            if (comparisons.length) return joint.kernel(false);
            return "scaleD(" ~ model.evidence ~ "," ~ gaussianPosterior ~ ")";
        }
        if (comparisons.length || isNumericTy(entry.ret) != NumericType.ℝ) return null;
        auto call = cast(CallExp)observationOperand(ret.e);
        bool expectation = call && isBuiltInCall(call) == BuiltIn.Expectation;
        GaussianForm f;
        if (!read(expectation ? call.arg : ret.e,f) || !model.condition(f)) return null;
        auto variance = expectation ? Rational(0) : model.covariance(f,f);
        if (variance.words > 32) return null;
        gaussianPosterior = variance.zero ? text("δ((",f.mean,":ℝ))") :
            ContinuousLaw(Token.gauss,text("(",f.mean,")"),text("(",variance,")")).distribution("t");
        return "scaleD(" ~ model.evidence ~ "," ~ gaussianPosterior ~ ")";
    }
}
