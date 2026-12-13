// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymarrayloops;

mixin template QArrayLoops(){
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isPreludeCall, typeForDecl;
    import astopt : trace, deferIntegration;
    import qsymfiniteloops : finiteRepeat, ExitLaw;
    import qsymoutcomes : NeedOutcomes;
    import std.conv : text;

    // An immutable length and scalar elements let us store an array as
    // a tuple between visits. Inside a visit, use PSI's ordinary array
    // translation, including checked indices, lookups and updates.
    private string finiteArrayLaw(FunctionDef fd){
        auto result = isNumericTy(fd.ret);
        if(!result || result>NumericType.ℝ || sourceStage || trace || deferIntegration ||
           fd.context || fd.params.length || fd.capturedDecls.length || !fd.body_ || fd.body_.s.length<3) return null;
        auto body=fd.body_.s;
        auto loop=cast(ForExp)unscopedStatement(body[$-2]);
        auto ret=cast(ReturnExp)unscopedStatement(body[$-1]);
        if(!loop || !ret || !ret.e) return null;
        auto range=loop.aggr.isRange;
        if(!range || range.step || range.leftExclusive || !range.rightExclusive) return null;

        // The prefix consists of scalar literals and one flat, filled
        // array. The size and the two bounds must be known before entry.
        auto saved=naturalArguments;
        naturalArguments=naturalArguments.dup;
        scope(exit) naturalArguments=saved;
        Env outer;
        bool natural(Expression e,out size_t n){
            return (cast(LiteralExp)e || cast(Identifier)e) && staticNatural(e,outer,n);
        }
        Declaration array;
        Expression init;
        size_t length;
        foreach(s;body[0..$-2]){
            auto def=cast(DefineExp)unscopedStatement(s);
            if(!def || def.replacements.length) return null;
            auto id=cast(Identifier)def.e1;
            if(!id) return null;
            auto src=observationOperand(def.e2);
            auto d=id.meaning;
            if(!d) return null;
            if(cast(LiteralExp)src && isNumericTy(src.type) && isNumericTy(src.type)<=NumericType.ℝ){
                auto v=trivial(src,null);
                if(!v) return null;
                outer[d]=v;
                size_t value;
                if(natural(src,value)) naturalArguments[v]=value;
                continue;
            }
            auto call=cast(CallExp)src;
            if(!call || array) return null;
            auto generic=cast(CallExp)call.e;
            auto args=cast(TupleExp)observationOperand(call.arg);
            if(!generic || !generic.isSquare || isPreludeCall(generic)!="array" ||
               !args || args.e.length!=2 || !natural(args.e[0],length) ||
               length<1 || length>8 || !cast(LiteralExp)args.e[1] || !isNumericTy(args.e[1].type)) return null;
            array=d;
            init=args.e[1];
        }
        size_t lo,hi;
        if(!array || !natural(range.left,lo) || !natural(range.right,hi) ||
           lo>=hi || hi-lo>6) return null;
        // No other mutable state may pass across this back edge.
        Carried carried;
        foreach(d;loop.bdy.blscope_.splitVars)
            foreach(outgoing;loop.bdy.blscope_.mergedVars)
                if(outgoing.getId==d.getId && !outgoing.isDerivedFrom(d)){
                    if(carried.entry || d.splitFrom !is array) return null;
                    carried=Carried(array,d,outgoing,outgoing.mergedInto);
                }
        if(!carried.entry) return null;
        auto ty=cast(ArrayTy)typeForDecl(carried.entry);
        if(!ty || !isNumericTy(ty.next) || isNumericTy(ty.next)>NumericType.ℝ) return null;
        size_t budget=128, paths=1;
        ForExp nested;
        bool supported(Expression e){
            if(!e || !budget || cast(WhileExp)e || cast(RepeatExp)e || cast(FunctionDef)e ||
               cast(LambdaExp)e || cast(CObserveExp)e || cast(PlaceholderExp)e) return false;
            --budget;
            if(auto inner=cast(ForExp)e){
                if(nested || containsInScope(inner.bdy,(x)=>!!cast(CallExp)x)) return false;
                nested=inner;
            }
            if(auto call=cast(CallExp)e){
                auto name=isPreludeCall(call);
                if(name=="flip" || name=="bernoulli") paths*=2;
                else if(name=="uniformInt"){
                    IntegerBound support;
                    if(!integerSupport(call,outer,support) || support.last<support.first ||
                       support.last-support.first>=12) return false;
                    paths*=1+(support.last-support.first).toLong();
                }else return false;
                if(paths>12) return false;
            }
            if(auto update=cast(AAssignExp)e)
                if(cast(ArrayTy)update.e1.type) return false;
            foreach(child;e.components) if(!supported(child)) return false;
            return true;
        }
        if(!supported(loop.bdy) || !supported(ret.e) || paths<=1) return null;
        // Bound visits before constructing any kernels. Identical states
        // can only reduce this worst-case number of transition rows.
        size_t rows=0;
        foreach(_;lo..hi){
            rows=1+paths*rows;
            if(rows>64) return null;
        }

        try{
            string[] types,seed,visits;
            Expression[] rowTypes=[Bool()];
            auto elem=typeName(ty.next,outer);
            auto literal=coerceValue(trivial(init,null),init.type,ty.next,outer);
            foreach(_;0..length){
                types~=elem;
                seed~=literal;
                rowTypes~=ty.next;
            }
            rowTypes~=Bool();
            rowTypes~=fd.ret;
            auto row=tupleTy(rowTypes), rowType=typeName(row,outer);
            auto retType=typeName(fd.ret,outer);
            auto stateType=packType(types);
            foreach(i;lo..hi){
                auto step=new typeof(this);
                step.tagged=tagged;
                step.answerType=rowType;
                step.stateAnswer=row;
                step.naturalArguments=naturalArguments.dup;
                auto state=step.fresh();
                auto before=outer.dup;
                before[array]=step.makeArray(text(length),elem,(string index){
                    auto value=argAt(state,length-1,length);
                    foreach_reverse(j;0..length-1)
                        value=text("(if ",index,"=",j," then ",argAt(state,j,length)," else ",value,")");
                    return value;
                });
                auto current=enterBlock(loop.bdy,before);
                auto indexType=typeName(typeForDecl(loop.loopVar),current);
                if(indexType!="ℕ" && indexType!="ℤ") return null;
                auto at=text("(",i,":",indexType,")");
                current[loop.loopVar]=at;
                step.naturalArguments[at]=i;
                if(nested && step.shortLoopCount(nested,current)<0) return null;

                // Returns use the same row type, with inert initial values
                // in the cell slots. Even the final iteration emits only
                // the returned scalar instead of every possible array.
                string emit(string cells,string output){
                    string[] fields=[output?"false":"true"];
                    foreach(j;0..length) fields~=output?seed[j]:arrayEntry(cells,text(j));
                    fields~=output?"true":"false";
                    fields~=output?output:retType=="𝔹"?"false":"(0:"~retType~")";
                    return step.point("("~tupleValue(fields)~":"~rowType~")");
                }
                step.visitReturn=(ReturnExp r,Env live)=>step.bindAs(r.e,fd.ret,live,
                        (string value)=>emit(null,value));
                auto visit=step.statements(loop.bdy.s,current,row,(Env updated){
                    auto cells=splitValue(carried.exit,updated);
                    if(!cells) throw new Exception("open array update");
                    if(i+1<hi) return emit(cells,null);
                    auto done=outer.dup;
                    done[carried.merged]=cells;
                    return step.visitReturn(ret,done);
                });
                visits~="(λ("~state~":"~stateType~")."~visit~")";
            }
            ExitLaw[] laws;
            if(!finiteRepeat(visits,[pack(seed)],types,retType,tagged,visits.length,laws)) return null;
            auto law=laws[0];
            if(law.exits.length) return null;
            string[] answers;
            foreach(answer;law.returns)
                answers~="scaleD("~answer.weight.toString~","~point(answer.value)~")";
            if(!law.failure.zero)
                answers~="scaleD("~law.failure.toString~","~fault(retType)~")";
            return answers.length?addAtoms(answers):reject(retType);
        }catch(NeedOutcomes e){ throw e; }
        catch(Exception e){ return null; }
    }
}
