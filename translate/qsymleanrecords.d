// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanrecords;

mixin template LeanRecords() {
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isInDataScope, typeForDecl;
    import std.conv : text;
    import qsymrecordlayout : RecordLayout;
    mixin RecordLayout!();
    import qsymleanpaths : LeanPaths;
    mixin LeanPaths!();

    // A record is the product of the declared members followed by the
    // bindings closed over at its declaration. The latter travel with an
    // escaped value, even after its defining scope has gone away.
    bool[DatDecl] describing;
    Locals[DatDecl] snapshots;
    Expression recordShape(Expression ty) {
        auto record=recordOf(ty);
        auto inst=cast(CallExp)ty;
        Expression[] types;
        foreach(field;recordFields(record)) {
            auto t=field.vtype;
            if(inst && record.decl.hasParams)
                t=t.substitute(record.decl.getSubst(inst.arg));
            types~=t.eval();
        }
        foreach(d;recordCaptures(record)) {
            if(d is record.decl.context)
                types~=isInDataScope(record.decl.scope_).decl.dtype;
            else types~=typeForDecl(d).eval();
        }
        return tupleTy(types);
    }

    string recordCarrier(Expression t,bool parameter=false) {
        auto d=recordOf(t).decl;
        if(d in describing) throw unsupported(t); // recursive records use a path representation
        describing[d]=true;
        scope(exit) describing.remove(d);
        auto family=pathFamily(recordOf(t));
        if(family.length) return pathCarrier(family,parameter);
        auto fields=recordShape(t);
        return parameter ? parameterType(fields) : carrier(fields);
    }

    string declareRecord(DatDecl d,Locals env,Finish next) {
        // Distinct names here are important: a later assignment can bind
        // a fresh PSI variable with exactly the original source spelling.
        Locals closed;
        string prefix;
        foreach(slot;recordCaptures(d.dtype)) {
            auto source=lookup(slot,env);
            if(!source) throw unsupported(d);
            auto name=local(slot.getName,text("capture",++serial));
            prefix~="let " ~ name ~ " := " ~ source ~ "\n";
            closed[slot]=name;
        }
        snapshots[d]=closed;
        scope(exit) snapshots.remove(d);
        return prefix ~ next(env);
    }

    string initialized(Locals env) {
        auto record=recordOf(current.ret);
        string[] values;
        foreach(field;recordFields(record)) {
            auto v=lookup(field,env);
            if(!v) throw unsupported(field);
            values~="some " ~ v;
        }
        foreach(slot;recordCaptures(record)) {
            auto v=lookup(slot,env);
            if(!v) throw unsupported(slot);
            values~="some " ~ v;
        }
        auto family=pathFamily(record);
        if(family.length) return pathNode(record,family,values);
        return values.length ? product(recordShape(current.ret).isTupleTy,values) : "some ()";
    }

    // The same reconstruction applies to a direct assignment and to a
    // record nested inside another address. Recompute any derived label
    // slots (row lengths, height) from the new set of children.
    string replaceMember(Expression ty,string old,size_t index,string value) {
        auto record=recordOf(ty);
        auto fields=recordShape(ty).isTupleTy;
        auto family=pathFamily(record);
        string[] items;
        foreach(i;0..fields.length)
            items~=i==index ? value : family.length ? projectMember(ty,old,i) : projection(fields,old,i);
        return family.length ? pathNode(record,family,items) : product(fields,items);
    }

    string storeMember(FieldExp f,Expression ty,string value,Expression rhs,AAssignExp.Replacement[] changes,
                       Locals env,Expression answer,Finish next) {
        auto member=cast(VarDecl)f.f.meaning;
        if(!member) throw unsupported(f);
        if(current.isConstructor && isReceiver(f.e,current.thisVar)) {
            auto name=local(member.getName,text("init",++serial));
            // Widening a known bit reduces to the selected mask arm.
            // A symbolic mask or a cast can still require a domain proof.
            bool bitLiteral=ty is Bool() && cast(LiteralExp)rhs;
            if(!bitLiteral && isNumericTy(ty) && isNumericTy(ty)<isNumericTy(member.vtype))
                promotedProjection=true;
            env[member]=name;
            return "assign " ~ paren(widenValue(value,ty,member.vtype)) ~ " fun " ~ name ~ " =>\n" ~ next(env);
        }
        auto id=cast(Identifier)f.e;
        if(!id) return nestedWrite(f,changes,env,answer,next,value,ty);
        if(!recordOf(id.type)) throw unsupported(f);
        auto dest=id.meaning;
        foreach(change;changes) if(dest is change.previous || dest.isSplitFrom(change.previous)) dest=change.new_;
        auto old=dest in env ? env[dest] : lookup(id.meaning,env);
        if(!old) throw unsupported(f);
        auto updated=replaceMember(id.type,"some " ~ old,fieldNumber(f),widenValue(value,ty,f.type));
        auto name=local(id.name,text("updated",++serial));
        env[dest]=name;
        if(updating(current) && isReceiver(id,current.context)) env[current.context]=name;
        return "assign " ~ paren(updated) ~ " fun " ~ name ~ " =>\n" ~ next(env);
    }

    string memberValue(FieldExp f,Locals env) {
        auto member=cast(VarDecl)f.f.meaning;
        if(!member || !recordOf(f.e.type)) return null;
        if(current.isConstructor && isReceiver(f.e,current.thisVar)) {
            auto v=lookup(member,env);
            if(!v) throw unsupported(f);
            return "some " ~ v;
        }
        if(auto v=atomic(f.e,env))
            return projectMember(f.e.type,v,fieldNumber(f));
        return null;
    }

    // Interpret the method body in the lexical environment stored by the
    // receiver. This also exposes the parent fields of nested constructors.
    string unpackRecord(Expression ty,string receiver,ref Locals env) {
        auto record=recordOf(ty);
        // A recursive receiver is not a product. Its field expressions
        // perform observations of the receiver itself as they are used.
        if(pathFamily(record).length) return null;
        string[] names;
        Declaration[] members;
        foreach(d;recordFields(record)) members~=d;
        foreach(d;members ~ recordCaptures(record)) {
            auto name=local(d.getName,text("slot",++serial));
            env[d]=name;
            names~=name;
        }
        return names.length ? unpackFields(recordShape(ty),receiver,names) : null;
    }

    string memberFunction(FunctionDef fd,Expression ty,Locals env,string receiver=null) {
        if(fd in functions || fd.isSquare || !fd.body_) throw unsupported(fd);
        auto record=recordOf(ty);
        if(!record) throw unsupported(ty);
        auto prior=typeBinders;
        typeBinders=prior.dup;
        scope(exit) typeBinders=prior;
        if(auto inst=cast(CallExp)ty) if(record.decl.hasParams) {
            auto subst=record.decl.getSubst(inst.arg);
            foreach(p;record.decl.params) {
                if(!cast(TypeTy)p.vtype) throw unsupported(p);
                auto t=carrier(subst[p.getId].eval());
                typeBinders[p]=t;
                if(p.name && p.name.meaning) typeBinders[p.name.meaning]=t;
            }
        }
        auto inner=env.dup;
        string prefix;
        if(receiver.length) {
            prefix=unpackRecord(ty,receiver,inner);
            if(fd.context) inner[fd.context]=receiver;
            if(fd.contextVal) inner[fd.contextVal]=receiver;
        } else if(fd.isConstructor && current && current.context && !current.isConstructor) {
            // A nested constructor closes over its parent at the call
            // site, which may follow writes to the enclosing receiver.
            if(auto parent=isInDataScope(record.decl.scope_))
                if(recordOf(current.context.vtype) is parent.decl.dtype) {
                    auto self=lookup(current.context,env);
                    if(!self) throw unsupported(fd);
                    prefix=unpackRecord(current.context.vtype,self,inner);
                    if(fd.context) inner[fd.context]=self;
                }
        }
        if(fd.isConstructor)
            if(auto saved=recordOf(fd.ret).decl in snapshots) foreach(d,v;*saved) inner[d]=v;
        auto body=functionBody(fd,inner,true);
        scope(exit) functions.remove(fd);
        if(!fd.params.length) body="fun (_ : Unit) =>\n  " ~ indent(body);
        return paren(prefix ~ body);
    }

    // A direct method call returns a single draw of the ordinary answer
    // and the new receiver. Extracting a method value instead closes over
    // the current receiver and discards the private update on each call.
    bool updating(FunctionDef f) {
        return f && f.context && !f.isConstructor && recordOf(f.context.vtype) && changesReceiver(f);
    }

    string updatedAnswer(string result,Locals env) {
        auto self=lookup(current.context,env);
        if(!self) throw unsupported(current);
        return point(product(methodResultType(current).isTupleTy,[result,"some " ~ self]));
    }

    // A product conversion can leave partial values under projections.
    // In that case bind the same (argument, receiver) pair as the
    // translated method before projecting either component.
    string applyMember(CallExp c,Expression domain,string self,string arg,string receiver,string body) {
        if(domain.isTupleTy && !isEqual(c.arg.type,domain,null)) {
            auto f=cast(FieldExp)c.e;
            auto pair=tupleTy([domain.eval(),f.e.type.eval()]).isTupleTy;
            auto packed=fresh();
            return "assign " ~ paren(product(pair,[arg,self])) ~ " fun " ~ packed ~ " =>\n" ~
                "assign " ~ paren(projection(pair,"some " ~ packed,1)) ~ " fun " ~ receiver ~ " =>\n" ~
                "assign " ~ paren(projection(pair,"some " ~ packed,0)) ~ " " ~ body;
        }
        return "assign " ~ paren(self) ~ " fun " ~ receiver ~ " =>\nassign " ~ paren(arg) ~ " " ~ body;
    }

    alias Stateful=string delegate(string,Locals);
    string methodUpdate(CallExp c,FunctionDef method,Locals env,Expression answer,Stateful next) {
        auto f=cast(FieldExp)c.e;
        auto argType=(cast(FunTy)f.type).dom;
        auto pair=tupleTy([c.type.eval(),f.e.type.eval()]).isTupleTy;
        auto receiver=local("this",text("recv",++serial));
        auto body=memberFunction(method,f.e.type,env,receiver);
        string apply(string self,string arg) {
            return applyMember(c,argType,self,widenValue(arg,c.arg.type,argType),receiver,body);
        }
        string invoke(string self,string arg,Locals after,Identifier id) {
            auto result=fresh();
            auto call=apply(self,arg);
            auto value=projection(pair,"some " ~ result,0);
            if(!id) return sequence(call,result,next(value,after),answer);
            auto name=local(id.name,text("updated",++serial));
            auto inner=after.dup;
            inner[id.meaning]=name;
            if(updating(current) && isReceiver(id,current.context)) inner[current.context]=name;
            auto write="assign " ~ paren(projection(pair,"some " ~ result,1)) ~ " fun " ~
                name ~ " =>\n" ~ next(value,inner);
            return sequence(call,result,write,answer);
        }
        string at(Expression address,Locals entry) {
            if(auto i=cast(IteExp)address) {
                if(!i.then || !i.othw || i.then.s.length!=1 || i.othw.s.length!=1) throw unsupported(i);
                return effect(i.cond,entry,answer,(p,inner)=>branch(p,at(i.then.s[0],inner),at(i.othw.s[0],inner)));
            }
            if(auto id=cast(Identifier)address)
                return effect(c.arg,entry,answer,(arg,after)=>invoke(atomic(id,after),arg,after,id));
            if(rootOfAddress(address)) {
                // Select the receiver before the call's argument. A further
                // mutation in that argument would require re-reading the
                // selected location in the new state.
                if(hasReceiverCall(c.arg)) throw unsupported(c);
                auto result=fresh();
                auto value=projection(pair,"some " ~ result,0);
                return locate(address,null,entry,answer,(after)=>next(value,after),
                    (self,ty,store)=>read(c.arg,entry,answer,(arg){
                        // The selected receiver can still be partial. Bind
                        // it together with its argument at the method's
                        // ordinary product domain, before entering the body.
                        auto input=tupleTy([argType.eval(),ty.eval()]);
                        auto args=product(input.isTupleTy,[widenValue(arg,c.arg.type,argType),self]);
                        auto pack=fresh(), actual=fresh();
                        auto call="assign " ~ paren(args) ~ " fun " ~ pack ~ " =>\n" ~
                            unpackFields(input,pack,[actual,receiver]) ~ "assign (some " ~ actual ~ ") " ~ body;
                        return sequence(call,result,store(projection(pair,"some " ~ result,1)),answer);
                    }));
            }
            // A call result is a temporary. Its modified value is local.
            if(!cast(CallExp)address) throw unsupported(address);
            return effect(address,entry,answer,(tmp,inner)=>
                effect(c.arg,inner,answer,(arg,after)=>invoke(tmp,arg,after,null)));
        }
        return at(f.e,env);
    }

    // Bind any stateful operands from left to right. Each subsequent read
    // sees the writes of its predecessors, including through a nested call.
    string[Expression] evaluatedOperands;
    string effect(Expression e,Locals env,Expression answer,Stateful next) {
        if(!hasReceiverCall(e)) return read(e,env,answer,(v)=>next(v,env));
        // A summary depends on all reaching paths, while the receiver
        // update is local to the current path. Preserve both effects.
        if(auto q=cast(CallExp)e) if(auto summary=visitSummary(q)) {
            import ast.semantic_ : BuiltIn, isBuiltInCall;
            return effect(q.arg,env,answer,(unused,after) {
                if(!checked || isBuiltInCall(q)!=BuiltIn.Expectation) return next(summary,after);
                auto name=fresh();
                return sequence(summary,name,next("some " ~ name,after),answer);
            });
        }
        if(auto fn=receiverMethod(e)) if(changesReceiver(fn))
            return methodUpdate(cast(CallExp)e,fn,env,answer,next);
        if(auto l=cast(LetExp)e)
            return statements(l.s.s,env,answer,(inner)=>effect(l.e,inner,answer,next));
        if(auto c=cast(CallExp)e)
            if(auto row=dependentTupleCall(c,env,answer,true,null,null,next)) return row;
        Expression[] args;
        if(auto b=cast(ABinaryExp)e) {
            if(cast(AndThenExp)e || cast(OrElseExp)e) throw unsupported(e);
            args=[b.e1,b.e2];
        } else if(auto t=cast(TupleExp)e) args=t.e;
        else if(auto v=cast(VectorExp)e) args=v.e;
        else if(auto u=cast(AUnaryExp)e) args=[u.e];
        else if(auto a=cast(TypeAnnotationExp)e) args=[a.e];
        else if(auto f=cast(FieldExp)e) args=[f.e];
        else if(auto i=cast(IndexExp)e) args=[i.e,i.a];
        else throw unsupported(e);
        string bind(size_t i,Locals inner) {
            if(i==args.length) return read(e,inner,answer,(v)=>next(v,inner));
            auto item=args[i];
            return effect(item,inner,answer,(value,after) {
                if(item in evaluatedOperands) throw unsupported(item);
                evaluatedOperands[item]=value;
                scope(exit) evaluatedOperands.remove(item);
                return bind(i+1,after);
            });
        }
        return bind(0,env);
    }

    // Recursive methods take the receiver as part of the kernel state.
    // A recursive invocation can therefore construct or select a different
    // receiver before evaluating the arguments of that invocation.
    private string[FunctionDef] methodKernels;
    private string readOnlyKernel(FunctionDef method,Expression ty,Expression domain,Locals env,
                                  string self,string arg) {
        auto state=tupleTy([domain.eval(),ty.eval()]);
        auto input=product(state.isTupleTy,[arg,self]);
        auto apply="assign " ~ paren(input) ~ " ";
        if(auto kernel=method in methodKernels) return apply ~ *kernel;
        recursive=true;
        auto next=fresh(), packed=fresh(), actual=fresh();
        auto receiver=local("this",text("recv",++serial));
        methodKernels[method]=next;
        scope(exit) methodKernels.remove(method);
        auto body=unpackFields(state,packed,[actual,receiver]) ~ "assign (some " ~ actual ~ ") " ~
            memberFunction(method,ty,env,receiver);
        auto node=recordOf(ty), family=pathFamily(node);
        string operator="recursiveAt";
        if(usesHeight(family) && !containsInScope(method.body_,(Expression e){
            if(receiverMethod(e) !is method) return false;
            auto selector=cast(FieldExp)(cast(CallExp)e).e;
            return !receiverEdge(selector.e,method,family);
        })) {
            auto x=fresh();
            auto selfValue=projection(state.isTupleTy,"some " ~ x,1,true);
            auto traversal=!checked && method.ret is ℝ() ? "recordTraverseReal" : "recordTraverse";
            operator=traversal ~ " (fun " ~ paren(x ~ " : " ~ carrier(state)) ~ " => " ~
                labelAtRoot(node,family,selfValue,0) ~ ")";
        }
        return apply ~ "(" ~ operator ~ " fun " ~ next ~ " " ~ paren(packed ~ " : " ~ carrier(state)) ~ " =>\n  " ~
            indent(body) ~ ")";
    }

    string memberCall(CallExp c,Locals env,Expression answer) {
        // A method's type arguments are bound outside the ordinary
        // lambda. Both layers close over the same evaluated receiver.
        if(!c.isSquare) if(auto inst=cast(CallExp)c.e) if(inst.isSquare)
            if(auto method=receiverMethod(inst)) {
                auto access=cast(FieldExp)inst.e;
                auto arrow=cast(FunTy)inst.type;
                auto body=method.body_;
                auto ret=body && body.s.length==1 ? cast(ReturnExp)body.s[0] : null;
                auto fun=ret ? cast(LambdaExp)ret.e : null;
                if(!arrow || !fun || fun.fd.isSquare || changesReceiver(method)) throw unsupported(c);
                auto args=cast(TupleExp)inst.arg;
                auto actuals=method.isTuple && args ? args.e : [inst.arg];
                auto family=read(access.e,env,inst.type,(v){
                    auto saved=typeBinders;
                    typeBinders=saved.dup;
                    scope(exit) typeBinders=saved;
                    if(!bindConcreteTypes(method,actuals)) throw unsupported(c);
                    auto receiver=local("this",text("recv",++serial));
                    auto inner=env.dup;
                    if(method.context) inner[method.context]=receiver;
                    if(method.contextVal) inner[method.contextVal]=receiver;
                    auto kernel=memberFunction(fun.fd,access.e.type,inner,receiver);
                    return point("Option.bind " ~ paren(v) ~ " (fun " ~ receiver ~ " => closure " ~ kernel ~ ")");
                });
                auto selected=fresh();
                auto apply=argument(c.arg,arrow.dom,env,answer,
                    (arg)=>"applyClosure (some " ~ selected ~ ") " ~ paren(arg));
                return sequence(family,selected,apply,answer);
            }
        if(auto method=receiverMethod(c)) {
            if(changesReceiver(method) || method.isSquare) throw unsupported(c);
            auto f=cast(FieldExp)c.e;
            auto arrow=cast(FunTy)f.type;
            return read(f.e,env,answer,(v)=>argument(c.arg,arrow.dom,env,answer,(arg){
                if(method in methodKernels || containsInScope(method.body_,(Expression e)=>receiverMethod(e) is method))
                    return readOnlyKernel(method,f.e.type,arrow.dom,env,v,arg);
                auto receiver=local("this",text("recv",++serial));
                auto body=memberFunction(method,f.e.type,env,receiver);
                return applyMember(c,arrow.dom,v,arg,receiver,body);
            }));
        }
        if(auto id=cast(Identifier)c.e) if(id.meaning)
            if(auto fd=cast(FunctionDef)id.meaning.canonicalSource) if(fd.isConstructor) {
                auto arrow=cast(FunTy)id.type;
                if(!arrow) throw unsupported(c);
                auto body=memberFunction(fd,arrow.cod,env);
                return argument(c.arg,arrow.dom,env,answer,(v)=>"assign " ~ paren(v) ~ " " ~ body);
            }
        return null;
    }

    string memberProgram(FieldExp f,Locals env,Expression answer) {
        if(!recordOf(f.e.type)) return null;
        if(cast(VarDecl)f.f.meaning) {
            if(auto v=memberValue(f,env)) return point(v);
            return read(f.e,env,answer,(v)=>point(projectMember(f.e.type,v,fieldNumber(f))));
        }
        if(auto method=cast(FunctionDef)f.f.meaning) {
            auto receiver=local("this",text("recv",++serial));
            auto body=memberFunction(method,f.e.type,env,receiver);
            if(updating(method)) {
                auto arg=fresh(), result=fresh();
                auto arrow=cast(FunTy)f.type;
                auto pair=tupleTy([arrow.cod.eval(),f.e.type.eval()]).isTupleTy;
                auto call="assign (some " ~ arg ~ ") " ~ body;
                body=paren("fun " ~ paren(arg ~ " : " ~ carrier(arrow.dom)) ~ " =>\n  " ~
                    indent(sequence(call,result,point(projection(pair,"some " ~ result,0)),arrow.cod)));
            }
            return read(f.e,env,answer,(v)=>"assign " ~ paren(v) ~ " fun " ~ receiver ~ " =>\n" ~
                point("closure " ~ body));
        }
        return null;
    }
}
