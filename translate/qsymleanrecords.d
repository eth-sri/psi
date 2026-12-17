// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanrecords;

mixin template LeanRecords() {
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isInDataScope, typeForDecl;
    import std.conv : text;
    import qsymrecordlayout : RecordLayout;
    mixin RecordLayout!();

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
        return values.length ? product(recordShape(current.ret).isTupleTy,values) : "some ()";
    }

    string storeMember(FieldExp f,Expression ty,string value,AAssignExp.Replacement[] changes,
                       Locals env,Expression answer,Finish next) {
        auto member=cast(VarDecl)f.f.meaning;
        if(!member) throw unsupported(f);
        if(current.isConstructor && isReceiver(f.e,current.thisVar)) {
            auto name=local(member.getName,text("init",++serial));
            if(isNumericTy(ty) && isNumericTy(ty)<isNumericTy(member.vtype))
                promotedProjection=true;
            env[member]=name;
            return "assign " ~ paren(widenValue(value,ty,member.vtype)) ~ " fun " ~ name ~ " =>\n" ~ next(env);
        }
        auto id=cast(Identifier)f.e;
        if(!id || !recordOf(id.type)) throw unsupported(f);
        auto dest=id.meaning;
        foreach(change;changes) if(dest is change.previous || dest.isSplitFrom(change.previous)) dest=change.new_;
        auto old=dest in env ? env[dest] : lookup(id.meaning,env);
        if(!old) throw unsupported(f);
        auto fields=recordShape(id.type).isTupleTy;
        auto index=fieldNumber(f);
        string[] items;
        foreach(i;0..fields.length)
            items~=i==index ? widenValue(value,ty,f.type) : projection(fields,"some " ~ old,i);
        auto name=local(id.name,text("updated",++serial));
        env[dest]=name;
        return "assign " ~ paren(product(fields,items)) ~ " fun " ~ name ~ " =>\n" ~ next(env);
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
            return projection(recordShape(f.e.type).isTupleTy,v,fieldNumber(f));
        return null;
    }

    // Interpret the method body in the lexical environment stored by the
    // receiver. This also exposes the parent fields of nested constructors.
    string unpackRecord(Expression ty,string receiver,ref Locals env) {
        auto record=recordOf(ty);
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
        }
        if(fd.isConstructor)
            if(auto saved=recordOf(fd.ret).decl in snapshots) foreach(d,v;*saved) inner[d]=v;
        auto body=functionBody(fd,inner,true);
        scope(exit) functions.remove(fd);
        if(!fd.params.length) body="fun (_ : Unit) =>\n  " ~ indent(body);
        return paren(prefix ~ body);
    }

    string memberCall(CallExp c,Locals env,Expression answer) {
        if(auto method=receiverMethod(c)) {
            if(changesReceiver(method) || method.isSquare) throw unsupported(c);
            auto f=cast(FieldExp)c.e;
            auto arrow=cast(FunTy)f.type;
            return read(f.e,env,answer,(v)=>argument(c.arg,arrow.dom,env,answer,(arg){
                auto receiver=local("this",text("recv",++serial));
                auto body=memberFunction(method,f.e.type,env,receiver);
                return "assign " ~ paren(v) ~ " fun " ~ receiver ~ " =>\nassign " ~ paren(arg) ~ " " ~ body;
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
            auto fields=recordShape(f.e.type).isTupleTy;
            return read(f.e,env,answer,(v)=>point(projection(fields,v,fieldNumber(f))));
        }
        if(auto method=cast(FunctionDef)f.f.meaning) {
            if(!method.isConstructor && changesReceiver(method)) throw unsupported(f);
            auto receiver=local("this",text("recv",++serial));
            return read(f.e,env,answer,(v)=>"assign " ~ paren(v) ~ " fun " ~ receiver ~ " =>\n" ~
                point("closure " ~ memberFunction(method,f.e.type,env,receiver)));
        }
        return null;
    }
}
