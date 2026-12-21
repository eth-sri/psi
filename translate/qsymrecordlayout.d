// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymrecordlayout;

// Both source interpretations use the same declaration identities, layout of
// captured slots and mutable receiver analysis. No generated terms enter here.
mixin template RecordLayout(){
	import ast.declaration, ast.expression, ast.semantic_, ast.type;
	import std.exception : enforce;
	import std.algorithm : canFind, sort;

	private AggregateTy recordOf(Expression ty){
		if(auto inst=cast(CallExp)ty) if(inst.isSquare) ty=inst.e;
		if(auto nominal=cast(Identifier)ty) if(auto d=cast(DatDecl)nominal.meaning)
			return isPreludeSymbol(d)=="Distribution"?null:d.dtype;
		return cast(AggregateTy)ty;
	}

	private VarDecl[] recordFields(AggregateTy ty){
		VarDecl[] fields;
		void collect(Expression s){
			if(auto d=cast(VarDecl)s) fields~=d;
			else if(auto c=cast(CommaExp)s){ collect(c.e1); collect(c.e2); }
			else enforce(cast(FunctionDef)s || cast(DatDecl)s,"unsupported dat member: "~s.toString());
		}
		foreach(s;ty.decl.body_.s) collect(s);
		return fields;
	}

	// A local type closes over its lexical bindings when its declaration runs.
	// Its instances carry that tuple, so a method can still use it after escape.
	private Declaration[] recordCaptures(AggregateTy ty){
		import ast.scope_ : NestedScope;
		import std.algorithm : canFind;
		Declaration[] slots;
		if(auto outer=isInDataScope(ty.decl.scope_)){
			// A nested constructor may run while its parent is still initializing
			// the field which will hold the child. Capture the referenced bindings,
			// as for a closure, without demanding the parent's future value.
			VarDecl[] fields;
			DatDecl[] parents;
			for(auto scope_=outer;scope_;scope_=isInDataScope(scope_.decl.scope_)){
				fields~=recordFields(scope_.decl.dtype);
				parents~=scope_.decl;
			}
			bool whole;
			bool[Expression] seen;
			void visit(Expression e){
				if(!e || e in seen) return;
				seen[e]=true;
				if(auto id=cast(Identifier)e) if(id.meaning){
					auto source=id.meaning.canonicalSource;
					foreach(field;fields) if(source is field && !slots.canFind(field)) slots~=field;
					if(auto fun=cast(FunctionDef)source) foreach(parent;parents)
						if(fun.scope_ is parent.body_.ascope_) whole=true;
				}
				if(auto fun=cast(FunctionDef)e) visit(fun.body_);
				else if(auto dat=cast(DatDecl)e) foreach(member;dat.body_.s) visit(member);
				else foreach(c;e.components) visit(c);
			}
			visit(ty.decl);
			if(whole) return [cast(Declaration)ty.decl.context];
		}
		foreach(d;ty.decl.capturedDecls){
			if(!cast(NestedScope)d.scope_) continue;
			if(auto nested=cast(DatDecl)d.canonicalSource){
				enforce(!!nested.constructor,"captured PSI dat requires a constructor");
				if(!slots.canFind(nested.constructor)) slots~=nested.constructor;
			}else if(!slots.canFind(d)) slots~=d;
		}
		return slots;
	}

	private size_t fieldNumber(FieldExp access){
		auto ty=recordOf(access.e.type);
		foreach(i,d;recordFields(ty)) if(d is access.f.meaning) return i;
		throw new Exception("unknown field in qsym record: "~access.toString());
	}

	private bool isReceiver(Expression e, VarDecl receiver){
		if(auto a=cast(TypeAnnotationExp)e) return isReceiver(a.e,receiver);
		auto id=cast(Identifier)e;
		// The type checker gives 'this' a new declaration after each field update.
		return receiver && id && id.meaning && id.meaning.getId==receiver.getId &&
			id.meaning.scope_ && id.meaning.scope_.getFunction() is receiver.scope_.getFunction();
	}

	private bool writesReceiver(Expression lhs, VarDecl receiver){
		if(auto a=cast(TypeAnnotationExp)lhs) return writesReceiver(a.e,receiver);
		if(auto choice=cast(IteExp)lhs){
			foreach(arm;[choice.then,choice.othw])
				if(arm && arm.s.length && writesReceiver(arm.s[$-1],receiver)) return true;
			return false;
		}
		if(auto f=cast(FieldExp)lhs) return writesReceiver(f.e,receiver);
		if(auto i=cast(IndexExp)lhs) return writesReceiver(i.e,receiver);
		if(auto t=cast(TupleExp)lhs) foreach(x;t.e) if(writesReceiver(x,receiver)) return true;
		return isReceiver(lhs,receiver);
	}

	private bool[FunctionDef] receiverEffects;
	private bool changesReceiver(FunctionDef method){
		if(auto cached=method in receiverEffects) return *cached;
		// A call on a child can update this record only if some reachable
		// method actually writes. Visiting a recursive cycle alone is pure.
		FunctionDef[] pending=[method];
		bool[FunctionDef] seen;
		while(pending.length){
			auto current=pending[$-1];
			pending.length--;
			if(current in seen) continue;
			seen[current]=true;
			bool writes(Expression e){
				if(!e || cast(FunctionDef)e || cast(LambdaExp)e) return false;
				if(auto a=cast(AAssignExp)e) if(writesReceiver(a.e1,current.context)) return true;
				if(auto called=receiverMethod(e)){
					auto receiver=(cast(FieldExp)(cast(CallExp)e).e).e;
					if(writesReceiver(receiver,current.context)) pending~=called;
				}
				foreach(c;e.components) if(writes(c)) return true;
				return false;
			}
			if(writes(current.body_)) return receiverEffects[method]=true;
		}
		return receiverEffects[method]=false;
	}

	private FunctionDef receiverMethod(Expression e){
		auto call=cast(CallExp)e;
		auto field=call?cast(FieldExp)call.e:null;
		auto method=field && recordOf(field.e.type)?cast(FunctionDef)field.f.meaning:null;
		return method && !method.isConstructor?method:null;
	}

	private bool containsInScope(Expression e, scope bool delegate(Expression) matches){
		if(!e || cast(FunctionDef)e || cast(LambdaExp)e) return false;
		if(matches(e)) return true;
		foreach(c;e.components) if(containsInScope(c,matches)) return true;
		return false;
	}

	private bool hasReceiverCall(Expression e){
		return containsInScope(e,(Expression a){
			auto method=receiverMethod(a);
			return method && changesReceiver(method);
		});
	}

	private Declaration rootOfAddress(Expression e){
		if(auto i=cast(Identifier)e) return i.meaning;
		if(auto f=cast(FieldExp)e) return rootOfAddress(f.e);
		if(auto sub=cast(IndexExp)e) return rootOfAddress(sub.e);
		if(auto ann=cast(TypeAnnotationExp)e) return rootOfAddress(ann.e);
		return null;
	}

	// Method calls mutate storage even when PSI's classical type checker did
	// not need to split the declaration. Include those roots at control joins.
	private Declaration[] receiverRoots(Expression body, string[Declaration] outer, FunctionDef updatingMethod){
		import std.algorithm : canFind;
		Declaration[] roots;
		void address(Expression a){
			if(auto branch=cast(IteExp)a){
				foreach(b;[branch.then,branch.othw]) if(b && b.s.length) address(b.s[$-1]);
			}else{
				auto d=rootOfAddress(a);
				while(d && d !in outer) d=d.splitFrom;
				if(d && !roots.canFind(d)) roots~=d;
			}
		}
		containsInScope(body,(Expression e){
			if(auto f=receiverMethod(e)) if(changesReceiver(f))
				address((cast(FieldExp)(cast(CallExp)e).e).e);
			if(auto write=cast(AAssignExp)e) if(cast(FieldExp)write.e1 || cast(IndexExp)write.e1){
				address(write.e1);
				if(updatingMethod && writesReceiver(write.e1,updatingMethod.context) &&
					updatingMethod.context in outer && !roots.canFind(updatingMethod.context)) roots~=updatingMethod.context;
			}
			return false;
		});
		return roots;
	}

	private Expression methodResultType(FunctionDef fd){
		return tupleTy([fd.ret.eval(), fd.context.vtype.eval()]);
	}

    // Recursive families share the nominal order of their observation
    // functions, field tags, and the test for a height slot. Each
    // interpreter constructs and consumes paths in its own semantics.
    private AggregateTy[][DatDecl] pathFamilies;

    private AggregateTy pathChild(VarDecl field){
        auto ty=field.vtype;
        if(auto arr=cast(ArrayTy)ty) ty=arr.next;
        return recordOf(ty);
    }

    private AggregateTy[] pathFamily(AggregateTy root){
        if(auto known=root.decl in pathFamilies) return *known;
        AggregateTy[] reachable;
        void visit(AggregateTy node){
            if(reachable.canFind(node)) return;
            reachable~=node;
            foreach(field;recordFields(node)) if(auto child=pathChild(field)) visit(child);
        }
        visit(root);
        bool returns(AggregateTy node,AggregateTy[] seen){
            if(seen.canFind(node)) return false;
            foreach(field;recordFields(node)) if(auto child=pathChild(field))
                if(child is root || returns(child,seen~node)) return true;
            return false;
        }
        AggregateTy[] family;
        foreach(node;reachable) if(returns(node,null)) family~=node;
        // Mutually recursive nominal declarations must agree on functions'
        // positions, independently of the declaration first queried.
        family.sort!((a,b)=>a.decl.getName<b.decl.getName);
        foreach(i,node;family){
            enforce(!i || node.decl.getName!=family[i-1].decl.getName,"recursive record names must be distinct within their family");
            enforce(!node.decl.hasParams && !recordCaptures(node).length,
                "recursive record families with type parameters or captured declarations require an indexed path label");
            pathFamilies[node.decl]=family;
        }
        return pathFamilies[root.decl]=family;
    }

    private bool isPathEdge(VarDecl field,AggregateTy[] family){
        auto child=pathChild(field);
        return child && family.canFind(child);
    }

    private bool[DatDecl] heightWitnesses;

    private FieldExp receiverEdge(Expression child,FunctionDef method,AggregateTy[] family){
        if(auto forward=cast(LetExp)child) if(auto source=forward.isForward(true)) child=source;
        auto index=cast(IndexExp)child;
        if(index) child=index.e;
        auto edge=cast(FieldExp)child;
        if(!edge || !isReceiver(edge.e,method.context)) return null;
        auto field=cast(VarDecl)edge.f.meaning;
        return field && isPathEdge(field,family) && (!!index == !!cast(ArrayTy)field.vtype) ? edge : null;
    }

    private bool usesHeight(AggregateTy[] family){
        if(!family.length) return false;
        if(auto exists=family[0].decl in heightWitnesses) return *exists;
        bool needed;
        foreach(node;family) foreach(member;node.decl.body_.s){
            auto fd=cast(FunctionDef)member;
            if(!fd || fd.isSquare || fd.isConstructor || changesReceiver(fd)) continue;
            if(containsInScope(fd.body_,(Expression e){
                auto call=cast(CallExp)e;
                if(!call || receiverMethod(call) !is fd) return false;
                return !!receiverEdge((cast(FieldExp)call.e).e,fd,family);
            })) needed=true;
        }
        return heightWitnesses[family[0].decl]=needed;
    }

    private bool traversesChildren(Expression body,string[FunctionDef] methods){
        foreach(method,_;methods){
            auto family=pathFamily(recordOf(method.context.vtype));
            if(!usesHeight(family)) continue;
            if(containsInScope(body,(Expression e){
                auto call=cast(CallExp)e;
                return call && receiverMethod(call) is method && !!receiverEdge((cast(FieldExp)call.e).e,method,family);
            })) return true;
        }
        return false;
    }

    private size_t labelFields(AggregateTy node,AggregateTy[] family){
        size_t n=usesHeight(family)?1:0;
        foreach(field;recordFields(node)) if(!isPathEdge(field,family)||cast(ArrayTy)field.vtype) ++n;
        return n;
    }

    private bool singleEdge(AggregateTy[] family){
        foreach(node;family){
            size_t edges;
            foreach(f;recordFields(node)) if(isPathEdge(f,family) && ++edges>1) return false;
        }
        return true;
    }

    private size_t kindIndex(AggregateTy node,AggregateTy[] family){
        foreach(i,t;family) if(node is t) return i;
        assert(0,"a path observation must name a member of the recursive family");
    }
}
