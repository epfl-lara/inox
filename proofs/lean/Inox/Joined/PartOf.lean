/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingOf
import all Inox.Semantics

@[expose] public section

/-!
# The parts of a value at a type

`Part rep cs ss E T v E' T' v'` says that the value `v'` is a part of the value `v` of the type `T` in the
environment `E`, of the type `T'` in the environment `E'`, by cases on `T`: the value itself at the base
of a refinement, the components of a tuple or of a dependent tuple, the elements of a set or of a bag,
the subsets of a set, the keys, the values and the default of a map, the fields of a value of a
datatype, and the value at what a type parameter stands for. The fields are those that `rep` gives,
which are the fields that the value stores but where its sort is a quotient, of which `rep` chooses the
representations.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- `v'` is one of the values `vs` of the parameters `ps`, of the type `T'` in the environment `E'`
where the parameters before it are bound. -/
inductive ParamPart : Env → List Param → List Value → Env → Ty → Value → Prop
  | head {E : Env} {x : Id} {T : Ty} {ps : List Param} {v : Value} {vs : List Value} :
      ParamPart E (.Param x T :: ps) (v :: vs) E T v
  | tail {E E' : Env} {x : Id} {T T' : Ty} {ps : List Param} {v v' : Value} {vs : List Value}
      (h : ParamPart (env_bind E x v) ps vs E' T' v') :
      ParamPart E (.Param x T :: ps) (v :: vs) E' T' v'

/-- `v'` is a part of the value `v` of the type `T` in the environment `E`, of the type `T'` in the
environment `E'`. -/
inductive Part (rep : Id → List Ty → List Value → List Value) (cs : List Constructor) (ss : List ADTSort) :
    Env → Ty → Value → Env → Ty → Value → Prop
  | base {E : Env} {y : Id} {U : Ty} {p : Expr} {v : Value} :
      Part rep cs ss E (.RefinementType y U p) v E U v
  | tuple {E : Env} {Ts : List Ty} {vs : List Value} {j : Nat} {T : Ty} {v : Value}
      (hT : Ts[j]? = some T) (hv : vs[j]? = some v) : Part rep cs ss E (.TupleType Ts) (.TupleV vs) E T v
  | sigma {E E' : Env} {ps : List Param} {U T : Ty} {vs : List Value} {v : Value}
      (h : ParamPart E (ps ++ [.Param "" U]) vs E' T v) :
      Part rep cs ss E (.SigmaType ps U) (.TupleV vs) E' T v
  | elem {E : Env} {U b : Ty} {xs : List Value} {x : Value} (h : x ∈ xs) :
      Part rep cs ss E (.SetType U) (.SetV b xs) E U x
  | subset {E : Env} {U b : Ty} {xs ys : List Value} (h : ys.Sublist xs) :
      Part rep cs ss E (.SetType U) (.SetV b xs) E (.SetType U) (.SetV b ys)
  | bagElem {E : Env} {U b : Ty} {xs : List BagEntry} {x : Value} {n : Int}
      (h : BagEntry.BagEntry x n ∈ xs) : Part rep cs ss E (.BagType U) (.BagV b xs) E U x
  | key {E : Env} {U W kt vt : Ty} {xs : List MapEntry} {d x y : Value}
      (h : MapEntry.MapEntry x y ∈ xs) : Part rep cs ss E (.MapType U W) (.MapV kt vt xs d) E U x
  | value {E : Env} {U W kt vt : Ty} {xs : List MapEntry} {d x y : Value}
      (h : MapEntry.MapEntry x y ∈ xs) : Part rep cs ss E (.MapType U W) (.MapV kt vt xs d) E W y
  | default {E : Env} {U W kt vt : Ty} {xs : List MapEntry} {d : Value} :
      Part rep cs ss E (.MapType U W) (.MapV kt vt xs d) E W d
  | field {E E' : Env} {s c c0 s0 : Id} {args tps : List Ty} {vs : List Value} {fields : List Param}
      {tparams : List Id} {inv eq : Option Id} {T : Ty} {v : Value}
      (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fields))
      (hs : lookup_sort ss s = .Ok (.Sort s0 tparams inv eq))
      (h : ParamPart (.Env (bind_types tparams args (env_types E)) []) fields
        (rep c tps vs) E' T v) :
      Part rep cs ss E (.ADTType s args) (.ADTV c tps vs) E' T v
  | param {E : Env} {x y : Id} {U : Ty} {uenv : List TypeBinding} {v : Value}
      (h : lookup_type (env_types E) x = some (.TypeBinding y U uenv)) :
      Part rep cs ss E (.TypeParameter x) v (.Env uenv []) U v

end Inox.Joined
