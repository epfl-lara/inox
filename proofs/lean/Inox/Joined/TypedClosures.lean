/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
public import Inox.Joined.Stored
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Values of type-checked closures

A value of the type `T` is, for the proofs, one of `TCV` at `T` without its refinements: its
closures, at any depth, have bodies that type check (`tcE`), and capture such values at their
types. The values that `semantics.md` admits are such values (`tcv_of_admissible`), and they are
related to themselves (`tcv_tr`): `TR` by its syntactic cases only.
-/

namespace Inox.Joined

open Inox.Semantics

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- The types of a context without their refinements. -/
theorem ibVarTy_map_erase (x : Id) : ∀ Γ : List (Id × Ty),
    ibVarTy (Γ.map fun p => (p.1, erase p.2)) x = (ibVarTy Γ x).map erase
  | [] => rfl
  | (y, U) :: Γ => by
    simp only [List.map_cons, ibVarTy]
    split
    · rfl
    · exact ibVarTy_map_erase x Γ

mutual
/-- `v` is a value of `T` whose closures have type-checked bodies, as far as `TR` goes by its
syntactic cases. -/
inductive TCV (O : Oracle) (P : Program) : Ty → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TCV O P T v
  | tuple {Ts : List Ty} {xs : List Value} (h : TCVL O P Ts xs) : TCV O P (.TupleType Ts) (.TupleV xs)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TCVL O P (erase_all Fs) xs)
      (hta : t = tps) :
      TCV O P (.ADTType s tps) (.ADTV c t xs)
  | prop {e : Expr} {tys : List TypeBinding} {vs : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true) (hbd : CtxBound Γ vs e)
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a) :
      TCV O P .PropType (.PropV e (.Env tys vs))
  | set {T t : Ty} {xs : List Value} (h : TCVE O P T xs) (hok : storedOk T t xs = true) :
      TCV O P (.SetType T) (.SetV t xs)
  | bag {T t : Ty} {xs : List BagEntry} (h : TCVB O P T xs) (ht : erase t = erase T) :
      TCV O P (.BagType T) (.BagV t xs)
  | map {K V k t : Ty} {xs : List MapEntry} {d : Value} (h : TCVM O P K V xs) (hd : TCV O P V d)
      (hok : storedOk K k (map_keys xs) = true ∧ erase t = erase V) :
      TCV O P (.MapType K V) (.MapV k t xs d)
  | refine {x : Id} {T : Ty} {p : Expr} {v : Value} (h : TCV O P T v) :
      TCV O P (.RefinementType x T p) v
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding}
      (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hbd : CtxBound Γ vs (.Lambda ps b))
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
      (hag : TyAgree σ tys) :
      TCV O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U))
        (.ClosureV ps b (.Env tys vs))
/-- `TCV` position by position. -/
inductive TCVL (O : Oracle) (P : Program) : List Ty → List Value → Prop where
  | nil : TCVL O P [] []
  | cons {T : Ty} {Ts : List Ty} {a : Value} {as : List Value} (h : TCV O P T a)
      (t : TCVL O P Ts as) : TCVL O P (T :: Ts) (a :: as)
/-- Elements of sets of `TCV` at `T`. -/
inductive TCVE (O : Oracle) (P : Program) : Ty → List Value → Prop where
  | nil {T : Ty} : TCVE O P T []
  | cons {T : Ty} {a : Value} {as : List Value} (h : TCV O P T a) (t : TCVE O P T as) :
      TCVE O P T (a :: as)
/-- Entries of bags of `TCV` at `T`. -/
inductive TCVB (O : Oracle) (P : Program) : Ty → List BagEntry → Prop where
  | nil {T : Ty} : TCVB O P T []
  | cons {T : Ty} {a : Value} {k : Int} {as : List BagEntry} (h : TCV O P T a)
      (t : TCVB O P T as) : TCVB O P T (.BagEntry a k :: as)
/-- Entries of maps of `TCV` keys at `K` and values at `V`. -/
inductive TCVM (O : Oracle) (P : Program) : Ty → Ty → List MapEntry → Prop where
  | nil {K V : Ty} : TCVM O P K V []
  | cons {K V : Ty} {a c : Value} {as : List MapEntry} (h : TCV O P K a) (hv : TCV O P V c)
      (t : TCVM O P K V as) : TCVM O P K V (.MapEntry a c :: as)
end

/-- The typed relation lets closures be related by their bodies and environments. -/
class Syn (l : Leaf) : Prop where
  out : ∀ L, l = some L → L.syn

instance : Syn none := ⟨fun _ h => by cases h⟩

theorem LeafOk.syn {Ws : Oracle → Prop} (h : LeafOk Ws P l) : Syn l := ⟨fun L hL => (h L hL).1⟩

section
mutual
/-- Values of type-checked closures are related to themselves, whatever the leaf relation, if it
lets closures be related by their bodies and environments. -/
theorem tcv_tr [hl : Syn l] : ∀ {T : Ty} {v : Value}, TCV O P T v → TRq Ws P l T v v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_tr h)
  | _, _, .adt hF h hta => .adt hF (tcvl_tr h) (fun _ => rfl) hta
  | _, _, .prop Γ hfv hbd hval => .prop (hsd := ⟨fun L h => ⟨hl.out L h, hbd, hbd⟩⟩) Γ hfv (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h)
  | _, _, .set h hok => .set (tcve_tr h) ⟨hok, hok⟩
  | _, _, .bag h ht => .bag (hsd := ⟨fun _ _ => ht⟩) (tcvb_tr h)
  | _, _, .map h hd hok => .map (tcvm_tr h) (tcv_tr hd) ⟨hok.1, hok.1, hok.2⟩
  | _, _, .refine h => .refine (tcv_tr h)
  | _, _, .clo GT hGT σ Γ hb hbd hval hag => .clo (hsd := ⟨fun L h => ⟨hl.out L h, hbd, hbd⟩⟩) GT hGT σ Γ hb (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h) hag
theorem tcvl_tr [hl : Syn l] : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → TRLq Ws P l Ts xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvl_tr t)
theorem tcve_tr [hl : Syn l] : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs → TREq Ws P l T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcve_tr t)
theorem tcvb_tr [hl : Syn l] : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs → TRBq Ws P l T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvb_tr t)
theorem tcvm_tr [hl : Syn l] : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs → TRMq Ws P l K V xs xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcv_tr h) (tcv_tr hv) (tcvm_tr t)
end

end

/-! ## Values of type-checked closures, whatever the oracle -/

section
variable {O O' : Oracle} {P : Program}

mutual
/-- `TCV` doesn't read the oracle. -/
theorem tcv_oracle : ∀ {T : Ty} {v : Value}, TCV O P T v → TCV O' P T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_oracle h)
  | _, _, .adt hF h hta => .adt hF (tcvl_oracle h) hta
  | _, _, .prop Γ hfv hbd hval => .prop Γ hfv hbd fun x T a hx ha => tcv_oracle (hval x T a hx ha)
  | _, _, .set h hok => .set (tcve_oracle h) hok
  | _, _, .bag h ht => .bag (tcvb_oracle h) ht
  | _, _, .map h hd hok => .map (tcvm_oracle h) (tcv_oracle hd) hok
  | _, _, .refine h => .refine (tcv_oracle h)
  | _, _, .clo GT hGT σ Γ hb hbd hval hag => .clo GT hGT σ Γ hb hbd (fun x T a hx ha => tcv_oracle (hval x T a hx ha)) hag
theorem tcvl_oracle : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → TCVL O' P Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcvl_oracle t)
theorem tcve_oracle : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs → TCVE O' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcve_oracle t)
theorem tcvb_oracle : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs → TCVB O' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcvb_oracle t)
theorem tcvm_oracle : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs → TCVM O' P K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcv_oracle h) (tcv_oracle hv) (tcvm_oracle t)
end

/-- Variables of `Γ` with values of `TCV` at their erased types relate their environment to
itself. -/
theorem tenv_of_tcv {Γ : List (Id × Ty)} {vs : List Binding}
    (h : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a) :
    TEnv Ws P Γ vs vs :=
  ⟨fun _ _ _ _ ha => by simp [ha],
    fun x T a a' hx ha ha' => by
      rw [ha] at ha'; cases ha'; exact tcv_tr (h x T a hx ha),
    fun _ _ _ h => h⟩

end

end Inox.Joined
