/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.MonoAll
public import Inox.Simplified
public import Inox.Classes
public import Inox.Bridge
public import Inox.BoundTyping
public import Inox.ClassCodes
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
# Types, contexts and captured environments

What the typed relation of values (`Joined/LamTR.lean`) and the reading of the input share: the
substitution of the type check (`esubst`), the types of the fields of constructors (`ctorTys`),
contexts of types (`ibVarTy`), and the environments that a term captures. None of it knows of the
query.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The functions of a program. -/
def progFuns : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- The type `T` without refinements and dependent types, with the type parameters that `σ` binds
replaced by their types: the substitution of the type check, which never looks inside refinements,
so that a type parameter in the base of a refinement stands for its type as well. -/
def esubst (σ : Id → Option Ty) (T : Ty) : Ty := Inox.Local.tsubst σ (erase T)

/-- The types of the fields of the constructor `c` of the sort `s` at the type arguments `tps`,
without refinements. -/
def ctorTys (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (c : Id) :
    Option (List Ty) :=
    match lookup_ctor cs c, lookup_sort ss s with
    | .Ok (.Constructor _ s' fs), .Ok (.Sort _ tparams _ _) =>
      if s' == s && tparams.length == tps.length then
        some ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x))
      else none
    | _, _ => none

theorem lookup_zip_erase : ∀ (tps : List Id) (Ts : List Ty) (a : Id),
    (tps.zip (erase_all Ts)).lookup a = ((tps.zip Ts).lookup a).map erase
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: tps, T :: Ts, a => by
    simp only [erase_all_cons, List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_zip_erase tps Ts a

mutual
/-- `erase_subst` for the instantiation of `ctorTys` and `arrowAt`, inside every component. -/
theorem erase_tsubst_zip (tps : List Id) (Us : List Ty) : ∀ T : Ty,
    erase (Inox.Local.tsubst (fun x => (tps.zip Us).lookup x) T) =
      erase (Inox.Local.tsubst (fun x => (tps.zip (erase_all Us)).lookup x) T)
  | .TypeParameter a => by
    simp only [Inox.Local.tsubst]
    rw [lookup_zip_erase]
    cases (tps.zip Us).lookup a <;> simp [erase_erase]
  | .TupleType ts => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubsts_zip tps Us ts]
  | .SetType u => by
    simp only [Inox.Local.tsubst]; simp only [erase, erase_tsubst_zip tps Us u]
  | .BagType u => by
    simp only [Inox.Local.tsubst]; simp only [erase, erase_tsubst_zip tps Us u]
  | .MapType u w => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubst_zip tps Us u, erase_tsubst_zip tps Us w]
  | .FunctionType ts u => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubsts_zip tps Us ts, erase_tsubst_zip tps Us u]
  | .ADTType s ts => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubsts_zip tps Us ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .PiType _ _ | .SigmaType _ _
  | .RefinementType _ _ _ => rfl
theorem erase_tsubsts_zip (tps : List Id) (Us : List Ty) : ∀ Ts : List Ty,
    erase_all (Inox.Local.tsubsts (fun x => (tps.zip Us).lookup x) Ts) =
      erase_all (Inox.Local.tsubsts (fun x => (tps.zip (erase_all Us)).lookup x) Ts)
  | [] => rfl
  | T :: Ts => by
    simp only [Inox.Local.tsubsts, erase_all_cons, erase_tsubst_zip tps Us T,
      erase_tsubsts_zip tps Us Ts]
end

theorem append_env_nil : ∀ bs : List Binding, append_env bs [] = bs
  | [] => by simp [append_env]
  | _ :: bs => by simp [append_env, append_env_nil bs]

/-- The type of a variable in a context of types. -/
def ibVarTy : List (Id × Ty) → Id → Option Ty
  | [], _ => none
  | (y, T) :: rest, x => if x = y then some T else ibVarTy rest x

/-- The value `v` is of the integer or Boolean type `T`. -/
def IBV : Ty → Value → Prop
  | .IntegerType, .IntV _ => True
  | .BooleanType, .BoolV _ => True
  | _, _ => False

/-- A variable with a type in a context has an entry there. -/
theorem ibVarTy_mem : ∀ {Γ : List (Id × Ty)} {x : Id} {T : Ty}, ibVarTy Γ x = some T →
    ∃ p ∈ Γ, p.1 = x
  | [], _, _, h => by simp [ibVarTy] at h
  | (y, U) :: Γ, x, T, h => by
    simp only [ibVarTy] at h
    split at h
    · next he => exact ⟨(y, U), .head _, he.symm⟩
    · obtain ⟨p, hp, hpx⟩ := ibVarTy_mem h
      exact ⟨p, .tail _ hp, hpx⟩

/-- A variable of the context of the entries `as`, typed by `f`, is of one of them. -/
theorem ibVarTy_map {f : Id × Id → Ty} : ∀ {as : List (Id × Id)} {x : Id} {T : Ty},
    ibVarTy (as.map fun p => (p.1, f p)) x = some T → ∃ p ∈ as, p.1 = x ∧ f p = T
  | [], _, _, h => by simp [ibVarTy] at h
  | q :: as, x, T, h => by
    simp only [List.map_cons, ibVarTy] at h
    split at h
    · next he => cases h; exact ⟨q, .head _, he.symm, rfl⟩
    · obtain ⟨p, hp, hpx, hT⟩ := ibVarTy_map h
      exact ⟨p, .tail _ hp, hpx, hT⟩

/-- A variable that a term captures has the value that the environment gives it. -/
theorem lookup_trim_ok {e : Expr} {l : List Binding} {x : Id} {w : Value}
    (h : lookup_var (sort_bindings (trim_vars e [] l)) x = .Ok w) :
    occurs_free x e = true ∧ lookup_var l x = .Ok w := by
  by_cases hx : occurs_free x e = true
  · exact ⟨hx, (Inox.Canon.lookup_sort_trim hx l).symm.trans h⟩
  · exfalso
    have : lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck :=
      Inox.Canon.lookup_not_mem fun v hm =>
        hx ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
    rw [this] at h; cases h

/-- Rationals are reduced fractions of the semantics. -/
theorem rat_canon (q : ℚ) :
    0 < (q.den : Int) ∧ Inox.Semantics.gcd (Inox.Semantics.abs q.num) (q.den : Int) = 1 := by
  have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  refine ⟨by exact_mod_cast q.den_pos, ?_⟩
  rw [ha, Inox.Bridge.gcd_nat]
  exact_mod_cast q.reduced

theorem eraseAll_length : ∀ Ts : List Ty, (erase_all Ts).length = Ts.length
  | [] => by simp [erase_all]
  | T :: Ts => by simp [erase_all, eraseAll_length Ts]

end Inox.Joined
