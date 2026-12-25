/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The closures in data that the semantics admits

`TCV` asks only that closures are admissible. Inox types a value (`has_type`) only where the semantics also admits
the closures that the value holds in its data (`admitted`). `AdmA A O P T v` says that, and that its datatype nodes are
as `A` asks (`Adm`: nothing): the closures that `v` holds at
the type `T`, through tuples, datatypes, sets, bags, maps and refinements, are admitted at their types. It looks
into neither the values that closures capture nor propositions.

`ResAdm O P`: the results of applying a closure that the semantics admits, to arguments of its parameter types, hold
closures that it admits. An oracle that admits every closure that checks has both, of every value of `TCV`
(`adm_of_tcv`, `resAdm_of_admitsChecked`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The closures that `v` holds in its data at the type `T` are admitted at their types, and its datatype nodes are
as `A` asks. -/
inductive AdmA (A : Ask) (O : Oracle) (P : Program) : Ty → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : AdmA A O P T v
  | tuple {Ts : List Ty} {xs : List Value} (hl : Ts.length = xs.length)
      (h : ∀ T x, (T, x) ∈ Ts.zip xs → AdmA A O P T x) : AdmA A O P (.TupleType Ts) (.TupleV xs)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
      (h : ∀ T x, (T, x) ∈ (erase_all Fs).zip xs → AdmA A O P T x) (hA : A (.ADTType s tps) (.ADTV c t xs)) :
      AdmA A O P (.ADTType s tps) (.ADTV c t xs)
  | prop {v : Value} : AdmA A O P .PropType v
  | set {T t : Ty} {xs : List Value} (h : ∀ x ∈ xs, AdmA A O P T x) : AdmA A O P (.SetType T) (.SetV t xs)
  | bag {T t : Ty} {xs : List BagEntry} (h : ∀ x k, BagEntry.BagEntry x k ∈ xs → AdmA A O P T x) :
      AdmA A O P (.BagType T) (.BagV t xs)
  | map {K V k t : Ty} {xs : List MapEntry} {d : Value}
      (hk : ∀ a c, MapEntry.MapEntry a c ∈ xs → AdmA A O P K a)
      (hv : ∀ a c, MapEntry.MapEntry a c ∈ xs → AdmA A O P V c) (hd : AdmA A O P V d) :
      AdmA A O P (.MapType K V) (.MapV k t xs d)
  | refine {x : Id} {T : Ty} {p : Expr} {v : Value} (h : AdmA A O P T v) : AdmA A O P (.RefinementType x T p) v
  | fn {Ts : List Ty} {U : Ty} {f : Value} (h : admitted O P (.FunctionType Ts U) f = true) :
      AdmA A O P (.FunctionType Ts U) f

/-- `AdmA`, asking nothing of datatype nodes. -/
abbrev Adm (O : Oracle) (P : Program) : Ty → Value → Prop := AdmA (.none O) O P

/-- The results of applying, with any answers that agree with determination, a closure that the semantics admits to
arguments that the answers say are of its parameter types without refinements, that are values of type-checked closures,
hold closures that it admits. -/
def ResAdm (O : Oracle) (P : Program) : Prop :=
  ∀ (Ts : List Ty) (U : Ty) (f : Value), admitted O P (.FunctionType Ts U) f = true → ∀ qa, O.ConsistentC qa →
    ∀ vs, qa (.have_types P (.Env [] []) vs (erase_all Ts)) = true → ∀ n r,
      apply_with O qa P true n f vs = .Ok r → TCV O P (erase U) r → Adm O P (erase U) r

variable {O : Oracle} {P : Program}

theorem tcvl_len' : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → Ts.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp only [List.length_cons, tcvl_len' t]

mutual
/-- Where the oracle admits each admissible closure, the values of `TCV` hold closures that it admits. -/
theorem adm_of_tcv (hC : AdmitsChecked O P) : ∀ {T : Ty} {v : Value}, TCV O P T v → Adm O P T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_len' h) (admL_of_tcvl hC h)
  | _, _, .adt (hA := _) hF h _ _ => .adt hF (admL_of_tcvl hC h) trivial
  | _, _, .prop .. => .prop
  | _, _, .set (hA := _) h _ => .set (admE_of_tcve hC h)
  | _, _, .bag (hA := _) h _ => .bag (admB_of_tcvb hC h)
  | _, _, .map (hA := _) h hd _ => .map (admM_of_tcvm hC h).1 (admM_of_tcvm hC h).2 (adm_of_tcv hC hd)
  | _, _, .refine h => .refine (adm_of_tcv hC h)
  | _, _, .clo (hA := h1) .. => .fn (hC _ _ _ _ (CloAsk.admissible h1.out))
theorem admL_of_tcvl (hC : AdmitsChecked O P) : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    ∀ T x, (T, x) ∈ Ts.zip xs → Adm O P T x
  | _, _, .nil => fun _ _ hm => by simp at hm
  | _, _, .cons h t =>
    have h1 := adm_of_tcv hC h
    have h2 := admL_of_tcvl hC t
    fun _ _ hm => by
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact h1
      · exact h2 _ _ hm
theorem admE_of_tcve (hC : AdmitsChecked O P) : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs →
    ∀ x ∈ xs, Adm O P T x
  | _, _, .nil => fun _ hm => by simp at hm
  | _, _, .cons h t =>
    have h1 := adm_of_tcv hC h
    have h2 := admE_of_tcve hC t
    fun _ hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h1
      · exact h2 _ hm
theorem admB_of_tcvb (hC : AdmitsChecked O P) : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs →
    ∀ x k, BagEntry.BagEntry x k ∈ xs → Adm O P T x
  | _, _, .nil => fun _ _ hm => by simp at hm
  | _, _, .cons h t =>
    have h1 := adm_of_tcv hC h
    have h2 := admB_of_tcvb hC t
    fun _ _ hm => by
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact h1
      · exact h2 _ _ hm
theorem admM_of_tcvm (hC : AdmitsChecked O P) : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs →
    (∀ a c, MapEntry.MapEntry a c ∈ xs → Adm O P K a) ∧ (∀ a c, MapEntry.MapEntry a c ∈ xs → Adm O P V c)
  | _, _, _, .nil => ⟨fun _ _ hm => by simp at hm, fun _ _ hm => by simp at hm⟩
  | _, _, _, .cons h hv t =>
    have h1 := adm_of_tcv hC h
    have h1' := adm_of_tcv hC hv
    have h2 := admM_of_tcvm hC t
    ⟨fun _ _ hm => by
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact h1
      · exact h2.1 _ _ hm,
     fun _ _ hm => by
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact h1'
      · exact h2.2 _ _ hm⟩
end

/-- An oracle that admits each admissible closure has `ResAdm`. -/
theorem resAdm_of_admitsChecked (hA : AdmitsChecked O P) : ResAdm O P :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => adm_of_tcv hA h

/-- An oracle that admits every closure has `ResAdm`. -/
theorem _root_.Inox.Semantics.Oracle.AdmitsAll.resAdm (hA : O.AdmitsAll P) : ResAdm O P :=
  resAdm_of_admitsChecked hA.admitsChecked

end Inox.Joined
