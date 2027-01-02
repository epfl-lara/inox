/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeFree
public import Inox.ErasedAlike
public import Inox.PairBack
public import Inox.RefColl
public import Inox.SortArgs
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
# Datatypes at wider type arguments

A value of a datatype at type arguments, such as `List[{x : Int | 0 < x}]`, is one of the datatype at type arguments
of more values that are the same without their refinements, such as `List[Int]` (`adt_mono`). The types of the fields may refine
others by predicates, and the datatype may have an invariant. These may mention the type parameters, but their truth
has to depend only on what the type arguments are without their refinements (`Rule.plain`), as that of expressions
without lambdas and quantifiers does. A function type is of `MonoTy` only where it mentions no type parameters.
-/

namespace Inox.TypeFree

open Inox.Semantics Inox.Local

variable {O : Oracle}

/-- Type arguments that are the same without their refinements. The types of literal sets, bags and maps mention no
type parameters, as the values keep these types with their refinements. -/
def Rule.plain (hO : O.Sound) : Rule O where
  lit := Inox.Encoded.closedTy
  args as bs := erase_all as = erase_all bs
  env := ErasedAlike O
  lits _ t h := by rw [Inox.Encoded.resolve_closed hO _ _ h, Inox.Encoded.resolve_closed hO _ _ h]
  resolved h ts := h.resolve_all hO ts
  erased h := h
  bind ps ts1 ts2 h := erasedAlike_bind hO ps ts1 ts2 h

end Inox.TypeFree

namespace Inox.Encoded
open Inox.Semantics Inox.TypeFree Inox.Typing Inox.SetOps

variable {O : Oracle} {Q : Program}

/-- The types whose values may only be more in an environment whose type parameters are of more values: those of type
parameters, types that mention none, and tuples, sets, bags, maps and sorts of `ok` of these, which predicates may
refine whose truth depends only on what the type parameters are without refinements. -/
inductive MonoTy (O : Oracle) (Q : Program) (ok : Id → Prop) : Ty → Prop
  | param (x : Id) : MonoTy O Q ok (.TypeParameter x)
  | closed {t : Ty} (h : ClosedTy O t) : MonoTy O Q ok t
  | tupleNil : MonoTy O Q ok (.TupleType [])
  | tupleCons {t : Ty} {ts : List Ty} (h : MonoTy O Q ok t) (hr : MonoTy O Q ok (.TupleType ts)) :
      MonoTy O Q ok (.TupleType (t :: ts))
  | set {t : Ty} (h : MonoTy O Q ok t) : MonoTy O Q ok (.SetType t)
  | bag {t : Ty} (h : MonoTy O Q ok t) : MonoTy O Q ok (.BagType t)
  | map {t u : Ty} (h : MonoTy O Q ok t) (h' : MonoTy O Q ok u) : MonoTy O Q ok (.MapType t u)
  | refine {x : Id} {t : Ty} {p : Expr} (h : MonoTy O Q ok t)
      (hp : ∀ e1 e2, ErasedAlike O e1 e2 → ∀ w qa,
        O.rhsWith qa (.holds Q (.Env e1 w) p) = O.rhsWith qa (.holds Q (.Env e2 w) p)) :
      MonoTy O Q ok (.RefinementType x t p)
  | sort {s : Id} {ts : List Ty} (hs : ok s) (h : ∀ t ∈ ts, MonoTy O Q ok t) : MonoTy O Q ok (.ADTType s ts)

/-- The fields of the sorts of `ok` are of the types of `MonoTy`, and the truth of their invariants depends only on
what the type arguments are without refinements. -/
def MonoSorts (O : Oracle) (Q : Program) (ok : Id → Prop) : Prop :=
  ∀ s, ok s → ∃ tps I, SortDef Q s tps I ∧ (∀ g, I = some g → ∀ {t1 t2 ts1 ts2},
      erase_all (O.resolve_all t1 ts1) = erase_all (O.resolve_all t2 ts2) → ∀ v qa,
        O.rhsWith qa (.invariant_holds Q g ts1 t1 v) = O.rhsWith qa (.invariant_holds Q g ts2 t2 v)) ∧
    ∀ c ps, CtorDef Q c s ps → ∀ p ∈ ps, MonoTy O Q ok (paramTy p)

/-- The values of the type `T` in the types `e1` are, below the size `n`, of the type `T'` in the types `e2`, and the types
are the same without their refinements. -/
def SubTy (O : Oracle) (Q : Program) (n : Nat) (e1 e2 : List TypeBinding) (T T' : Ty) : Prop :=
  erase (O.resolve e1 T) = erase (O.resolve e2 T') ∧ ∀ vars v, sizeOf v < n →
    O.has_type Q (.Env e1 vars) v T = true → O.has_type Q (.Env e2 vars) v T' = true

/-- The type parameters are bound to types of more values, below the size `n`. -/
def SubEnv (O : Oracle) (Q : Program) (n : Nat) (e1 e2 : List TypeBinding) : Prop :=
  ∀ x, (lookup_type e1 x = none ∧ lookup_type e2 x = none) ∨
    ∃ y t u y' t' u', lookup_type e1 x = some (.TypeBinding y t u) ∧
      lookup_type e2 x = some (.TypeBinding y' t' u') ∧ SubTy O Q n u u' t t'

theorem SubEnv.erased {n : Nat} {e1 e2 : List TypeBinding} (h : SubEnv O Q n e1 e2) : ErasedAlike O e1 e2 := fun x =>
  (h x).imp id fun ⟨y, t, u, y', t', u', h1, h2, h3⟩ => ⟨y, t, u, y', t', u', h1, h2, h3.1⟩

theorem subEnv_bind {n : Nat} {e1 e2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : List.Forall₂ (SubTy O Q n e1 e2) ts1 ts2) : ∀ ps : List Id,
      SubEnv O Q n (bind_types ps ts1 e1) (bind_types ps ts2 e2) := by
  induction h with
  | nil => intro ps x; cases ps <;> exact .inl (by simp [bind_types, lookup_type])
  | cons h _ ih =>
    intro ps
    cases ps with
    | nil => exact fun x => .inl (by simp [bind_types, lookup_type])
    | cons p ps =>
      intro x
      simp only [bind_types, lookup_type]
      split
      · exact .inr ⟨_, _, _, _, _, _, rfl, rfl, h⟩
      · exact ih ps x

theorem subTy_all (hO : O.Sound) {n : Nat} {e1 e2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : List.Forall₂ (SubTy O Q n e1 e2) ts1 ts2) :
    erase_all (O.resolve_all e1 ts1) = erase_all (O.resolve_all e2 ts2) := by
  induction h with
  | nil => rw [hO.resolve_all, hO.resolve_all]
  | cons h _ ih => rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, h.1, ih]

/-- The values of a sort, in any environment. -/
theorem sort_inv_iff (hO : O.Sound) (hT : O.Answered) {s : Id} {tps : List Id} {I : Option Id} (hs : SortDef Q s tps I)
    {tys : List TypeBinding} {vars : List Binding} {args : List Ty} {v : Value} :
    O.has_type Q (.Env tys vars) v (.ADTType s args) = true ↔ ∃ c ps vs,
      v = .ADTV c (erase_all (O.resolve_all tys args)) vs ∧ CtorDef Q c s ps ∧
        O.params_have_types Q (.Env (bind_types tps args tys) []) vs ps = true ∧
          ∀ g, I = some g → O.invariant_holds Q g args tys v = true := by
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨s3, eqf, hss⟩ := hs
  constructor
  · intro hv
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
    cases v <;> simp only [Bool.false_eq_true] at hv
    simp only [hss, env_types] at hv
    split at hv
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨h1, h2⟩, hpar, hi⟩ := hv
      obtain rfl := dec_true h1
      obtain rfl := dec_true h2
      exact ⟨_, fields, _, rfl, ⟨c1, hc⟩, hpar, fun g hg => by subst hg; exact hi⟩
    · cases hv
  · rintro ⟨c, ps, vs, rfl, ⟨c1, hc⟩, hv, hi⟩
    refine hT.has_type_up hO ?_
    simp only [Oracle.rhsWith, hc, hss, env_types, decide_true, Bool.true_and, Bool.and_eq_true, Oracle.answer]
    refine ⟨hv, ?_⟩
    cases I with
    | none => rfl
    | some g => exact hi g rfl

section
variable (hO : O.Sound) (hT : O.Answered) {ok : Id → Prop} (hM : MonoSorts O Q ok)
include hO hT hM

/-- **A value of a sort at type arguments is one at type arguments of more values.** -/
theorem adt_mono_step {n : Nat} (ih : ∀ {T e1 e2}, MonoTy O Q ok T → SubEnv O Q n e1 e2 → SubTy O Q n e1 e2 T T)
    {s : Id} (hs : ok s) {e1 e2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : List.Forall₂ (SubTy O Q n e1 e2) ts1 ts2) :
    SubTy O Q (n + 1) e1 e2 (.ADTType s ts1) (.ADTType s ts2) := by
  have e := subTy_all hO h
  obtain ⟨tps, I, hd, hI, hc⟩ := hM s hs
  refine ⟨by rw [hO.resolve, hO.resolve]; simp only [erase, e], fun vars v hv t => ?_⟩
  obtain ⟨c, ps, vs, rfl, hcd, hp, hi⟩ := (sort_inv_iff hO hT hd).1 t
  refine (sort_inv_iff hO hT hd).2 ⟨c, ps, vs, by rw [e], hcd, ?_, fun g hg => ?_⟩
  · have hE := subEnv_bind h tps
    have sz : ∀ v ∈ vs, sizeOf v < n := fun v hv' => by
      have := List.sizeOf_lt_of_mem hv'
      simp at hv
      omega
    have hc := hc c ps hcd
    clear hcd t hv hi
    generalize ([] : List Binding) = w at hp ⊢
    induction ps generalizing vs w with
    | nil =>
      have := params_have_types_length hO _ _ hp
      simp only [List.length_nil, List.length_eq_zero_iff] at this
      subst this
      exact hT.params_up hO (by simp only [Oracle.rhsWith])
    | cons p ps ihp =>
      obtain ⟨x, F⟩ := p
      obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hp
      exact (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl,
        (ih (hc _ List.mem_cons_self) hE).2 _ _ (sz _ List.mem_cons_self) h1,
        ihp us (fun v hv => sz v (List.mem_cons_of_mem _ hv)) (fun p hp => hc p (List.mem_cons_of_mem _ hp)) _ h2⟩
  · have hi := hi g hg
    exact hT.detC (.invariant_holds Q g ts2 e2 _) _ ((hT.true_detC (.invariant_holds Q g ts1 e1 _) (by simp [Question.IsExt]) hi).of_rhs
      fun qa => (hI g hg e _ qa).symm)

/-- The values of a type of `MonoTy` are of it in environments whose type parameters are of more values. -/
theorem monoTy_sub : ∀ (n : Nat) {T : Ty} {e1 e2 : List TypeBinding}, MonoTy O Q ok T → SubEnv O Q n e1 e2 →
    SubTy O Q n e1 e2 T T := by
  intro n
  induction n with
  | zero => exact fun _ hE => ⟨hE.erased.resolve hO _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ihn =>
  intro T e1 e2 h hE
  refine ⟨hE.erased.resolve hO _, ?_⟩
  have low : ∀ {T e1 e2}, SubTy O Q (n + 1) e1 e2 T T → SubTy O Q n e1 e2 T T := fun h =>
    ⟨h.1, fun vars v hv => h.2 vars v (by omega)⟩
  induction h with
  | param x =>
    intro vars v hv t
    rcases hE x with ⟨h1, h2⟩ | ⟨_, _, _, _, _, _, h1, h2, h3⟩
    · exact hT.detC (.has_type Q (.Env e2 vars) v (.TypeParameter x)) _
        ((hT.true_detC (.has_type Q (.Env e1 vars) v (.TypeParameter x)) (by simp [Question.IsExt]) t).of_rhs
          fun qa => by cases v <;> (simp only [Oracle.rhsWith, env_types]; split <;> split <;> simp_all))
    · exact (tparam_typed_iff hO hT h2 vars v).trans
        (h3.2 [] v hv ((tparam_typed_iff hO hT h1 vars v).symm.trans t))
  | closed h =>
    intro vars v _ t
    exact (hT.respecting _ _ (h.2 Q e2 vars v)).trans ((hT.respecting _ _ (h.2 Q e1 vars v)).symm.trans t)
  | tupleNil =>
    intro vars v _ t
    cases (nil_typed hO _ _ _).2.1 t
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro vars v hv t
    obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 t
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hv
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih vars u (by omega) t1,
      ihr vars (.TupleV us) (by simp only [Value.TupleV.sizeOf_spec]; omega) t2⟩
  | set _ ih =>
    intro vars v hv t
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (set_typed_iff hO hT).1 t
    refine (set_typed_iff hO hT).2 ⟨b, xs, rfl, ?_, fun x hm => ih vars x ?_ (h2 x hm), h3⟩
    · simp only [env_types] at h1 ⊢
      rw [h1, hE.erased.resolve hO]
    · have := set_size b hm; omega
  | bag _ ih =>
    intro vars v hv t
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (bag_typed_iff hO hT).1 t
    refine (bag_typed_iff hO hT).2 ⟨b, xs, rfl, ?_, fun x m hm => ⟨(h2 x m hm).1, ih vars x ?_ (h2 x m hm).2⟩, h3⟩
    · simp only [env_types] at h1 ⊢
      rw [h1, hE.erased.resolve hO]
    · have := List.sizeOf_lt_of_mem hm
      simp at this hv
      omega
  | map _ _ ih ih' =>
    intro vars v hv t
    obtain ⟨kt, vt, xs, d, rfl, h1, h1', hd, h2, h3⟩ := (map_typed_iff hO hT).1 t
    refine (map_typed_iff hO hT).2 ⟨kt, vt, xs, d, rfl, ?_, ?_, ih' vars d ?_ hd,
      fun k w hm => ⟨ih vars k ?_ (h2 k w hm).1, ih' vars w ?_ (h2 k w hm).2⟩, h3⟩
    · simp only [env_types] at h1 ⊢
      rw [h1, hE.erased.resolve hO]
    · simp only [env_types] at h1' ⊢
      rw [h1', hE.erased.resolve hO]
    · have := default_size d xs kt vt; omega
    · have := map_size (d := d) kt vt hm; omega
    · have := map_size (d := d) kt vt hm; omega
  | @refine x t p _ hp ih =>
    intro vars v hv t
    obtain ⟨t1, t2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 t
    exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨ih vars v hv t1,
      hT.detC (.holds Q (.Env e2 (.Binding x v :: vars)) p) _ ((hT.true_detC (.holds Q (.Env e1 (.Binding x v :: vars)) p) (by simp [Question.IsExt]) t2).of_rhs
        fun qa => (hp _ _ hE.erased _ qa).symm)⟩
  | @sort s ts hs _ ih =>
    refine (adt_mono_step hO hT hM (fun h hE => ihn h hE) hs ?_).2
    clear hs
    induction ts with
    | nil => exact .nil
    | cons t ts ihs2 =>
      exact .cons (low ⟨hE.erased.resolve hO _, ih t List.mem_cons_self⟩)
        (ihs2 (fun t h => ‹∀ t' ∈ _, MonoTy O Q ok t'› t (List.mem_cons_of_mem _ h)) fun t h => ih t (List.mem_cons_of_mem _ h))

/-- A value of a sort at the type arguments `ts1` is one at `ts2`, where the values of each of `ts1` below its size are of that of
`ts2`. -/
theorem adt_mono {n : Nat} {s : Id} (hs : ok s) {e1 e2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : List.Forall₂ (SubTy O Q n e1 e2) ts1 ts2) :
    SubTy O Q (n + 1) e1 e2 (.ADTType s ts1) (.ADTType s ts2) :=
  adt_mono_step hO hT hM (fun h hE => monoTy_sub hO hT hM n h hE) hs h

end

/-! ## Plain types of fields -/

open Inox.Local

/-- The truth of the predicate `p` depends only on what the type parameters are without refinements. -/
def HoldsErased (O : Oracle) (Q : Program) (p : Expr) : Prop :=
  ∀ e1 e2, ErasedAlike O e1 e2 → ∀ w qa,
    O.rhsWith qa (.holds Q (.Env e1 w) p) = O.rhsWith qa (.holds Q (.Env e2 w) p)

/-- The truth of the invariant `g` depends only on what its type arguments are without refinements. -/
def InvErased (O : Oracle) (Q : Program) (g : Id) : Prop :=
  ∀ t1 t2 ts1 ts2, erase_all (O.resolve_all t1 ts1) = erase_all (O.resolve_all t2 ts2) → ∀ v qa,
    O.rhsWith qa (.invariant_holds Q g ts1 t1 v) = O.rhsWith qa (.invariant_holds Q g ts2 t2 v)

/-- The type is plain, or refines a plain type by predicates of `HoldsErased`. -/
inductive FieldErased (O : Oracle) (Q : Program) (ok : Id → Bool) : Ty → Prop
  | plain {T : Ty} (h : plainTy ok (fun _ => true) T = true) : FieldErased O Q ok T
  | refine {x : Id} {T : Ty} {p : Expr} (h : FieldErased O Q ok T) (hp : HoldsErased O Q p) :
      FieldErased O Q ok (.RefinementType x T p)

/-- The program defines the sorts of `ok`, whose fields are of the types of `FieldErased` and whose invariants are of
`InvErased`. -/
def ErasedSorts (O : Oracle) (Q : Program) (ok : Id → Bool) : Prop :=
  ∀ s, ok s = true → ∃ tps I, SortDef Q s tps I ∧ (∀ g, I = some g → InvErased O Q g) ∧
    ∀ c ps, CtorDef Q c s ps → ∀ p ∈ ps, FieldErased O Q ok (paramTy p)

theorem tyAlike_erased {e1 e2 : List TypeBinding} (h : TyAlike O e1 e2) : ErasedAlike O e1 e2 := fun x =>
  (h x).imp id fun ⟨y, t, u, y', t', u', h1, h2, h3⟩ => ⟨y, t, u, y', t', u', h1, h2, by rw [h3]⟩

theorem ErasedSorts.plain {ok : Id → Bool} (h : ErasedSorts O Q ok) : PlainSorts O Q ok := by
  have field : ∀ {T}, FieldErased O Q ok T → FieldPlain O Q ok T := fun h => by
    induction h with
    | plain h => exact .plain h
    | refine _ hp ih => exact .refine ih fun e1 e2 he => hp e1 e2 (tyAlike_erased he)
  cases Q with
  | Program fs cs ss is eqs ft =>
  refine ⟨fun s s0 tps I eq hs hl f hf t1 t2 ts1 ts2 ht => ?_, fun c c' s fields hs hl => ?_⟩
  · obtain ⟨_, _, ⟨_, _, h1⟩, h2, -⟩ := h s hs
    rw [hl] at h1
    cases h1
    exact h2 f hf t1 t2 ts1 ts2 (by rw [ht])
  · obtain ⟨_, _, -, -, h3⟩ := h s hs
    have h3 := h3 c fields ⟨_, hl⟩
    clear hl
    induction fields with
    | nil => trivial
    | cons p ps ih =>
      obtain ⟨x, T⟩ := p
      exact ⟨field (h3 _ List.mem_cons_self), ih fun p hp => h3 p (List.mem_cons_of_mem _ hp)⟩

mutual
theorem monoTy_plain (hO : O.Sound) {ok : Id → Bool} : ∀ {T : Ty}, plainTy ok (fun _ => true) T = true →
    MonoTy O Q (fun s => ok s = true) T
  | .TypeParameter x, _ => .param x
  | .TupleType ts, h => by simp only [plainTy] at h; exact monoTys_plain hO h |>.1
  | .SetType _, h => by simp only [plainTy] at h; exact .set (monoTy_plain hO h)
  | .BagType _, h => by simp only [plainTy] at h; exact .bag (monoTy_plain hO h)
  | .MapType _ _, h => by
    simp only [plainTy, Bool.and_eq_true] at h; exact .map (monoTy_plain hO h.1) (monoTy_plain hO h.2)
  | .ADTType s [], _ => .closed ⟨fun tys => Inox.Local.resolve_closed hO tys rfl, fun _ tys vars v => sq_closed rfl tys vars v⟩
  | .ADTType s (t :: ts), h => by
    simp only [plainTy, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at h
    exact .sort h.1 (monoTys_plain hO h.2).2
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ =>
    .closed ⟨fun tys => Inox.Local.resolve_closed hO tys rfl, fun _ tys vars v => sq_closed rfl tys vars v⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [plainTy, primTy] at h
theorem monoTys_plain (hO : O.Sound) {ok : Id → Bool} : ∀ {ts : List Ty}, plainTys ok (fun _ => true) ts = true →
    MonoTy O Q (fun s => ok s = true) (.TupleType ts) ∧ ∀ t ∈ ts, MonoTy O Q (fun s => ok s = true) t
  | [], _ => ⟨.tupleNil, by simp⟩
  | t :: ts, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    have h1 := monoTy_plain hO h.1
    have h2 := monoTys_plain hO h.2
    exact ⟨.tupleCons h1 h2.1, fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ h1) (h2.2 u)⟩
end

theorem ErasedSorts.mono (hO : O.Sound) {ok : Id → Bool} (h : ErasedSorts O Q ok) :
    MonoSorts O Q (fun s => ok s = true) := fun s hs => by
  obtain ⟨tps, I, h1, h2, h3⟩ := h s hs
  refine ⟨tps, I, h1, fun g hg _ _ _ _ he v qa => h2 g hg _ _ _ _ he v qa, fun c ps hc p hp => ?_⟩
  have h := h3 c ps hc p hp
  generalize paramTy p = T at h
  induction h with
  | plain h => exact monoTy_plain hO h
  | refine _ hp ih => exact .refine ih hp

/-! ## The values of refined types are values of the types without the refinements -/

/-- The types without functions whose sorts at type arguments with refinements are of `ok`. -/
inductive NoFunTy (ok : Id → Bool) : Ty → Prop
  | base {t : Ty} (h : erase t = t) : NoFunTy ok t
  | refine {x : Id} {t : Ty} {p : Expr} (h : NoFunTy ok t) : NoFunTy ok (.RefinementType x t p)
  | tupleNil : NoFunTy ok (.TupleType [])
  | tupleCons {t : Ty} {ts : List Ty} (h : NoFunTy ok t) (hr : NoFunTy ok (.TupleType ts)) : NoFunTy ok (.TupleType (t :: ts))
  | set {t : Ty} (h : NoFunTy ok t) : NoFunTy ok (.SetType t)
  | bag {t : Ty} (h : NoFunTy ok t) : NoFunTy ok (.BagType t)
  | map {t u : Ty} (h : NoFunTy ok t) (h' : NoFunTy ok u) : NoFunTy ok (.MapType t u)
  | sigmaLast {t : Ty} (h : NoFunTy ok t) : NoFunTy ok (.SigmaType [] t)
  | sigmaCons {x : Id} {t u : Ty} {ps : List Param} (h : NoFunTy ok t) (hr : NoFunTy ok (.SigmaType ps u)) :
      NoFunTy ok (.SigmaType (.Param x t :: ps) u)
  | sort {s : Id} {ts : List Ty} (hs : ok s = true) (h : ∀ t ∈ ts, NoFunTy ok t) : NoFunTy ok (.ADTType s ts)

/-- **A value of a type of `NoFunTy` is one of the type without its refinements.** -/
theorem NoFunTy.typed_erase (hO : O.Sound) (hT : O.Answered) {ok : Id → Bool} (hS : ErasedSorts O Q ok) {T : Ty}
    (h : NoFunTy ok T) : ∀ vars v, O.has_type Q (.Env [] vars) v T = true →
      O.has_type Q (.Env [] vars) v (erase T) = true := by
  have r0 := Inox.Bridge.resolve_empty hO
  induction h with
  | base he => intro vars v hv; rwa [he]
  | refine _ ih => intro vars v hv; exact ih vars v ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1
  | tupleNil => intro vars v hv; exact hv
  | tupleCons _ _ ih ihr =>
    intro vars v hv
    obtain ⟨_, _, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih vars _ h1, ihr vars _ h2⟩
  | bag _ ih =>
    intro vars v hv
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (bag_typed_iff hO hT).1 hv
    refine (bag_typed_iff hO hT).2 ⟨b, xs, rfl, ?_, fun x n hm => ⟨(h2 x n hm).1, ih vars x (h2 x n hm).2⟩, h3⟩
    simp only [env_types, r0] at h1 ⊢
    rw [h1, erase_erase]
  | set _ ih =>
    intro vars v hv
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (set_typed_iff hO hT).1 hv
    refine (set_typed_iff hO hT).2 ⟨b, xs, rfl, ?_, fun x hm => ih vars x (h2 x hm), h3⟩
    simp only [env_types, r0] at h1 ⊢
    rw [h1, erase_erase]
  | map _ _ ih ih' =>
    intro vars v hv
    obtain ⟨kt, vt, xs, d, rfl, h1, h1', hd, h2, h3⟩ := (map_typed_iff hO hT).1 hv
    refine (map_typed_iff hO hT).2 ⟨kt, vt, xs, d, rfl, ?_, ?_, ih' vars d hd,
      fun k w hm => ⟨ih vars k (h2 k w hm).1, ih' vars w (h2 k w hm).2⟩, h3⟩
    all_goals simp only [env_types, r0] at h1 h1' ⊢
    · rw [h1, erase_erase]
    · rw [h1', erase_erase]
  | sigmaLast _ ih =>
    intro vars v hv
    obtain ⟨u, rfl, h⟩ := (sigma_nil_typed_iff hO hT).1 hv
    simp only [erase, erase_params, append_types]
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih vars u h, (nil_typed hO _ _ _).2.2 rfl⟩
  | @sigmaCons x t u ps _ _ ih ihr =>
    intro vars v hv
    obtain ⟨w, ws, rfl, h1, h2⟩ := (sigma_cons_typed_iff hO hT).1 hv
    have h2 := ihr _ _ h2
    rw [has_type_vars hO hT (erase_erase _) Q _ vars] at h2
    simp only [erase, erase_params, append_types] at h2 ⊢
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih vars w h1, h2⟩
  | @sort s ts hs _ ih =>
    intro vars v hv
    simp only [erase]
    refine (adt_mono hO hT (hS.mono hO) (n := sizeOf v) hs (e1 := []) (e2 := []) (ts1 := ts) (ts2 := erase_all ts) ?_).2
      vars v (Nat.lt_succ_self _) hv
    clear hv hs
    induction ts with
    | nil => exact .nil
    | cons t ts ihs2 =>
      exact .cons ⟨by rw [r0, r0, erase_erase], fun vars v _ hv => ih t List.mem_cons_self vars v hv⟩
        (ihs2 (fun t h => ‹∀ t' ∈ _, NoFunTy ok t'› t (List.mem_cons_of_mem _ h)) fun t h => ih t (List.mem_cons_of_mem _ h))

end Inox.Encoded
