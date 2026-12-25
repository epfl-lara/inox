/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BoolInv
public import Inox.Joined.RefinedTyping
public import Inox.Joined.Up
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
# Types whose typings determination decides

A typing that isn't determined to be false need not be determined to be true: whether a function value
is of a type may hang on answers that nothing determines. At types without function values, whose
refinements and invariants read no answers (`settledTy`), it is determined to be true
(`settled_type`): in tuples, collections, and data of any sorts, recursive ones, those with
invariants and with refined fields included.

So the arguments of a lambda whose parameters are of such types have these types
(`typed_closure_settled`), and its body may be typed under that assumption by the rules of
`RefinedTyping`, the invariants of the data that it constructs or returns included.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Bridge
open Inox.QaFree

/-- The question holds by determination where it isn't determined not to. -/
def Settled (O : Oracle) (q : Question) : Prop :=
  openAns O q = true → O.DetC QEquiv.SQ q true

mutual
/-- Types without function values, of the sorts `S`, whose refinements are predicates of `ok`. -/
def settledTy (ok : Expr → Bool) (S : List Id) : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => false
  | .TupleType Ts => settledTys ok S Ts
  | .SetType T | .BagType T => settledTy ok S T
  | .MapType K V => settledTy ok S K && settledTy ok S V
  | .ADTType s Ts => S.contains s && settledTys ok S Ts
  | .RefinementType _ T p => settledTy ok S T && ok p
  | .SigmaType ps T => settledPs ok S ps && settledTy ok S T
  | _ => true
/-- `settledTy` of each type. -/
def settledTys (ok : Expr → Bool) (S : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => settledTy ok S T && settledTys ok S Ts
/-- `settledTy` of the type of each parameter. -/
def settledPs (ok : Expr → Bool) (S : List Id) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => settledTy ok S T && settledPs ok S ps
end

/-- The types bound in an environment of types, and in the environments of their bindings, are of
`settledTy`. -/
inductive SettledEnv (ok : Expr → Bool) (S : List Id) : List TypeBinding → Prop where
  | nil : SettledEnv ok S []
  | cons {x : Id} {u : Ty} {uenv rest : List TypeBinding} (hu : settledTy ok S u = true)
      (he : SettledEnv ok S uenv) (hr : SettledEnv ok S rest) :
      SettledEnv ok S (.TypeBinding x u uenv :: rest)

theorem settledEnv_lookup {ok : Expr → Bool} {S : List Id} :
    ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty} {uenv : List TypeBinding}, SettledEnv ok S tenv →
      lookup_type tenv x = some (.TypeBinding y u uenv) →
        settledTy ok S u = true ∧ SettledEnv ok S uenv
  | _, _, _, _, _, .nil, hl => by simp [lookup_type] at hl
  | _, _, _, _, _, .cons hu he hr, hl => by
    simp only [lookup_type] at hl
    split at hl
    · cases hl; exact ⟨hu, he⟩
    · exact settledEnv_lookup hr hl

theorem settledEnv_bind {ok : Expr → Bool} {S : List Id} {tys : List TypeBinding}
    (h : SettledEnv ok S tys) : ∀ (tparams : List Id) (args : List Ty),
      settledTys ok S args = true → SettledEnv ok S (bind_types tparams args tys)
  | [], _, _ => by simp only [bind_types]; exact .nil
  | _ :: _, [], _ => by simp only [bind_types]; exact .nil
  | _ :: tparams, a :: args, ha => by
    simp only [settledTys, Bool.and_eq_true] at ha
    simp only [bind_types]
    exact .cons ha.1 h (settledEnv_bind h tparams args ha.2)

/-- What the program has for typings at `settledTy` to be determined: the fields of the sorts `S` are
of such types, and the predicates of `ok` and the invariants of the sorts `S` are settled. -/
structure SettledProg (O : Oracle) (P : Program) (ok : Expr → Bool) (S : List Id) : Prop where
  fields : ∀ c c' s fs, S.contains s = true → lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) →
    settledPs ok S fs = true
  preds : ∀ {p}, ok p = true → ∀ E, Settled O (.holds P E p)
  invs : ∀ s k tparams f eqf, S.contains s = true →
    lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf) →
      ∀ args tenv v, Settled O (.invariant_holds P f args tenv v)

section
variable {O : Oracle} {P : Program} (hT : O.Answered)
include hT

theorem settled_types {E : Env} : ∀ {vs : List Value} {Ts : List Ty},
    (∀ v ∈ vs, ∀ T ∈ Ts, Settled O (.has_type P E v T)) → Settled O (.have_types P E vs Ts)
  | [], [], _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    have := open_types hT h; simp [Oracle.rhsWith] at this
  | v :: vs, T :: Ts, ih, h => by
    have h := open_types hT h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    have h1 := ih v (.head _) T (.head _) h.1
    have h2 := settled_types (fun w hw U hU => ih w (.tail _ hw) U (.tail _ hU)) h.2
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

theorem settled_params {ok : Expr → Bool} {S : List Id} {tys : List TypeBinding} :
    ∀ {vs : List Value} {ps : List Param} {E : Env}, env_types E = tys → settledPs ok S ps = true →
      (∀ v ∈ vs, ∀ E T, env_types E = tys → settledTy ok S T = true → Settled O (.has_type P E v T)) →
      Settled O (.params_have_types P E vs ps)
  | [], [], _, _, _, _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
    have := open_params hT h; simp [Oracle.rhsWith] at this
  | v :: vs, .Param x T :: ps, E, hE, hp, ih, h => by
    simp only [settledPs, Bool.and_eq_true] at hp
    have h := open_params hT h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    have h1 := ih v (.head _) E T hE hp.1 h.1
    have h2 := settled_params (E := env_bind E x v) (by rw [← hE]; cases E; rfl) hp.2
      (fun w hw => ih w (.tail _ hw)) h.2
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

theorem settled_sigma {ok : Expr → Bool} {S : List Id} {tys : List TypeBinding} {U : Ty}
    (hU : settledTy ok S U = true) :
    ∀ {vs : List Value} {ps : List Param} {E : Env}, env_types E = tys → settledPs ok S ps = true →
      (∀ v ∈ vs, ∀ E T, env_types E = tys → settledTy ok S T = true → Settled O (.has_type P E v T)) →
      Settled O (.sigma_has_type P E vs ps U) := by
  have hm : ∀ {E vs ps}, openAns O (.sigma_has_type P E vs ps U) = true →
      O.rhsWith (openAns O) (.sigma_has_type P E vs ps U) = true := fun h =>
    openAns_rhs hT (fun qa qa' hm h => by
      simp only [Oracle.rhsWith] at h ⊢
      (repeat' split) <;> simp_all) h
  intro vs
  induction vs with
  | nil =>
    intro ps E _ _ _ h
    rcases ps with _ | ⟨⟨_, _⟩, _⟩ <;> have := hm h <;> simp [Oracle.rhsWith] at this
  | cons v vs ihv =>
    intro ps E hE hp ih h
    replace h := hm h
    cases ps with
    | nil =>
      cases vs with
      | nil =>
        simp only [Oracle.rhsWith] at h
        have h1 := ih v (.head _) E U hE hU h
        exact hT.step fun qa hq => by simp only [Oracle.rhsWith, hq.2 _ _ h1]
      | cons => simp [Oracle.rhsWith] at h
    | cons p ps =>
      obtain ⟨x, T⟩ := p
      simp only [settledPs, Bool.and_eq_true] at hp
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      have h1 := ih v (.head _) E T hE hp.1 h.1
      have h2 := ihv (E := env_bind E x v) (by rw [← hE]; cases E; rfl) hp.2
        (fun w hw => ih w (.tail _ hw)) h.2
      exact hT.step fun qa hq => by
        simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

theorem settled_all {E : Env} {T : Ty} : ∀ {vs : List Value},
    (∀ v ∈ vs, Settled O (.has_type P E v T)) → Settled O (.all_have_type P E vs T)
  | [], _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, ih, h => by
    replace h := openAns_rhs hT (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    have h1 := ih v (.head _) h.1
    have h2 := settled_all (fun w hw => ih w (.tail _ hw)) h.2
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

theorem settled_bag {E : Env} {T : Ty} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → Settled O (.has_type P E x T)) →
      Settled O (.bag_has_type P E xs T)
  | [], _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | .BagEntry x k :: xs, ih, h => by
    replace h := openAns_rhs hT (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    have h1 := ih x k (.head _) h.1.2
    have h2 := settled_bag (fun y j hm => ih y j (.tail _ hm)) h.2
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, h.1.1, Bool.and_self]

theorem settled_map {E : Env} {K V : Ty} : ∀ {xs : List MapEntry},
    (∀ x y, MapEntry.MapEntry x y ∈ xs → Settled O (.has_type P E x K) ∧ Settled O (.has_type P E y V)) →
      Settled O (.map_has_type P E xs K V)
  | [], _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | .MapEntry x y :: xs, ih, h => by
    replace h := openAns_rhs hT (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    have h1 := (ih x y (.head _)).1 h.1.1
    have h3 := (ih x y (.head _)).2 h.1.2
    have h2 := settled_map (fun z w hm => ih z w (.tail _ hm)) h.2
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, hq.2 _ _ h3, Bool.and_self]

omit hT in
theorem settledTys_mem {ok : Expr → Bool} {S : List Id} : ∀ {Ts : List Ty},
    settledTys ok S Ts = true → ∀ T ∈ Ts, settledTy ok S T = true
  | [], _, _, h => by cases h
  | T :: Ts, h, U, hU => by
    simp only [settledTys, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact h.1
    · exact settledTys_mem h.2 U hU

variable {ok : Expr → Bool} {S : List Id} (hP : SettledProg O P ok S)
include hP

theorem settled_type_sz : ∀ n (v : Value), sizeOf v < n → ∀ m (E : Env) (T : Ty),
    sizeOf (env_types E) + sizeOf T < m → SettledEnv ok S (env_types E) → settledTy ok S T = true →
      Settled O (.has_type P E v T) := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  have IH : ∀ a, sizeOf a < sizeOf v → ∀ E T, SettledEnv ok S (env_types E) →
      settledTy ok S T = true → Settled O (.has_type P E a T) :=
    fun a ha E T hE h => ihn a (by omega) _ E T (Nat.lt_succ_self _) hE h
  induction m with
  | zero => intro E T h; omega
  | succ m ihm =>
  intro E T hm hE hs h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ | PropType =>
    replace h := open_type hT h
    exact hT.step fun qa _ => by simpa only [Oracle.rhsWith] using h
  | TypeParameter x =>
    replace h := open_type hT h
    cases hl : lookup_type (env_types E) x with
    | none =>
      rw [Oracle.rhsWith_tparam_none _ hl] at h
      exact hT.step fun qa _ => by rw [Oracle.rhsWith_tparam_none _ hl]; exact h
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [Oracle.rhsWith_tparam _ hl] at h
      obtain ⟨hu, hue⟩ := settledEnv_lookup hE hl
      have hz := lookup_type_size2 hl
      have := ihm (.Env uenv []) u (by show sizeOf uenv + sizeOf u < m; simp at hm; omega) hue hu
        (open_of_rhs hT h)
      exact hT.step fun qa hqa => by rw [Oracle.rhsWith_tparam _ hl]; exact this.rhs hqa
  | TupleType Ts =>
    replace h := open_type hT h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [settledTy] at hs
    have := settled_types hT (fun a ha T hT => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp; omega) E T hE (settledTys_mem hs T hT)) h
    exact hT.step fun qa hq => by simp only [Oracle.rhsWith, hq.2 _ _ this]
  | SetType U =>
    replace h := open_type hT h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [settledTy] at hs
    have := settled_all hT (fun a ha => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp; omega) E U hE hs) h.2.1
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ this, h.1, Bool.true_and]; exact h.2.2
  | BagType U =>
    replace h := open_type hT h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [settledTy] at hs
    have := settled_bag hT (fun a k ha => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) E U hE hs) h.2.1
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ this, h.1, Bool.true_and]; exact h.2.2
  | MapType K V =>
    replace h := open_type hT h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [settledTy, Bool.and_eq_true] at hs
    have h1 := IH _ (by simp) E V hE hs.2 h.2.1
    have h2 := settled_map hT (fun a b ha => ⟨IH a
      (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) E K hE hs.1, IH b
      (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) E V hE hs.2⟩) h.2.2.1
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, h.1.1, h.1.2, Bool.true_and]
      exact h.2.2.2
  | RefinementType x U p =>
    replace h := open_type hT h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    simp only [settledTy, Bool.and_eq_true] at hs
    exact typed_refine hT (ihm E U (by simp at hm; omega) hE hs.1 h.1) (hP.preds hs.2 _ h.2)
  | FunctionType _ _ => simp [settledTy] at hs
  | «PiType» _ _ => simp [settledTy] at hs
  | «SigmaType» ps U =>
    replace h := open_type hT h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [settledTy, Bool.and_eq_true] at hs
    have := settled_sigma hT hs.2 rfl hs.1 (fun a ha E' T he ht => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp; omega) E' T (he ▸ hE) ht) h
    exact hT.step fun qa hq => by simp only [Oracle.rhsWith, hq.2 _ _ this]
  | «ADTType» s args =>
    replace h := open_type hT h
    simp only [settledTy, Bool.and_eq_true] at hs
    have hfl := hP.fields
    have hiv := hP.invs
    obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    split at h
    · rename_i c' s2 fs hc
      split at h
      · rename_i k tparams inv eqf hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
        have hp := settled_params hT rfl (hfl _ _ _ _ hs.1 hc) (fun a ha E' T he ht => IH a
          (by have := List.sizeOf_lt_of_mem ha; simp; omega) E' T
            (by rw [he]; exact settledEnv_bind hE tparams args hs.2) ht) h1
        refine hT.step fun qa hq => ?_
        simp only [Oracle.rhsWith, hc, hk, hq.2 _ _ hp, decide_true, Bool.true_and]
        cases inv with
        | none => rfl
        | some f => exact hq.2 _ _ (hiv _ _ _ _ _ hs.1 hk _ _ _ h2)
      · cases h
    · cases h

/-- **Typings without function values are decided.** A value has a type of `settledTy`, refinements
and invariants included, unless it is determined not to. -/
theorem settled_type {E : Env} {v : Value} {T : Ty} (hE : SettledEnv ok S (env_types E))
    (hs : settledTy ok S T = true) (h : openAns O (.has_type P E v T) = true) : HasTy O P E v T :=
  settled_type_sz hT hP _ v (Nat.lt_succ_self _) _ E T (Nat.lt_succ_self _) hE hs h

end

/-! ## Predicates and invariants that read no answers -/

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {F : Id → Bool}

/-- The predicates that read no answers and give Booleans, as their syntax shows. -/
def settledPred (fns : List FunDef) (F : Id → Bool) (p : Expr) : Bool := qaFree F p && boolExpr fns p

theorem settled_holds (hO : O.Sound) (hT : O.Answered)
    (hF : QaProg F (.Program fns cs ss is eqs ft)) {p : Expr} (hp : settledPred fns F p = true)
    (E : Env) : Settled O (.holds (.Program fns cs ss is eqs ft) E p) := fun h => by
  simp only [settledPred, Bool.and_eq_true] at hp
  obtain ⟨qa, -, hr⟩ := (open_iff hT).1 h
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hr
  obtain ⟨n, r, hr, hv⟩ := hr
  have h1 := (eval_qaFree (qa' := O.answer) hO hF (Int.le_refl n) E hp.1).ok hr
  rw [eval_with_answer_eq] at h1
  have hB := hp.2
  simp only [boolExpr, Bool.and_eq_true] at hB
  obtain ⟨b, rfl⟩ := eval_boolRes hO (fun f hf tps tenv vs r =>
    call_boolRes hO hB.2 n.toNat n (Nat.le_refl _) f hf tps tenv vs r) p E r hB.1 h1
  simp only [value_holds_with] at hv
  subst hv
  refine hT.step fun qa' _ => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨n, _, (eval_qaFree (qa' := qa') hO hF (Int.le_refl n) E hp.1).ok hr, rfl⟩

theorem settled_invariant (hO : O.Sound) (hT : O.Answered)
    (hF : QaProg F (.Program fns cs ss is eqs ft)) (hB : allInvsBool fns ss = true)
    {s k f : Id} {tparams : List Id} {eqf : Option Id}
    (hs : lookup_sort ss s = .Ok (.Sort k tparams (some f) eqf)) (args : List Ty)
    (tenv : List TypeBinding) (v : Value) :
    Settled O (.invariant_holds (.Program fns cs ss is eqs ft) f args tenv v) := fun h => by
  obtain ⟨qa, -, hr⟩ := (open_iff hT).1 h
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hr
  obtain ⟨n, r, hr, hv⟩ := hr
  have key : ∀ qa', call_with O qa' (.Program fns cs ss is eqs ft) true n f args tenv [v] = .Ok r :=
    fun qa' => (le_call_qf hF (Int.le_refl n) (fun _ e env he =>
      eval_qaFree hO hF (Int.le_refl _) env he) f (hF.2 _ _ _ _ _ hs) args tenv [v]).ok hr
  obtain ⟨b, rfl⟩ := allInvsBool_sound (O := O) (cs := cs) (is := is) (eqs := eqs) (ft := ft) hO hB
    _ _ _ _ _ hs n args tenv [v] r (by rw [← call_with_answer_eq]; exact key _)
  simp only [value_holds_with] at hv
  subst hv
  refine hT.step fun qa' _ => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨n, _, key qa', rfl⟩

/-- The fields of the constructors of the sorts `S` are of `settledTy`. -/
def settledFields (ok : Expr → Bool) (S : List Id) (cs : List Constructor) : Bool :=
  cs.all fun | .Constructor _ s fs => !S.contains s || settledPs ok S fs

/-- What `SettledProg` asks, by the syntax of the program. -/
theorem settledProg_ok (hO : O.Sound) (hT : O.Answered)
    (hF : QaProg F (.Program fns cs ss is eqs ft)) (hB : allInvsBool fns ss = true) {S : List Id}
    (hS : settledFields (settledPred fns F) S cs = true) :
    SettledProg O (.Program fns cs ss is eqs ft) (settledPred fns F) S where
  fields _ _ _ _ hs hc := by
    have := List.all_eq_true.mp hS _ (Inox.Simplified.lookup_ctor_mem hc).1
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    exact this.resolve_left (by simp only [hs, Bool.true_eq_false, not_false_eq_true])
  preds hp E := settled_holds hO hT hF hp E
  invs _ _ _ _ _ _ hs args tenv v := settled_invariant hO hT hF hB hs args tenv v

end

/-! ## Lambdas over such types -/

section
variable {O : Oracle} {P : Program} (hT : O.Answered) {ok : Expr → Bool} {S : List Id}
  (hP : SettledProg O P ok S)
include hT hP

/-- A closure of the type of functions from settled types to `U`, whatever `U` is: its body has
the type `U` at the arguments of these types, refinements and invariants included. -/
theorem typed_closure_settled {E : Env} {ps : List Param} {b : Expr} {e : Env} {As : List Ty} {U : Ty}
    (hE : SettledEnv ok S (env_types E)) (hA : settledTys ok S As = true)
    (hps : erase_all (O.resolve_all (env_types e) (param_types ps)) =
      erase_all (O.resolve_all (env_types E) As))
    (hr : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → O.DetC QEquiv.SQ (.have_types P E vs As) true →
      EvalTyIn O P (.Env (env_types e) (append_env bs (env_vars e))) b E U)
    (h0 : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P (.Env [] (env_vars E)) vs (erase_all (O.resolve_all (env_types E) As))) = true →
        HasTy O P (.Env [] (env_vars E)) r (erase (O.resolve (env_types E) U)))
    (hterm : O.DetC QEquiv.SQ (.function_terminates P E (.ClosureV ps b e) As) true)
    (hcg : O.DetC QEquiv.SQ (.congruent P (.ClosureV ps b e)) true)
    (hadm : admitted O P (O.resolve (env_types E) (.FunctionType As U)) (.ClosureV ps b e) = true) :
    HasTy O P E (.ClosureV ps b e) (.FunctionType As U) := by
  refine typed_closure hT hps (fun qa hqa n vs r ha hv => ?_) h0 hterm hcg hadm
  obtain ⟨bs, hb, he⟩ := apply_closure ha
  exact hr vs bs hb (settled_types hT (fun v _ T hm => settled_type hT hP hE (settledTys_mem hA T hm)) hv)
    qa hqa _ r he

/-- `typed_closure_settled` for a dependent function type. -/
theorem typed_closure_pi_settled {E : Env} {ps qs : List Param} {b : Expr} {e : Env} {U : Ty}
    (hE : SettledEnv ok S (env_types E)) (hA : settledPs ok S qs = true)
    (hps : erase_all (O.resolve_all (env_types e) (param_types ps)) =
      erase_params (O.resolve_params (env_types E) qs))
    (hr : ∀ vs bs cs, bind_all (param_ids ps) vs = .Ok bs → bind_all (param_ids qs) vs = .Ok cs →
      O.DetC QEquiv.SQ (.params_have_types P E vs qs) true →
        EvalTyIn O P (.Env (env_types e) (append_env bs (env_vars e))) b
          (.Env (env_types E) (append_env cs (env_vars E))) U)
    (h0 : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P (.Env [] (env_vars E)) vs
          (erase_params (O.resolve_params (env_types E) qs))) = true →
        HasTy O P (.Env [] (env_vars E)) r (erase (O.resolve (env_types E) U)))
    (hterm : O.DetC QEquiv.SQ (.pi_terminates P E (.ClosureV ps b e) qs) true)
    (hcg : O.DetC QEquiv.SQ (.congruent P (.ClosureV ps b e)) true)
    (hadm : admitted O P (O.resolve (env_types E) (.PiType qs U)) (.ClosureV ps b e) = true) :
    HasTy O P E (.ClosureV ps b e) (.PiType qs U) := by
  refine typed_closure_pi hT hps (fun qa hqa n vs r cs hc ha hv => ?_) h0 hterm hcg hadm
  obtain ⟨bs, hb, he⟩ := apply_closure ha
  exact hr vs bs cs hb hc (settled_params hT rfl hA (fun v _ E' T hE' hs =>
    settled_type hT hP (hE' ▸ hE) hs) hv) qa hqa _ r he

end
end Inox.Joined
