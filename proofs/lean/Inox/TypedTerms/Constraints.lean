/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Compared
public import Inox.Lowered.Total
public import Inox.Joined.FoEq
public import Inox.Truth
public import Inox.LocalTyping
public import Inox.FLocal
import all Inox.FEval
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
# The types that the constraints of an input give its variables

An input may give the refinements of the sort of a variable as constraints: `p` of the variable
itself, or `(forall ((s B)) (=> (member s x) p))` of the members of a set, those of their members
again. `refOf y B q` is the type of `y : B` that a constraint `q` on `y` gives: sets of the types
that the constraint on their members gives, for sets of any depth and members of any first-order
type, and the refinement by `q` otherwise. `refOf_sound` proves that a value of `B` where `q` holds
is of the type `refOf y B q`, so that the generator of clauses (`Inox.TypedTerms.Clauses`) reads
these constraints as it reads types.

A member of a set is one of it for the equality of the semantics (`set_contains_self`), as the
equality of the values of a first-order type is reflexive (`value_eq_self`): none of their sorts
has an equality of its own.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-! ## The equality of the values of a first-order type is reflexive -/

/-- The types that a type environment binds are first-order. -/
def foEnv (ss : List ADTSort) (E : List Id) : List TypeBinding → Bool
  | [] => true
  | .TypeBinding _ u e :: r => foTy ss E u && foEnv ss E e && foEnv ss E r

theorem foEnv_lookup {ss : List ADTSort} {E : List Id} {x y : Id} {u : Ty} {e : List TypeBinding} :
    ∀ {tenv : List TypeBinding}, foEnv ss E tenv = true →
      lookup_type tenv x = some (.TypeBinding y u e) →
      foTy ss E u = true ∧ foEnv ss E e = true ∧ sizeOf e < sizeOf tenv
  | [], _, h => by simp [lookup_type] at h
  | .TypeBinding z u' e' :: r, hf, h => by
    simp only [foEnv, Bool.and_eq_true] at hf
    simp only [lookup_type] at h
    split at h
    · cases h
      exact ⟨hf.1.1, hf.1.2, by simp; omega⟩
    · obtain ⟨h1, h2, h3⟩ := foEnv_lookup hf.2 h
      exact ⟨h1, h2, by simp; omega⟩

theorem foEnv_bind {ss : List ADTSort} {E : List Id} {tenv : List TypeBinding}
    (he : foEnv ss E tenv = true) : ∀ {ids : List Id} {tps : List Ty}, foTys ss E tps = true →
      foEnv ss E (bind_types ids tps tenv) = true
  | [], _, _ => by simp [bind_types, foEnv]
  | _ :: _, [], _ => by simp [bind_types, foEnv]
  | _ :: _, _ :: _, h => by
    simp only [foTys, Bool.and_eq_true] at h
    simp only [bind_types, foEnv, Bool.and_eq_true]
    exact ⟨⟨h.1, he⟩, foEnv_bind he h.2⟩

/-- Where the equality of the semantics compares `v` with itself, it says that it is the same. -/
def SelfEq (O : Oracle) (P : Program) (v : Value) : Prop :=
  ∀ n r, O.value_eq P n v v = .Ok r → r = true

section Self
variable {O : Oracle} (hO : O.Sound) {P : Program}
include hO

theorem values_eq_self : ∀ {vs : List Value}, (∀ v ∈ vs, SelfEq O P v) →
    ∀ n r, O.values_eq P n vs vs = .Ok r → r = true
  | [], _, n, r, h => by rw [hO.values_eq] at h; cases h; rfl
  | v :: vs, hv, n, r, h => by
    rw [hO.values_eq] at h
    dsimp only at h
    split at h
    · next s hs =>
      have := hv v List.mem_cons_self n s hs
      subst this
      exact values_eq_self (fun u hu => hv u (List.mem_cons_of_mem _ hu)) n r h
    · cases h
    · cases h

/-- Where the semantics decides whether a member of a set is one of it, it is. -/
theorem set_contains_self {v : Value} (hv : SelfEq O P v) : ∀ {xs : List Value}, v ∈ xs →
    ∀ n r, O.set_contains P n xs v = .Ok r → r = true
  | x :: xs, hm, n, r, h => by
    rw [hO.set_contains] at h
    dsimp only at h
    split at h
    · next s hs =>
      split at h
      · cases h; rfl
      · next hne =>
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd (hv n s hs) hne
        · exact set_contains_self hv hm n r h
    · cases h
    · cases h

theorem subset_self {ys : List Value} (hv : ∀ v ∈ ys, SelfEq O P v) : ∀ {xs : List Value},
    (∀ x ∈ xs, x ∈ ys) → ∀ n r, O.subset P n xs ys = .Ok r → r = true
  | [], _, n, r, h => by rw [hO.subset] at h; cases h; rfl
  | x :: xs, hs, n, r, h => by
    rw [hO.subset] at h
    dsimp only at h
    have hx := hs x List.mem_cons_self
    split at h
    · next s hc =>
      have := set_contains_self hO (hv x hx) hx n s hc
      subst this
      exact subset_self hv (fun u hu => hs u (List.mem_cons_of_mem _ hu)) n r h
    · cases h
    · cases h

theorem map_get_of {k d a : Value} {n : Int} : ∀ {es : List MapEntry},
    O.map_get P n es k d = .Ok a → a = d ∨ ∃ k', .MapEntry k' a ∈ es
  | [], h => by rw [hO.map_get] at h; cases h; exact .inl rfl
  | .MapEntry x v :: es, h => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · exact (map_get_of h).imp_right fun ⟨k', hk⟩ => ⟨k', List.mem_cons_of_mem _ hk⟩
    · cases h
    · cases h

theorem same_entries_self {es : List MapEntry} {d : Value} (hd : SelfEq O P d)
    (hv : ∀ k v, .MapEntry k v ∈ es → SelfEq O P v) : ∀ {ks : List MapEntry} (n r),
      O.same_entries P n ks es d es d = .Ok r → r = true
  | [], n, r, h => by rw [hO.same_entries] at h; cases h; rfl
  | .MapEntry k _ :: ks, n, r, h => by
    rw [hO.same_entries] at h
    dsimp only at h
    split at h
    · next a ha =>
      dsimp only at h
      split at h
      · next s hs =>
        have hs' : s = true := by
          rcases map_get_of hO ha with rfl | ⟨k', hk⟩
          · exact hd n s hs
          · exact hv k' a hk n s hs
        split at h
        · next l hl =>
          have := same_entries_self hd hv n l hl
          subst this; subst hs'
          cases h; rfl
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h

end Self

section Typed
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

mutual
/-- The equality of the semantics is reflexive on the values of a first-order type. -/
theorem value_eq_self {P : Program} : ∀ {T : Ty} {v : Value} {tenv : List TypeBinding}
    {vs : List Binding}, O.has_type P (.Env tenv vs) v T = true →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      foEnv (pSs P) (foSorts (pCs P) (pSs P)) tenv = true → SelfEq O P v
  | .IntegerType, v, _, _, h, _, _ | .BooleanType, v, _, _, h, _, _ | .UnitType, v, _, _, h, _, _
  | .CharType, v, _, _, h, _, _ | .RealType, v, _, _, h, _, _ | .StringType, v, _, _, h, _, _
  | .BVType _ _, v, _, _, h, _, _ | .FPType _ _, v, _, _, h, _, _
  | .RoundingModeType, v, _, _, h, _, _ => by
    have h := (has_type_prim hO hTW (by simp)).mp h
    intro n r hr
    rw [hO.value_eq] at hr
    cases v <;> simp [prim_has_type] at h
    simp at hr; exact hr
  | .TypeParameter x, v, tenv, vs, h, _, he => by
    cases hl : lookup_type tenv x with
    | none =>
      obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW (env := .Env tenv vs) hl).mp h
      intro n r hr
      rw [hO.value_eq] at hr
      simp at hr; exact hr
    | some b =>
      obtain ⟨y, u, e⟩ := b
      obtain ⟨hu, he', _⟩ := foEnv_lookup he hl
      exact value_eq_self ((has_type_tparam_bound hO hTW (env := .Env tenv vs) hl).mp h) hu he'
  | .RefinementType _ T _, v, tenv, vs, h, hT, he =>
    value_eq_self ((has_type_ref hO hTW).mp h).1 (by simpa [foTy] using hT) he
  | .TupleType Ts, v, tenv, vs, h, hT, he => by
    obtain ⟨ws, rfl, hs⟩ := (has_type_tuple hO hTW).mp h
    intro n r hr
    rw [hO.value_eq] at hr
    exact values_eq_self hO (values_self hs (by simpa [foTy] using hT) he) n r hr
  | .SetType T, v, tenv, vs, h, hT, he => by
    obtain ⟨b, xs, rfl, -, hs, -⟩ := (has_type_set hO hTW).mp h
    have hself : ∀ x ∈ xs, SelfEq O P x := fun x hx =>
      have := List.sizeOf_lt_of_mem hx
      value_eq_self (hs x hx) (by simpa [foTy] using hT) he
    intro n r hr
    rw [hO.value_eq] at hr
    dsimp only at hr
    split at hr
    · next s hsub =>
      have := subset_self hO hself (fun _ hx => hx) n s hsub
      subst this
      exact subset_self hO hself (fun _ hx => hx) n r hr
    · cases hr
    · cases hr
  | .MapType K W, v, tenv, vs, h, hT, he => by
    obtain ⟨kt, vt, es, d, hv, -, -, hd, hes, -⟩ := (has_type_map hO hTW).mp h
    simp only [foTy, Bool.and_eq_true] at hT
    have hds : SelfEq O P d :=
      have : sizeOf d < sizeOf v := by rw [hv]; simp only [Value.MapV.sizeOf_spec]; omega
      value_eq_self hd hT.2 he
    have hself : ∀ a b, MapEntry.MapEntry a b ∈ es → SelfEq O P b := fun a b hab =>
      have : sizeOf b < sizeOf v := by
        rw [hv]
        have := List.sizeOf_lt_of_mem hab
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        simp only [Value.MapV.sizeOf_spec]
        omega
      value_eq_self (hes a b hab).2 hT.2 he
    subst hv
    intro n r hr
    rw [hO.value_eq] at hr
    dsimp only at hr
    split at hr
    · next s hs =>
      have := hds n s hs
      subst this
      simp only [↓reduceDIte] at hr
      split at hr
      · next l hl =>
        have := same_entries_self hO hds hself n l hl
        subst this
        exact same_entries_self hO hds hself n r hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | .ADTType s args, v, tenv, vs, h, hT, he => by
    obtain ⟨fns, cs, ss, is, fe, ft⟩ := P
    obtain ⟨c, tps, ws, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, -, hp, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp h
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hT
    obtain ⟨⟨hse, hsE⟩, hargs⟩ := hT
    have hnone : sort_equality (.Program fns cs ss is fe ft) c = none := by
      simp only [pSs, sortEq, hs] at hse
      simp only [sort_equality, hc, hs]
      cases eq <;> simp_all
    have hfields : foTys ss (foSorts cs ss) (param_types fields) = true := by
      have h1 := foSorts_fields cs ss s hsE
      have h2 := List.all_eq_true.mp h1 _ (Inox.Simplified.lookup_ctor_mem hc).1
      obtain ⟨-, k0, fs0, hk⟩ := Inox.Simplified.lookup_ctor_mem hc
      cases hk
      simp only [bne_self_eq_false, Bool.false_or] at h2
      exact foTys_all.mpr (List.all_eq_true.mp h2)
    intro n r hr
    rw [hO.value_eq] at hr
    dsimp only at hr
    rw [hnone] at hr
    simp only [↓reduceDIte] at hr
    exact values_eq_self hO (params_self hp hfields (foEnv_bind he hargs)) n r hr
  | .FunctionType _ _, _, _, _, _, hT, _ | .PiType _ _, _, _, _, _, hT, _
  | .SigmaType _ _, _, _, _, _, hT, _ | .BagType _, _, _, _, _, hT, _
  | .PropType, _, _, _, _, hT, _ => by simp [foTy] at hT
termination_by T v tenv => (sizeOf v, sizeOf tenv, sizeOf T)

/-- `value_eq_self` of the components of a tuple. -/
theorem values_self {P : Program} : ∀ {ws : List Value} {Ts : List Ty} {tenv : List TypeBinding}
    {vs : List Binding}, List.Forall₂ (fun v t => O.has_type P (.Env tenv vs) v t = true) ws Ts →
      foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      foEnv (pSs P) (foSorts (pCs P) (pSs P)) tenv = true → ∀ v ∈ ws, SelfEq O P v
  | [], _, _, _, _, _, _, _, hm => by cases hm
  | w :: ws, _ :: Ts, tenv, vs, .cons h hs, hT, he, v, hm => by
    simp only [foTys, Bool.and_eq_true] at hT
    rcases List.mem_cons.mp hm with hv | hm
    · rw [hv]; exact value_eq_self h hT.1 he
    · exact values_self hs hT.2 he v hm
termination_by ws _ tenv => (sizeOf ws, sizeOf tenv, 0)

/-- `value_eq_self` of the fields of a constructor. -/
theorem params_self {P : Program} : ∀ {ws : List Value} {ps : List Param} {tenv : List TypeBinding}
    {vs : List Binding}, ParamsTyped O P (.Env tenv vs) ws ps →
      foTys (pSs P) (foSorts (pCs P) (pSs P)) (param_types ps) = true →
      foEnv (pSs P) (foSorts (pCs P) (pSs P)) tenv = true → ∀ v ∈ ws, SelfEq O P v
  | [], _, _, _, _, _, _, _, hm => by cases hm
  | _ :: _, [], _, _, h, _, _, _, _ => by simp [ParamsTyped] at h
  | w :: ws, .Param x t :: ps, tenv, vs, h, hT, he, v, hm => by
    simp only [param_types, foTys, Bool.and_eq_true] at hT
    simp only [ParamsTyped, env_bind] at h
    rcases List.mem_cons.mp hm with hv | hm
    · rw [hv]; exact value_eq_self h.1 hT.1 he
    · exact params_self h.2 hT.2 he v hm
termination_by ws _ tenv => (sizeOf ws, sizeOf tenv, 0)
end

end Typed

/-! ## The type that a constraint gives -/

/-- The kind that the values of a type are known to be of where their operations can't get stuck
(`TotalK`): integers and Booleans, and any other values. -/
def tyLK : Ty → LK
  | .IntegerType => .int
  | .BooleanType => .bool
  | .RefinementType _ B _ => tyLK B
  | _ => .any

/-- The kinds of the variables that a constraint is on. -/
abbrev KCtx := Id → Option (Expr × LK)

/-- The constraint `q` on the elements `s : B` of a set has a value, as does whether an element is a
member: under partial functions, a quantifier says nothing of the instances that get stuck. -/
def elemTotal (cs : List Constructor) (ss : List ADTSort) (Γ : KCtx) (s : Id) (B : Ty) (q : Expr) :
    Bool :=
  cmpTy false (cmpSorts false cs ss) cmpDepth [] B &&
    totalB 1000 (bindCtx Γ s (some (.Variable s, tyLK B))) q .bool

/-- The type of `y : B` where the constraint `q` holds: a set of the elements of the type that `q`
gives them, where it is a constraint on each member of `y` (as a Boolean implication, which has a
value where functions are partial (`elemTotal`), or as one of propositions); the type that a
constraint on another name of `y` gives; the type that each
conjunct gives after those before it; or the refinement of `B` by `q`. -/
def refOf (tot : Bool) (cs : List Constructor) (ss : List ADTSort) :
    KCtx → Id → Ty → Expr → Ty
  | Γ, y, .SetType B, .Forall [.Param s B'] (.Implies (.ElementOfSet (.Variable s') (.Variable y')) q) =>
    let U := refOf tot cs ss (bindCtx Γ s (some (.Variable s, tyLK B))) s B q
    if (tot || elemTotal cs ss Γ s B q) && s' == s && y' == y && s != y && tyBeq B' B &&
        foTy ss (foSorts cs ss) B && !occurs_free_type y B && !occurs_free_type y U then .SetType U
    else .RefinementType y (.SetType B)
      (.Forall [.Param s B'] (.Implies (.ElementOfSet (.Variable s') (.Variable y')) q))
  | Γ, y, .SetType B, .Forall [.Param s B']
      (.PropImplies (.ElementOfSet (.Variable s') (.Variable y')) q) =>
    let U := refOf tot cs ss (bindCtx Γ s (some (.Variable s, tyLK B))) s B q
    if s' == s && y' == y && s != y && tyBeq B' B && foTy ss (foSorts cs ss) B &&
        !occurs_free_type y B && !occurs_free_type y U then .SetType U
    else .RefinementType y (.SetType B)
      (.Forall [.Param s B'] (.PropImplies (.ElementOfSet (.Variable s') (.Variable y')) q))
  | Γ, y, B, .Let z (.Variable y') q =>
    let U := refOf tot cs ss (bindCtx Γ z (Γ y)) z B q
    if y' == y && !occurs_free_type y B && !occurs_free_type y U then U
    else .RefinementType y B (.Let z (.Variable y') q)
  | Γ, y, B, .And qs => qs.attach.foldl (fun T ⟨q, _⟩ => refOf tot cs ss Γ y T q) B
  | Γ, y, B, .PropAnd qs => qs.attach.foldl (fun T ⟨q, _⟩ => refOf tot cs ss Γ y T q) B
  | _, y, B, q => .RefinementType y B q
termination_by _ _ _ q => sizeOf q

/-- What a step keeps of a type, all of them keep. -/
theorem foldl_keeps {α β : Type} {f : β → α → β} {I : β → Prop} : ∀ {l : List α} {b : β}, I b →
    (∀ b a, a ∈ l → I b → I (f b a)) → I (l.foldl f b)
  | [], _, h, _ => h
  | a :: _, b, h, hs => by
    rw [List.foldl_cons]
    exact foldl_keeps (hs b a List.mem_cons_self h)
      fun b' a' ha => hs b' a' (List.mem_cons_of_mem _ ha)

section Sound
open Inox.FMono Inox.Truth
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program}

include hO in
/-- The type that a constraint gives is a refinement of the type, at any depth: they are erased to
the same type. -/
theorem erase_resolve_refOf (tot : Bool) (cs : List Constructor) (ss : List ADTSort) (tys : List TypeBinding) :
    ∀ (Γ : KCtx) (y : Id) (B : Ty) (q : Expr),
      erase (O.resolve tys (refOf tot cs ss Γ y B q)) = erase (O.resolve tys B) := by
  intro Γ y B q
  fun_induction refOf tot cs ss Γ y B q with
  | case1 Γ y B s B' s' y' q U h ih | case3 Γ y B s B' s' y' q U h ih =>
    rw [hO.resolve, hO.resolve tys (.SetType B)]
    simp only [erase]
    exact congrArg _ ih
  | case5 Γ y B z y' q U h ih => exact ih
  | case7 Γ y B qs ih | case8 Γ y B qs ih =>
    exact foldl_keeps (I := fun T => erase (O.resolve tys T) = erase (O.resolve tys B)) rfl
      fun T ⟨q, hq⟩ _ hT => (ih T q hq).trans hT
  | case2 | case4 | case6 | case9 =>
    rw [hO.resolve]
    simp only [erase]

include hO hTW in
/-- Where a quantifier holds, its body holds of each value of the type of its variable for which it
doesn't get stuck, as it may under partial functions. -/
theorem forall_one {d : Depth} {n : Int} {tys : List TypeBinding} {vars : List Binding} {s : Id}
    {B : Ty} {b : Expr} {w : Value}
    (hpf : partialFns P = true → ∀ d' m, fevalA (asmD noGraph O P d') noGraph O P m
      (.Env tys (.Binding s w :: vars)) b ≠ .Stuck)
    (h : ftruthA (asmD noGraph O P d) noGraph O P n (.Env tys vars) (.Forall [.Param s B] b) =
      .Ok true) (hw : O.has_type P (.Env tys vars) w B = true) :
    ∃ d' m, ftruthA (asmD noGraph O P d') noGraph O P m (.Env tys (.Binding s w :: vars)) b =
      .Ok true := by
  rw [ftruthA] at h
  split at h
  · next r hr =>
    cases h
    cases d with
    | zero => rw [asmD] at hr; cases hr
    | node g =>
      obtain ⟨hf, _⟩ | ⟨_, hall⟩ := asmD_node_inv hr
      · cases hf
      · have hp : O.params_have_types P
            (capture (.Env tys vars) (.Forall [.Param s B] (.BooleanLiteral true))) [w]
            [.Param s B] = true :=
          (Inox.Local.pht_capture_iff hO hTW).mpr
            ((params_have_types_iff hO hTW).mpr ⟨hw, trivial⟩)
        obtain ⟨m, hm⟩ := hall [w] (fun _ => hp) (fun hpt _ ⟨m, hst⟩ => by
          rw [Inox.FLocal.finstance_capture (Inox.FLocal.asmD_local _)] at hst
          simp only [finstanceA, param_ids, bind_all, append_env] at hst
          exact hpf hpt _ m hst)
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        simp only [ftinstanceA, param_ids, bind_all, append_env] at hm
        exact ⟨_, m, hm⟩
  · cases h

include hO in
/-- A member of the set that `y` stands for is one of it, where this has a truth value. -/
theorem member_true {A : Asm} {n : Int} {tys : List TypeBinding} {vars : List Binding} {s y : Id}
    {b : Ty} {xs : List Value} {w : Value} (hne : s ≠ y)
    (hy : lookup_var vars y = .Ok (.SetV b xs)) (hm : w ∈ xs) (hw : SelfEq O P w) {r : Value}
    (h : fevalA A noGraph O P n (.Env tys (.Binding s w :: vars))
      (.ElementOfSet (.Variable s) (.Variable y)) = .Ok r) : r = .BoolV true := by
  have hs : fevalA A noGraph O P n (.Env tys (.Binding s w :: vars)) (.Variable s) = .Ok w := by
    rw [fevalA]; simp [env_vars, lookup_var]
  have hx : feval_setA A noGraph O P n (.Env tys (.Binding s w :: vars)) (.Variable y) =
      .Ok (.SetV b xs) := by
    rw [feval_setA, fevalA]
    have hv : lookup_var (.Binding s w :: vars) y = lookup_var vars y := by
      simp only [lookup_var, Ne.symm hne, ↓reduceDIte]
    simp [env_vars, hv, hy]
  rw [fevalA, hs, hx] at h
  dsimp only [set_elems] at h
  split at h
  · next t ht =>
    cases h
    rw [set_contains_self hO hw hm n t ht]
  · cases h
  · cases h

include hO hTW in
/-- What holds in the evaluation holds in the semantics. -/
theorem holds_of_ftruth {d : Depth} {n : Int} {env : Env} {q : Expr}
    (h : ftruthA (asmD noGraph O P d) noGraph O P n env q = .Ok true) :
    O.holds P env q = true := by
  have h1 := asmD_pd_as (P := P) hO hTW d
  exact hTW.detC _ _ (truth_det hO hTW h1.1 h1.2 n q env true h).1.1

/-- The typing of a value in an environment with one more variable, that the type doesn't
mention. -/
theorem has_type_bind {tys : List TypeBinding} {vars : List Binding} {y : Id} {v w : Value} {T : Ty}
    (hTW : O.TypingWF PW) (hy : occurs_free_type y T = false) :
    O.has_type P (.Env tys (.Binding y v :: vars)) w T = O.has_type P (.Env tys vars) w T := by
  have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := P) (v := w) (T := T) (tys := tys)
    (v1 := .Binding y v :: vars) (v2 := vars) fun z hz => ?_)
  · simpa only [Oracle.answer] using this
  · have : z ≠ y := fun h => by rw [h, hy] at hz; cases hz
    simp [lookup_var, this]

/-- The value of a conjunction is a Boolean. -/
theorem feval_and_bool {A : Asm} {n : Int} {env : Env} : ∀ {qs : List Expr} {r : Value},
    feval_andA A noGraph O P n env qs = .Ok r → ∃ b, r = .BoolV b
  | [], r, h => by rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
  | e :: qs, r, h => by
    rw [feval_andA] at h
    split at h
    · split at h
      · exact feval_and_bool h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

/-- Each conjunct holds where the conjunction does. -/
theorem and_true {A : Asm} {n : Int} {env : Env} : ∀ {qs : List Expr},
    feval_andA A noGraph O P n env qs = .Ok (.BoolV true) → ∀ q ∈ qs,
      ftruthA A noGraph O P n env q = .Ok true
  | [], _, _, hq => by cases hq
  | e :: qs, h, q, hq => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp hq with rfl | hq
        · refine ftruth_of_bool ?_
          rw [feval_boolA] at hb
          split at hb
          · split at hb
            · next hr => cases hb; exact hr
            · cases hb
          · cases hb
          · cases hb
        · exact and_true h q hq
      · cases h
    · cases h
    · cases h

/-- `and_true` of propositions. -/
theorem all_true {A : Asm} {n : Int} {env : Env} : ∀ {qs : List Expr},
    ftruth_allA A noGraph O P n env qs = .Ok true → ∀ q ∈ qs,
      ftruthA A noGraph O P n env q = .Ok true
  | [], _, _, hq => by cases hq
  | e :: qs, h, q, hq => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hb
        · exact all_true h q hq
      · cases h
    · cases h
    · cases h

/-- The value of an expression has the truth of the expression. -/
theorem ftruth_of_leaf {A : Asm} (hA : Inox.FLocal.ALocal A) {n : Int} {env : Env} {q : Expr}
    (h : leafT (fevalA A noGraph O P n env q) (fun t penv =>
      if n ≤ 0 then .OutOfFuel else if propForm t then ftruthA A noGraph O P (n - 1) penv t
      else .Stuck) = .Ok true) : ∃ m, ftruthA A noGraph O P m env q = .Ok true := by
  by_cases hp : propForm q = false
  · exact ⟨n, by rw [ftruthA_leaf _ _ _ _ _ _ hp]; exact h⟩
  · have hv : fevalA A noGraph O P n env q = .Ok (.PropV q (capture env q)) := by
      cases q <;> (simp [propForm] at hp) <;> rw [fevalA]
    rw [hv] at h
    simp only [leafT] at h
    split at h
    · cases h
    · split at h
      · exact ⟨n - 1, by rw [← Inox.FLocal.ftruth_capture hA]; exact h⟩
      · cases h

include hO hTW in
/-- The members of a set are of the type that the constraint on them gives. -/
theorem members_ref {tys : List TypeBinding} {vars : List Binding} {y : Id} {B U : Ty}
    {v : Value} (htys : foEnv (pSs P) (foSorts (pCs P) (pSs P)) tys = true)
    (hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) B = true) (hyB : occurs_free_type y B = false)
    (hyU : occurs_free_type y U = false)
    (hUB : erase (O.resolve tys U) = erase (O.resolve tys B))
    (hv : O.has_type P (.Env tys vars) v (.SetType B) = true)
    (h : ∀ w b xs, v = .SetV b xs → w ∈ xs → SelfEq O P w →
      O.has_type P (.Env tys (.Binding y v :: vars)) w B = true →
      O.has_type P (.Env tys (.Binding y v :: vars)) w U = true) :
    O.has_type P (.Env tys vars) v (.SetType U) = true := by
  obtain ⟨b, xs, rfl, hb, hxs, hd⟩ := (has_type_set hO hTW).mp hv
  refine (has_type_set hO hTW).mpr ⟨b, xs, rfl, hb.trans hUB.symm, fun w hw => ?_, hd⟩
  rw [← has_type_bind hTW hyU]
  exact h w b xs rfl hw (value_eq_self hO hTW (hxs w hw) hfo htys)
    (by rw [has_type_bind hTW hyB]; exact hxs w hw)

/-- What the kinds say of the variables of a constraint: no function values. -/
abbrev KHas (Γ : KCtx) (vars : List Binding) : Prop :=
  ∀ x y k, Γ x = some (y, k) → ∃ v, lookup_var vars x = .Ok v ∧
    Has (fun _ _ => none) { code := fun _ _ => True } k v

theorem kHas_bind {Γ : KCtx} {vars : List Binding} {x : Id} {v : Value} {o : Option (Expr × LK)}
    (h : KHas Γ vars) (ho : ∀ y k, o = some (y, k) → Has (fun _ _ => none) { code := fun _ _ => True } k v) :
    KHas (bindCtx Γ x o) (.Binding x v :: vars) := by
  intro z y k hz
  simp only [bindCtx] at hz
  split at hz
  · next hx => exact ⟨v, by simp [lookup_var, hx], ho y k hz⟩
  · next hx =>
    obtain ⟨w, hw, hk⟩ := h z y k hz
    exact ⟨w, by simpa [lookup_var, hx] using hw, hk⟩

include hO hTW in
/-- The values of a type are of the kind `tyLK`. -/
theorem has_tyLK {env : Env} {v : Value} : ∀ {B : Ty}, O.has_type P env v B = true →
    Has (fun _ _ => none) { code := fun _ _ => True } (tyLK B) v := by
  intro B h
  fun_induction tyLK B with
  | case1 =>
    rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases v <;> simp at h
    exact .int _
  | case2 =>
    rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases v <;> simp at h
    exact .bool _
  | case3 x B p ih => exact ih ((has_type_ref hO hTW).mp h).1
  | case4 => exact .any _

include hO in
/-- An instance of a constraint on the elements of a set doesn't get stuck (`elemTotal`). -/
theorem elem_not_stuck (hTW : O.TypingWF P) {Γ : KCtx} {vars : List Binding} {s y : Id} {B : Ty}
    {q : Expr}
    (h : elemTotal (pCs P) (pSs P) Γ s B q = true) (hΓ : KHas Γ vars) (hne : s ≠ y)
    {b : Ty} {xs : List Value} {w : Value} (hy : lookup_var vars y = .Ok (.SetV b xs))
    (hx : ∀ x ∈ xs, O.has_type P (.Env [] vars) x B = true)
    (hw : O.has_type P (.Env [] vars) w B = true) (A : Asm) (n : Int) :
    fevalA A noGraph O P n (.Env [] (.Binding s w :: vars))
      (.Implies (.ElementOfSet (.Variable s) (.Variable y)) q) ≠ .Stuck := by
  obtain ⟨fns, cs, ss, is, fe, ft⟩ := P
  simp only [elemTotal, Bool.and_eq_true] at h
  have hB : cmpTy false (cmpSorts false cs ss) cmpDepth [] B = true := by
    simpa only [pCs, pSs] using h.1
  have hc : ∀ x ∈ xs, ∃ r, O.value_eq (.Program fns cs ss is fe ft) n x w = .Ok r := by
    intro x hm
    have hq : EqC O (.Program fns cs ss is fe ft) x w :=
      cmpTy_ok hO hTW [] B hB vars x w (hx x hm) hw (foV_noClo (foTy_ok hO hTW hB (hx x hm)))
        (foV_noClo (foTy_ok hO hTW hB hw))
    exact ⟨_, hq n⟩
  have hm := Inox.Lowered.contains_ok hO hc
  have hΓ' := kHas_bind (x := s) (v := w) (o := some (.Variable s, tyLK B)) hΓ
    fun _ _ e => by cases e; exact has_tyLK hO hTW hw
  obtain ⟨r, hr, hk⟩ := total_ok hO (A := A) (G := noGraph) (O := O)
    (P := .Program fns cs ss is fe ft) (env := .Env [] (.Binding s w :: vars))
    hΓ' (totalB_sound h.2) n
  cases hk
  have hs : fevalA A noGraph O (.Program fns cs ss is fe ft) n (.Env [] (.Binding s w :: vars))
      (.Variable s) = .Ok w := by
    rw [fevalA]; simp [env_vars, lookup_var]
  have hx : feval_setA A noGraph O (.Program fns cs ss is fe ft) n
      (.Env [] (.Binding s w :: vars)) (.Variable y) = .Ok (.SetV b xs) := by
    rw [feval_setA, fevalA]
    have hv : lookup_var (.Binding s w :: vars) y = lookup_var vars y := by
      simp only [lookup_var, Ne.symm hne, ↓reduceDIte]
    simp [env_vars, hv, hy]
  rw [fevalA, feval_boolA, fevalA, hs, hx]
  simp only [set_elems, hm, feval_boolA, hr]
  split <;> simp

include hO in
/-- A value of the type `B` where the constraint `q` holds is of the type that it gives. -/
theorem refOf_sound (hTW : O.TypingWF P) {tot : Bool} (htot : tot = true → partialFns P = false) :
    ∀ (Γ : KCtx) (y : Id) (B : Ty) (q : Expr) {d : Depth} {n : Int} {vars : List Binding}
      {v : Value}, KHas Γ (.Binding y v :: vars) →
      O.has_type P (.Env [] vars) v B = true →
      ftruthA (asmD noGraph O P d) noGraph O P n (.Env [] (.Binding y v :: vars)) q = .Ok true →
      O.has_type P (.Env [] vars) v (refOf tot (pCs P) (pSs P) Γ y B q) = true := by
  intro Γ y B q
  fun_induction refOf tot (pCs P) (pSs P) Γ y B q with
  | case1 Γ y B s B' s' y' q U hc ih =>
    intro d n vars v hΓ hv h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨htt, rfl⟩, rfl⟩, hne⟩, hB⟩, hfo⟩, hyB⟩, hyU⟩ := hc
    rw [Bool.or_eq_true] at htt
    cases tyBeq_eq _ _ hB
    refine members_ref hO hTW (tys := []) (by simp [foEnv]) hfo hyB hyU
      (erase_resolve_refOf hO _ _ _ _ _ _ _ _) hv
      fun w b xs hvs hw hself hwB => ?_
    obtain ⟨d', m, hm⟩ := forall_one hO hTW (fun hp => by
      rcases htt with htt | htt
      · rw [htot htt] at hp; cases hp
      · intro d' m
        obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp hv
        refine elem_not_stuck hO hTW htt hΓ hne (b := b) (xs := xs)
          (by rw [lookup_var]; simp) (fun x hx => ?_) hwB _ m
        rw [has_type_bind hTW hyB]; exact hxs x hx) h hwB
    refine ih (kHas_bind hΓ fun _ _ e => by cases e; exact has_tyLK hO hTW hwB) hwB (d := d')
      (n := m) ?_
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at hm
    have hl : ∀ r, feval_boolA (asmD noGraph O P d') noGraph O P m
        (.Env [] (.Binding s' w :: .Binding y' v :: vars))
        (.ElementOfSet (.Variable s') (.Variable y')) = .Ok r → r = true := by
      intro r hr
      rw [feval_boolA] at hr
      split at hr
      · next r' hr' =>
        rw [member_true hO hne (b := b) (xs := xs) (by rw [lookup_var, hvs]; simp) hw hself hr'] at hr
        cases hr; rfl
      · cases hr
      · cases hr
    split at hm
    · next a ha =>
      cases hl a ha
      simp only [↓reduceDIte] at hm
      split at hm
      · next e he =>
        have : e = true := by simpa [leafT] using hm
        subst this
        refine ftruth_of_bool ?_
        rw [feval_boolA] at he
        split at he
        · next r hr =>
          split at he
          · cases he; exact hr
          · cases he
        · cases he
        · cases he
      · cases hm
      · cases hm
    · cases hm
    · cases hm
  | case3 Γ y B s B' s' y' q U hc ih =>
    intro d n vars v hΓ hv h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hB⟩, hfo⟩, hyB⟩, hyU⟩ := hc
    cases tyBeq_eq _ _ hB
    refine members_ref hO hTW (tys := []) (by simp [foEnv]) hfo hyB hyU
      (erase_resolve_refOf hO _ _ _ _ _ _ _ _) hv
      fun w b xs hvs hw hself hwB => ?_
    obtain ⟨d', m, hm⟩ := forall_one hO hTW (fun _ _ _ => by rw [fevalA]; simp) h hwB
    refine ih (kHas_bind hΓ fun _ _ e => by cases e; exact has_tyLK hO hTW hwB) hwB (d := d')
      (n := m) ?_
    rw [ftruthA] at hm
    split at hm
    · next a ha =>
      have : a = true := by
        rw [ftruthA_leaf _ _ _ _ _ _ rfl] at ha
        cases he : fevalA (asmD noGraph O P d') noGraph O P m
            (.Env [] (.Binding s' w :: .Binding y' v :: vars))
            (.ElementOfSet (.Variable s') (.Variable y')) with
        | Ok r =>
          rw [he, member_true hO hne (b := b) (xs := xs) (by rw [lookup_var, hvs]; simp) hw hself he] at ha
          simpa [leafT] using ha.symm
        | Stuck => rw [he] at ha; cases ha
        | OutOfFuel => rw [he] at ha; cases ha
      subst this
      simpa using hm
    · cases hm
    · cases hm
  | case5 Γ y B z y' q U hc ih =>
    intro d n vars v hΓ hv h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨rfl, hyB⟩, hyU⟩ := hc
    have hx : fevalA (asmD noGraph O P d) noGraph O P n (.Env [] (.Binding y' v :: vars))
        (.Variable y') = .Ok v := by
      rw [fevalA]; simp [env_vars, lookup_var]
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, hx] at h
    obtain ⟨m, hm⟩ := ftruth_of_leaf (Inox.FLocal.asmD_local _) h
    rw [← has_type_bind hTW hyU (y := y') (v := v)]
    exact ih (kHas_bind hΓ fun _ _ e => by
      obtain ⟨u, hu, hk⟩ := hΓ _ _ _ e
      rw [lookup_var] at hu; simp at hu; exact hu ▸ hk) (by rw [has_type_bind hTW hyB]; exact hv) hm
  | case7 Γ y B qs ih =>
    intro d n vars v hΓ hv h
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at h
    have h' : feval_andA (asmD noGraph O P d) noGraph O P n (.Env [] (.Binding y v :: vars)) qs =
        .Ok (.BoolV true) := by
      cases hr : feval_andA (asmD noGraph O P d) noGraph O P n
          (.Env [] (.Binding y v :: vars)) qs with
      | Ok r =>
        obtain ⟨b, rfl⟩ := feval_and_bool hr
        rw [hr] at h
        simpa [leafT] using h
      | Stuck => rw [hr] at h; cases h
      | OutOfFuel => rw [hr] at h; cases h
    exact foldl_keeps (I := fun T => O.has_type P (.Env [] vars) v T = true) hv
      fun T ⟨q, hq⟩ _ hT => ih T q hq hΓ hT (and_true h' q hq)
  | case8 Γ y B qs ih =>
    intro d n vars v hΓ hv h
    rw [ftruthA] at h
    exact foldl_keeps (I := fun T => O.has_type P (.Env [] vars) v T = true) hv
      fun T ⟨q, hq⟩ _ hT => ih T q hq hΓ hT (all_true h q hq)
  | case2 | case4 | case6 | case9 =>
    intro d n vars v hΓ hv h
    exact (has_type_ref hO hTW).mpr ⟨hv, holds_of_ftruth hO hTW h⟩

end Sound

end Inox.TypedTerms
