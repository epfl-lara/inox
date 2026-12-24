/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.SetParts
public import Inox.TypedTerms.Steps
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
# What a typing symbol says of a value of the query

A typing symbol that holds of a term says that the value of the term is the lowering of a value of the
type of the symbol, but not that this lowering is of the type of the term in the query: it is another
value with the same SMT value. What is under a refinement or in a dependent type is asked for with such a
lowering, since the terms that mention it read its value. `symTy` accepts the types, the kinds and the
types of the query where there is one (`symTy_ok`): those of primitive values, those that `up` accepts,
which are those of the datatypes of the query for the link, and the refinements, the tuples and the sets
of such types.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-! ## The components of tuples -/

/-- The number of arguments of an application. -/
def nApp : SmtValue → Nat
  | .Apply f _ => nApp f + 1
  | _ => 0

theorem nApp_applyVs : ∀ (as : List SmtValue) (f : SmtValue),
    nApp (applyVs f as) = nApp f + as.length
  | [], _ => rfl
  | a :: as, f => by
    show nApp (applyVs (.Apply f a) as) = _
    rw [nApp_applyVs as (.Apply f a)]
    simp only [nApp, List.length_cons]
    omega

theorem applyVs_cons_inj {s s' : native_String} {dd dd' : SmtDatatypeDecl} {i i' : Nat}
    {as bs : List SmtValue}
    (h : applyVs (.DtCons s dd i) as = applyVs (.DtCons s' dd' i') bs) :
    (s, dd, i) = (s', dd', i') ∧ as = bs := by
  have hl := congrArg nApp h
  simp only [nApp_applyVs, nApp, Nat.zero_add] at hl
  obtain ⟨h1, h2⟩ := applyVs_inj _ _ _ _ hl h
  cases h1
  exact ⟨rfl, h2⟩

/-- The kinds of the `n` components of a tuple of the kind `k`, where its values are lowered to
tuples. -/
def tupKinds (k : LK) (n : Nat) : Option (List LK) :=
  match k with
  | .tuple ks => some ks
  | .any => some (List.replicate n .any)
  | _ => none

section
variable [FunTyping] [FunCodes]

/-- Values that are lowered at the kind of any value are so as components of one. -/
theorem vks_rep_any {K : CMap} {C : Codes} {CT : DCodes} : ∀ {n : Nat} {vs ws : List Value},
    VKs K C (List.replicate n .any) vs ws CT → AnyRs K C (fun k v v' => VK K C k v v' CT) vs ws
  | 0, [], [], _ => .nil
  | _ + 1, _ :: _, _ :: _, h => .cons (vk_any.mp h.1) (vks_rep_any h.2)
  | 0, [], _ :: _, h | 0, _ :: _, _, h | _ + 1, [], _, h | _ + 1, _ :: _, [], h => h.elim

/-- A tuple of components that are lowered at the kinds of `tupKinds` is so at the kind. -/
theorem vk_of_tupKinds {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {n : Nat} {ks : List LK}
    (hk : tupKinds k n = some ks) {vs ws : List Value} (h : VKs K C ks vs ws CT) :
    VK K C k (.TupleV vs) (.TupleV ws) CT := by
  unfold tupKinds at hk
  split at hk <;> cases hk
  · simpa only [VK] using h
  · exact vk_any.mpr (.tuple (vks_rep_any h))

/-- The lowering of a tuple at a kind of `tupKinds` is one of lowerings of its components. -/
theorem vk_tupKinds {K : CMap} {C : Codes} {k : LK} {vs : List Value} {ks : List LK} {v' : Value}
    (hk : tupKinds k vs.length = some ks) (h : VK K C k (.TupleV vs) v') :
    ∃ vs', v' = .TupleV vs' ∧ VKs K C ks vs vs' := by
  obtain ⟨vs', h1, h2⟩ := vk_tuple h
  unfold tupKinds at hk
  split at hk <;> cases hk <;> exact ⟨vs', h1, h2⟩

theorem trV_tuple_congr {D : List Data} {ws ws' : List Value}
    (h : ws'.map (trV D) = ws.map (trV D)) : trV D (.TupleV ws') = trV D (.TupleV ws) := by
  simp only [trV, trVl_eq, trVs_eq, h]

/-- The components of tuples of the same SMT value have the same SMT values, where one of the tuples is
of a type of the query. -/
theorem trV_tuple_comps {D : List Data} (hD : DataOk D) {vs ws : List Value} {As : List Ty}
    (hw : HasV D (.TupleV ws) (.TupleType As)) (h : trV D (.TupleV vs) = trV D (.TupleV ws)) :
    vs.map (trV D) = ws.map (trV D) := by
  obtain ⟨_, he, hvs⟩ := hasV_tuple hw
  cases he
  obtain ⟨-, d, hf, -⟩ := fragTy_tuple (hasV_fragTy hw)
  have hw' := trV_tuple hD hf hvs
  rw [hw'] at h
  rw [trV] at h
  split at h
  · rw [trVs_eq] at h
    exact (applyVs_cons_inj h).2
  · have := congrArg nApp h
    have h0 : ∀ (as : List SmtValue) (f : SmtValue), f ≠ .NotValue → SmtValue.NotValue ≠ applyVs f as := by
      intro as
      induction as with
      | nil => exact fun f hf h => hf h.symm
      | cons a as ih => exact fun f _ => ih (.Apply f a) (by simp)
    exact absurd h (h0 _ _ (by simp))

end

/-! ## The types -/

/-- The kind `k'` of a set, of elements of the kind that is given to `f`, and the kind `k` of a set. -/
def setTys (f : LK → LK → Bool) (k' k : LK) : Bool :=
  match k', setKind k with
  | .mset _ e', some e => f e' e
  | _, _ => false

mutual
/-- The values of the type `T` of a typing symbol of the kind `k'` whose lowerings have the SMT value of
a value of the type `A` of the query have that of a lowering, at the kind `k`, of a value of `T`, which is
of the type `A`; where `keep` asks for it, of the same value of `T`, as the predicate of a refinement
does. A set is lowered to that of the elements of `A` alone. -/
def symTy (cmp : List TypeBinding → Ty → Bool) (up : Ty → LK → LK → Ty → Bool) (keep : Bool) :
    Ty → LK → LK → Ty → Bool
  | .RefinementType y U p, k', k, A => up (.RefinementType y U p) k' k A || symTy cmp up true U k' k A
  | .TupleType Ts, k', k, A => up (.TupleType Ts) k' k A || match A with
    | .TupleType As => match tupKinds k' Ts.length, tupKinds k As.length with
      | some ks', some ks => symTys cmp up keep Ts ks' ks As
      | _, _ => false
    | _ => false
  | .SetType U, k', k, A => up (.SetType U) k' k A || match A with
    | .SetType B => !keep && cmp [] U && setTys (fun e' e => symTy cmp up false U e' e B) k' k
    | _ => false
  | T, k', k, A => up T k' k A || kindLe k' .any && primElem T A k
/-- `symTy` position by position. -/
def symTys (cmp : List TypeBinding → Ty → Bool) (up : Ty → LK → LK → Ty → Bool) (keep : Bool) :
    List Ty → List LK → List LK → List Ty → Bool
  | [], [], [], [] => true
  | T :: Ts, k' :: ks', k :: ks, A :: As =>
    symTy cmp up keep T k' k A && symTys cmp up keep Ts ks' ks As
  | _, _, _, _ => false
end

variable [FunTyping] [FunCodes]

/-- What `symTy` says of the values of the type `T`. -/
def SymAt (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes) (keep : Bool)
    (E : Env) (T : Ty) (k' k : LK) (A : Ty) : Prop :=
  ∀ v v' w, O.has_type P E v T = true → VK K C k' v v' → HasV D w A → trV D v' = trV D w →
    ∃ v1 u, (keep = true → v1 = v) ∧ O.has_type P E v1 T = true ∧ trV D u = trV D w ∧
      HasV D u A ∧ VK K C k v1 u CT ∧ VK K C k v1 u

/-- The values of the types and the kinds that `up` accepts are lowered to values of the type of the
query of the SMT values of their lowerings, where these are SMT values of that type. -/
def UpOk (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (up : Ty → LK → LK → Ty → Bool) : Prop :=
  ∀ T k' k A, up T k' k A = true → ∀ bs v v', O.has_type P (.Env [] bs) v T = true →
    VK K C k' v v' → ∀ w, HasV D w A → trV D v' = trV D w →
      ∃ u, trV D u = trV D v' ∧ HasV D u A ∧ VK K C k v u CT ∧ VK K C k v u

section
variable {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {up : Ty → LK → LK → Ty → Bool} {cmp : List TypeBinding → Ty → Bool}
  (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
include hO hTW

theorem symAt_up (hup : UpOk D O P K C CT up) {T A : Ty} {k' k : LK} (h : up T k' k A = true)
    {keep : Bool} {bs : List Binding} : SymAt D O P K C CT keep (.Env [] bs) T k' k A :=
  fun v v' w ht hr hwA hw => by
    obtain ⟨u, h1, h2⟩ := hup _ _ _ _ h bs v v' ht hr w hwA hw
    exact ⟨v, u, fun _ => rfl, ht, h1.trans hw, h2⟩

theorem symAt_prim {T A : Ty} {k' k : LK} (hk : kindLe k' .any = true) (hp : primElem T A k = true)
    {keep : Bool} {E : Env} : SymAt D O P K C CT keep E T k' k A := by
  intro v v' w ht hr _ hw
  unfold primElem at hp
  split at hp
  · next p hp' =>
    simp only [Bool.and_eq_true] at hp
    have hA := hasV_has (D := D) hO hTW hp' (tyBeq_eq _ _ hp.1) ht
    have hv := ofV_collPrim hp' hA
    obtain rfl := vk_prim_eq hr (isPrim_ofV hv) hk
    exact ⟨v', v', fun _ => rfl, ht, hw, hA, vk_sub hp.2 (vk_pk.mpr ⟨hv, rfl⟩),
      vk_sub hp.2 (vk_pk.mpr ⟨hv, rfl⟩)⟩
  · cases hp

include hD

/-- The set that a typing symbol holds of is one of elements that are lowered to values of the type of
the query. -/
theorem setElems_of_sym {E : Env} {U A : Ty} {e' e : LK} {o : Option Ty}
    (hs : SymAt D O P K C CT false E U e' e A) {v v' w : Value}
    (ht : O.has_type P E v (.SetType U) = true) (hr : VK K C (.mset o e') v v')
    (hw : HasV D w (.SetType A)) (hvw : trV D v' = trV D w)
    {full : Bool} : SetHolds D O P K C CT full E e (trV D w) U A := by
  obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp ht
  obtain ⟨b', xs', rfl, -, hm⟩ := vk_set hr
  obtain ⟨B, ys, rfl, hB, hF, hys⟩ := hasV_set hw
  refine ⟨_, by rw [trV, trVl_eq, hB], fun s hs' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs'
  refine ⟨⟨y, hys y hy, rfl⟩, ?_⟩
  rw [trV, trVl_eq, trV, trVl_eq, hB, SmtValue.Set.injEq] at hvw
  have hl := setOf_lookup default (trT D A) (ys.map (trV D)) (trV D y) (fun w hw => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD default _ _ (hys y hy)).2)
  rw [← hvw, decide_eq_true hs'] at hl
  obtain ⟨x', hx', hxy⟩ := List.mem_map.mp (mem_of_setOf hl)
  obtain ⟨x, hx, hxx⟩ := hm x' hx'
  obtain ⟨v1, u, -, h1, h2, h3, h4, h5⟩ := hs x x' y (hxs x hx) hxx (hys y hy) hxy
  exact ⟨v1, u, h2, fun _ => ⟨h3, h4⟩, h1, h5⟩

variable (hrp : C.Plain) (hup : UpOk D O P K C CT up) (hcmp : CmpOk O P cmp)
include hrp hup hcmp

mutual
/-- The types that `symTy` accepts are as it says. -/
theorem symTy_ok {keep : Bool} {bs : List Binding} : ∀ {T : Ty} {k' k : LK} {A : Ty},
    symTy cmp up keep T k' k A = true → SymAt D O P K C CT keep (.Env [] bs) T k' k A
  | .RefinementType y U p, k', k, A, h => by
    simp only [symTy, Bool.or_eq_true] at h
    rcases h with h | h
    · exact symAt_up hO hTW hup h
    · intro v v' w ht hr hw he
      obtain ⟨v1, u, hv, -, h1⟩ :=
        symTy_ok (bs := bs) h v v' w ((has_type_ref hO hTW).mp ht).1 hr hw he
      obtain rfl := hv rfl
      exact ⟨v1, u, fun _ => rfl, ht, h1⟩
  | .TupleType Ts, k', k, A, h => by
    simp only [symTy, Bool.or_eq_true] at h
    rcases h with h | h
    · exact symAt_up hO hTW hup h
    · split at h
      · next As =>
        split at h
        · next ks' ks hk' hk =>
          intro v v' w ht hr hw he
          obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp ht
          obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
          obtain ⟨vs', rfl, hrs⟩ := vk_tupKinds (hvs.length_eq ▸ hk') hr
          obtain ⟨v1, us, h1, h2, h3, h4, h5, h6⟩ :=
            symTys_ok h hvs hrs hws (trV_tuple_comps hD hw he)
          exact ⟨.TupleV v1, .TupleV us, fun hk => by rw [h1 hk], (has_type_tuple hO hTW).mpr
            ⟨v1, rfl, h2⟩, trV_tuple_congr h3, hasV_tuple_of (hasV_fragTy hw) h4,
            vk_of_tupKinds hk h5, vk_of_tupKinds hk h6⟩
        · cases h
      · cases h
  | .SetType U, k', k, A, h => by
    simp only [symTy, Bool.or_eq_true] at h
    rcases h with h | h
    · exact symAt_up hO hTW hup h
    · split at h
      · next B =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨rfl, hc⟩, h⟩ := h
        unfold setTys at h
        split at h
        · next o e' e hk =>
          intro v v' w ht hr hw he
          have hF := hasV_fragTy hw
          simp only [FragTy] at hF
          obtain ⟨v1, u, h1, h2, h3, h4⟩ := setElems_typed hO hTW hrp hk (hcmp _ _ hc bs) hF.1 hF.2
            (setElems_of_sym hO hTW hD (full := true) (symTy_ok h) ht hr hw he)
          exact ⟨v1, u, fun h => (by cases h), h3, h1.symm, (h2 rfl).1, (h2 rfl).2, h4⟩
        · cases h
      · cases h
  | .IntegerType, _, _, _, h | .BooleanType, _, _, _, h | .RealType, _, _, _, h
  | .StringType, _, _, _, h | .BVType _ _, _, _, _, h | .UnitType, _, _, _, h
  | .CharType, _, _, _, h | .FPType _ _, _, _, _, h | .RoundingModeType, _, _, _, h
  | .TypeParameter _, _, _, _, h | .BagType _, _, _, _, h | .MapType _ _, _, _, _, h
  | .FunctionType _ _, _, _, _, h | .ADTType _ _, _, _, _, h | .PropType, _, _, _, h
  | .PiType _ _, _, _, _, h | .SigmaType _ _, _, _, _, h => by
    simp only [symTy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact symAt_up hO hTW hup h
    · exact symAt_prim hO hTW h1 h2
/-- `symTy_ok` position by position. -/
theorem symTys_ok {keep : Bool} {bs : List Binding} : ∀ {Ts : List Ty}
    {ks' ks : List LK} {As : List Ty}, symTys cmp up keep Ts ks' ks As = true →
    ∀ {vs vs' ws : List Value},
      List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs Ts →
      VKs K C ks' vs vs' → List.Forall₂ (HasV D) ws As → vs'.map (trV D) = ws.map (trV D) →
      ∃ v1 us, (keep = true → v1 = vs) ∧
        List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) v1 Ts ∧
        us.map (trV D) = ws.map (trV D) ∧ List.Forall₂ (HasV D) us As ∧ VKs K C ks v1 us CT ∧
        VKs K C ks v1 us
  | [], [], [], [], _, _, _, _, .nil, hr, .nil, he => ⟨[], [], fun _ => rfl, .nil, rfl, .nil, trivial, trivial⟩
  | T :: Ts, k' :: ks', k :: ks, A :: As, h, _, vs', _, .cons hv hvs, hr, .cons hw hws, he => by
    simp only [symTys, Bool.and_eq_true] at h
    cases vs' with
    | nil => exact hr.elim
    | cons v' vs' =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨v1, u, a1, a2, a3, a4, a5, a6⟩ := symTy_ok h.1 _ _ _ hv hr.1 hw he.1
      obtain ⟨vs1, us, b1, b2, b3, b4, b5, b6⟩ := symTys_ok h.2 hvs hr.2 hws he.2
      exact ⟨v1 :: vs1, u :: us, fun hk => by rw [a1 hk, b1 hk], .cons a2 b2, by simp [a3, b3],
        .cons a4 b4, ⟨a5, b5⟩, ⟨a6, b6⟩⟩
  | [], _ :: _, _, _, h, _, _, _, _, _, _, _ | [], [], _ :: _, _, h, _, _, _, _, _, _, _
  | [], [], [], _ :: _, h, _, _, _, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _, _, _, _
  | _ :: _, _ :: _, [], _, h, _, _, _, _, _, _, _
  | _ :: _, _ :: _, _ :: _, [], h, _, _, _, _, _, _, _ => by simp [symTys] at h
end

end
end Inox.TypedTerms
