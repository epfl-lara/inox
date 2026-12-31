/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
public import Inox.TypedTerms.PredKinds
public import Inox.Lowered.Typed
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
# The kinds of datatypes

A value of a datatype is of the kind of its sort where its fields are of the kinds that the lowering
gives to the fields of its constructor. For a type, `reachData` lists the types of datatypes that
the fields of its values reach, without type parameters, and `dataOk` checks the fields of each of
them, whose own datatypes are again of the list: recursive datatypes, parametric ones and those
with function fields too. `dataH` accepts the kind of a sort for a type by these checks, as `hasK`
reads it, and `dataH_sound` proves it by induction on the sizes of values.

`relOk` checks that the lowerings of the values of a list of sorts at the kind of any value are those
at the kinds of the sorts.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

/-! ## The checks -/

/-- The name of the instance of the sort of `p` at its type arguments, which `I` names by the
types without refinements. -/
def instOfTy (I : Id → List Ty → Id) (p : Id × List Ty) : Id :=
  I p.1 (erase_all (Intended.resolveA [] p.2))

/-- `atomH`, and that the values of a type that is one of `A` are of the kind of its instance. -/
def withData (I : Id → List Ty → Id) (A : List (Id × List Ty)) (atomH : List TypeBinding → Ty → LK → Bool)
    (tenv : List TypeBinding) (T : Ty) (k : LK) : Bool :=
  atomH tenv T k || match k with
    | .data i => A.any fun p => instOfTy I p == i && sameClosed tenv T (.ADTType p.1 p.2)
    | _ => false

/-- The fields of the values of each type of `A`, a sort at type arguments, are of the kinds of
`N`, where the values of the types of `A` in them are of the kinds of their instances. -/
def dataOk (cs : List Constructor) (ss : List ADTSort) (N : Id → List Ty → Option (Id × List LK))
    (I : Id → List Ty → Id) (atomH : List TypeBinding → Ty → LK → Bool) (n : Nat)
    (A : List (Id × List Ty)) : Bool :=
  A.all fun (s, args) => cs.all fun
    | .Constructor c s' fs => s' != s || match N c (erase_all (Intended.resolveA [] args)), lookup_sort ss s with
      | some (i, ks), .Ok (.Sort _ tparams _ _) => i == instOfTy I (s, args) &&
        all2 (hasK (withData I A atomH) n (bind_types tparams args [])) (param_types fs) ks
      | _, _ => false

mutual
/-- The types of datatypes in a type. -/
def dataIn : Ty → List (Id × List Ty)
  | .ADTType s ts => (s, ts) :: datasIn ts
  | .TupleType ts => datasIn ts
  | .SetType u | .BagType u | .RefinementType _ u _ => dataIn u
  | .MapType u w => dataIn u ++ dataIn w
  | .SigmaType ps u => dataInPs ps ++ dataIn u
  | _ => []
/-- The types of datatypes in types. -/
def datasIn : List Ty → List (Id × List Ty)
  | [] => []
  | t :: ts => dataIn t ++ datasIn ts
/-- The types of datatypes in the types of parameters. -/
def dataInPs : List Param → List (Id × List Ty)
  | [] => []
  | .Param _ t :: ps => dataIn t ++ dataInPs ps
end

/-- `p` is one of `A`. -/
def inData (A : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  A.any fun q => q.1 == p.1 && tysEqB q.2 p.2

/-- The types of datatypes that the fields of those of `todo` reach, with those of `seen`, in at
most `n` steps. -/
def reachData (cs : List Constructor) (ss : List ADTSort) :
    Nat → List (Id × List Ty) → List (Id × List Ty) → List (Id × List Ty)
  | n + 1, seen, (s, args) :: todo =>
    if inData seen (s, args) then reachData cs ss n seen todo
    else
      let fields := match lookup_sort ss s with
        | .Ok (.Sort _ tparams _ _) => cs.flatMap fun
          | .Constructor _ s' fs => if s' == s then
              (param_types fs).flatMap fun T =>
                dataIn (Intended.resolveT (bind_types tparams args []) T)
            else []
        | _ => []
      reachData cs ss n ((s, args) :: seen) (fields ++ todo)
  | _, seen, _ => seen

/-- `atomH`, and that the values of the type of a datatype are of the kind of its instance, by the kinds
of the fields that they reach. -/
def dataH (cs : List Constructor) (ss : List ADTSort) (N : Id → List Ty → Option (Id × List LK))
    (I : Id → List Ty → Id) (atomH : List TypeBinding → Ty → LK → Bool) (n : Nat) (tenv : List TypeBinding) (T : Ty)
    (k : LK) : Bool :=
  atomH tenv T k || match k, Intended.resolveT tenv T with
    | .data i, .ADTType s' args =>
      let A := reachData cs ss 1000 [] [(s', args)]
      instOfTy I (s', args) == i && sameClosed tenv T (.ADTType s' args) && inData A (s', args) &&
        dataOk cs ss N I atomH n A
    | _, _ => false

mutual
/-- The lowerings of values of the kind `k` at the kind of any value are their lowerings at `k`,
where so are those of the instances `S`. -/
def relAny (S : List Id) : LK → Bool
  | .any => true
  | .data s => S.contains s
  | .tuple ks => relAnys S ks
  | k => k.primLike
/-- `relAny` of each kind. -/
def relAnys (S : List Id) : List LK → Bool
  | [] => true
  | k :: ks => relAny S k && relAnys S ks
end

/-- The lowerings of values of the instance `i`, whose type arguments `A` gives, at the kind of any
value are those at the kind of `i`, where those of the instances `S` are: the fields of their
constructors are of kinds that `relAny` accepts. -/
def relInst (cs : List Constructor) (N : Id → List Ty → Option (Id × List LK)) (A : Id → List Ty)
    (S : List Id) (i : Id) : Bool :=
  cs.all fun
    | .Constructor c _ _ => match N c (A i) with
      | some (i', ks) => i' != i || relAnys S ks
      | none => true

/-- The lowerings of values of the instances `S` at the kind of any value are those at their
kinds. -/
def relOk (cs : List Constructor) (N : Id → List Ty → Option (Id × List LK)) (A : Id → List Ty)
    (S : List Id) : Bool :=
  S.all (relInst cs N A S)

/-- The instances among `S` that `relOk` keeps, after at most `n` removals of those it doesn't. -/
def relSorts (cs : List Constructor) (N : Id → List Ty → Option (Id × List LK))
    (A : Id → List Ty) : Nat → List Id → List Id
  | 0, S => if relOk cs N A S then S else []
  | n + 1, S => if relOk cs N A S then S else relSorts cs N A n (S.filter (relInst cs N A S))

theorem relSorts_ok (cs : List Constructor) (N : Id → List Ty → Option (Id × List LK))
    (A : Id → List Ty) : ∀ (n : Nat) (S : List Id), relOk cs N A (relSorts cs N A n S) = true
  | 0, S => by
    unfold relSorts
    split
    · next h => exact h
    · rfl
  | n + 1, S => by
    unfold relSorts
    split
    · next h => exact h
    · exact relSorts_ok cs N A n _

theorem relSorts_sub (cs : List Constructor) (N : Id → List Ty → Option (Id × List LK))
    (A : Id → List Ty) : ∀ (n : Nat) (S : List Id), ∀ i ∈ relSorts cs N A n S, i ∈ S
  | 0, S, i, h => by
    unfold relSorts at h
    split at h
    · exact h
    · cases h
  | n + 1, S, i, h => by
    unfold relSorts at h
    split at h
    · exact h
    · exact (List.mem_filter.mp (relSorts_sub cs N A n _ i h)).1

/-- The constructors of the instances `S` are lowered to one constructor, at all type arguments. -/
def OneCtor (K : CMap) (S : List Id) : Prop :=
  ∀ i ∈ S, ∀ c tps ks, K.kinds c tps = some (i, ks) → ∀ tps0,
    (∀ c', K c tps0 = some c' → K c tps = some c') ∧
      ∀ r, K.kinds c tps0 = some r → r = (i, ks)

/-! ## They are sound -/

section Sound
variable {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
  {N : Id → List Ty → Option (Id × List LK)} {I : Id → List Ty → Id} {Cd : Vals}
  {atomH : List TypeBinding → Ty → LK → Bool}

theorem paramsTyped_forall {P : Program} {tenv : List TypeBinding} : ∀ {bs : List Binding}
    {vs : List Value} {ps : List Param}, ParamsTyped O P (.Env tenv bs) vs ps →
      List.Forall₂ (fun v T => ∃ bs, O.has_type P (.Env tenv bs) v T = true) vs (param_types ps)
  | _, [], [], _ => .nil
  | bs, v :: vs, .Param x t :: ps, h => by
    simp only [ParamsTyped] at h
    exact .cons ⟨bs, h.1⟩ (paramsTyped_forall (by simpa only [env_bind] using h.2))
  | _, [], .Param _ _ :: _, h | _, _ :: _, [], h => by simp [ParamsTyped] at h

include hO in
/-- The values of the types that `dataOk` accepts are of the kinds of their instances. -/
theorem dataOk_sound (hTW : O.TypingWF (.Program fns cs ss is fe ft))
    (hCd : Cd.Typed O (.Program fns cs ss is fe ft)) (hcl : Cd.DistColl O (.Program fns cs ss is fe ft))
    (hA : ∀ tenv T k, atomH tenv T k = true → ∀ bs v,
      O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true → Has N Cd k v)
    {n : Nat} {A : List (Id × List Ty)} (h : dataOk cs ss N I atomH n A = true) :
    ∀ (m : Nat) (v : Value), sizeOf v < m → ∀ p ∈ A,
      O.has_type (.Program fns cs ss is fe ft) (.Env [] []) v (.ADTType p.1 p.2) = true →
        Has N Cd (.data (instOfTy I p)) v
  | 0, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, v, hm, (s, args), hp, hv => by
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps, hps, -⟩ :=
      (has_type_adt hO hTW).mp hv
    obtain ⟨rfl, hcm⟩ := lookup_ctor_mem hc
    simp only [dataOk, List.all_eq_true] at h
    have h0 := h _ hp _ hcm
    simp only [bne_self_eq_false, Bool.false_or, hs] at h0
    split at h0
    · next i ks tparams1 _ _ hN hs1 =>
      cases hs1
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      obtain ⟨rfl, hks⟩ := h0
      simp only [env_types] at htps hps
      rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at htps
      subst htps
      refine .data hN ?_ (hCd _ _ _ _ _ _ hv)
      have hlt : ∀ w ∈ vs, sizeOf w < m := fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hm
        omega
      refine has_tuple_of (Q := fun T v => (∃ bs, O.has_type (.Program fns cs ss is fe ft)
          (.Env (bind_types tparams args []) bs) v T = true) ∧ sizeOf v < m)
        (fun T k hk w ⟨⟨_, hw⟩, hl⟩ => hasK_sound hO hTW (m := m) hcl (fun tenv T k ha bs w hl hw => ?_)
          n hk hl hw) hks (forall₂_lt (paramsTyped_forall hps) hlt)
      simp only [withData, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact hA _ _ _ ha _ _ hw
      · split at ha
        · next s2 =>
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
          obtain ⟨q, hq, rfl, hq2⟩ := ha
          exact dataOk_sound hTW hCd hcl hA (by simpa only [dataOk, List.all_eq_true] using h) m w hl q hq
            ((has_type_sameClosed hTW hq2 bs [] w).symm.trans hw)
        · cases ha
    · cases h0

include hO in
/-- The values of a type are of the kinds that `dataH` accepts for it. -/
theorem dataH_sound (hTW : O.TypingWF (.Program fns cs ss is fe ft))
    (hCd : Cd.Typed O (.Program fns cs ss is fe ft)) (hcl : Cd.DistColl O (.Program fns cs ss is fe ft))
    (hA : ∀ tenv T k, atomH tenv T k = true → ∀ bs v,
      O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true → Has N Cd k v)
    {n : Nat} {tenv : List TypeBinding} {T : Ty} {k : LK}
    (h : dataH cs ss N I atomH n tenv T k = true) (bs : List Binding) (v : Value)
    (hv : O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true) : Has N Cd k v := by
  simp only [dataH, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hA _ _ _ h _ _ hv
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, inData, List.any_eq_true] at h
      obtain ⟨⟨⟨rfl, hs⟩, ⟨s1, a1⟩, hq, he, ha⟩, hok⟩ := h
      dsimp only at he ha
      subst he
      cases tysEqB_eq ha
      exact dataOk_sound hO hTW hCd hcl hA hok _ v (Nat.lt_succ_self _) _ hq
        ((has_type_sameClosed hTW hs bs [] v).symm.trans hv)
    · cases h

/-- The lowerings of values of the kinds that `relAny` accepts at the kind of any value are those at
these kinds. -/
theorem relAny_sound {K : CMap} {C : Codes} {CT : DCodes} {S : List Id} {A : Id → List Ty}
    (hS : relOk cs K.kinds A S = true) (hOne : OneCtor K S)
    (hN : ∀ c θ i ks, K.kinds c θ = some (i, ks) →
      θ = A i ∧ ∃ s fs, Constructor.Constructor c s fs ∈ cs)
    (hrep : ∀ c θ i ks, K.kinds c θ = some (i, ks) → i ∈ S → ∀ vs, C.rep c θ vs = vs) {k : LK}
    {v : Value} (h : Has K.kinds Cd k v) : relAny S k = true → ∀ {w : Value},
      VK K C .any v w CT → VK K C k v w CT := by
  have prim : ∀ {k : LK} {v w : Value}, k.primLike = true → Has K.kinds Cd k v →
      VK K C .any v w CT → VK K C k v w CT := fun hp h hw => by
    rw [any_prim hw (has_primLike hp h)]; exact vk_primLike hp h
  induction h with
  | any _ => exact fun _ _ hw => hw
  | tupleNil =>
    intro _ w hw
    obtain ⟨ws, rfl, hs⟩ := anyRs_of_tuple hw
    cases hs
    trivial
  | @tupleCons k ks v vs _ _ ih ihr =>
    intro hk w hw
    simp only [relAny, relAnys, Bool.and_eq_true] at hk
    obtain ⟨ws, rfl, hs⟩ := anyRs_of_tuple hw
    cases hs with
    | cons h1 h2 =>
      have hr := ihr (by simpa only [relAny] using hk.2) (vk_any.mpr (.tuple h2))
      simp only [VK] at hr ⊢
      exact ⟨ih hk.1 (vk_any.mpr h1), hr⟩
  | @data s c tps ks vs hc _ _ ih =>
    intro hk w hw
    obtain ⟨rfl, s', fs, hm⟩ := hN _ _ _ _ hc
    simp only [relAny, List.contains_iff_mem] at hk
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hS _ hk) _ hm
    simp only [hc, bne_self_eq_false, Bool.false_or] at hs
    cases vk_any.mp hw with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | adt hc' hvs =>
      have hr := hrep _ _ _ _ hc hk vs
      rw [hr] at hvs
      have := ih (by simpa only [relAny] using hs) (vk_any.mpr (.tuple hvs))
      simp only [VK] at this
      exact vk_data.mpr (.mk ((hOne _ hk _ _ _ hc _).1 _ hc') hc (by rw [hr]; exact vks_rels.mp this))
    | @kind k _ _ hkc _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hkc
      · have h' := h
        cases vk_data.mp h with
        | mk _ hk' _ => cases (hOne _ hk _ _ _ hc _).2 _ hk'; exact h'
      all_goals exact h.elim
  | int i => exact fun _ _ hw => prim rfl (.int i) hw
  | bool b => exact fun _ _ hw => prim rfl (.bool b) hw
  | bv h | real h | str h => exact fun _ _ hw => prim rfl (by constructor; exact h) hw
  | prim h => exact fun _ _ hw => prim rfl (.prim h) hw
  | _ => exact fun hk => by simp [relAny, LK.primLike] at hk

end Sound

end Inox.TypedTerms
