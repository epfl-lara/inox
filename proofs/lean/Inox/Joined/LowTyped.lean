/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemGuard
public import Inox.Joined.LowAll
public import Inox.Joined.Down
public import Inox.Lowered.RepK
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
# The lowered values are typed in the program of the query

The value that `lowA` gives a value of a type of the input is of the type that `lowTy` gives in the
program of the query (`lowA_typed`), with the refinements of the fields of its constructors: fields
may be sets, maps, tuples and function values, at any type arguments of their datatype. A refinement
of a field of the query is one of a field whose values are the same to its predicate as the values
that they are lowered to (`selfTy`), or the invariant of the sort of the field.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)
open Inox.Encoded (IsPrim)

/-- The fields that `Rf` refines have, where their type parameters are the types of `σ`, types of
`selfTy`. -/
def refSelf (Rf : List Refinement) (c' : Id) (σ : List (Id × Ty)) :
    List Param → List (Id × Ty) → Bool
  | .Param _ T :: fs, (f', _) :: fs' =>
    ((Rf.find? (fun r => r.1 == c' && r.2.1 == f')).isNone ||
      selfTy (Inox.Simplified.substTy σ T)) && refSelf Rf c' σ fs fs'
  | _, _ => true

section
variable {O : Oracle} {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
  {Kc : Id → List Ty → Option Id} {τ τs : List (Id × Id)} {M : List (Ty × Id)}
  {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id} {D : List Data}
  {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality} {fe : FunctionEquality}
  {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {I : Id → Option Id}
  {rep : Id → List Ty → List Value → List Value}

/-- A value of a type of `selfTy` is the same to a predicate as the value it is lowered to. -/
theorem lowA_alike {v : Value} : ∀ {T : Ty}, Rep cs ss T v → selfTy T = true →
    Alike v (lowA cs ss cd Kc τ τs M T v)
  | .RefinementType _ T _, h, hs => by
    simp only [lowA]; exact lowA_alike (T := T) (rep_refine h) hs
  | .IntegerType, h, _ | .BooleanType, h, _ | .StringType, h, _ | .RealType, h, _
  | .BVType false _, h, _ => by
    cases rep_prim h (fun x h => by cases h; rfl)
    exact .inl (by simp [lowA, lowerV])
  | .ADTType _ _, h, _ => by
    obtain ⟨c, t, ys, _, _, _, _, rfl, -⟩ := rep_adt h
    simp only [lowA]; exact .inr ⟨trivial, trivial⟩
  | .BVType true _, _, h | .CharType, _, h | .UnitType, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType _ _, _, h | .FunctionType _ _, _, h | .PropType, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h | .TypeParameter _, _, h => by simp [selfTy] at h

/-- `lowA_alike` for the value `u` that represents `v`. -/
theorem lowA_repV_alike {v u : Value} (hr : RepV rep v u) {T : Ty} (h : Rep cs ss T u)
    (hs : selfTy T = true) : Alike v (lowA cs ss cd Kc τ τs M T u) := by
  have hu := lowA_alike (cd := cd) (Kc := Kc) (τ := τ) (τs := τs) (M := M) h hs
  cases hr with
  | leaf => exact hu
  | adt _ =>
    rcases hu with hu | hu
    · rw [← hu]; exact .inr ⟨trivial, trivial⟩
    · exact .inr ⟨trivial, hu.2⟩
  | tuple _ =>
    rcases hu with hu | hu
    · rw [← hu]; exact .inr ⟨trivial, trivial⟩
    · exact .inr ⟨trivial, hu.2⟩
  | set _ =>
    rcases hu with hu | hu
    · rw [← hu]; exact .inr ⟨trivial, trivial⟩
    · exact .inr ⟨trivial, hu.2⟩
  | map _ _ =>
    rcases hu with hu | hu
    · rw [← hu]; exact .inr ⟨trivial, trivial⟩
    · exact .inr ⟨trivial, hu.2⟩

/-- The components of a tuple of a type are of its types. -/
theorem ofTy_tuple {Ts : List Ty} {y : Value} (h : OfTy cs ss (.TupleType Ts) y) :
    ∃ ys, y = .TupleV ys ∧ List.Forall₂ (OfTy cs ss) Ts ys := by
  cases h with
  | @tuple _ vs h =>
    refine ⟨_, rfl, ?_⟩
    induction Ts generalizing vs with
    | nil => cases h; exact .nil
    | cons T Ts ih => cases h with | cons h hs => exact .cons h (ih hs)

/-- The elements of a set of a type are of the type of its elements. -/
theorem ofTy_set {A : Ty} {y : Value} (h : OfTy cs ss (.SetType A) y) :
    ∃ A' ys, y = .SetV A' ys ∧ ∀ v ∈ ys, OfTy cs ss A v := by
  cases h with | set h _ _ => exact ⟨_, _, rfl, h⟩

/-- The keys and values of a map of a type are of its types. -/
theorem ofTy_entries {A B : Ty} {y : Value} (h : OfTy cs ss (.MapType A B) y) :
    ∃ A' B' es d, y = .MapV A' B' es d ∧ OfTy cs ss B d ∧
      ∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss A a ∧ OfTy cs ss B b := by
  cases h with
  | map hk hw hd _ _ _ => exact ⟨_, _, _, _, rfl, hd, fun a b h => ⟨hk a b h, hw a b h⟩⟩

/-- The fields of a construction of a datatype are of the types of the fields of its constructor. -/
theorem ofTy_adt {s : Id} {tps : List Ty} {y : Value} (h : OfTy cs ss (.ADTType s tps) y) :
    ∃ c ys fs tparams inv eq, y = .ADTV c (erase_all tps) ys ∧
      lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s tparams inv eq) ∧
      List.Forall₂ (OfTy cs ss) (fieldsAt cs ss s tps c) ys := by
  cases h with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
    have key : ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
        List.Forall₂ (OfTy cs ss) (fs.map paramTy) vs := by
      intro fs
      induction fs with
      | nil => intro vs h; cases h; exact .nil
      | cons p fs ih => intro vs h; cases h with | cons h hs => exact .cons h (ih hs)
    refine ⟨_, _, _, _, _, _, by rw [he], hc, hs, ?_⟩
    simp only [fieldsAt, hc, hs]
    exact key hvs

/-- The fields of the constructors of the datatypes of `dom` have the refinements of those of the
query that they are lowered to. -/
def RefCtorsA (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (D : List Data)
    (Kc : Id → List Ty → Option Id) (Rf : List Refinement) (I : Id → Option Id)
    (dom : Id → List Ty → Bool) : Prop :=
  ∀ s tps, dom s tps = true → ∀ c fs d i fs' s0 tparams inv eq,
    lookup_ctor cs c = .Ok (.Constructor c s fs) → lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) →
    findCtor D ((Kc c (erase_all tps)).getD c) = some (d, i, fs') →
      refPos fns Rf I ((Kc c (erase_all tps)).getD c) (tparams.zip tps) fs fs' = true ∧
        refSelf Rf ((Kc c (erase_all tps)).getD c) (tparams.zip tps) fs fs' = true

/-- `RefCtorsA` of the datatypes `es`, as it is checked. -/
def refCtorsACheck (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (D : List Data)
    (Kc : Id → List Ty → Option Id) (Rf : List Refinement) (I : Id → Option Id)
    (es : List (Id × List Ty)) : Bool :=
  es.all fun (s, tps) => match lookup_sort ss s with
    | .Ok (.Sort _ tparams _ _) => cs.all fun
      | .Constructor c s1 fs => s1 != s ||
        match findCtor D ((Kc c (erase_all tps)).getD c) with
        | some (_, _, fs') =>
          refPos fns Rf I ((Kc c (erase_all tps)).getD c) (tparams.zip tps) fs fs' &&
            refSelf Rf ((Kc c (erase_all tps)).getD c) (tparams.zip tps) fs fs'
        | none => true
    | _ => true

theorem refCtorsA_of {es : List (Id × List Ty)} (h : refCtorsACheck fns cs ss D Kc Rf I es = true)
    (hd : ∀ s tps, dom s tps = true → (s, tps) ∈ es) : RefCtorsA fns cs ss D Kc Rf I dom := by
  intro s tps hs c fs d i fs' s0 tparams inv eq hc hls hf
  have h1 := List.all_eq_true.mp h _ (hd s tps hs)
  simp only [hls] at h1
  have h2 := List.all_eq_true.mp h1 _ (Inox.Simplified.lookup_ctor_mem hc).1
  simpa only [hf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] using h2

/-- The functions that `I` gives the sorts of the input, such as the functions that their
invariants are lowered to, hold of what the values of those sorts that `H` holds of are lowered
to. -/
def InvLowA (O : Oracle) (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (Kc : Id → List Ty → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id)) (dom : Id → List Ty → Bool)
    (H : Ty → Value → Prop) (Pin Pout : Program) (I : Id → Option Id) : Prop :=
  ∀ s g, I s = some g → dom s [] = true → ∀ (T : Ty) (E : Env) (w : Value), O.has_type Pin E w T = true →
    O.resolve (env_types E) T = .ADTType s [] → OfTy cs ss (.ADTType s []) w →
    H (.ADTType s []) w → ∀ E1 y, ∃ fuel, ∀ qa, O.ConsistentC qa →
      eval_with O qa Pout true fuel (env_bind E1 y (lowA cs ss cd Kc τ τs M (.ADTType s []) w))
        (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true)

/-- `InvLowA` where a value is lowered as the value with its representatives. -/
def InvLowAR (rep : Id → List Ty → List Value → List Value) (O : Oracle) (cs : List Constructor)
    (ss : List ADTSort) (cd : Ty → Value → Int) (Kc : Id → List Ty → Option Id) (τ τs : List (Id × Id))
    (M : List (Ty × Id)) (dom : Id → List Ty → Bool) (H : Ty → Value → Prop) (Pin Pout : Program)
    (I : Id → Option Id) : Prop :=
  ∀ s g, I s = some g → dom s [] = true → ∀ (T : Ty) (E : Env) (v : Value), O.has_type Pin E v T = true →
    O.resolve (env_types E) T = .ADTType s [] → ∀ w, RepV rep v w → OfTy cs ss (.ADTType s []) w →
    H (.ADTType s []) w → ∀ E1 y, ∃ fuel, ∀ qa, O.ConsistentC qa →
      eval_with O qa Pout true fuel (env_bind E1 y (lowA cs ss cd Kc τ τs M (.ADTType s []) w))
        (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true)

/-- The representatives of the constructions of the datatypes of `dom` have the types of what they
represent. -/
def RepsTypedA (rep : Id → List Ty → List Value → List Value) (O : Oracle) (P : Program)
    (dom : Id → List Ty → Bool) : Prop :=
  ∀ c tps vs s args E, dom s (O.resolve_all (env_types E) args) = true →
    O.has_type P E (.ADTV c tps vs) (.ADTType s args) = true →
      O.has_type P E (.ADTV c tps (rep c tps vs)) (.ADTType s args) = true

/-- The induction hypothesis of `lowA_fields`. -/
def TypedIH (rep : Id → List Ty → List Value → List Value) (O : Oracle) (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (Kc : Id → List Ty → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id))
    (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id) (cg : Ty → Option Id) (D : List Data)
    (H : Ty → Value → Prop) (Pin Pout : Program) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (T : Ty) (E E' : Env), O.has_type Pin E v T = true →
    ∀ T0, O.resolve (env_types E) T = T0 → ∀ u, RepV rep v u → OfTy cs ss T0 u → H T0 u →
      (∃ k, kA τ dom nm cg T0 = some k) → fieldEkOk D τ τs M T0 = true →
        O.has_type Pout E' (lowA cs ss cd Kc τ τs M T0 u) (lowTy τs M T0) = true

theorem np_of_hasV [FunTyping] {w : Value} {T : Ty} (h : HasV D w T) : ∀ a e, w ≠ .PropV a e := by
  rintro a e rfl; cases T <;> simp [HasV] at h

theorem lowA_fields [FunTyping] (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hF : FoData D)
    (hD : DataTyA cs ss D Kc τ τs M dom)
    (hk : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks)
    (hI : InvLowAR rep O cs ss cd Kc τ τs M dom H (.Program fns cs ss is eqm ft)
      (programWithR D Rf eqs extra fe) I) {n : Nat}
    (ih : TypedIH rep O cs ss cd Kc τ τs M dom nm cg D H (.Program fns cs ss is eqm ft)
      (programWithR D Rf eqs extra fe) n) {c' : Id} {tps : List Id} {args : List Ty}
    {tenv : List TypeBinding} :
    ∀ (fs : List Param) (fs' : List (Id × Ty)) (vs us : List Value) (E E' : Env) (ks : List LK),
      env_types E = bind_types tps args tenv → RepVs rep vs us → (∀ v ∈ vs, sizeOf v < n) →
      refPos fns Rf I c' (tps.zip (O.resolve_all tenv args)) fs fs' = true →
      refSelf Rf c' (tps.zip (O.resolve_all tenv args)) fs fs' = true →
      List.Forall₂ (OfTy cs ss) ((substParams (tps.zip (O.resolve_all tenv args)) fs).map paramTy) us →
      List.Forall₂ H ((substParams (tps.zip (O.resolve_all tenv args)) fs).map paramTy) us →
      kAs τ dom nm cg ((substParams (tps.zip (O.resolve_all tenv args)) fs).map paramTy) = some ks →
      fieldsEkOk D τ τs M ((substParams (tps.zip (O.resolve_all tenv args)) fs).map paramTy) = true →
      fs'.map Prod.snd =
        lowTys τs M ((substParams (tps.zip (O.resolve_all tenv args)) fs).map paramTy) →
      ParamsTyped O (.Program fns cs ss is eqm ft) E vs fs →
      ParamsTyped O (programWithR D Rf eqs extra fe) E'
        (lowAs cs ss cd Kc τ τs M
          ((substParams (tps.zip (O.resolve_all tenv args)) fs).map paramTy) us)
        (refineParams Rf c' fs')
  | [], [], [], _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => by
    simp [substParams, lowAs, refineParams, ParamsTyped]
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | .Param _ _ :: _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [refPos] at h
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [refPos] at h
  | .Param f T :: fs, (f', T') :: fs', v :: vs, u :: us, E, E', ks, henv, .cons hu hus, hsz, hr, hs, hrep, hh, hks, hok, hfs,
      ⟨hv, hvs⟩ => by
    simp only [refPos, Bool.and_eq_true] at hr
    obtain ⟨href, hr⟩ := hr
    simp only [refSelf, Bool.and_eq_true] at hs
    obtain ⟨hself, hs⟩ := hs
    simp only [substParams, List.map_cons, paramTy] at hrep hh hks hok hfs ⊢
    simp only [kAs] at hks
    split at hks <;> cases hks
    next k1 ks1 hk1 hks1 =>
    simp only [fieldsEkOk, Bool.and_eq_true] at hok
    simp only [lowTys, List.cons.injEq] at hfs
    obtain ⟨rfl, hfs⟩ := hfs
    cases hrep with
    | cons hrv hrep =>
    cases hh with
    | cons hhv hh =>
    have hres : O.resolve (env_types E) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T := by
      rw [henv]; exact resolve_inst hO tps args tenv T
    generalize hsT : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = T0
      at hres href hself hk1 hok hrv hhv ⊢
    have hv' := ih v (hsz v (.head _)) T E E' hv T0 hres u hu hrv hhv ⟨_, hk1⟩ hok.1
    have hnw := np_of_hasV (lowA_hasVF (cd := cd) hF hD hk _ u T0 (Nat.lt_succ_self _) (rep_self hrv) hk1 hok.1)
    have hrest := lowA_fields hO hTW hTQ hF hD hk hI ih fs fs' vs us (env_bind E f v)
      (env_bind E' f' (lowA cs ss cd Kc τ τs M T0 u)) ks1
      (by rw [Inox.Simplified.env_types_bind]; exact henv) hus
      (fun x hx => hsz x (.tail _ hx)) hr hs hrep hh hks1 hok.2 hfs hvs
    simp only [lowAs, refineParams, List.map_cons, ParamsTyped]
    refine ⟨?_, hrest⟩
    unfold refineTy
    generalize hw : lowA cs ss cd Kc τ τs M T0 u = w at hv' hnw ⊢
    split at href
    · next hf => simp only [hf]; exact hv'
    · next a b y q hf =>
      simp only [hf]
      simp only [hf, Option.isNone_some, Bool.false_or] at hself
      have hal : Alike v w := hw ▸ lowA_repV_alike hu (rep_self hrv) hself
      have hnp := np_of_alike hal hnw
      split at href
      · next y' U p =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at href
        obtain ⟨rfl, href⟩ := href
        rcases href with ⟨he, hpure⟩ | ⟨hc, he⟩
        swap
        · have := Inox.Lowered.exprEq_eq _ _ _ he
          subst this
          refine hTQ.up_has_type hO fun qa hqa => ?_
          simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
          apply hqa (.holds _ _ _)
          cases E' with
          | Env t' vs0' =>
          obtain ⟨fuel, hfu⟩ := has_type_chain hO hTW (Q := programWithR D Rf eqs extra fe) hnp
            (sizeOf (env_types E) + sizeOf T + 1) T E y' U p (by omega) hv hres hc t' vs0'
          refine hO.det (Oracle.Det.leaf fun qa' _ => ?_)
          simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
          refine ⟨fuel, .BoolV true, ?_, rfl⟩
          rw [Inox.Typing.eval_with_pure (normTop_pure (chainPred_pure hc))]
          simp only [env_bind]
          exact (eval_normTop _).mpr (eval_pure_alike_true hO (chainPred_pure hc) hal hfu)
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        obtain ⟨E2, hw2, hv2⟩ := has_type_refined hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E v
          (by omega) hv hres
        refine hTQ.up_has_type hO fun qa hqa => ?_
        simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
        apply hqa (.holds _ _ _)
        rw [(hTW.so hO).holds _ _ _ hw2] at hv2
        refine hO.det (Oracle.Det.leaf fun qa' _ => ?_)
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hv2 ⊢
        obtain ⟨fuel, r, hfu, hr⟩ := hv2
        have hr' : r = .BoolV true := by
          cases E2 with
          | Env t vs0 =>
          simp only [env_bind] at hfu
          exact holds_true (eval_pure_noprop (Inox.Input.pureExprCheck_sound hpure) hnp hfu) hr
        subst hr'
        refine ⟨fuel, .BoolV true, ?_, rfl⟩
        cases E2 with
        | Env t vs0 =>
        cases E' with
        | Env t' vs0' =>
        simp only [env_bind] at hfu ⊢
        rw [Inox.Typing.eval_with_pure (Inox.Input.pureExprCheck_sound hpure)]
        exact eval_pure_alike_true hO (Inox.Input.pureExprCheck_sound hpure) hal hfu
      · next s' =>
        split at href
        · next g y'' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at href
          obtain ⟨rfl, hIg⟩ := href
          refine hTQ.up_has_type hO fun qa hqa => ?_
          simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
          apply hqa (.holds _ _ _)
          refine hTQ.answer_of_step (q := .holds _ _ _) (fun qa' hqa' => ?_)
          simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
          obtain ⟨fuel, hfu⟩ := hI s' g (by simpa using hIg) (by
            simp only [kA] at hk1
            split at hk1 <;> [assumption; cases hk1]) T E v hv hres u hu hrv hhv E' y''
          rw [hw] at hfu
          exact ⟨fuel, .BoolV true, hfu qa' hqa', rfl⟩
        · cases href
      · cases href

/-- The values without repeats among those of a type that the semantics compares are distinct to
it. -/
theorem distinct_dedup [FunTyping] [FunCodes] (hO : O.Sound) {P : Program} (hD : DataOk D)
    (hPD : ProgData D P) {A : Ty} (hE : EqTy D A) (hfA : finFreeD D A = true) {xs : List Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hn : (xs.map canonD).Nodup) : distinct_values O P 0 xs = .Ok true := by
  classical
  rw [Inox.Bridge.distinct_of_eq hO (κ := canonD) (fun a ha => no_closure_hasV hE (hxs a ha))
    fun a ha b hb => ?_]
  · simpa using hn
  · rw [value_eq_hasV hD hO P hPD hE (hxs a ha) (hxs b hb)]
    simp only [trV_canonD_eq hD hE (hxs a ha) (hxs b hb) (noFin_hasV hfA (hxs a ha))
      (noFin_hasV hfA (hxs b hb))]

/-- A value of a type of the input that has a kind is lowered to a value of the type that `lowTy`
gives in the program of the query with the refinements `Rf` of the fields of its constructors, also where
the value is lowered as the value with its representatives. -/
theorem lowA_typedR [FunTyping] [FunCodes] (hO : O.Sound)
    (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hDO : DataOk D) (hF : FoData D)
    (hD : DataTyA cs ss D Kc τ τs M dom)
    (hk : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks)
    (hRC : RefCtorsA fns cs ss D Kc Rf I dom)
    (hW : ∀ c s, (∃ a, τ.lookup a = some c) → wrapOk D c s = true → ∀ i env',
      O.has_type (programWithR D Rf eqs extra fe) env' (.ADTV c [] [.IntV i]) (.ADTType s []) = true)
    (hI : InvLowAR rep O cs ss cd Kc τ τs M dom H (.Program fns cs ss is eqm ft)
      (programWithR D Rf eqs extra fe) I) (hH : PartsH cs ss dom H)
    (hRs : RepsSmaller rep) (hRT : RepsTypedA rep O (.Program fns cs ss is eqm ft) dom) :
    ∀ n, TypedIH rep O cs ss cd Kc τ τs M dom nm cg D H (.Program fns cs ss is eqm ft)
      (programWithR D Rf eqs extra fe) n
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, T, E, E', h, T0, hres, u, hu, hrep, hh, hkT, hok => by
    have hPD := progData_programWithR D Rf eqs extra fe
    have hV := lowA_hasVF (cd := cd) hF hD hk _ u T0 (Nat.lt_succ_self _) (rep_self hrep) hkT.choose_spec hok
    suffices key : ∀ (m : Nat) (T : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
        O.has_type (.Program fns cs ss is eqm ft) E v T = true → ∀ T0,
        O.resolve (env_types E) T = T0 → OfTy cs ss T0 u → H T0 u → (∃ k, kA τ dom nm cg T0 = some k) →
        fieldEkOk D τ τs M T0 = true →
        HasV D (lowA cs ss cd Kc τ τs M T0 u) (lowTy τs M T0) →
        O.has_type (programWithR D Rf eqs extra fe) E' (lowA cs ss cd Kc τ τs M T0 u)
          (lowTy τs M T0) = true from
      key _ T E (Nat.lt_succ_self _) h T0 hres hrep hh hkT hok hV
    clear h hres hrep hh hkT hok hV T E T0
    intro m
    induction m with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ m ihm =>
    intro T E hm h T0 hres hrep hh hkT hok hV
    rw [hO.resolve] at hres
    cases T with
    | IntegerType =>
      subst hres; exact has_type_of_hasV_prim hO (.inl rfl) hV _
    | BooleanType =>
      subst hres; exact has_type_of_hasV_prim hO (.inr (.inl rfl)) hV _
    | StringType =>
      subst hres; exact has_type_of_hasV_prim hO (.inr (.inr (.inr rfl))) hV _
    | BVType | FPType | CharType | RoundingModeType =>
      subst hres; exact has_type_of_hasV_prim hO (.inr (.inr (.inl ⟨_, _, rfl⟩))) hV _
    | RealType =>
      subst hres; exact (real_has_type_iff hO).mpr hV
    | UnitType =>
      subst hres
      simp only [lowTy] at hV ⊢
      obtain ⟨ws, hws, hv⟩ := hasV_tuple hV
      cases hv
      exact (has_type_tuple hO hTQ).mpr ⟨_, hws, .nil⟩
    | FunctionType | «PiType» =>
      subst hres; exact has_type_of_hasV_prim hO (.inl rfl) hV _
    | RefinementType y U p =>
      subst hres
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      simp only [lowA, lowTy] at hV ⊢
      obtain ⟨k, hk'⟩ := hkT
      exact ihm U E (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 _ rfl
        (by cases hrep with | refine h => exact h) (hH.refine hh) ⟨k, by simpa only [kA] using hk'⟩ (by rwa [fieldEkOk_refine] at hok) hV
    | TypeParameter a =>
      simp only at hres
      split at hres
      · next b U uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact ihm U (.Env uenv []) (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf U < m
            omega) h T0 hres hrep hh hkT hok hV
      · subst hres
        replace hok := ek_of_fieldEkOk (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hok
        simp only [ekTyOk] at hok
        split at hok
        · next c s hc hs =>
          simp only [Bool.and_eq_true] at hok
          cases hrep
          simp only [lowA, hc, lowTy, hs]
          exact hW c s ⟨a, hc⟩ hok.1.1 _ _
        · cases hok
    | TupleType Ts =>
      subst hres
      obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp h
      obtain ⟨us, rfl, hus⟩ : ∃ us, u = .TupleV us ∧ RepVs rep vs us := by
        cases hu with
        | leaf h => cases h
        | tuple h => exact ⟨_, rfl, h⟩
      obtain ⟨ks, hks, -⟩ := Option.map_eq_some_iff.mp hkT.choose_spec
      obtain ⟨_, hy, hys⟩ := ofTy_tuple hrep
      cases hy
      replace hok := ek_of_fieldEkOk (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hok
      simp only [ekTyOk, Bool.and_eq_true] at hok
      simp only [lowA, lowTy]
      refine (has_type_tuple hO hTQ).mpr ⟨_, rfl, ?_⟩
      have hszs : ∀ x ∈ vs, sizeOf x < n := fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hsz
        omega
      replace hok := hok.1
      replace hh := hH.tuple hh
      clear h hrep hkT hV hm hsz ihm hu
      induction hvs generalizing ks us with
      | nil => cases hus; rw [hO.resolve_all]; simp only [lowAs, lowTys]; exact .nil
      | @cons v t vs Ts hv _ ihs =>
        rw [hO.resolve_all] at hks hys hok hh ⊢
        cases hus with
        | cons hu hus =>
        cases hys with
        | cons hy hys =>
        cases hh with
        | cons hhv hh =>
        simp only [kAs] at hks
        split at hks <;> cases hks
        next hk1 hks1 =>
        simp only [ekTysOk, Bool.and_eq_true] at hok
        simp only [lowAs, lowTys]
        exact .cons (lowA_typedR hO hTW hTQ hDO hF hD hk hRC hW hI hH hRs hRT n v (hszs v (.head _)) t E E' hv _
          rfl _ hu hy hhv ⟨_, hk1⟩ (fieldEkOk_of_ek hok.1)) (ihs _ hus _ hks1 hys (fun x hx => hszs x (.tail _ hx)) hok.2 hh)
    | SigmaType ps U =>
      subst hres
      obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp h
      obtain ⟨us, rfl, hus⟩ : ∃ us, u = .TupleV us ∧ RepVs rep vs us := by
        cases hu with
        | leaf h => cases h
        | tuple h => exact ⟨_, rfl, h⟩
      obtain ⟨k, hk'⟩ := hkT
      rw [kA_sigma] at hk'
      replace hok := ek_of_fieldEkOk (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hok
      rw [ekTyOk_sigma] at hok
      obtain ⟨ks, hks, -⟩ := Option.map_eq_some_iff.mp hk'
      obtain ⟨_, hy, hys⟩ := ofTy_tuple (ofTy_bareTy.mpr hrep)
      cases hy
      simp only [ekTyOk, Bool.and_eq_true] at hok
      rw [lowA_sigma, lowTy_sigma]
      simp only [lowA, lowTy]
      refine (has_type_tuple hO hTQ).mpr ⟨_, rfl, ?_⟩
      have hszs : ∀ x ∈ vs, sizeOf x < n := fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hsz
        omega
      replace hok := hok.1
      replace hh := hH.tuple (hH.sigma hh)
      clear h hrep hk' hV hm hsz ihm hu
      generalize he : env_types E = tenv at hks hys hok hh ⊢
      induction ps generalizing vs us ks E with
      | nil =>
        rw [hO.resolve_params] at hks hys hok hh ⊢
        simp only [param_types, List.nil_append] at hks hys hok hh ⊢
        cases hys with
        | cons hy hys =>
        cases hys
        cases hus with
        | @cons v _ vs _ hu hus =>
        cases hus
        cases hh with
        | cons hhv _ =>
        simp only [SigmaTyped] at hvs
        simp only [kAs] at hks
        split at hks <;> cases hks
        next hk1 _ =>
        simp only [ekTysOk, Bool.and_eq_true] at hok
        simp only [lowAs, lowTys]
        exact .cons (lowA_typedR hO hTW hTQ hDO hF hD hk hRC hW hI hH hRs hRT n v (hszs v (.head _)) U E E' hvs _
          (by rw [he]) _ hu hy hhv ⟨_, hk1⟩ (fieldEkOk_of_ek hok.1)) .nil
      | cons p ps ihs =>
        obtain ⟨x, t⟩ := p
        rw [hO.resolve_params] at hks hys hok hh ⊢
        simp only [param_types, List.cons_append] at hks hys hok hh ⊢
        cases hys with
        | cons hy hys =>
        cases hus with
        | @cons v _ vs _ hu hus =>
        cases hh with
        | cons hhv hh =>
        simp only [SigmaTyped] at hvs
        simp only [kAs] at hks
        split at hks <;> cases hks
        next hk1 hks1 =>
        simp only [ekTysOk, Bool.and_eq_true] at hok
        simp only [lowAs, lowTys]
        exact .cons (lowA_typedR hO hTW hTQ hDO hF hD hk hRC hW hI hH hRs hRT n v (hszs v (.head _)) t E E' hvs.1 _
          (by rw [he]) _ hu hy hhv ⟨_, hk1⟩ (fieldEkOk_of_ek hok.1)) (ihs (E := env_bind E x v) (vs := vs) (us := _) (ks := _) hvs.2 (hus := hus)
            (hszs := fun x hx => hszs x (.tail _ hx))
            (he := by rw [Inox.Simplified.env_types_bind, he]) (hks := hks1) (hys := hys) (hok := hok.2) (hh := hh))
    | SetType A =>
      subst hres
      obtain ⟨B, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp h
      obtain ⟨us, rfl, hus⟩ : ∃ us, u = .SetV B us ∧ RepVs rep xs us := by
        cases hu with
        | leaf h => cases h
        | set h => exact ⟨_, rfl, h⟩
      obtain ⟨k, hkk, -⟩ := Option.map_eq_some_iff.mp hkT.choose_spec
      obtain ⟨_, _, hy, hys⟩ := ofTy_set hrep
      cases hy
      replace hok := ek_of_fieldEkOk (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hok
      have hff : finFreeD D (lowTy τs M (O.resolve (env_types E) A)) = true := by
        simp only [ekTyOk, Bool.and_eq_true] at hok; exact hok.2
      have hok : ekTyOk D τ τs M (O.resolve (env_types E) A) = true := by
        simp only [ekTyOk, Bool.and_eq_true] at hok; exact hok.1
      obtain ⟨_, _, he, -, -, hVs⟩ := hasV_set hV
      simp only [lowA, lowTy, lowAl_eq] at he ⊢
      cases he
      refine (has_type_set hO hTQ).mpr ⟨_, _, rfl, ?_, fun z hz => ?_, 0, ?_⟩
      · rw [Inox.Local.resolve_closed hO _ (closed_frag (ek_frag hF hok))]
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (dedupTr_sub _ hz)
        obtain ⟨x0, hx0, hr⟩ := (repVs_mem hus).2 x hx
        refine lowA_typedR hO hTW hTQ hDO hF hD hk hRC hW hI hH hRs hRT n x0 ?_ A E E' (hxs x0 hx0) _ rfl
          x hr (hys x hx) (hH.set hh x hx) ⟨_, hkk⟩ (fieldEkOk_of_ek hok)
        have := List.sizeOf_lt_of_mem hx0
        simp only [Value.SetV.sizeOf_spec] at hsz
        omega
      · exact distinct_dedup hO hDO hPD (ek_eq hF hok) hff hVs (dedupTr_nodup _ _)
    | MapType A B =>
      subst hres
      obtain ⟨_, _, es, d, rfl, -, -, hd, hes, -⟩ := (has_type_map hO hTW).mp h
      obtain ⟨us, e, rfl, hus, hue⟩ : ∃ us e, u = .MapV _ _ us e ∧ RepVE rep es us ∧ RepV rep d e := by
        cases hu with
        | leaf h => cases h
        | map h h' => exact ⟨_, _, rfl, h, h'⟩
      obtain ⟨k, hk'⟩ := hkT
      simp only [kA] at hk'
      split at hk' <;> cases hk'
      next h1 h2 =>
      obtain ⟨_, _, _, _, hy, hyd, hys⟩ := ofTy_entries hrep
      cases hy
      obtain ⟨hA, hB, hff, -⟩ := fieldEkOk_map hok
      obtain ⟨_, _, _, _, he, -, -, -, -, -, -, hVs⟩ := hasV_map hV
      simp only [lowA, lowTy, lowAe_eq] at he ⊢
      cases he
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hIH := lowA_typedR hO hTW hTQ hDO hF hD hk hRC hW hI hH hRs hRT n
      obtain ⟨hhe, hhd⟩ := hH.map hh
      refine (has_type_map hO hTQ).mpr ⟨_, _, _, _, rfl, ?_, ?_, ?_, fun a b hab => ?_, 0, ?_⟩
      · rw [Inox.Local.resolve_closed hO _ (closed_frag (ek_frag hF hA))]
      · rw [Inox.Local.resolve_closed hO _ (closed_frag (ek_frag hF hB))]
      · exact hIH d (by omega) B E E' hd _ rfl _ hue hyd hhd ⟨_, h2⟩ (fieldEkOk_of_ek hB)
      · obtain ⟨⟨a, b⟩, hx, he⟩ := List.mem_map.mp (dedupTr_sub _ hab)
        cases he
        obtain ⟨a0, b0, hx0, ra, rb⟩ := repVE_mem hus hx
        have := List.sizeOf_lt_of_mem hx0
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        exact ⟨hIH a0 (by omega) A E E' (hes a0 b0 hx0).1 _ rfl a ra (hys a b hx).1 (hhe a b hx).1 ⟨_, h1⟩ (fieldEkOk_of_ek hA),
          hIH b0 (by omega) B E E' (hes a0 b0 hx0).2 _ rfl b rb (hys a b hx).2 (hhe a b hx).2 ⟨_, h2⟩ (fieldEkOk_of_ek hB)⟩
      · refine distinct_dedup hO hDO hPD (ek_eq hF hA) hff (keys_hasV hVs) ?_
        rw [Inox.Bridge.map_keys_eq, List.map_map]
        exact dedupTr_nodup (fun e => canonD (entryKey e)) _
    | ADTType s args =>
      subst hres
      have hdom : dom s (O.resolve_all (env_types E) args) = true := by
        obtain ⟨k, hk'⟩ := hkT
        simp only [kA] at hk'
        split at hk' <;> [assumption; cases hk']
      obtain ⟨c, tps, vs0, -, -, -, -, -, -, rfl, -⟩ := (Inox.Lowered.has_type_adt hO hTW).mp h
      obtain ⟨us, rfl, hus⟩ : ∃ us, u = .ADTV c tps us ∧ RepVs rep (rep c tps vs0) us := by
        cases hu with
        | leaf h => cases h
        | adt h => exact ⟨_, rfl, h⟩
      have hszs : ∀ w ∈ rep c tps vs0, sizeOf w < n := fun w hw => by
        have := hRs c tps vs0 w hw
        omega
      replace h := hRT c tps vs0 s args E hdom h
      generalize rep c tps vs0 = vs at h hus hszs
      obtain ⟨_, _, _, c0, fields, s0, tparams, inv, eq, hy, hlc, hls, -, hpv, -⟩ :=
        (Inox.Lowered.has_type_adt hO hTW).mp h
      cases hy
      obtain ⟨c1, ys, fs1, _, _, _, hy, hc1, hs1, hys⟩ := ofTy_adt hrep
      cases hy
      rw [hlc] at hc1; cases hc1
      rw [hls] at hs1; cases hs1
      obtain ⟨d, i, fs', hfc, hn, hfs, hfo⟩ := hD s _ hdom c fields hlc
      obtain ⟨ks, hks⟩ := hk s _ hdom c fields hlc
      obtain ⟨hr1, hr2⟩ := hRC s _ hdom c fields d i fs' _ _ _ _ hlc hls hfc
      have hfa : fieldsAt cs ss s (O.resolve_all (env_types E) args) c =
          (substParams (tparams.zip (O.resolve_all (env_types E) args)) fields).map paramTy := by
        simp only [fieldsAt, hlc, hls]
      have hh := hH.adt hdom hh
      rw [hfa] at hys hks hfs hfo hh
      simp only [lowA, lowTy, hfa]
      have hfl := lowA_fields (E := .Env (bind_types tparams args (env_types E)) [])
        (E' := .Env [] []) hO hTW hTQ hF hD hk hI
        (lowA_typedR hO hTW hTQ hDO hF hD hk hRC hW hI hH hRs hRT n) fields fs' vs us ks rfl hus hszs hr1 hr2 hys hh hks hfo hfs hpv
      refine (Inox.Lowered.has_type_adt hO hTQ).mpr ⟨_, [], _, _, _, _, [], none, none, rfl,
        hn ▸ lookup_ctor_ofR Rf hfc, hn ▸ lookup_sort_of (findCtor_spec hfc).1,
        by simp [hO.resolve_all], ?_, by simp⟩
      simpa [bind_types, programWithR] using hfl
    | _ => subst hres; obtain ⟨_, h⟩ := hkT; simp [kA] at h

/-- `lowA_typedR` for a value that is lowered as it is. -/
theorem lowA_typed [FunTyping] [FunCodes] (hO : O.Sound)
    (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hDO : DataOk D) (hF : FoData D)
    (hD : DataTyA cs ss D Kc τ τs M dom)
    (hk : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks)
    (hRC : RefCtorsA fns cs ss D Kc Rf I dom)
    (hW : ∀ c s, (∃ a, τ.lookup a = some c) → wrapOk D c s = true → ∀ i env',
      O.has_type (programWithR D Rf eqs extra fe) env' (.ADTV c [] [.IntV i]) (.ADTType s []) = true)
    (hI : InvLowA O cs ss cd Kc τ τs M dom H (.Program fns cs ss is eqm ft)
      (programWithR D Rf eqs extra fe) I) (hH : PartsH cs ss dom H) (n : Nat) (v : Value)
    (hsz : sizeOf v < n) (T : Ty) (E E' : Env) (h : O.has_type (.Program fns cs ss is eqm ft) E v T = true)
    (T0 : Ty) (hres : O.resolve (env_types E) T = T0) (hv : OfTy cs ss T0 v) (hh : H T0 v)
    (hkT : ∃ k, kA τ dom nm cg T0 = some k) (hok : ekTyOk D τ τs M T0 = true) :
    O.has_type (programWithR D Rf eqs extra fe) E' (lowA cs ss cd Kc τ τs M T0 v) (lowTy τs M T0) = true :=
  lowA_typedR (rep := fun _ _ vs => vs) hO hTW hTQ hDO hF hD hk hRC hW
    (fun s g hs hd T E w h1 h2 u hu h3 h4 => by
      cases repV_own_eq hu
      exact hI s g hs hd T E w h1 h2 h3 h4) hH
    (fun c tps vs w hw => by
      have := List.sizeOf_lt_of_mem (show w ∈ vs from hw)
      simp only [Value.ADTV.sizeOf_spec]
      omega)
    (fun _ _ _ _ _ _ _ h => h) n v hsz T E E' h T0 hres v (repV_own v) hv hh hkT (fieldEkOk_of_ek hok)

end

end Inox.Joined
