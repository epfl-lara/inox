/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffCheck
public import Inox.Joined.Parts
public import Inox.Joined.LinkCodes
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
# Inputs extended by the parts of their sets and maps

The input `R.addParts ds` has, for each definition of `ds` (`PartDef`), variables beside those of `R`
for the parts of the set or the map that a path of the input has the value of. A solution of
`R` extends to one of the extended input (`no_solution_of_parts`) where the definitions are of
`partsCheck`: their types can be compared and have values, and their variables are fresh. The values
of the variables are the parts of the value of the path where it has some (`PartAt`): the first
element of the set, or the first key of the map with its value, and the set or the map itself.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered
open Inox.Simplified (OfTy)

/-- The input with the variables of the definition `d` beside those of `R`. -/
def InputRead.addPart (R : InputRead) (d : PartDef) : InputRead :=
  R.addVars (d.vars.map Prod.fst) (d.vars.map Prod.snd)

/-- The input extended by the parts of the definitions `ds`, one after the other. -/
def InputRead.addParts (R : InputRead) (ds : List PartDef) : InputRead :=
  ds.foldl InputRead.addPart R

/-- The type of the definition `d` is that of its path, without the refinements around it and
around the types of its elements, or of its keys and of its values. -/
def partTyOk (R : InputRead) (d : PartDef) : Bool :=
  match (partTy R 100 d.path).map stripRefs, d with
  | some (.SetType W), .set _ _ _ U => tyEq 1000 (stripRefs W) U
  | some (.MapType A B), .map _ _ _ _ _ K V => tyEq 1000 (stripRefs A) K && tyEq 1000 (stripRefs B) V
  | _, _ => false

/-- The type `T` has a value, that of a variable of the input or one of `hasValue`. -/
def hasValueIn (R : InputRead) (T : Ty) : Bool :=
  hasValue (!R.exact) R.ctors R.sorts T ||
    R.vars.any fun p => (R.vars.lookup p.1).any fun T0 => tyEq 100 (R.tyOf p.1 T0) T

/-- The definition `d` extends `R` by the parts of the value of its path. -/
def partCheck (R : InputRead) (d : PartDef) : Bool :=
  partTyOk R d &&
  decide (d.vars.map Prod.fst).Nodup &&
  (d.vars.all fun p => !(R.vars.map Prod.fst).contains p.1 && (R.funTys.lookup p.1).isNone &&
    R.query.all (fun q => !occurs_free p.1 q) &&
    R.vars.all (fun q => !occurs_free_type p.1 (R.tyOf q.1 q.2)) &&
    closedIn 100 [] p.2 && noSig p.2 && hasValueIn R p.2)

/-- `partCheck` of each definition, in the input extended by the parts of those before it. -/
def partsCheck (R : InputRead) : List PartDef → Bool
  | [] => true
  | d :: ds => partCheck R d && partsCheck (R.addPart d) ds

/-- The definitions of `ds` that `partCheck` takes, in the input extended by the parts of those
before them. -/
def takeParts (R : InputRead) : List PartDef → List PartDef
  | [] => []
  | d :: ds => if partCheck R d then d :: takeParts (R.addPart d) ds else takeParts R ds

theorem takeParts_ok : ∀ (ds : List PartDef) (R : InputRead), partsCheck R (takeParts R ds) = true
  | [], _ => rfl
  | d :: ds, R => by
    unfold takeParts
    split
    · next h => simp only [partsCheck, h, takeParts_ok ds, Bool.and_self]
    · exact takeParts_ok ds R

section
variable {O : Oracle}

/-- The value `v` is of the type `T`. -/
def OfInput (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  O.has_type R.program (.Env [] []) v T = true ∧ OfTy R.ctors R.sorts T v

/-- The values of a type of function values are closures. -/
theorem ofTy_fn (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) :
    ∀ {T : Ty} {bs : List Binding} {v : Value}, isFnTy T = true →
      O.has_type R.program (.Env [] bs) v T = true → OfTy R.ctors R.sorts T v
  | .RefinementType _ T _, _, _, hf, h => .refine (ofTy_fn hO hTW (T := T) hf
      ((Inox.Lowered.has_type_ref hO hTW).1 h).1)
  | .FunctionType _ _, _, _, hf, h => by
    obtain ⟨-, _, _, _, rfl⟩ := has_type_fn_clo hO hTW hf h; exact .fn
  | .PiType _ _, _, _, hf, h => by
    obtain ⟨-, _, _, _, rfl⟩ := has_type_fn_clo hO hTW hf h; exact .pi

theorem OfInput.strip (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {T : Ty} {v : Value}
    (h : OfInput O R T v) : OfInput O R (stripRefs T) v :=
  ⟨has_type_stripRefs hO hTW h.1, ofTy_stripRefs h.2⟩

theorem fits_set (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {W : Ty} {v : Value}
    (h : OfInput O R (.SetType W) v) : OfInput O R (.SetType (stripRefs W)) v ∧
      ∃ B xs, v = .SetV B xs ∧ ∀ x ∈ xs, OfInput O R (stripRefs W) x := by
  obtain ⟨B, xs, rfl, hB, hxs, hd⟩ := (Inox.Lowered.has_type_set hO hTW).mp h.1
  simp only [env_types, resolve_empty hO] at hB
  have h2 := h.2
  cases h2 with
  | set hx he hn =>
    refine ⟨⟨(Inox.Lowered.has_type_set hO hTW).mpr ⟨B, xs, rfl, ?_, fun x hm =>
      has_type_stripRefs hO hTW (hxs x hm), hd⟩, .set (fun x hm => ofTy_stripRefs (hx x hm)) ?_ hn⟩,
      B, xs, rfl, fun x hm => ⟨has_type_stripRefs hO hTW (hxs x hm), ofTy_stripRefs (hx x hm)⟩⟩
    · simp only [env_types, resolve_empty hO, erase_stripRefs, hB]
    · rw [erase_stripRefs, he]

theorem fits_map (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {A B : Ty} {v : Value}
    (h : OfInput O R (.MapType A B) v) : OfInput O R (.MapType (stripRefs A) (stripRefs B)) v ∧
      ∃ k0 v0 es d, v = .MapV k0 v0 es d ∧ OfInput O R (stripRefs B) d ∧
        ∀ a b, MapEntry.MapEntry a b ∈ es → OfInput O R (stripRefs A) a ∧ OfInput O R (stripRefs B) b := by
  obtain ⟨k0, v0, es, d, rfl, hA, hB, hdT, hes, hd⟩ := (Inox.Lowered.has_type_map hO hTW).mp h.1
  simp only [env_types, resolve_empty hO] at hA hB
  have h2 := h.2
  cases h2 with
  | map hk hw hd' hek hew hn =>
    have s := @has_type_stripRefs O hO hTW.toAnswered R.program (.Env [] [])
    refine ⟨⟨(Inox.Lowered.has_type_map hO hTW).mpr ⟨k0, v0, es, d, rfl, ?_, ?_, s hdT,
      fun a b hm => ⟨s (hes a b hm).1, s (hes a b hm).2⟩, hd⟩,
      .map (fun a b hm => ofTy_stripRefs (hk a b hm)) (fun a b hm => ofTy_stripRefs (hw a b hm))
        (ofTy_stripRefs hd') ?_ ?_ hn⟩,
      k0, v0, es, d, rfl, ⟨s hdT, ofTy_stripRefs hd'⟩, fun a b hm =>
        ⟨⟨s (hes a b hm).1, ofTy_stripRefs (hk a b hm)⟩, s (hes a b hm).2, ofTy_stripRefs (hw a b hm)⟩⟩
    · simp only [env_types, resolve_empty hO, erase_stripRefs, hA]
    · simp only [env_types, resolve_empty hO, erase_stripRefs, hB]
    · rw [erase_stripRefs, hek]
    · rw [erase_stripRefs, hew]

/-- The variables of the input have values of their types. -/
theorem solution_vars {R : InputRead} {vs : List Value} (hsol : InputSolution O R vs)
    {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∀ x T0, R.vars.lookup x = some T0 → ∃ v, lookup_var bs x = .Ok v ∧
      O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true ∧
      (isFnTy (R.tyOf x T0) = false → OfTy R.ctors R.sorts (sigPlain (R.tyOf x T0)) v) := by
  obtain ⟨hty, -⟩ := hsol
  rw [bindsOf_eq hbs] at hty
  have key : ∀ (l : List (Id × Ty)) (vs : List Value) (bs' : List Binding),
      bind_all (l.map Prod.fst) vs = .Ok bs' →
      List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
        O.has_type R.program (.Env [] bs) v T = true ∧ isFnTy T = false) ∨
        (O.has_type R.program (.Env [] bs) v T = true ∧ isFnTy T = true)) vs
        (l.map fun p => R.tyOf p.1 p.2) →
      ∀ x T0, l.lookup x = some T0 → ∃ v, lookup_var bs' x = .Ok v ∧
        O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true ∧
        (isFnTy (R.tyOf x T0) = false → OfTy R.ctors R.sorts (sigPlain (R.tyOf x T0)) v) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ h; simp at h
    | cons p l ih =>
      obtain ⟨y, T⟩ := p
      intro vs bs' hb hf x T0 hx
      cases hf with
      | @cons v _ vs _ h hr =>
        simp only [List.map_cons, bind_all] at hb
        split at hb
        · next bs0 hb0 =>
          simp only [Result.Ok.injEq] at hb; subst hb
          simp only [List.lookup] at hx
          by_cases hxy : x = y
          · subst hxy
            simp only [beq_self_eq_true, Option.some.injEq] at hx
            subst hx
            refine ⟨v, by simp [lookup_var], ?_, fun hn => ?_⟩
            · exact h.elim (·.2.1) (·.1)
            · rcases h with h | h
              · exact h.1
              · rw [h.2] at hn; cases hn
          · have hb' : (x == y) = false := by simpa using hxy
            simp only [hb'] at hx
            simp only [lookup_var, hxy, dite_false]
            exact ih vs bs0 hb0 hr x T0 hx
        · cases hb
        · cases hb
  exact key _ _ _ hbs hty

/-- A type of `hasValueIn` has a value. -/
theorem hasValueIn_fits (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hNF : R.exact = false → O.NoOpaque R.program) {vs : List Value} (hsol : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {T : Ty} (h : hasValueIn R T = true)
    (hc : closedIn 100 [] T = true) (hs : noSig T = true) : ∃ v, OfInput O R T v := by
  simp only [hasValueIn, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨v, hv, hd⟩ := hasValue_typed hO hTW (fun h => hNF (by simpa using h)) T h
    exact ⟨v, hTW.detC _ _ (hd []), ofTy_of_tcv hv⟩
  · obtain ⟨p, -, he⟩ := List.any_eq_true.mp h
    simp only [Option.any_eq_true] at he
    obtain ⟨T0, hx, he⟩ := he
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ he
    obtain ⟨v, -, hv, hvO⟩ := solution_vars hsol hbs p.1 T0 hx
    refine ⟨v, has_type_closed hO hTW hc hv, ?_⟩
    cases hf : isFnTy (R.tyOf p.1 T0) with
    | false =>
      have := hvO hf
      rwa [sigPlain_noSig hs] at this
    | true => exact ofTy_fn hO hTW hf hv

/-- The parts of the value of the path of a definition of `partTyOk`, and values of its types where
the path has no value or no parts. -/
theorem part_values (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vs : List Value} (hsol : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {d : PartDef} (h : partTyOk R d = true)
    (hV : ∀ p ∈ d.vars, ∃ v, OfInput O R p.2 v) :
    ∃ xs, List.Forall₂ (fun (p : Id × Ty) x => OfInput O R p.2 x) d.vars xs ∧
      ∀ bs', List.Forall₂ (fun (p : Id × Ty) x => lookup_var bs' p.1 = .Ok x) d.vars xs →
        ∀ v, (∀ A n, fevalA A noGraph O R.program n (.Env [] bs) d.path = .Ok v) →
          OfTy R.ctors R.sorts d.ty v ∧ PartBinds bs' v d := by
  have hdflt : ∃ xs, List.Forall₂ (fun (p : Id × Ty) x => OfInput O R p.2 x) d.vars xs := by
    revert hV
    generalize d.vars = l
    intro hV
    induction l with
    | nil => exact ⟨[], .nil⟩
    | cons p l ih =>
      obtain ⟨v, hv⟩ := hV p (.head _)
      obtain ⟨xs, hxs⟩ := ih fun q hq => hV q (.tail _ hq)
      exact ⟨v :: xs, .cons hv hxs⟩
  unfold partTyOk at h
  have hval : ∀ {T}, (partTy R 100 d.path).map stripRefs = some T → isFnTy T = false →
      (∃ v, (∀ A n, fevalA A noGraph O R.program n (.Env [] bs) d.path = .Ok v) ∧ OfInput O R T v) ∨
      ∀ v, ¬ ∀ A n, fevalA A noGraph O R.program n (.Env [] bs) d.path = .Ok v := by
    intro T hT hf
    obtain ⟨T1, h1, rfl⟩ := Option.map_eq_some_iff.mp hT
    rcases partTy_eval hO hTW (solution_vars hsol hbs) _ _ _ h1 with ⟨v, hv, ht, ho⟩ | hn
    · exact .inl ⟨v, fun A n => hv A _ inferInstance n, OfInput.strip hO hTW ⟨ht, ho (isFnTy_stripRefs hf)⟩⟩
    · exact .inr fun v hv => hn ⟨fun _ _ _ => none, fun _ _ => none⟩ noGraph inferInstance 0 v (hv _ _)
  have huniq : ∀ {v w}, (∀ A n, fevalA A noGraph O R.program n (.Env [] bs) d.path = .Ok v) →
      (∀ A n, fevalA A noGraph O R.program n (.Env [] bs) d.path = .Ok w) → w = v := fun hv hw => by
    have h1 := hv ⟨fun _ _ _ => none, fun _ _ => none⟩ 0
    rw [hw] at h1; cases h1; rfl
  split at h
  · next W p e rest U hT =>
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ h
    rcases hval hT rfl with ⟨v, hv, hfit⟩ | hn
    · obtain ⟨hfs, B, ys, rfl, hys⟩ := fits_set hO hTW hfit
      cases ys with
      | nil =>
        obtain ⟨x, hx⟩ := hV (e, _) (.head _)
        refine ⟨[x, .SetV B []], .cons hx (.cons hfs .nil), fun bs' hb w hw => ?_⟩
        obtain rfl := huniq hv hw
        obtain _ | ⟨-, hr⟩ := hb
        obtain _ | ⟨hr, -⟩ := hr
        exact ⟨hfs.2, hr, B, [], rfl, fun _ _ h => by cases h⟩
      | cons y ys =>
        refine ⟨[y, .SetV B (y :: ys)], .cons (hys y (.head _)) (.cons hfs .nil), fun bs' hb w hw => ?_⟩
        obtain rfl := huniq hv hw
        obtain _ | ⟨h1, hr⟩ := hb
        obtain _ | ⟨hr, -⟩ := hr
        exact ⟨hfs.2, hr, B, _, rfl, fun _ _ h => by cases h; exact h1⟩
    · obtain ⟨xs, hxs⟩ := hdflt
      exact ⟨xs, hxs, fun _ _ w hw => absurd hw (hn w)⟩
  · next A B p k w d rest K V hT =>
    simp only [Bool.and_eq_true] at h
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ h.1
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ h.2
    rcases hval hT rfl with ⟨v, hv, hfit⟩ | hn
    · obtain ⟨hfs, k0, v0, es, δ, rfl, hδ, hes⟩ := fits_map hO hTW hfit
      cases es with
      | nil =>
        obtain ⟨x, hx⟩ := hV (k, _) (.head _)
        refine ⟨[x, δ, δ, _], .cons hx (.cons hδ (.cons hδ (.cons hfs .nil))), fun bs' hb w hw => ?_⟩
        obtain rfl := huniq hv hw
        obtain _ | ⟨-, hr⟩ := hb
        obtain _ | ⟨-, hr⟩ := hr
        obtain _ | ⟨hd, hr⟩ := hr
        obtain _ | ⟨hr, -⟩ := hr
        exact ⟨hfs.2, hr, k0, v0, [], δ, rfl, hd, fun _ _ _ h => by cases h⟩
      | cons y es =>
        obtain ⟨a, b⟩ := y
        obtain ⟨h1, h2⟩ := hes a b (.head _)
        refine ⟨[a, b, δ, _], .cons h1 (.cons h2 (.cons hδ (.cons hfs .nil))), fun bs' hb w hw => ?_⟩
        obtain rfl := huniq hv hw
        obtain _ | ⟨hk, hr⟩ := hb
        obtain _ | ⟨hw', hr⟩ := hr
        obtain _ | ⟨hd, hr⟩ := hr
        obtain _ | ⟨hr, -⟩ := hr
        exact ⟨hfs.2, hr, k0, v0, _, δ, rfl, hd, fun _ _ _ h => by cases h; exact ⟨hk, hw'⟩⟩
    · obtain ⟨xs, hxs⟩ := hdflt
      exact ⟨xs, hxs, fun _ _ w hw => absurd hw (hn w)⟩
  · cases h

/-! ## The extension -/

/-- A path has the values of its type in bindings that extend those of the input. -/
theorem partVal_append {R : InputRead} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {p : Expr} {T : Ty}
    (hp : ∀ z, occurs_free z p = true → z ∈ R.vars.map Prod.fst) (h : PartVal O R bs p T)
    (cs : List Binding) {v : Value}
    (hv : ∀ A n, fevalA A noGraph O R.program n (.Env [] (bs ++ cs)) p = .Ok v) :
    ∀ A n, fevalA A noGraph O R.program n (.Env [] bs) p = .Ok v := by
  have hag : Inox.Local.Agree p bs (bs ++ cs) := fun z hz => by
    obtain ⟨w, hw⟩ := lookup_bind_all_mem hbs z (hp z hz)
    rw [hw, lookup_append_of_ok hw]
  have h1 := hv (asmC noGraph O R.program) 0
  rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 p (Nat.lt_succ_self _) 0 [] _ _ hag] at h1
  rcases h with ⟨v0, hv0, -⟩ | hn
  · have h2 := hv0 (asmC noGraph O R.program) noGraph inferInstance 0
    rw [h1] at h2
    cases h2
    exact fun A n => hv0 A _ inferInstance n
  · exact absurd h1 (hn _ _ inferInstance _ _)

/-- A solution of `R` extends to one of `R` extended by the parts of a definition of `partCheck`,
where the variables of the definition have the parts, whatever other variables are bound. -/
theorem inputSolution_addPart (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hNF : R.exact = false → O.NoOpaque R.program)
    {vs : List Value} (hsol : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {d : PartDef} (h : partCheck R d = true) :
    ∃ xs cs, InputSolution O (R.addPart d) (vs ++ xs) ∧
      bind_all ((R.addPart d).vars.map Prod.fst) (vs ++ xs) = .Ok (bs ++ cs) ∧
      ∀ cs', PartAt O R (bs ++ cs ++ cs') d := by
  simp only [partCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  obtain ⟨⟨hty, hnd⟩, hv⟩ := h
  obtain ⟨xs, hxs, hparts⟩ := part_values hO hTW hsol hbs hty fun p hp =>
    hasValueIn_fits hO hTW hNF hsol hbs (hv p hp).2 (hv p hp).1.1.2 (hv p hp).1.2
  have hlen : (d.vars.map Prod.fst).length = xs.length := by simpa using hxs.length_eq
  have hfr : FreshFor R (d.vars.map Prod.fst) := fun w hw => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hv p hp
    exact ⟨by simpa using h1, h2, h3, h4⟩
  have hfit : List.Forall₂ (fun T x => (isFnTy T = false → OfTy R.ctors R.sorts (sigPlain T) x) ∧
      ∀ E, O.has_type R.program (.Env [] E) x T = true)
      (d.vars.map Prod.snd) xs := by
    rw [List.forall₂_map_left_iff]
    have hm : ∀ p ∈ d.vars, closedIn 100 [] p.2 = true ∧ noSig p.2 = true := fun p hp =>
      ⟨(hv p hp).1.1.2, (hv p hp).1.2⟩
    clear hparts hlen hv
    revert hm
    generalize d.vars = l at hxs
    intro hm
    induction hxs with
    | nil => exact .nil
    | @cons p x l xs h _ ih =>
      obtain ⟨hc, hs⟩ := hm p (.head _)
      exact .cons ⟨fun _ => by rw [sigPlain_noSig hs]; exact h.2, fun E => has_type_open hTW hc h.1⟩
        (ih fun q hq => hm q (.tail _ hq))
  obtain ⟨hsol', hbs'⟩ := inputSolution_addTyped hTW hsol (by simp) hfit hfr hbs
  refine ⟨xs, _, hsol', hbs', fun cs' v hval => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, partTy R 100 d.path = some T := by
    unfold partTyOk at hty
    cases hp : partTy R 100 d.path with
    | some T => exact ⟨T, rfl⟩
    | none => simp [hp] at hty
  rw [List.append_assoc] at hval ⊢
  have hval' := partVal_append hbs (partTy_vars hT)
    (partTy_eval hO hTW (solution_vars hsol hbs) _ _ _ hT) _ hval
  obtain ⟨h1, h2⟩ := hparts _ (by
    have := (forall₂_zipBinds hnd hlen).imp (S := fun w x =>
        lookup_var (bs ++ (zipBinds (d.vars.map Prod.fst) xs ++ cs')) w = .Ok x) fun w y ⟨hw, hl⟩ => by
      rw [lookup_append_of_ne (keys_bind_all hbs w (hfr w hw).1)]
      exact lookup_append_of_ok hl
    exact List.forall₂_map_left_iff.mp this) v hval'
  exact ⟨h1, h2⟩

theorem addParts_cons (R : InputRead) (d : PartDef) (ds : List PartDef) :
    R.addParts (d :: ds) = (R.addPart d).addParts ds := rfl

theorem addParts_same : ∀ (ds : List PartDef) (R : InputRead),
    (R.addParts ds).program = R.program ∧ (R.addParts ds).total = R.total ∧
      (R.addParts ds).ctors = R.ctors ∧ (R.addParts ds).sorts = R.sorts ∧
      (R.addParts ds).extEq = R.extEq
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | d :: ds, R => addParts_same ds (R.addPart d)

/-- Every solution of `R` extends to a solution of `R` extended by the parts of definitions of
`partsCheck`, where the variables have the parts, whatever other variables are bound. -/
theorem inputSolution_addParts (hO : O.Sound) : ∀ (ds : List PartDef) {R : InputRead}
    [KeepsAdmitted O R.program],
    O.TypingWF R.program → (R.exact = false → O.NoOpaque R.program) → partsCheck R ds = true →
    ∀ {vs : List Value}, InputSolution O R vs → ∀ {bs : List Binding},
    bind_all (R.vars.map Prod.fst) vs = .Ok bs →
    ∃ xs cs, InputSolution O (R.addParts ds) (vs ++ xs) ∧
      bind_all ((R.addParts ds).vars.map Prod.fst) (vs ++ xs) = .Ok (bs ++ cs) ∧
      ∀ d ∈ ds, ∀ cs', PartAt O R (bs ++ cs ++ cs') d
  | [], _, _, _, _, _, vs, hsol, bs, hbs => ⟨[], [], by simpa [InputRead.addParts] using hsol,
      by simpa [InputRead.addParts] using hbs, fun _ h => by cases h⟩
  | d :: ds, R, hKA, hTW, hNF, hc, vs, hsol, bs, hbs => by
    simp only [partsCheck, Bool.and_eq_true] at hc
    obtain ⟨xs, cs, h1, h2, h3⟩ := inputSolution_addPart hO hTW hNF hsol hbs hc.1
    have : KeepsAdmitted O (R.addPart d).program := hKA
    obtain ⟨ys, cs2, h4, h5, h6⟩ := inputSolution_addParts hO ds (R := R.addPart d) hTW hNF hc.2 h1 h2
    refine ⟨xs ++ ys, cs ++ cs2, by rw [addParts_cons, ← List.append_assoc]; exact h4,
      by rw [addParts_cons, ← List.append_assoc, ← List.append_assoc]; exact h5, fun d' hd cs' => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · have := h3 (cs2 ++ cs')
      simpa only [List.append_assoc] using this
    · have := partAt_vars (R' := R) rfl rfl rfl (h6 d' hd cs')
      simpa only [List.append_assoc] using this

/-! ## The theorem through the parts and the witnesses -/

theorem addParts_interps (is : List Interpretation) : ∀ (ds : List PartDef) (R : InputRead),
    ({ R with interps := is }).addParts ds = { R.addParts ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => addParts_interps is ds (R.addPart d)

theorem interpsOk_addParts : ∀ (ds : List PartDef) {R : InputRead},
    InterpsOk O R → InterpsOk O (R.addParts ds)
  | [], _, h => h
  | d :: ds, R, h => interpsOk_addParts ds (R := R.addPart d) ⟨h.typed, h.fit, h.noOpaque, h.lams, h.consts⟩

theorem addParts_len : ∀ (ds : List PartDef) (R : InputRead),
    R.vars.length ≤ (R.addParts ds).vars.length
  | [], _ => Nat.le_refl _
  | d :: ds, R => Nat.le_trans (by simp [InputRead.addPart, InputRead.addVars])
      (addParts_len ds (R.addPart d))

theorem addParts_take {n : Nat} : ∀ (ds : List PartDef) (R : InputRead), n ≤ R.vars.length →
    (R.addParts ds).vars.take n = R.vars.take n
  | [], _, _ => rfl
  | d :: ds, R, h => (addParts_take ds (R.addPart d)
      (h.trans (addParts_len [d] R))).trans (by
      simp only [InputRead.addPart, InputRead.addVars]; exact List.take_append_of_le_length h)

theorem addParts_fields : ∀ (ds : List PartDef) (R : InputRead),
    (R.addParts ds).unintTys = R.unintTys ∧ (R.addParts ds).interps = R.interps ∧
      (R.addParts ds).funTys = R.funTys
  | [], _ => ⟨rfl, rfl, rfl⟩
  | d :: ds, R => addParts_fields ds (R.addPart d)

theorem partTy_interps (is : List Interpretation) (R : InputRead) : ∀ (n : Nat) (p : Expr),
    partTy { R with interps := is } n p = partTy R n p
  | 0, _ => rfl
  | n + 1, p => by
    have ih : partTy { R with interps := is } n = partTy R n := by
      funext p; exact partTy_interps is R n p
    unfold partTy
    simp only [ih]
    unfold partSelTy plainOk InputRead.sorted
    rfl

theorem partsCheck_interps (is : List Interpretation) : ∀ (ds : List PartDef) (R : InputRead),
    partsCheck { R with interps := is } ds = partsCheck R ds
  | [], _ => rfl
  | d :: ds, R => by
    have h := partsCheck_interps is ds (R.addPart d)
    have h1 : partCheck { R with interps := is } d = partCheck R d := by
      unfold partCheck partTyOk
      simp only [partTy_interps]
      rfl
    simp only [partsCheck, h1, ← h]
    rfl

/-- The link `L` where the parts of the definitions `ds` are the variables of the query of the same
names. -/
def Link.addParts (L : Link) (ds : List PartDef) : Link :=
  { L with
    ρ := L.ρ ++ ds.flatMap fun d => d.vars.map fun p => (p.1, p.1)
    parts := ds }

/-- An input has no solution, whatever the interpretations of its uninterpreted functions, where
its extension by the parts of definitions of `partsCheck`, and then by the arguments of definitions
of `diffsCheckP`, has none whose values are the parts of the sets and maps and are where the
function values of the definitions differ if they do, where its function values are of `CallsTyped`. -/
theorem no_solution_withParts [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hEC : O.ExtCoherent)
    {R : InputRead} {L : Link} {ps : List PartDef} {ds : List DiffDef} {Qv : List Interpretation → Prop}
    (hps : partsCheck R ps = true) (hok : diffsCheckP (R.addParts ps) ds = true)
    (hL : L.parts = ps) (hn : L.outer ≤ R.vars.length)
    (h : ∀ (is : List Interpretation),
      InterpsOk O { (R.addParts ps).addVarsL ds with interps := is } →
      O.TypingWF { (R.addParts ps).addVarsL ds with interps := is }.program →
      KeepsAdmitted O { (R.addParts ps).addVarsL ds with interps := is }.program → Qv is →
      ∀ vs, WitFIn O { (R.addParts ps).addVarsL ds with interps := is } (L.addWits ds) vs →
        ¬ InputSolution O { (R.addParts ps).addVarsL ds with interps := is } vs)
    (hR : ByResults.on → ∀ (is : List Interpretation),
      InterpsOk O { R.addParts ps with interps := is } →
      O.TypingWF { R.addParts ps with interps := is }.program →
      KeepsAdmitted O { R.addParts ps with interps := is }.program →
      ResultsOk O { R.addParts ps with interps := is }.program) :
    ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      KeepsAdmitted O { R with interps := is }.program → Qv is →
      ∀ vs, InputRead.CallsTyped O { R with interps := is } L.outer
          (InputRead.bindsOf { R with interps := is } vs) →
        (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ L.lets,
            LetAt O ({ R with interps := is } : InputRead).program (bs ++ cs) p) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW hKA hq vs hcalls hlets hsol
  obtain ⟨-, bs, hbs, -⟩ := id hsol
  obtain ⟨xs, cs, h1, h2, h3⟩ := inputSolution_addParts hO ps (R := { R with interps := is }) hTW InterpsOk.noOpaque
    (by rw [partsCheck_interps]; exact hps) hsol hbs
  rw [addParts_interps] at h1 h2
  refine no_solution_withWits hO hRsp hEC (R := R.addParts ps) (L := L) hok
    (hn.trans (addParts_len ps R)) hR h is ?_ ?_ ?_ hq _ (fun bs' hbs' cs' d hd => ?_) ?_
    (fun bs' hbs' cs' p hp => ?_) h1
  · rw [← addParts_interps]; exact interpsOk_addParts ps hit
  · rw [← addParts_interps, (addParts_same ps _).1]; exact hTW
  · rw [← addParts_interps, (addParts_same ps _).1]; exact hKA
  · rw [h2] at hbs'
    cases hbs'
    rw [hL] at hd
    rw [← addParts_interps]
    exact partAt_vars (addParts_same ps _).1 (addParts_same ps _).2.2.1 (addParts_same ps _).2.2.2.1
      (h3 d hd cs')
  · rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    rw [bindsOf_eq h2, ← addParts_interps]
    obtain ⟨e1, e2, e3⟩ := addParts_fields ps { R with interps := is }
    exact callsTyped_vars (addParts_same ps _).1 (addParts_same ps _).2.1 e1 e2 e3
      (addParts_take ps { R with interps := is } hn) hbs hcalls
  · rw [h2] at hbs'
    cases hbs'
    rw [← addParts_interps, (addParts_same ps _).1, List.append_assoc]
    exact hlets bs hbs _ p hp

end

/-! ## The definitions of the parts that the query names -/

/-- The unfolded typings of sets and maps in the expression `e` of the query, those outside others
first: the expression that a set or a map is lowered to, with the definition that names its parts, of
the path and the types that `mk` gives. -/
def partsIn : Nat → Expr → List (Expr × (Expr → Ty → Option PartDef))
  | 0, _ => []
  | n + 1, e => (match e with
    | .IfExpr (.Equals q (.FiniteSet [] _)) (.BooleanLiteral true)
        (.Assume (.Equals _ (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e)) (.Variable rest))) _) =>
      [(q, fun p T => match T with
        | .SetType W => some (.set p e rest (stripRefs W))
        | _ => none)]
    | .IfExpr (.Equals q (.FiniteMap [] (.Variable d) _ _)) (.BooleanLiteral true)
        (.Assume (.Equals _ (.MapUpdated (.Variable rest) (.Variable k) (.Variable v))) _) =>
      [(q, fun p T => match T with
        | .MapType A B => some (.map p k v d rest (stripRefs A) (stripRefs B))
        | _ => none)]
    | _ => []) ++
    match e with
    | .And es | .Or es => es.flatMap (partsIn n)
    | .IfExpr a b c => partsIn n a ++ partsIn n b ++ partsIn n c
    | .Assume a b | .Implies a b | .Equals a b => partsIn n a ++ partsIn n b
    | .Not a => partsIn n a
    | _ => []

/-- The paths of the input that are lowered to the expression `q` of the query: variables, and
components and fields of the values of the paths that the expression that `q` selects from is the
lowering of. -/
def pathsOf (R : InputRead) (L : Link) : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, q =>
    let below (a : Expr) : List Expr := (pathsOf R L n a).flatMap fun p =>
      match (partTy R 100 p).map stripRefs with
      | some (.TupleType ts) => (List.range ts.length).map fun i => .TupleSelect p (i + 1)
      | some (.ADTType s _) => (R.ctors.flatMap fun
          | .Constructor _ s' fs => if s' == s then fs.map paramName else []).eraseDups.map (.ADTSelector p)
      | _ => []
    let all : List Expr := match q with
      | .Variable _ => R.vars.map fun p => Expr.Variable p.1
      | .ADTSelector a _ | .TupleSelect a _ => below a
      | _ => []
    all.filter fun p =>
      (lower (L.sig R) (fun _ _ => none) 1000 (L.ctx R) p).any fun r => exprEq 1000 r.1 q

/-- The definitions of the parts that the query of `r` names, of the sets and maps of the input
other than the sets of integers that variables have the values of, whose parts `Link.sd` names. -/
def chooseParts (R : InputRead) (r : Inox.TermSteps) (L : Link) : List PartDef :=
  let step (ds : List PartDef) (g : Expr × (Expr → Ty → Option PartDef)) : List PartDef :=
    let R' := R.addParts ds
    match (pathsOf R' (L.addParts ds) 20 g.1).findSome? fun p =>
        ((partTy R' 100 p).map stripRefs).bind (g.2 p) with
    | some d => if partCheck R' d && !(match d with
        | .set (.Variable _) e _ .IntegerType => L.sd.any (·.2.1 == e)
        | _ => false) then ds ++ [d]
      else ds
    | none => ds
  takeParts R (((queryOf r.tuples (appIds r) r.query).flatMap (partsIn 100)).foldl step [])

theorem chooseParts_ok (R : InputRead) (r : Inox.TermSteps) (L : Link) :
    partsCheck R (chooseParts R r L) = true := takeParts_ok _ _

end Inox.Joined
