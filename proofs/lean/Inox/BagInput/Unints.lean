/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.SolutionAt
public import Inox.BagInput.FitPoly
public import Inox.EncodesCl
public import Inox.TypedEncodes
public import Inox.TypeParams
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
# The uninterpreted functions of a coverage at `sigOf C`

An uninterpreted function of the input has an interpretation, a body of its parameters. The
encoded input interprets the function as what the encoder makes of that body (`encInterps`), and
`unints_sigOf_plain` gives what `Funs` assumes of the uninterpreted functions without type parameters
at `sigOf C`: both programs interpret them, and the encoded body encodes the body (`enc_encodes`, at
`cl = true`, which gives the encoding at the totality of the signature, `Encodes.mono_cl`; the
functions aren't flat). It takes of the interpretations of the input that they are pure and typed
(`InterpsEncodable`).

Those with type parameters are interpreted at the encodings of all the type arguments at which the
input interprets them (`genInterps`, `lookup_genInterps`); `unints_sigOf_gen` (UnintsPoly.lean)
covers them, under `unintGenCheck` and `InterpsEncodableG`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The types of the parameters of a type of functions. -/
def paramTysOf : Ty → List Ty
  | .FunctionType Ts _ => Ts
  | .PiType ps _ => param_types ps
  | _ => []

/-- The type of the result of a type of functions. -/
def resTyOf : Ty → Ty
  | .FunctionType _ U => U
  | .PiType _ U => U
  | T => T

/-- A type of functions, dependent or not, without the refinements of its parameters and of its result. -/
theorem erase_arrow {T : Ty} {ts : List Ty} {u : Ty} (h : erase T = .FunctionType ts u) (hT : isArrow T = true) :
    erase_all (paramTysOf T) = ts ∧ erase (resTyOf T) = u := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;> simp only [erase, Ty.FunctionType.injEq] at h
  · exact h
  · exact ⟨by rw [paramTysOf, ← Encoded.erase_params_types]; exact h.1, h.2⟩

theorem arrow_erase {T : Ty} (hT : isArrow T = true) :
    erase T = .FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T)) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;> simp only [erase, paramTysOf, resTyOf]
  rw [← Encoded.erase_params_types]

/-- The types of the uninterpreted functions of the coverage, in the input, without refinements. -/
def inSigs (C : Coverage) (R0 : InputRead) : InterpSigs :=
  C.sig.unint.filterMap fun u => match unintTyOf R0 u.1 with
    | some T => if isArrow T then some (u.1, [], erase_all (paramTysOf T), erase (resTyOf T)) else none
    | none => none

/-- The context of the parameters `ps` of an interpretation of a function of type `T`. -/
def interpCtx (T : Ty) (ps : List Id) : List Param := zip_params ps (erase_all (paramTysOf T))

/-- The type parameters and the type of the uninterpreted function `f` of the input. -/
def unintTyAt (R0 : InputRead) (f : Id) : Option (List Id × Ty) :=
  (R0.unintTys.find? fun u => u.1 == f).map (·.2)

theorem unintTParams_ne_nil {C : Coverage} {f : Id} {xs : List Id} (h : unintTParams C f = some xs) : xs ≠ [] := by
  obtain ⟨e, -, hs⟩ := List.exists_of_findSome?_eq_some h
  split at hs
  · split at hs
    · split at hs
      · cases hs
      · next hne => cases hs; simpa using hne
    · cases hs
  · cases hs

theorem unintTyAt_mem {R0 : InputRead} {f : Id} {xs : List Id} {T : Ty} (h : unintTyAt R0 f = some (xs, T)) :
    (f, xs, T) ∈ R0.unintTys := by
  simp only [unintTyAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, xs', T'⟩, hf, he⟩ := h
  cases he
  have := List.find?_some hf
  simp only [beq_iff_eq] at this
  subst this
  exact List.mem_of_find?_eq_some hf

/-- An uninterpreted function `f` with the type parameters `xs` in the coverage: the input declares
it first with these type parameters, at a type of functions whose bags are of elements of the
coverage where they mention them (`bagsIn`), and the entry of the coverage at the elements of `xs`
has the kinds of the types of its parameters and of its result. The functions that the checker adds
to the encoded input (merges, `walk` and `drop`) are others, and the signature is as `polyOk` asks. -/
def unintGenCheck (C : Coverage) (R0 : InputRead) (f : Id) (xs : List Id) : Bool :=
  polyOk C && (C.plain.sig.merge.all fun m => m.2 != f) && (C.plain.sig.drop.all fun d => d.1 != f && d.2 != f) &&
  match unintTyAt R0 f with
  | some (xs', T) => decide (xs' = xs) && isArrow T && declared_type R0.sorts (erase T) &&
      bagsInL C xs (erase_all (paramTysOf T)) &&
      bagsIn C xs (erase (resTyOf T)) &&
      match tparamElems C f xs with
      | some js => match C.sig.sig.unint f js, pkinds C [] (erase_all (paramTysOf T)), pkind C [] (erase (resTyOf T)) with
        | some (ks, k), some ks', some k' => kindsEq ks ks' && kindEq k k'
        | _, _, _ => false
      | none => false
  | none => false

/-- The uninterpreted functions of the coverage aren't flat. Those without type parameters are at
no elements, and have the kinds of the types of their parameters and of their results in the input;
those with type parameters are as `unintGenCheck` asks, at elements of types without the
datatypes of the encoder. -/
def unintsAtCheck (C : Coverage) (R0 : InputRead) : Bool :=
  C.sig.unint.all fun (f, is, ks, k) => !C.sig.flat.contains (f, is) &&
    match unintTParams C f with
    | some xs => unintGenCheck C R0 f xs && noBags C.names (is.map (elemTy C.elems))
    | none => is.isEmpty &&
      match unintTyOf R0 f with
      | some T => match pkinds C [] (erase_all (paramTysOf T)), pkind C [] (erase (resTyOf T)) with
        | some ks', some k' => kindsEq ks ks' && kindEq k k'
        | _, _ => false
      | none => false

/-- The interpretation of an uninterpreted function of the type `T`, of the parameters `ps` and the
body `b`, is one that the encoder covers with the instances `gt`: the body is pure (`pure_expr`), or has
no lambdas, such as a body with quantifiers, whose closure the oracle lists by itself (`interpLamsWith`),
type checks without type bindings at the type of the result of the function, in the context of its
parameters, and is one that the encoder covers (`gapFree`, `bagsOk`). -/
def InterpEncodable (C : Coverage) (R0 : InputRead) (T : Ty) (ps : List Id) (b : Expr)
    (gt : List Inst) : Prop :=
  instances_ok R0.program gt gt = true ∧
    (pure_expr R0.sorts b = true ∨ Inox.Encoded.anyE Inox.Encoded.isLam (fun _ => false) b = false) ∧
    type_of R0.program gt [] (interpCtx T ps) b = some (erase (resTyOf T)) ∧
    gapFree C.names (K_of C) b = true ∧ bagsOk (K_of C) R0.program gt [] (interpCtx T ps) b = true

/-- **The interpretations of the input whose bodies aren't pure are ones that the encoder of the coverage
covers**: their bodies have no lambdas, and, where they type check at the type of the result of a function
in the context of their parameters, the encoder takes them (`gapFree`, `bagsOk`): their quantifiers range over
types of `qParamOkOf`, and the operands of their propositions have truths (`truthOk`), and they mention no type
parameters and are of uninterpreted functions without type parameters. Pure bodies need
nothing: the encoder covers them where they type check (`interp_enc_body`). -/
def InterpsQuantOk (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f us ps pts r b, Interpretation.Interpretation f us ps pts r b ∈ R0.interps → pure_expr R0.sorts b = false →
    Inox.Encoded.anyE Inox.Encoded.isLam (fun _ => false) b = false ∧ gapFree C.names (K_of C) b = true ∧
      (∀ gt T, instances_ok R0.program gt gt = true →
        type_of R0.program gt [] (interpCtx T ps) b = some (erase (resTyOf T)) →
        bagsOk (K_of C) R0.program gt [] (interpCtx T ps) b = true) ∧
      Inox.Encoded.noTPs pts = true ∧ Inox.Encoded.noTPE b = true ∧ us = []

/-- **The interpretations of the uninterpreted functions of the coverage are pure and typed**: each
uninterpreted function of the coverage has an interpretation that the encoder covers, with some
instances (`InterpEncodable`). -/
def InterpsEncodable (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f is ks k, (f, is, ks, k) ∈ C.sig.unint → ∀ T, unintTyOf R0 f = some T →
    ∃ ps pts r b gt, lookup_interpretation R0.interps f [] = .Ok (.Interpretation f [] ps pts r b) ∧
      ids_fit_exactly ps (paramTysOf T) = true ∧ InterpEncodable C R0 T ps b gt

open Classical in
/-- Instances with which the encoder covers an interpretation, where there are some. -/
noncomputable def interpInsts (C : Coverage) (R0 : InputRead) (T : Ty) (ps : List Id) (b : Expr) :
    List Inst :=
  if h : ∃ gt, InterpEncodable C R0 T ps b gt then h.choose else []

theorem interpInsts_spec {C : Coverage} {R0 : InputRead} {T : Ty} {ps : List Id} {b : Expr}
    {gt : List Inst} (h : InterpEncodable C R0 T ps b gt) :
    InterpEncodable C R0 T ps b (interpInsts C R0 T ps b) := by
  have h' : ∃ gt, InterpEncodable C R0 T ps b gt := ⟨gt, h⟩
  rw [interpInsts, dite_eq_left h']; exact h'.choose_spec

/-- The body of the interpretation of the uninterpreted function `f` in the input. -/
noncomputable def inBody (R0 : InputRead) (f : Id) : Expr :=
  match lookup_interpretation R0.interps f [] with
  | .Ok (.Interpretation _ _ _ _ _ c) => c
  | _ => .Error

/-- The interpretation of the uninterpreted function `f` in the encoded input: what the encoder
makes of its interpretation in the input. -/
noncomputable def encInterp (C : Coverage) (R0 : InputRead) (f : Id) : Option Interpretation :=
  match lookup_interpretation R0.interps f [], unintTyOf R0 f with
  | .Ok (.Interpretation _ _ ps _ _ b), some T =>
    some (.Interpretation f [] ps (encTys C.names (erase_all (paramTysOf T))) (encTy C.names (erase (resTyOf T)))
      (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T ps b) [] (interpCtx T ps) b))
  | _, _ => none

/-- The type arguments `tps` of the uninterpreted function `f` are the types of the elements of an entry
of `f` in `sigOf C`. -/
def ElemArgs (C : Coverage) (f : Id) (tps : List Ty) : Prop :=
  ∃ is : List Nat, tps = is.map (elemsAt C) ∧ ((sigOf C).unint f is).isSome = true

open Classical in
/-- Whether the encoded input interprets the uninterpreted function `f` with type parameters at the
encodings of the type arguments `tps`: `f` is one of the coverage with type parameters
(`unintTParams`), `tps` are as many as its type parameters in the input, and have no types of the
encoder, so that their encodings are distinct, and they are the types of elements of an entry of `f` in
`sigOf C` (`ElemArgs`), where the encoder relates the values of their bags. -/
noncomputable def genKeep (C : Coverage) (R0 : InputRead) (f : Id) (tps : List Ty) : Bool :=
  (unintTParams C f).isSome && match unintTyAt R0 f with
    | some (xs, _) => !xs.isEmpty && xs.length == tps.length && noBags C.names tps && decide (ElemArgs C f tps)
    | none => false

theorem genKeep_spec {C : Coverage} {R0 : InputRead} {f : Id} {tps : List Ty} (h : genKeep C R0 f tps = true) :
    ∃ xs ys T, unintTParams C f = some ys ∧ unintTyAt R0 f = some (xs, T) ∧ xs ≠ [] ∧ xs.length = tps.length ∧
      noBags C.names tps = true ∧ ElemArgs C f tps := by
  unfold genKeep at h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨ys, hys⟩, h⟩ := h
  split at h
  · next xs T hT =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hxs, hl⟩, hnb⟩, he⟩ := h
    exact ⟨xs, ys, T, hys, hT, hxs, hl, hnb, he⟩
  · cases h

theorem genKeep_of {C : Coverage} {R0 : InputRead} {f : Id} {tps : List Ty} {xs : List Id} {T : Ty}
    (hu : (unintTParams C f).isSome = true) (hT : unintTyAt R0 f = some (xs, T)) (hxs : xs ≠ [])
    (hl : xs.length = tps.length) (hnb : noBags C.names tps = true) (he : ElemArgs C f tps) :
    genKeep C R0 f tps = true := by
  simp only [genKeep, hu, hT, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨hxs, hl⟩, hnb⟩, he⟩

/-- **The interpretations of the uninterpreted functions with type parameters are pure and typed**: each
interpretation of the input of such a function at type arguments that the encoder interprets it at
(`genKeep`) is one that the encoder covers, at the type of the function at these, with some instances,
its parameters fit the types of the parameters of the function there, and these are declared. -/
def InterpsEncodableG (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f xs T tps ps pts r b, unintTParams C f = some xs → unintTyAt R0 f = some (xs, T) → genKeep C R0 f tps = true →
    Interpretation.Interpretation f tps ps pts r b ∈ R0.interps →
      ids_fit_exactly ps (paramTysOf (tyAt (xs.zip tps) T)) = true ∧
        declared_types R0.sorts (erase_all (paramTysOf (tyAt (xs.zip tps) T))) = true ∧
        ∃ gt, InterpEncodable C R0 (tyAt (xs.zip tps) T) ps b gt

/-- What the encoder makes of an interpretation of the parameters `ps` and the body `b` of the
uninterpreted function `f` with type parameters at the type arguments `tps`: an interpretation at
their encodings, of the encodings of the types of the function at `tps`. -/
noncomputable def encGen (C : Coverage) (R0 : InputRead) (f : Id) (tps : List Ty) (ps : List Id) (b : Expr) :
    Option Interpretation :=
  match unintTyAt R0 f with
  | some (xs, T) =>
    some (.Interpretation f (encTys C.names tps) ps
      (encTys C.names (erase_all (paramTysOf (tyAt (xs.zip tps) T))))
      (encTy C.names (erase (resTyOf (tyAt (xs.zip tps) T))))
      (encLamBody C.names (K_of C) R0.program (interpInsts C R0 (tyAt (xs.zip tps) T) ps b) []
        (interpCtx (tyAt (xs.zip tps) T) ps) b))
  | none => none

/-- The encoding of an interpretation of the input of an uninterpreted function with type parameters. -/
noncomputable def encInterpG (C : Coverage) (R0 : InputRead) : Interpretation → Option Interpretation
  | .Interpretation f tps ps _ _ b => if genKeep C R0 f tps then encGen C R0 f tps ps b else none

/-- The encodings of the interpretations of the input of uninterpreted functions with type parameters,
at all their type arguments. -/
noncomputable def genInterps (C : Coverage) (R0 : InputRead) : List Interpretation :=
  R0.interps.filterMap (encInterpG C R0)

/-- The interpretations of the uninterpreted functions of the coverage in the encoded input: those
without type parameters, and those with type parameters at all type arguments that the input
interprets them at. -/
noncomputable def encInterps (C : Coverage) (R0 : InputRead) : List Interpretation :=
  (C.sig.unint.filterMap fun u => encInterp C R0 u.1) ++ genInterps C R0

theorem encGen_spec {C : Coverage} {R0 : InputRead} {f g : Id} {tps us : List Ty} {ps qs : List Id} {b c : Expr}
    {pts : List Ty} {r : Ty} (h : encGen C R0 f tps ps b = some (.Interpretation g us qs pts r c)) :
    g = f ∧ us = encTys C.names tps ∧ qs = ps := by
  unfold encGen at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem encGen_isSome {C : Coverage} {R0 : InputRead} {f : Id} {tps : List Ty} (h : genKeep C R0 f tps = true)
    (ps : List Id) (b : Expr) : ∃ i, encGen C R0 f tps ps b = some i := by
  unfold genKeep at h
  unfold encGen
  split at h
  · simp
  · simp at h

/-- **The interpretations of the encoded input of an uninterpreted function with type parameters** are
the encodings of the first of the input at the same type arguments. -/
theorem lookup_genInterps {C : Coverage} {R0 : InputRead} {f : Id} {tps : List Ty} (hk : genKeep C R0 f tps = true) :
    ∀ (is : List Interpretation),
      (∀ g us ps pts r b, lookup_interpretation is f tps = .Ok (.Interpretation g us ps pts r b) →
        ∃ i, encGen C R0 f tps ps b = some i ∧
          lookup_interpretation (is.filterMap (encInterpG C R0)) f (encTys C.names tps) = .Ok i) ∧
      (lookup_interpretation is f tps = .Stuck →
        lookup_interpretation (is.filterMap (encInterpG C R0)) f (encTys C.names tps) = .Stuck)
  | [] => by
    refine ⟨fun _ _ _ _ _ _ h => ?_, fun _ => rfl⟩
    simp [lookup_interpretation] at h
  | .Interpretation g us ps pts r b :: is => by
    obtain ⟨ih1, ih2⟩ := lookup_genInterps hk is
    by_cases e : f = g ∧ tps = us
    · obtain ⟨e1, e2⟩ := e
      subst g us
      obtain ⟨i, hi⟩ := encGen_isSome hk ps b
      have hi' := hi
      obtain ⟨g', us', qs, pts', r', c⟩ := i
      obtain ⟨e1, e2, e3⟩ := encGen_spec hi'
      subst g' us' qs
      have hd : lookup_interpretation (.Interpretation f tps ps pts r b :: is) f tps =
          .Ok (.Interpretation f tps ps pts r b) := by
        rw [lookup_interpretation, dite_eq_left ⟨rfl, rfl⟩]
      refine ⟨fun g1 us1 ps1 pts1 r1 b1 h => ?_, fun h => by rw [hd] at h; cases h⟩
      rw [hd] at h
      cases h
      refine ⟨_, hi, ?_⟩
      simp only [List.filterMap_cons, encInterpG, hk, ↓reduceIte, hi]
      rw [lookup_interpretation, dite_eq_left ⟨rfl, rfl⟩]
    · have hd : lookup_interpretation (.Interpretation g us ps pts r b :: is) f tps = lookup_interpretation is f tps := by
        rw [lookup_interpretation, dite_eq_right e]
      have hskip : lookup_interpretation ((Interpretation.Interpretation g us ps pts r b :: is).filterMap (encInterpG C R0))
          f (encTys C.names tps) = lookup_interpretation (is.filterMap (encInterpG C R0)) f (encTys C.names tps) := by
        rw [List.filterMap_cons]
        split
        · rfl
        · next j hj =>
          obtain ⟨g', us', qs, pts', r', c⟩ := j
          simp only [encInterpG] at hj
          split at hj
          · next hk' =>
            obtain ⟨e1, e2, e3⟩ := encGen_spec hj
            subst g' us' qs
            rw [lookup_interpretation, dite_eq_right]
            rintro ⟨e1, e2⟩
            refine e ⟨e1, encTys_inj ?_ ?_ e2⟩
            · exact (genKeep_spec hk).choose_spec.choose_spec.choose_spec.2.2.2.2.1
            · exact (genKeep_spec hk').choose_spec.choose_spec.choose_spec.2.2.2.2.1
          · cases hj
      rw [hd, hskip]
      exact ⟨ih1, ih2⟩

/-- An interpretation of `genInterps` is one of a function of the coverage at encodings of type arguments. -/
theorem mem_genInterps {C : Coverage} {R0 : InputRead} {i : Interpretation} (hm : i ∈ genInterps C R0) :
    ∃ f tps ps pts r b, i = .Interpretation f (encTys C.names tps) ps pts r b ∧ genKeep C R0 f tps = true ∧
      ∃ e ∈ C.sig.unint, e.1 = f := by
  obtain ⟨⟨f, tps, ps0, pts0, r0, b0⟩, -, he⟩ := List.mem_filterMap.1 hm
  simp only [encInterpG] at he
  split at he
  · next hk =>
    obtain ⟨g, us, qs, pts, r, c⟩ := i
    obtain ⟨e1, e2, e3⟩ := encGen_spec he
    subst g us qs
    refine ⟨f, tps, ps0, pts, r, c, rfl, hk, ?_⟩
    obtain ⟨-, ys, -, hxs, -⟩ := genKeep_spec hk
    exact unintTParams_mem hxs
  · cases he

/-- A coverage without uninterpreted functions with type parameters has no interpretations of these. -/
theorem genInterps_nil_tp {C : Coverage} {R0 : InputRead} (h : ∀ f, unintTParams C f = none) :
    genInterps C R0 = [] := by
  refine List.filterMap_eq_nil_iff.2 fun i _ => ?_
  obtain ⟨f, tps, ps, pts, r, b⟩ := i
  simp [encInterpG, genKeep, h f]

/-- An input whose uninterpreted functions have no type parameters has no interpretations of these. -/
theorem genInterps_nil {C : Coverage} {R0 : InputRead} (h : ∀ f xs T, unintTyAt R0 f = some (xs, T) → xs = []) :
    genInterps C R0 = [] := by
  refine List.filterMap_eq_nil_iff.2 fun i _ => ?_
  obtain ⟨f, tps, ps, pts, r, b⟩ := i
  simp only [encInterpG]
  split
  · next hk =>
    exfalso
    obtain ⟨xs, -, T, -, hT, hxs, -⟩ := genKeep_spec hk
    exact hxs (h f xs T hT)
  · rfl

theorem ctxKinds_zip (K : EncCfg) : ∀ (ps : List Id) (ts : List Ty) (x : Id),
    ctxKinds K (zip_params ps ts) x = (ps.zip (kindsOf K ts)).lookup x
  | [], _, x => by simp [ctxKinds, zip_params, ctx_type]
  | _ :: _, [], x => by simp [ctxKinds, zip_params, ctx_type, kindsOf]
  | p :: ps, t :: ts, x => by
    have ih := ctxKinds_zip K ps ts x
    simp only [ctxKinds] at ih ⊢
    simp only [zip_params, ctx_type, kindsOf, List.zip_cons_cons, List.lookup]
    by_cases hx : x = p
    · subst hx; simp
    · simp only [hx, ↓reduceDIte]
      have : (x == p) = false := by simpa using hx
      simp only [this]
      exact ih

/-- The entries of `sigOf C` of an uninterpreted function without type parameters are those of the coverage. -/
theorem sigOf_unint_plain {C : Coverage} {f : Id} (hu : unintTParams C f = none) (is : List Nat) :
    (sigOf C).unint f is = C.sig.sig.unint f is := by
  rw [sigOf_unint, polyUnint_none hu, Option.or_none]

/-- A coverage whose uninterpreted functions are at no elements has none with type parameters. -/
theorem unintTParams_nil {C : Coverage} (h : ∀ e ∈ C.sig.unint, e.2.1 = []) (f : Id) : unintTParams C f = none := by
  unfold unintTParams
  refine List.findSome?_eq_none_iff.2 fun e he => ?_
  simp [h e he]

section
variable {O : Oracle} {C : Coverage} {R0 : InputRead}

/-- **What `Funs` assumes of the uninterpreted functions without type parameters at `sigOf C`**, where
the checks hold, the interpretations of the input are pure and typed (`InterpsEncodable`), and the
encoded program `P` interprets the functions as bodies that the encoding `encInterp` of the body of the
input encodes as. -/
theorem unints_sigOf_plain' (hFA : FitAll C R0)
    (hc : unintsAtCheck C R0 = true)
    (hE : InterpsEncodable C R0) {P : Program}
    (hP : ∀ f ps pts r b', (∃ u ∈ C.sig.unint, u.1 = f) →
      encInterp C R0 f = some (.Interpretation f [] ps pts r b') → ∃ b'', InterpIn f [] ps b'' P ∧
        ∀ b ks k, inBody R0 f = b → (∀ T, unintTyOf R0 f = some T →
            pkinds C [] (erase_all (paramTysOf T)) = some ks ∧ pkind C [] (erase (resTyOf T)) = some k) →
          Encodes C.names (sigOf C) (teOf C) true (fun x => (ps.zip ks).lookup x) b b' k false →
          Encodes C.names (sigOf C) (teOf C) true (fun x => (ps.zip ks).lookup x) b b'' k false)
    {f : Id} {is : List Nat} {ks : List Kind} {k : Kind} (hn : unintTParams C f = none)
    (hu : (sigOf C).unint f is = some (ks, k)) : UnintAt C R0.program P (elemsAt C) f is ks k := by
  rw [sigOf_unint_plain hn] at hu
  have hm : (f, is, ks, k) ∈ C.sig.unint := entryAt_mem hu
  have hck := List.all_eq_true.1 hc _ hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨hfl, hck⟩ := hck
  rw [hn] at hck
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hck
  obtain ⟨rfl, hck⟩ := hck
  split at hck
  · next T hT =>
    split at hck
    · next ks' k' hks hk =>
      simp only [Bool.and_eq_true] at hck
      obtain ⟨hks', hk'⟩ := hck
      cases kindsEq_eq hks'
      cases kindEq_eq hk'
      obtain ⟨ps, pts, r, b, gt, hl, -, hE⟩ := hE f [] ks k hm T hT
      obtain ⟨hgt, -, hty, hg, hbo⟩ := interpInsts_spec hE
      have hF := hFA _ hgt
      have he := enc_encodes_ctx hF hty hg hbo
      replace he := encLamBody_encodes hF hty hg he
      rw [pkind_kind C _ _ hk] at he
      have hΓ : ctxKinds (K_of C) (interpCtx T ps) = fun x => (ps.zip ks).lookup x := by
        funext x
        rw [interpCtx, ctxKinds_zip, pkinds_kind C _ _ hks]
      rw [hΓ] at he
      obtain ⟨b'', hin, htr⟩ := hP f ps (encTys C.names (erase_all (paramTysOf T))) (encTy C.names (erase (resTyOf T)))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T ps b) [] (interpCtx T ps) b) ⟨_, hm, rfl⟩
        (by simp only [encInterp, hl, hT])
      refine .inl ⟨teOf C, ps, b, b'', ⟨_, _, hl⟩, hin, ?_, ?_⟩
      · have hfl' : (sigOf C).flat f [] = false := by
          simpa [sigOf, CSig.sig] using hfl
        rw [hfl']
        exact (htr b ks k (by simp only [inBody, hl]) (fun T' hT' => by
          rw [hT] at hT'; cases hT'; exact ⟨hks, hk⟩) he).mono_cl fun _ => rfl
      · intro O hO
        exact ⟨fun i T' h => by rw [Inox.Bridge.resolve_empty hO T']; exact h.1,
          fun i T' h hq => by rw [Inox.Bridge.resolve_empty hO T']; exact h.2 hq⟩
    · cases hck
  · cases hck


/-- **What `Funs` assumes of the uninterpreted functions without type parameters at `sigOf C`**, where
the encoded program `P` interprets the functions as `encInterp`. -/
theorem unints_sigOf_plain (hFA : FitAll C R0)
    (hc : unintsAtCheck C R0 = true)
    (hE : InterpsEncodable C R0) {P : Program}
    (hP : ∀ f ps pts r b', (∃ u ∈ C.sig.unint, u.1 = f) →
      encInterp C R0 f = some (.Interpretation f [] ps pts r b') → InterpIn f [] ps b' P)
    {f : Id} {is : List Nat} {ks : List Kind} {k : Kind} (hn : unintTParams C f = none)
    (hu : (sigOf C).unint f is = some (ks, k)) : UnintAt C R0.program P (elemsAt C) f is ks k :=
  unints_sigOf_plain' hFA hc hE (fun f ps pts r b' hu he => ⟨b', hP f ps pts r b' hu he, fun _ _ _ _ _ h => h⟩)
    hn hu

end

end Inox.BagInput
