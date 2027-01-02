/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.BagEqEv
public import Inox.BagInput.CheckInput
public import Inox.BagInput.TypedCerts
public import Inox.Joined.AdmitsTypedOf
public import Inox.Joined.EvalAdmitsOf
public import Inox.Joined.AsmsFixed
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
# Inputs whose variables are functions, through the encoding of their bags

`no_solution_of_varsOf` takes that evaluation keeps closures admissible in the input and in the encoded input.
`admCheck` computes what gives it: the bodies of both programs type
check generically, the certificate lists the lambdas of the encoded one, the types of the coverage are closed
under the unfolding of the semantics in both (`inPlainB`, `encPlainB`), and the equality of the bags of the
encoder type checks at its type parameter (`bagEqB`). `no_solution_of_admCheck` then only asks the oracle to
list the lambdas of programs, as that of the semantics does, and that the interpretations of the input are typed,
of the declared types, with pure bodies. Where some types of functions are of `exactFns`, the functions have to be
total and the oracle of the input has to admit the closures of its lambdas (`admitsTypedB`): the oracle of the encoded
input then only admits those of its own lambdas, besides the encodings.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The values of the types of `PrimTy` are typed alike by the semantics and by the bridge. -/
theorem hasTyOk_prim {ss : List ADTSort} : ∀ t, PrimTy t → HasTyOk ss t = true
  | _, .unit | _, .char | _, .real | _, .string | _, .rm => rfl
  | _, .bv hw => by simpa [HasTyOk] using hw
  | _, .fp hf => by simpa [HasTyOk] using hf

/-! ## The equality of the bags of the encoder -/

/-- The instances of the equality of the bags of the encoder at its type parameter. -/
def bagEqInsts (L : BagLink) (Re : InputRead) : List Inst :=
  (instsOf Re [(L.eq, [.TypeParameter L.N.T])]).filter isInstance

/-- Whether the equality of the bags of the encoder has an instance at its type parameter, whose bodies compare
values only at types of this parameter, and is of the shape that `bagEq_of_generic` takes. -/
def bagEqB (L : BagLink) (Re : InputRead) : Bool :=
  let P := Re.program
  let N := L.N
  let tree := Ty.ADTType N.bag [.TypeParameter N.T]
  relInstsOk P [] (bagEqInsts L Re) && TypeOfSubst.closedCheck P &&
    TypeOfSubst.bodiesF P (bagEqInsts L Re) (TypeOfSubst.kMaps (· == N.T) (· == N.T) fun _ => false) &&
    (bagEqInsts L Re).any (fun
      | .Instance g us _ _ => g == L.eq && tysEq us [.TypeParameter N.T]
      | .Interp .. | .Assumption .. => false) &&
    (match lookup_sort (pSs P) N.wbag with
      | .Ok (.Sort s [t] none (some g)) => s == N.wbag && t == N.T && g == L.eq
      | _ => false) &&
    (match lookup_fun (Joined.progFuns P) L.eq with
      | .Ok (.FunDef _ [x] _ pts r _) => x == N.T && tyEq (erase r) .BooleanType && tysEq (erase_all pts) [tree, tree]
      | _ => false) &&
    ((pCs P).all fun | .Constructor _ s fs => s != N.wbag || tysEq (erase_all (param_types fs)) [tree]) &&
    decide (N.bag ∈ eqSorts (pCs P) (pSs P) true) && Inox.Joined.sortArity (pSs P) N.bag [.TypeParameter N.T]

/-- `bagEqB` doesn't read the interpretations of the encoded input. -/
theorem bagEqB_interps (L : BagLink) (Re : InputRead) (js : List Interpretation) :
    bagEqB L { Re with interps := js } = bagEqB L Re := by
  unfold bagEqB
  simp only [InputRead.program, relInstsOk_interps (is := js) (js := Re.interps),
    bodiesF_interps (is := js) (js := Re.interps)]
  rfl

/-- **The equality of the bags of the encoder evaluates at every type of `cmpOkE`** where `bagEqB` holds. -/
theorem bagEq_of_check {L : BagLink} {Re : InputRead} (h : bagEqB L Re = true) :
    ∀ ts, (ts.all fun u => cmpOkE Re.program (erase u)) = true → erase_all ts = ts → ∀ c Fs,
      ctorTys (pCs Re.program) (pSs Re.program) L.N.wbag ts c = some Fs → EqEv Re.program L.N.wbag ts Fs := by
  simp only [bagEqB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  simp only [relInstsOk_def, sigInsts, List.map_nil, List.append_nil, Bool.and_eq_true] at h1
  obtain ⟨⟨g, us, ts0, u0⟩ | _ | _, hm, hg⟩ := List.any_eq_true.1 h4
  iterate 2 on_goal 2 => cases hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨rfl, hus⟩ := hg
  cases tysEq_eq hus
  refine bagEq_of_generic h1.2 h2 ⟨fun f us ts u hf => ?_, fun p s c hf => ?_⟩ h3 hm ?_ ?_ ?_ h8 h9
  · have := List.all_eq_true.1 h1.1 _ hf
    cases this
  · have := List.all_eq_true.1 h1.1 _ hf
    cases this
  · split at h5
    · next s t g hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h5
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
      exact hl
    · cases h5
  · intro nm xs ids pts r body hl
    rw [hl] at h6
    split at h6
    · next he =>
      cases he
      simp only [Bool.and_eq_true, beq_iff_eq] at h6
      obtain ⟨⟨rfl, hr⟩, hp⟩ := h6
      exact ⟨rfl, tyEq_eq hr, tysEq_eq hp⟩
    · cases h6
  · intro c c' fs hl
    have := List.all_eq_true.1 h7 _ (TypeOfSubst.lookup_ctor_mem hl)
    simp only [Bool.or_eq_true, bne_self_eq_false, Bool.false_eq_true, false_or] at this
    exact tysEq_eq this

/-! ## The check -/

/-- The instances of the equalities of the sorts of `Ad` that have one, and of the functions that they call. -/
def eqInsts (R : InputRead) (Ad : List (Id × List Ty)) : List Inst :=
  (instsOf R (Ad.filterMap fun a => match lookup_sort R.sorts a.1 with
    | .Ok (.Sort _ _ _ (some g)) => some (g, a.2)
    | _ => none)).filter isInstance

/-- The types of the functions that drop the keys of multiplicity 0, which the checker adds to the encoded input
without its declaring them: `walk` takes and gives the encoder's trees, and `drop` its bags, at any type of elements. -/
def dropSigs (C : Coverage) : Inox.Joined.USig := fun f =>
  let T := Ty.TypeParameter "T"
  match C.plain.sig.drop with
  | some (w, d) =>
    if f == w then (["T"], [.ADTType C.names.bag [T], .ADTType C.names.bag [T], .ADTType C.names.bag [T]],
      .ADTType C.names.bag [T])
    else if f == d then (["T"], [.ADTType C.names.wbag [T]], .ADTType C.names.wbag [T])
    else ([], [], .UnitType)
  | none => ([], [], .UnitType)

/-- The computed hypotheses of `no_solution_of_admCheck`, each with its name. -/
def admChecks (L : BagLink) (C : Coverage) (R0 Re : InputRead) : List (String × Bool) :=
  let G := eqInsts R0 (inAds C R0.program)
  let G' := eqInsts Re (encAds C Re.program)
  [("functions are total and the input admits its lambdas, if quantifiers or functions take functions",
      (exactFns C).isEmpty || Re.total && admitsTypedB R0 ((certLams C R0 ++ Inox.Joined.constLamsOf (R0.simps.map Prod.fst)).map fun
        | .LambdaEntry ps b ctx => (ps, b, ctx))),
    ("the names of the encoder are those of the coverage", L.N.wbag == C.names.wbag),
    ("the bodies of the functions of the input type check generically", genericB R0),
    ("the bodies of the functions of the encoded input type check generically", genericB Re),
    ("the lambdas of the input are read from its functions", bodiesGeneric R0),
    ("the lambdas of the functions of the encoded input are those of the certificate", lamsListedB Re (funLamsC Re)),
    ("the uninterpreted functions of the encoded input are of the types that it declares",
      sigsDeclX Re (dropSigs C) (encSigs C R0 Re)),
    ("the instances of the equalities of the input are typed", relInstsOk R0.program (inSigs C R0) G),
    ("the instances of the equalities of the encoded input are typed",
      relInstsOk Re.program (encSigs C R0 Re) G'),
    ("the types of the input are closed under the semantics", inPlainB C R0 (G ++ sigInsts (inSigs C R0))),
    ("the types of the encoded input are closed under the semantics",
      encPlainB C Re (G' ++ sigInsts (encSigs C R0 Re))),
    ("the equality of the bags of the encoder is typed at any type", bagEqB L Re),
    ("the functions of the encoded input assume nothing about function values", asmsFixed Re.program)]

/-- Whether evaluation keeps closures admissible in the input and in the encoded input, where functions are total or
the coverage has no types of functions of `exactFns`. -/
def admCheck (L : BagLink) (C : Coverage) (R0 Re : InputRead) : Bool :=
  (admChecks L C R0 Re).all (·.2)

/-- `admCheck` doesn't read the interpretations of the input. -/
theorem admCheck_interps (L : BagLink) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) :
    admCheck L C { R0 with interps := is } Re = admCheck L C R0 Re := by
  have h : ∀ U G, relInstsOk ({ R0 with interps := is } : InputRead).program U G = relInstsOk R0.program U G :=
    fun U G => relInstsOk_interps U G
  have ha : inAds C ({ R0 with interps := is } : InputRead).program = inAds C R0.program := rfl
  simp only [admCheck, admChecks, h, ha]
  rfl

/-- `admCheck` doesn't read the interpretations of the encoded input. -/
theorem admCheck_interps_enc (L : BagLink) (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) :
    admCheck L C R0 { Re with interps := js } = admCheck L C R0 Re := by
  have h : ∀ U G, relInstsOk ({ Re with interps := js } : InputRead).program U G = relInstsOk Re.program U G :=
    fun U G => relInstsOk_interps U G
  have ha : encAds C ({ Re with interps := js } : InputRead).program = encAds C Re.program := rfl
  have hf : asmsFixed ({ Re with interps := js } : InputRead).program = asmsFixed Re.program :=
    rfl
  simp only [admCheck, admChecks, h, ha, hf, bagEqB_interps]
  rfl

/-- The contracts of the encoded input `Re` that `unintInterpsCheck` accepts, at the coverage that `coverCheck`
accepts first, as `varsOf` tries them. -/
def varsContracts (certificate : Logos.Sexp) (R0 Re : InputRead) : List Contract :=
  match linkOf (encoderSymbols certificate "bags") Re with
  | some L =>
    ([false, true].findSome? fun quants =>
      coversFirst (Inox.Input.readInput (unintsAsVars certificate) (some L.N)).withGenerics fun C0 =>
        let C := varsCover C0 R0 Re quants
        let cs := Re.contracts.filter
          (keepContract C R0 Re (some (resultBaseCheck C (dataSorts C R0.program Re.program))))
        if coverCheck L C R0 (withMerges C { Re with contracts := cs }) then some cs else none).getD []
  | none => Re.contracts

/-- The interpretations of an input that are those of merges have pure bodies. -/
theorem interpsPure_of_merges {wide : Ty → Bool} {R : InputRead} {is : List Interpretation}
    (h : MergeTyped.mergesOnlyCheck wide R is = true) :
    InterpsPure ({ R with interps := is } : InputRead).program := by
  intro f us qs pts r body hm
  simp only [MergeTyped.mergesOnlyCheck, MergeTyped.mergesTypedCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨m, a, c, -, rfl, -⟩ := MergeTyped.mergeInterpOk_spec (h.2 _ hm).1
  refine ⟨by simp [MergeTyped.mergeBody, pure_expr], fun ⟨_, _, _, _, _, _, hl⟩ => ?_⟩
  have h := noLam_sound hl 3
  cases h

/-! ## The types of the uninterpreted functions -/

/-- Where the interpretations of an input are of the types that it declares for its uninterpreted functions, which
have no type parameters and are interpreted, any types that fit the interpretations are the declared ones. -/
theorem sigAgree_of_declared {O : Oracle} {C : Coverage} {R0 : InputRead} (hud : unintDeclCheck C R0 = true)
    (hid : InterpsDeclared R0) (hit : InputRead.InterpsTyped O R0) {S : USig} (hS : SigsOk R0.program S) :
    R0.SigAgree S := by
  intro f hf us hl
  obtain ⟨⟨f', tparams, T⟩, hfd⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (List.any_eq_true.1 hf))
  have hm := List.mem_of_find?_eq_some hfd
  have hf' := List.find?_some hfd
  simp only [beq_iff_eq] at hf'
  subst hf'
  obtain ⟨rfl, hT, hu, -⟩ := unintDeclCheck_spec hud hm
  have hD : R0.declSig f' = ([], paramTysOf T, resTyOf T) := by
    unfold InputRead.declSig
    rw [hfd]
    cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;> rfl
  rw [hD] at hl ⊢
  cases us with
  | cons => simp at hl
  | nil =>
    obtain ⟨ps, pts, r, b, hi⟩ := hit.2.1 f' T hm
    obtain ⟨tparams', T', hm', hlen, e1, e2⟩ := hid _ _ _ _ _ _ hi
    obtain ⟨rfl, -, hu', -⟩ := unintDeclCheck_spec hud hm'
    rw [hu] at hu'
    cases hu'
    simp only [List.zip_nil_right, tyAt_nil] at e1 e2
    obtain ⟨h1, h2, h3⟩ := hS.2 _ _ _ _ _ _ hi
    simp only [List.zip_nil_right] at h2 h3 ⊢
    have hE : ∀ t, erase (esubst (fun x => List.lookup x []) t) = erase t := fun t => by
      rw [esubst_nil0, erase_erase]
    have hEs : ∀ ts : List Ty, erase_all (ts.map (esubst fun x => List.lookup x [])) = erase_all ts := fun ts => by
      induction ts with
      | nil => rfl
      | cons t ts ih => simp only [List.map_cons, erase_all, hE, ih]
    exact ⟨h1, (hEs _).trans (e1.symm.trans h2), (hE _).trans (e2.symm.trans h3)⟩

/-- The interpretations of the encoded input are of the types of `encSigs`, or, for those of
uninterpreted functions with type parameters (`genInterps`), of the types that the encoded input declares,
at their type arguments. -/
theorem encSigs_of_mem {C : Coverage} {R0 Re : InputRead} {F : List (Id × List Ty × Kind)}
    (hud : unintDeclCheck C R0 = true) {js : List Interpretation}
    (hck : unintInterpsCheck C F R0 { Re with interps := js } = true) {f : Id}
    {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hm : Interpretation.Interpretation f us qs pts r b ∈ allInterps C R0 Re) :
    (∃ ts u, (f, us, ts, u) ∈ encSigs C R0 Re ∧ erase_all pts = erase_all ts ∧ erase r = erase u) ∨
      (Re.unintTys.any (·.1 == f) = true ∧ (Re.declSig f).1.length = us.length ∧
        erase_all pts = erase_all ((Re.declSig f).2.1.map (esubst fun x => ((Re.declSig f).1.zip us).lookup x)) ∧
        erase r = erase (esubst (fun x => ((Re.declSig f).1.zip us).lookup x) (Re.declSig f).2.2)) := by
  rcases List.mem_append.1 hm with hm | hm
  · exact .inl ⟨_, _, List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩), (erase_all_erase_all _).symm,
      (erase_erase _).symm⟩
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨f0, is, ks, k0⟩, hu, he⟩ := List.mem_filterMap.1 hm
    obtain ⟨_, _, _, _, _, _, hen, hei⟩ := guardedInterp_spec he
    simp only [Interpretation.Interpretation.injEq] at hei
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hei
    obtain ⟨rfl, rfl, T, _, _, _, _, _, hT, -, rfl, rfl, -⟩ := encInterp_spec hen
    obtain ⟨-, ha, -⟩ := unintDeclCheck_spec hud (unintTyOf_mem hT)
    exact .inl ⟨_, _, List.mem_append_left _ (List.mem_map.2 ⟨_, mem_inSigs hu hT ha, rfl⟩), rfl, rfl⟩
  · right
    obtain ⟨f0, tps, ps, pts0, r0, b0, xs, T, -, hk, hT, he⟩ := mem_genInterps_tys hm
    simp only [Interpretation.Interpretation.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := he
    obtain ⟨xs', T', hT', -, hlen, -, hA, hall, T1, hm1⟩ := genDecl_of hck hk
    dsimp only at hall hm1
    rw [hT] at hT'
    obtain ⟨rfl, rfl⟩ := Option.some.inj hT' |> fun h => Prod.mk.inj h
    have hD : Re.declSig f = (xs, encTys C.names (erase_all (paramTysOf T)), encTy C.names (erase (resTyOf T))) := by
      unfold InputRead.declSig
      obtain ⟨p, hp⟩ : ∃ p, Re.unintTys.find? (·.1 == f) = some p :=
        Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hm1, by simp⟩)
      have hpf := List.find?_some hp
      simp only [beq_iff_eq] at hpf
      obtain ⟨g, tparams, T2⟩ := p
      simp only at hpf
      subst hpf
      obtain ⟨rfl, rfl⟩ := hall _ _ (List.mem_of_find?_eq_some hp)
      rw [hp, arrow_erase hA]
      rfl
    have hany : Re.unintTys.any (·.1 == f) = true := List.any_eq_true.2 ⟨_, hm1, by simp⟩
    rw [hD]
    obtain ⟨e1, e2⟩ := genSig_tys C.names (xs := xs) (tps := tps) hA
    exact ⟨hany, by simp only [encTys_map, List.length_map]; exact hlen, e1, e2⟩

/-- The input with interpretations `is` fits its declarations where `sigsDeclX` holds, and each interpretation is
of the types of an instance of `U`, or of a function that the input declares, of the types that it declares at
its type arguments. -/
theorem sigsDeclX_ok_or {R : InputRead} {X : USig} {U : List (Id × List Ty × List Ty × Ty)}
    (h : sigsDeclX R X U = true) {is : List Interpretation}
    (hU : ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ is →
      (∃ ts u, (f, us, ts, u) ∈ U ∧ erase_all pts = erase_all ts ∧ erase r = erase u) ∨
      (R.unintTys.any (·.1 == f) = true ∧ (R.declSig f).1.length = us.length ∧
        erase_all pts = erase_all ((R.declSig f).2.1.map (esubst fun x => ((R.declSig f).1.zip us).lookup x)) ∧
        erase r = erase (esubst (fun x => ((R.declSig f).1.zip us).lookup x) (R.declSig f).2.2))) :
    InputRead.SigsFit { R with interps := is } := by
  simp only [sigsDeclX, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hu : ∀ f, tpFree R.program (R.sigWith X U f).1 (erase (R.sigWith X U f).2.2) = true ∧
      declared_type R.sorts (erase (R.sigWith X U f).2.2) = true := fun f => by
    by_cases hf : R.unintTys.any (·.1 == f) = true
    · obtain ⟨u, hu, he⟩ := List.any_eq_true.1 hf
      have := h.1 u hu
      rw [eq_of_beq he] at this
      simp only [InputRead.sigWith, hf, ite_true]
      exact this
    · by_cases hg : U.any (·.1 == f) = true
      · obtain ⟨⟨g, us, ts, u⟩, hm, he⟩ := List.any_eq_true.1 hg
        have := h.2 _ hm
        rw [eq_of_beq he] at this
        exact ⟨this.1.1.1.1, this.1.1.1.2⟩
      · simp only [InputRead.sigWith, hf, hg, Bool.false_eq_true, ite_false]
        simp [erase, tpIn, declared_type]
  refine ⟨R.sigWith X U, ⟨fun f => (hu f).1, fun f us qs pts r body hm => ?_⟩,
    fun f hf => by show (if _ then _ else _) = _; exact ite_eq_left_of_eq_true _ _ (eq_true hf), fun f => (hu f).2⟩
  rcases hU _ _ _ _ _ _ hm with ⟨ts, u, hm, e1, e2⟩ | ⟨hf, hd⟩
  · have := h.2 _ hm
    exact ⟨this.1.1.2, e1.trans (ebeqs_sound this.1.2), e2.trans (ebeq_sound this.2)⟩
  · have hs : R.sigWith X U f = R.declSig f := by simp only [InputRead.sigWith, hf, ite_true]
    rw [hs]
    exact hd

/-- Pure interpretations have pure bodies, where they have one. -/
theorem inBody_pure {R : InputRead} (h : InterpsPure R.program) (f : Id) : pure_expr R.sorts (inBody R f) = true := by
  unfold inBody
  split
  · next hl => exact (h _ _ _ _ _ _ (lookup_interpretation_mem hl).1).1
  · rfl

/-- Pure interpretations are ones that the encoder of any coverage takes (`InterpsQuantOk`). -/
theorem interpsQuantOk_pure {R : InputRead} (h : InterpsPure R.program) (C : Coverage) : InterpsQuantOk C R :=
  fun _ _ _ _ _ _ hm hp => by
    have e : pure_expr R.sorts _ = true := (h _ _ _ _ _ _ hm).1
    rw [hp] at e; cases e

/-! ## The theorem -/

/-- The closures of the lambdas of the interpretations of `R` whose bodies are not pure have encodings, whose
closures are admitted in the encoded program `Pe` (`QLDS`). -/
def InterpLamsEnc (O : Oracle) (C : Coverage) (R : InputRead) (Pe : Program) (Le : List LambdaEntry) : Prop :=
  ∀ gt, instances_ok R.program gt gt = true → ∀ ps b tys, declared_params R.sorts (env_subst O tys) = true →
    LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) R.program gt (interpEntries R)
      (QLDS O R.program Pe Le R.sorts C.names (sigOf C)) ps b tys

/-- Pure interpretations have no such lambdas. -/
theorem interpLamsEnc_pure {O : Oracle} {C : Coverage} {R : InputRead} (h : InterpsPure R.program) {Pe : Program}
    {Le : List LambdaEntry} : InterpLamsEnc O C R Pe Le := by
  intro _ _ _ _ _ _ _ _ _ hm
  simp only [interpEntries, interpLamsWith_pure h, List.map_nil] at hm
  exact nomatch mem_lambda_iff.1 hm

/-- **The input of a certificate that `varsOf` and `admCheck` accept has no solution, whatever its
interpretations are where they are typed, of the declared types and pure, where the encoded input has none** for
typed interpretations of its uninterpreted functions, of the types that it declares, under the oracles that admit
every function that evaluation makes. -/
theorem no_solution_of_admCheckQ {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hTW : ∀ Q, O.AdmitsAll Q) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    (hid : InterpsDeclared { R0 with interps := is })
    (hW : InterpsWf ({ R0 with interps := is } : InputRead).program)
    (hQ : InterpsQuantOk C { R0 with interps := is })
    (hQS : InterpsQSkel { R0 with interps := is })
    (hNG : ∀ S, (withInterps C { R0 with interps := is } Re).SigAgree S →
      GenericWith (withInterps C { R0 with interps := is } Re).program S →
      ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈
        pIs (withInterps C { R0 with interps := is } Re).program →
        pure_expr (pSs (withInterps C { R0 with interps := is } Re).program) body = false →
        (∃ us0 pts0 r0 b0, Interpretation.Interpretation f us0 qs pts0 r0 b0 ∈ is ∧ pure_expr R0.sorts b0 = false) →
          Generic (withInterps C { R0 with interps := is } Re).program S [] (.Lambda (zip_params qs (erase_all pts)) body))
    (hGP : ∀ f, guardCheck C { R0 with interps := is } (withInterps C { R0 with interps := is } Re) f = true →
      pure_expr R0.sorts (inBody { R0 with interps := is } f) = true)
    (hLi : InterpLamsEnc O C { R0 with interps := is } (withInterps C { R0 with interps := is } Re).program
      ((lamsCertOf C R0 (withMerges C Re)).entries ++
        nonPureEntries (withInterps C { R0 with interps := is } Re).program))
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) (hGd : GuardsOk C { R0 with interps := is } Re)
    (hno : ∀ O1 : Oracle, O1.Sound → O1.Respects → O1.ExtCoherent → (∀ Q, O1.TypingWF Q) →
      KeepsAdmitted O1 (withInterps C { R0 with interps := is } Re).program →
      InputRead.InterpsTyped O1 (refinedIn C { R0 with interps := is } (withInterps C { R0 with interps := is } Re)) →
      InputRead.SigsFit (withInterps C { R0 with interps := is } Re) → (exactFns C = [] → ∀ Q, O1.NoOpaque Q) →
      (exactFns C ≠ [] → O1.AdmitsLams (withInterps C { R0 with interps := is } Re).program
        (admEntries C R0 (withMerges C Re) ++ (withMerges C Re).constEntries) ∧
        O1.TypesLams (withInterps C { R0 with interps := is } Re).program (typedEnc C R0 Re)) →
        ∀ vs, ¬ InputSolution O1 (withInterps C { R0 with interps := is } Re) vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  obtain ⟨-, hv⟩ := varsOf_sound h
  rw [← checkVars_interps _ _ _ _ _ _ _ is, withMerges, checkVars_interps_enc,
    ← checkVars_interps_enc _ _ _ _ _ _ _ (allInterps C { R0 with interps := is } Re)] at hv
  rw [← admCheck_interps _ _ _ _ is, ← admCheck_interps_enc _ _ _ _ (allInterps C { R0 with interps := is } Re)] at hK
  simp only [admCheck, admChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hK
  obtain ⟨hx, hN, hg0, hgE, hb0, hLs, hsd, hG0, hGE, hp0, hpE, hbe, hFx⟩ := hK
  obtain ⟨hGB, hcl0⟩ := genericB_ok hg0 hfit hW
  have hGw0 := genSig_spec hGB
  have hud : unintDeclCheck C { R0 with interps := is } = true := by
    have h := hv
    simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hud, -⟩ := h
    exact hud
  have hui : unintInterpsCheck C (dataSorts C ({ R0 with interps := is } : InputRead).program
      (withInterps C { R0 with interps := is } Re).program) { R0 with interps := is }
      { Re with interps := allInterps C { R0 with interps := is } Re } = true := by
    have h := hv
    simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hui, -⟩ := h
    exact hui
  have hAg := sigAgree_of_declared hud hid hit hGw0.1
  have hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas ({ R0 with interps := is } : InputRead).program) = true →
      LambdaEntry.LambdaEntry ps b ctx ∈ funLamsC R0 ∨
        LambdaEntry.LambdaEntry ps b ctx ∈ interpEntries { R0 with interps := is } := fun ps b ctx hm => by
    obtain ⟨Δ, rfl, hl⟩ := (hLL _ ps b ctx).1 hm
    rcases List.mem_append.1 hl with hl | hl
    · rw [← progLamsC_eq hAg hb0] at hl
      exact .inl (List.mem_map.2 ⟨_, hl, rfl⟩)
    · exact .inr (List.mem_map.2 ⟨_, hl, rfl⟩)
  obtain ⟨hne, ⟨hWe, hNLe, hNO⟩, -, hH0, hHE⟩ := programs_of_checkVars hO (allInterps_interps_r _ _ _ _).symm hv hid hit
    hQ hQS hW hGP
  have hfitE : InputRead.SigsFit (withInterps C { R0 with interps := is } Re) :=
    sigsDeclX_ok_or hsd fun _ _ _ _ _ _ hm =>
      encSigs_of_mem (Re := withInterps C { R0 with interps := is } Re) hud hui
        (by rw [withInterps, allInterps_interps_r]; exact hm)
  obtain ⟨⟨S, hAgE, hGwE⟩, hclE⟩ := genericB_with hgE hfitE hWe
  have hLLe := lamsListed_varOracle (O := O) (C := C) (R0 := { R0 with interps := is }) hAgE hNLe
    (fun _ _ _ _ _ _ hm hp => hNG S hAgE hGwE _ _ _ _ _ _ hm hp (hNO _ _ _ _ _ _ hm hp)) hLs
  refine no_solution_of_varsOf (Li := interpEntries { R0 with interps := is }) hO hR hE hTA hTW h is hid hL
    hLi hit hGd hQ hQS hGP
    (varKeeps_of_check hO hTA hR hne hLLe hGwE hclE hWe hasTyOk_prim (hHE _ hGE) hpE
      (fun ts h1 _ h3 => by rw [← hN]; exact bagEq_of_check hbe ts h1 h3))
    (inKeeps_of_check hO hTA hR hne (hLL _) hGw0 hcl0 hW hasTyOk_prim (hH0 _ hG0) hp0)
    (keepsAdmitted_varOracle hO hTA hR hne (hasGenUnints_of_unintDeclCheck hud) (exactFnsCheck_of_checkVars hv) (hTW _) hLLe hGwE hclE hWe
      (asmsAlike_of_fixed hFx))
    (fun hx' => admitsTyped_of_check hO.toSoundRest hTA ((hTW _).listed.checked hO.toSoundRest (hLL _) fun _ _ h => h) (hTW _).noOpaque (hLL _) hGw0 hAg
      (hx.resolve_left hx').2)
    fun O1 h1 _ h3 h9 h4 h5 h6 h7 _ h8 => hno O1 h1 h4 h5 (fun Q => h3 Q fun hx' => by
      rw [progPartial_program, show Re.total = true from (hx.resolve_left hx').1]; rfl) h6 h8 hfitE h9
      fun hx' => ⟨(h7 hx').1, typesLams_enc hO hR hTA hTW hLL hGw0 hcl0 hW hfit hit (h7 hx').2⟩


/-- **The input of a certificate that `varsOf` and `admCheck` accept has no solution, whatever its
interpretations are where they are typed, of the declared types and pure, where the encoded input has none** for
typed interpretations of its uninterpreted functions, of the types that it declares, under the oracles that admit
every function that evaluation makes, or, where quantifiers range over functions or functions take functions
(`exactFns`), those of the lambdas of the encoded input. -/
theorem no_solution_of_admCheck {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hTW : ∀ Q, O.AdmitsAll Q) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    (hid : InterpsDeclared { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) (hGd : GuardsOk C { R0 with interps := is } Re)
    (hno : ∀ O1 : Oracle, O1.Sound → O1.Respects → O1.ExtCoherent → (∀ Q, O1.TypingWF Q) →
      KeepsAdmitted O1 (withInterps C { R0 with interps := is } Re).program →
      InputRead.InterpsTyped O1 (refinedIn C { R0 with interps := is } (withInterps C { R0 with interps := is } Re)) →
      InputRead.SigsFit (withInterps C { R0 with interps := is } Re) → (exactFns C = [] → ∀ Q, O1.NoOpaque Q) →
      (exactFns C ≠ [] → O1.AdmitsLams (withInterps C { R0 with interps := is } Re).program
        (admEntries C R0 (withMerges C Re) ++ (withMerges C Re).constEntries) ∧
        O1.TypesLams (withInterps C { R0 with interps := is } Re).program (typedEnc C R0 Re)) →
        ∀ vs, ¬ InputSolution O1 (withInterps C { R0 with interps := is } Re) vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro vs
  exact no_solution_of_admCheckQ hO hR hE hTA hTW hLL h hK is hid hIP.wf (interpsQuantOk_pure hIP C)
    (interpsQSkel_of_pure fun _ _ _ _ _ _ hm => (hIP _ _ _ _ _ _ hm).1)
    (fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, hm, hp⟩ => by
      have e : pure_expr R0.sorts _ = true := (hIP _ _ _ _ _ _ hm).1
      rw [hp] at e; cases e)
    (fun f _ => inBody_pure hIP f) (interpLamsEnc_pure hIP) hfit hit hGd hno vs

end Inox.BagInput
