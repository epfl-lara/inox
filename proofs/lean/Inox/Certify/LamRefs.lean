/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsmFo
public import Inox.Joined.TypedHeads
public import Inox.Joined.DecidedTypes
public import Inox.Joined.LamRuns
public import Inox.Joined.LamTyped
public import Inox.Joined.SafeUnints
public import Inox.Joined.NoAsmEval
public import Inox.Joined.PerClass
public import Inox.Joined.TypeWitness
public import Inox.Certify.Lambdas
public import Inox.TypedTerms.Symbols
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
# The typings of the lambdas of the query

The variables of the query that name lambdas have the codes of closures of these (`LamVars`). Those
of lambdas whose bodies have values are function values of the types of the lambdas as Inox types
them, under total functions too (`valLamRefs`, `valLamRefs_hold`): the bodies of integers and Booleans
that `tk` reads, and at any types those of `valuedIn`, which may call the functions of the input that
have contracts, recursive ones too, and apply captured function values and the function values that the
lambda takes (`lamValued`).
-/

namespace Inox.Certify

open Inox.Joined Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

variable [ByResults]

/-- The variables of the query that name lambdas of `Link.lc` have in `bs` the codes of closures of
these (`Inox.Lowered.LamVar`). -/
def LamVars (O : Oracle) (R : InputRead) (L : Link) (bs : List Binding) : Prop :=
  ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
    (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
      L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
    LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c) .IntV
      (L.lcCode O (linkCd O R.program) R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
      ((L.la.lookup c).getD [])

theorem capOk_congr {L L' : Link} {R R' : InputRead} {c : Id} (htd : L.ltd = L'.ltd) (hψ : L.ψ = L'.ψ)
    (hk : ∀ x, eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy c x)) =
      eqKind (L'.sig R').injSorts (valK L'.τ (L'.ds R') (L'.ltTy c x)))
    (hl : ∀ x, L.ltTy c x = L'.ltTy c x) (hd : ∀ s, L.dataKind R s = L'.dataKind R' s)
    (hn : ∀ s θ, L.nm s θ = L'.nm s θ)
    (ht : ∀ i s Us, L.instIs R i s Us = L'.instIs R' i s Us) (hp : ∀ x, L.pre x = L'.pre x)
    (hc : ∀ x, L.ctx R x = L'.ctx R' x)
    (ha : ∀ T, argK L.τ (L.ds R) (L.cg R) T = argK L'.τ (L'.ds R') (L'.cg R') T)
    (hg : ∀ x, L.capG R c x = L'.capG R' c x)
    (q : Id × Id) : L.capOk R c q = L'.capOk R' c q := by
  unfold Link.capOk
  rw [htd, hψ, hg, hk, hl, hp, hc, ha, capData_congr (L := L') (L' := L) (R := R') (R' := R) hd hn ht]

theorem capOk_link {R : InputRead} {r : TermSteps} {L0 L : Link}
    (h : ∃ Bs, L = Link.withInBs { L0 with ur := [] } Bs ∨ L = (L0.withRefs R r).withInBs Bs) (c : Id)
    (p : Id × Id) : L.capOk R c p = L0.capOk R c p := by
  obtain ⟨_, rfl | rfl⟩ := h <;>
    refine capOk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ <;> intros <;> rfl

omit [ByResults] in
/-- `LamVar` reads of a signature only the lowered maps and the kinds of the variables. -/
theorem LamVar.sig {S S' : LSig} {C : Codes} {Cd : Vals} {CT : DCodes} {kd : Id → LK} {val : Int → Value}
    {code : List Value → Int} {bs : List Binding} {c : Id} {ps : List Param} {b : Expr} {h : Id}
    {as : List (Id × Id)} (hm : S.cmap = S'.cmap) (hk : S.kinds = S'.kinds)
    (H : LamVar S C Cd CT kd val code bs c ps b h as) : LamVar S' C Cd CT kd val code bs c ps b h as := by
  unfold LamVar CapVal at H ⊢
  rwa [← hm, ← hk]

/-- `LamVars` reads of a link only what these equations are about. -/
theorem LamVars.link {O : Oracle} {R : InputRead} {L L' : Link} {bs : List Binding}
    (H : LamVars O R L bs) (hlc : L.lc = L'.lc) (hla : L.la = L'.la) (hg : L.ωg = L'.ωg)
    (hcap : ∀ c p, L.capOk R c p = L'.capOk R c p) (hm : (L.sig R).cmap = (L'.sig R).cmap)
    (hk : (L.sig R).kinds = (L'.sig R).kinds) (hl : ∀ c, (L.sig R).lamKind c = (L'.sig R).lamKind c)
    (hCd : CodeTy O R L = CodeTy O R L')
    (hCT : linkCT O (linkCd O R.program) R L = linkCT O (linkCd O R.program) R L')
    (hcode : ∀ c ps b h xs, L.lcCode O (linkCd O R.program) R c ps b h xs =
      L'.lcCode O (linkCd O R.program) R c ps b h xs) : LamVars O R L' bs := by
  intro c ps b h h1 h2
  rw [← hlc] at h1
  simp only [← hla, ← hg, ← hcap] at h2
  have := H c ps b h h1 h2
  rw [hCd, hCT, hcode, hla, hl] at this
  exact LamVar.sig hm hk this

/-- What the link gives of the lambdas of the query. -/
theorem lamVars_of_linked {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) : LamVars O R L0 bs := by
  have H : LamVars O R L bs := fun c ps b h h1 h2 => (hL.vars bs hbs c ps b h h1 h2).1
  have hcap := capOk_link hL.link
  obtain ⟨Bs, h | h⟩ := hL.link <;> clear hL hbs <;>
    refine H.link ?_ ?_ ?_ hcap ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> rw [h] <;> rfl

/-- Inox types the function values whose applications call `g`: the link shows it (`Link.clTyped`), or the
classes go by results and the semantics gives the type of `g` to the values of the classes (`ResTold`),
which the function values of the query are. This holds of a type that the query also has lambdas of, whose
bodies need no look. -/
def codeTyped (R : InputRead) (L : Link) (g : Id) : Bool :=
  L.clTyped R g || ByResults.on && (L.appTy R g).any fun T =>
    toldTy ByResults.looses true true R.ctors R.sorts (erase T)

/-- The function values of `codeTyped` are of their types. -/
theorem codeTyped_ok {O : Oracle} {R : InputRead} {L : Link} (hR : ByResults.on → ResTold O R.program)
    {g : Id} (hg : codeTyped R L g = true) {w : Value} (hw : (CodeTy O R L).code g w) {T : Ty}
    (hT : L.appTy R g = some T) (E : List Binding) :
    O.has_type R.program (.Env [] E) w (erase T) = true := by
  obtain ⟨T', hT', hpl, hty, hper⟩ := hw
  rw [hT] at hT'; cases hT'
  rcases Bool.or_eq_true _ _ ▸ hg with hg | hg
  · exact hty hg E
  · simp only [Bool.and_eq_true, hT, Option.any_some] at hg
    exact (hR hg.1 _ hg.2 E w).2 ⟨hpl.2, hper⟩

/-- The captured variables of a lambda that are integers and Booleans, with these kinds. -/
def capKinds (kd : Id → LK) (as : List (Id × Id)) : List (Id × SK) :=
  as.filterMap fun p => match kd p.1 with
    | .int => some (p.1, .int)
    | .bool => some (p.1, .bool)
    | _ => none

/-- The type arguments of the calls of the function `f` of the input that the link reads. -/
def callTys (L : Link) (f : Id) : List (List Ty) := (L.callInsts f).map (·.getD [])

/-- The type of the values of a variable `x` that the lambda `c` captures at the kind `k`: that of the kind,
where it tells one, and otherwise the type at which the link lowers the variable (`Link.laTy`), of sets
and maps, of type parameters or of datatypes with function values too. -/
def capVTy (R : InputRead) (L : Link) (c x : Id) (k : LK) : Option Ty :=
  match kindVTy R L k with
  | some T => some T
  | none => if (L.capG R c x).isNone && LK.eqB k (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) &&
      ((L.ltTy c x matches .IntegerType) || L.argN R (L.ltTy c x)) then
      L.laTy R c x
    else none

/-- The captured variables of a lambda with the types of their values. -/
def capTys (R : InputRead) (L : Link) (c : Id) (kd : Id → LK) (as : List (Id × Id)) :
    List (Id × Ty) :=
  as.filterMap fun p => (capVTy R L c p.1 (kd p.1)).map (p.1, ·)

/-- The captured variables of a lambda that are function values with values at every argument, with the
types of their parameters. -/
def capFuns (R : InputRead) (L : Link) (kd : Id → LK) (as : List (Id × Id)) : List (Id × List Ty) :=
  if R.total then as.filterMap fun p => match kd p.1 with
    | .code g => match (L.appTy R g).map erase with
      | some (.FunctionType Ts _) =>
        if codeTyped R L g && dataTys R Ts && Ts.all (fun T => !(fvT T).contains "") then some (p.1, Ts)
        else none
      | _ => none
    | _ => none
  else []

/-- The captured variables of a lambda that are function values of their types as Inox types them, with
these types. -/
def capTyped (R : InputRead) (L : Link) (kd : Id → LK) (as : List (Id × Id)) : List (Id × Ty) :=
  as.filterMap fun p => match kd p.1 with
    | .code g => if codeTyped R L g then (L.appTy R g).map fun T => (p.1, erase T) else none
    | _ => none

/-- The captured variables of a lambda that are function values of `appTy` are ones that Inox types
(`HeadEnv`), so that its body may apply them and what they return. -/
def capHeads (R : InputRead) (L : Link) (c : Id) (kd : Id → LK) (as : List (Id × Id)) : Bool :=
  let D := capTyped R L kd as
  (capTys R L c kd as).all fun p => !appTy R (erase p.2) || (D.lookup p.1).any (ebeq · (erase p.2))

/-- The values that a lambda captures as `x`, of the kind `k`, assume nothing: they are of a type
without function values, or function values that Inox types. -/
def capNeed (R : InputRead) (L : Link) (c x : Id) (k : LK) : Bool :=
  (capVTy R L c x k).any (fun T => foTy R.sorts (foSorts R.ctors R.sorts) (erase T)) ||
    match k with
    | .code g => codeTyped R L g &&
        (L.appTy R g).any fun T => tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T)
    | _ => false

/-- The closures of the lambda of the parameters `ps` and the body `b`, which captures `as`, are ones
that the typings need (`Oracle.AdmitNeed`): functions are partial, or the body and what it captures
assume nothing. -/
def lamNeed (R : InputRead) (L : Link) (c : Id) (kd : Id → LK) (as : List (Id × Id))
    (ps : List Param) (b : Expr) : Bool :=
  !R.total || as.all (fun p => !occurs_free p.1 (.Lambda ps b) || capNeed R L c p.1 (kd p.1)) &&
    noAsm R.safe b

/-- The body `b` of a lambda of the parameters `ps`, of the types `Ts`, and of the result type `U`,
which captures `as`, has values of its type (`typedAs_sound`). -/
def lamValued (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (c : Id) (kd : Id → LK) (as : List (Id × Id))
    (ps : List Param) (b : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  let Γ := capTys R L c kd as
  (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
    (ebeqs (erase_all Ts) Ts && ebeq (erase U) U) &&
    (fvE (.Lambda ps b)).all (fun x => (ibVarTy Γ x).isSome) &&
    typedAs W V (parTF R) R.funs R.ctors R.sorts (R.stepGt (.Lambda ps b)) (typedHeads R W V (R.stepGt (.Lambda ps b)))
      200 (capHeads R L c kd as) [] { funs := capFuns R L kd as } Γ (capTyped R L kd as) (.Lambda ps b) (.FunctionType Ts U) &&
    lamNeed R L c kd as ps b

/-- The body `b` of a lambda of the parameters `ps`, which captures `as`, has values at arguments of the
types `Ts` (`lam_applies`). -/
def lamRuns (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (c : Id)
    (kd : Id → LK) (as : List (Id × Id)) (ps : List Param) (b : Expr) (Ts : List Ty) : Bool :=
  let Γ := capTys R L c kd as
  (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
    tcvTys R.sorts (tcvSorts R.ctors R.sorts) Ts && decide ((param_ids ps).length = Ts.length) &&
    (fvE (.Lambda ps b)).all (fun x => (ibVarTy Γ x).isSome) &&
    valuedIn W R.funs R.ctors R.sorts (R.stepGt (.Lambda ps b))
      (typedHeads R W V (R.stepGt (.Lambda ps b))) 200
      (capHeads R L c kd as && Ts.all (foArg R.ctors R.sorts)) []
      (Known.pars { funs := (capFuns R L kd as).filter fun p => !mem_id p.1 (param_ids ps) }
        (parTF R) (param_ids ps) Ts) ((param_ids ps).zip Ts ++ Γ) b &&
    lamsPure R.ctors R.sorts (R.stepGt (.Lambda ps b)) [] ((param_ids ps).zip Ts ++ Γ) b

/-- The body `b` of a lambda of integers and Booleans has values, by `tk`. -/
def lamTk (R : InputRead) (kd : Id → LK) (as : List (Id × Id)) (ps : List Param) (b : Expr)
    (Ts : List Ty) (U : Ty) : Bool :=
  match Ts.mapM skOf, skOf U with
  | some ks, some k => (param_ids ps).length == ks.length &&
      ((tk false (fkOf false R.program) ((param_ids ps).zip ks ++ capKinds kd as) b).map (·.1)) ==
        some k
  | _, _ => false

/-- The variables of the query that name lambdas whose applications have values, at the types of these
lambdas: those whose closures Inox doesn't type whatever their bodies are (`codeTyped`). -/
def valLamRefs (R : InputRead) (r : TermSteps) (L : Link) : List TRef :=
  let W := contractVals R (callTys L)
  let V := contractTys R (callTys L)
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  L.lc.filterMap fun (c, _) =>
    match L.lc.lookup c, Γ.lookup c with
    | some (ps, b, h), some .IntegerType => match (L.appTy R h).map erase with
      | some (.FunctionType Ts U) =>
        let as := (L.la.lookup c).getD []
        let kd := (L.sig R).lamKind c
        if !codeTyped R L h && as.all (fun p =>
            occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) && L.capOk R c p) &&
            (lamTk R kd as ps b Ts U || lamValued R L W V c kd as ps b Ts U) then
          some ⟨[], [], .UConst (nm c) (trT (dataOf r) .IntegerType), .code h, .FunctionType Ts U,
            .IntegerType⟩
        else none
      | _ => none
    | _, _ => none

theorem capVTy_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capVTy { R with interps := is } L = capVTy R L := by
  funext c x k
  unfold capVTy
  rw [laTy_interps, argN_interps]
  rfl

theorem lamNeed_interps {R : InputRead} {is : List Interpretation} {L : Link} :
    lamNeed { R with interps := is } L = lamNeed R L := by
  have h : capNeed { R with interps := is } L = capNeed R L := by
    funext c x k
    simp only [capNeed, capVTy_interps]
    rfl
  funext c kd as ps b
  simp only [lamNeed, h]
  rfl

theorem lamValued_interps {R : InputRead} {is : List Interpretation} {L : Link} :
    lamValued { R with interps := is } L = lamValued R L := by
  funext W V c kd as ps b Ts U
  simp only [lamValued, capHeads, capTys, capVTy_interps, lamNeed_interps, typedHeads_interps]
  rfl

theorem lamRuns_interps {R : InputRead} {is : List Interpretation} {L : Link} :
    lamRuns { R with interps := is } L = lamRuns R L := by
  funext W V c kd as ps b Ts
  simp only [lamRuns, capHeads, capTys, capVTy_interps, typedHeads_interps]
  rfl

omit [ByResults] in
theorem capVTy_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    capVTy R (L.withInBs bs) = capVTy R L := by
  funext c x k
  unfold capVTy
  rw [laTy_inBs, argN_inBs]
  rfl

theorem lamNeed_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamNeed R (L.withInBs bs) = lamNeed R L := by
  have h : capNeed R (L.withInBs bs) = capNeed R L := by
    funext c x k
    simp only [capNeed, capVTy_inBs]
    rfl
  funext c kd as ps b
  simp only [lamNeed, h]

theorem lamValued_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamValued R (L.withInBs bs) = lamValued R L := by
  funext W V c kd as ps b Ts U
  simp only [lamValued, capHeads, capTys, capVTy_inBs, lamNeed_inBs]
  rfl

theorem lamRuns_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamRuns R (L.withInBs bs) = lamRuns R L := by
  funext W V c kd as ps b Ts
  simp only [lamRuns, capHeads, capTys, capVTy_inBs]
  rfl

theorem lamRuns_refs (R : InputRead) (L : Link) (u : List (Id × List Id × Id × Expr)) (f : List Id) :
    lamRuns R { L with ur := u, rf := f } = lamRuns R L := by
  have h : capVTy R { L with ur := u, rf := f } = capVTy R L := by
    funext c x k
    unfold capVTy
    rw [laTy_refs, argN_refs]
    rfl
  funext W V c kd as ps b Ts
  simp only [lamRuns, capHeads, capTys, h]
  rfl

theorem valLamRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    valLamRefs { R with interps := is } r L = valLamRefs R r L := by
  unfold valLamRefs
  have h1 : ∀ kd as ps b Ts U, lamTk { R with interps := is } kd as ps b Ts U =
      lamTk R kd as ps b Ts U := fun _ _ _ _ _ _ => rfl
  have h2 : ∀ g, L.appTy { R with interps := is } g = L.appTy R g := fun _ => rfl
  have h3 : ∀ c x, L.capOk { R with interps := is } c x = L.capOk R c x := fun c x => by
    refine capOk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ <;> intros <;> rfl
  have h4 : ∀ c, (L.sig { R with interps := is }).lamKind c = (L.sig R).lamKind c := fun _ => rfl
  have h5 := lamValued_interps (R := R) (is := is) (L := L)
  have h6 : ∀ g, codeTyped { R with interps := is } L g = codeTyped R L g := fun _ => rfl
  simp only [h1, h2, h3, h4, h5, h6, contractVals_interps, contractTys_interps]

omit [ByResults] in
theorem mapM_skOf : ∀ {Ts : List Ty} {ks : List SK}, Ts.mapM skOf = some ks →
    Ts.map skOf = ks.map some
  | [], _, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨k, hk, ks, hks, rfl⟩ := h
    simp only [List.map_cons, hk, mapM_skOf hks]

omit [ByResults] in
/-- The captured integers and Booleans have values of their kinds. -/
theorem envK_capKinds {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has T Cd (kd p.1) w) :
    EnvK (capKinds kd as) (.Env [] vs) := by
  intro x k hx
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
  obtain ⟨w, hw, hhas⟩ := h p hp
  split at he
  · next hk => cases he; rw [hk] at hhas; cases hhas; exact ⟨_, hw, _, rfl⟩
  · next hk => cases he; rw [hk] at hhas; cases hhas; exact ⟨_, hw, _, rfl⟩
  · cases he

/-- The sorts with fields of function values of a link that the check accepts are of `Link.CloSorts`. -/
theorem cloSorts_link {R : InputRead} {r : TermSteps} {L : Link} (hlink : linkCheck R r L = true) :
    L.CloSorts R (L.cloSorts R) := by
  have hlink := linkCheckAt_accepted hlink
  have key : ∀ {L' : Link}, linkCheckAt R r L' = true → L'.CloSorts R (L'.cloSorts R) := by
    intro L hlink
    unfold linkCheckAt linkCheckWith linkCheckOn qArms at hlink
    simp only [Bool.and_eq_true, List.all_eq_true] at hlink
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hψ⟩, -⟩, -⟩, -⟩,
      -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink
    exact cloSorts_spec hψ (cloSorts_ok L R)
  have h := key hlink
  rcases accepted_cases L R r with e | e <;> rw [e] at h <;> exact h

/-- A captured variable has a value of the type of `capVTy`. -/
theorem capVTy_typed [FunTyping] {O : Oracle} {R : InputRead} {L : Link}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) {c x : Id} {k : LK} {U : Ty} (hU : capVTy R L c x k = some U)
    {w : Value} (hh : Has (L.sig R).kinds (CodeTy O R L) k w) : TCV O R.program (erase U) w := by
  unfold capVTy at hU
  split at hU
  · next hk => cases hU; exact (tcv_of_has hS hh).1 _ hk
  obtain ⟨hc, hU⟩ := (Option.ite_none_right_eq_some (p := _ = true)).mp hU
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  rw [LK.eqB_eq _ _ hc.1.2] at hh
  obtain ⟨rfl, -⟩ := laTy_argN hc.1.1 hU
  replace hc := hc.2
  rw [Bool.or_eq_true] at hc
  rcases hc with hI | hN
  · replace hI : L.ltTy c x = .IntegerType := by
      revert hI; cases L.ltTy c x <;> simp
    rw [hI] at hh ⊢
    cases hh with | int i => exact .base rfl
  · exact (argN_of_has hS hcl hN hh).2

/-- The captured variables have values of the types of `capTys`. -/
theorem capTys_typed [FunTyping] {O : Oracle} {R : InputRead} {L : Link}
    (hcl : L.CloSorts R (L.cloSorts R))
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w) :
    CtxV O R.program (capTys R L c kd as) vs ∧
      ∀ x, (ibVarTy (capTys R L c kd as) x).isSome = true → ∃ a, lookup_var vs x = .Ok a := by
  have key : ∀ x T, ibVarTy (capTys R L c kd as) x = some T → ∃ w, lookup_var vs x = .Ok w ∧
      TCV O R.program (erase T) w := fun x T hx => by
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (ibVarTy_pair hx)
    obtain ⟨U, hU, he⟩ := Option.map_eq_some_iff.mp he
    cases he
    obtain ⟨w, hw, hh⟩ := h p hp
    exact ⟨w, hw, capVTy_typed hS hcl hU hh⟩
  refine ⟨fun x T a hx ha => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, ht⟩ := key x T hx
    rw [hw] at ha; cases ha; exact ht
  · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨w, hw, -⟩ := key x T hT
    exact ⟨w, hw⟩

/-- The captured function values of `capFuns` have values at every argument. -/
theorem capFuns_vals [FunTyping] {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w) :
    FunsV (.admitted O R.program) O R.program (capFuns R L kd as) vs := by
  intro x Ts w hx hw xs hxs
  unfold capFuns at hx
  split at hx
  swap
  · cases hx
  next htot =>
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
  split at he
  swap
  · cases he
  next g hk =>
  split at he
  swap
  · cases he
  next Us U hT =>
  split at he
  swap
  · cases he
  next hc =>
  cases he
  simp only [Bool.and_eq_true] at hc
  obtain ⟨w', hw', hh⟩ := h p hp
  rw [hw] at hw'; cases hw'
  rw [hk] at hh
  cases hh with
  | code hc' =>
    obtain ⟨T, hT', -⟩ := id hc'
    rw [hT', Option.map_some, Option.some.injEq] at hT
    exact funs_of_typed hO hTW htot hc.1.2 hc.2 (E := []) (hT ▸ codeTyped_ok hR hc.1.1 hc' hT' []) hxs

/-- The captured function values of `capTyped` are of its types. -/
theorem capTyped_ok [FunTyping] {O : Oracle} {R : InputRead} {L : Link} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program)
    {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w) :
    VarsT O R.program (capTyped R L kd as) vs := by
  intro x T w hx hw E
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
  split at he
  swap
  · cases he
  next g hk =>
  split at he
  swap
  · cases he
  next hg =>
  obtain ⟨U, hU, he⟩ := Option.map_eq_some_iff.mp he
  cases he
  obtain ⟨w', hw', hh⟩ := h p hp
  rw [hw] at hw'; cases hw'
  rw [hk] at hh
  cases hh with
  | code hc =>
    exact hTW.true_detC _ (by simp [Question.IsExt]) (codeTyped_ok hR hg hc hU E)

theorem capHeads_ok [FunTyping] {O : Oracle} {R : InputRead} {L : Link} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    (hc : capHeads R L c kd as = true) : HeadEnv O R (capTys R L c kd as) vs := by
  intro x T w hx hw ha
  have := List.all_eq_true.mp hc (x, T) (ibVarTy_pair hx)
  simp only [ha, Bool.not_true, Bool.false_or, Option.any_eq_true] at this
  obtain ⟨U, hU, he⟩ := this
  exact ebeq_sound he ▸ capTyped_ok hTW hR h x U w hU hw

omit [ByResults] in
/-- The lambdas of `lamTk` are of their types. -/
theorem lamTk_typed {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    {S : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has S Cd (kd p.1) w)
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} (hc : lamTk R kd as ps b Ts U = true)
    (htcv : TCV O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs))) (E : List Binding) :
    O.has_type R.program (.Env [] E) (.ClosureV ps b (.Env [] vs)) (.FunctionType Ts U) = true := by
  unfold lamTk at hc
  split at hc
  swap
  · cases hc
  next ks k hks hk =>
  simp only [Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff, Prod.exists, exists_and_right,
    exists_eq_right] at hc
  obtain ⟨hl, n, hb⟩ := hc
  exact typed_lam hO hTW htcv (mapM_skOf hks) hk (fkOf_ok false _) (envK_capKinds h) hl hb E

/-- The closures of the lambdas of `lamNeed` are ones that the typings need. -/
theorem lamNeed_ok [FunTyping] {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hcl : L.CloSorts R (L.cloSorts R))
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {ps : List Param} {b : Expr} (hfv : ∀ x, occurs_free x (.Lambda ps b) = true → ∃ p ∈ as, p.1 = x)
    (hc : lamNeed R L c kd as ps b = true) :
    O.AdmitNeed R.program (.ClosureV ps b (.Env [] vs)) := by
  by_cases hN : O.AdmitsAll R.program ∨ progPartial R.program = true
  · exact hN.elim .inl fun h => .inr (.inl h)
  simp only [lamNeed, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  rcases hc with hc | ⟨hcap, hb⟩
  · exact .inr (.inl (by simp [InputRead.program, hc, progPartial]))
  refine .inr (.inr ?_)
  simp only [noAsmV, Bool.or_eq_true, Bool.and_eq_true]
  refine .inr ⟨noAsm_mono (safe_le hO hTW hN) hb, (noAsmFree_iff _ _ _).2 fun x v hx hs hv => ?_⟩
  have hx' : occurs_free x (.Lambda ps b) = true := by simp [occurs_free, hx, hs]
  obtain ⟨p, hp, rfl⟩ := hfv x hx'
  obtain ⟨w, hw, hh⟩ := h p hp
  rw [hw] at hv; cases hv
  have hk := (hcap p hp).resolve_left (by simp [hx'])
  simp only [capNeed, Bool.or_eq_true, Option.any_eq_true] at hk
  rcases hk with ⟨T, hT, hF⟩ | hk
  · exact noAsmV_of_fo hF (tcv_valTy (capVTy_typed hS hcl hT hh))
  split at hk
  swap
  · cases hk
  next g hkd =>
  simp only [Bool.and_eq_true, Option.any_eq_true] at hk
  obtain ⟨hg, T, hT, hF⟩ := hk
  rw [hkd] at hh
  cases hh with
  | code hc =>
    exact admitNeed_or (admitNeed_of_typed hO hTW _ [] (erase T) []
      (by rw [Inox.QEquiv.resolveT_nil, erase_erase]; exact hF)
      (open_type hTW (openAns_true hTW (by simp [Question.IsExt]) (codeTyped_ok hR hg hc hT [])))) hN

/-- The lambdas of `lamValued` are of their types. -/
theorem lamValued_typed [FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hcl : L.CloSorts R (L.cloSorts R))
    {W : List (Callee × List Ty × List Ty)}
    (hW : CallsV O R.program (HeadV O R) W) (hD : ByResults.on → TypesDetR O R.program) {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hc : lamValued R L W V c kd as ps b Ts U = true)
    (htcv : TCV O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs))) (E : List Binding) :
    O.has_type R.program (.Env [] E) (.ClosureV ps b (.Env [] vs)) (.FunctionType Ts U) = true := by
  simp only [lamValued, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hS, hT, hU⟩, hfv⟩, hb⟩, hnd⟩ := hc
  obtain ⟨hΓ, hbd⟩ := capTys_typed hcl hS h
  exact hTW.detC _ _ (typedAs_clo hO hRsp hTW hW (stepGt_sub hO hTW (.Lambda ps b))
    (rich_heads hO hTW (stepGt_sub hO hTW (.Lambda ps b)) hRsp hW hV) (fun _ _ _ => HeadV.typed) hV
    (parTF_ok hO hTW hD) 200 tyAgree_nil
    hb (by rw [erase, ebeqs_sound hT, ebeq_sound hU]) hΓ
    (fun x hx => by
      have hs := List.all_eq_true.mp hfv x (fvE_sound _ hx)
      exact ⟨hbd x, fun _ => hs⟩)
    (knownV_funs (capFuns_vals hO hTW hR h)) (capHeads_ok hTW hR h) (capTyped_ok hTW hR h) htcv
    (lamNeed_ok hO hTW hR hcl hS h (fun x hx => by
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hfv x (fvE_sound _ hx))
      obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (ibVarTy_pair hT)
      obtain ⟨U, -, he⟩ := Option.map_eq_some_iff.mp he
      cases he; exact ⟨p, hp, rfl⟩) hnd) E)

/-- The applications of the lambdas of `lamRuns` have values. -/
theorem lamRuns_det [FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hcl : L.CloSorts R (L.cloSorts R))
    {W : List (Callee × List Ty × List Ty)} (hW : CallsV O R.program (HeadV O R) W)
    {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V)
    (hD : ByResults.on → TypesDetR O R.program)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {ps : List Param} {b : Expr} {Ts : List Ty} (hE1 : erase_all Ts = Ts)
    (hc : lamRuns R L W V c kd as ps b Ts = true) :
    AppsDet O R.program (.ClosureV ps b (.Env [] vs)) Ts := by
  simp only [lamRuns, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hS, hTs⟩, hl⟩, hfv⟩, hb⟩, hL⟩ := hc
  obtain ⟨hΓ, hbd⟩ := capTys_typed hcl hS h
  intro E xs ho
  have hxs : TCVL O R.program Ts xs := hE1 ▸ tcvl_of_open hO hTW (hE1.symm ▸ hTs) ho
  obtain ⟨n, r, hr⟩ := lam_applies hO hW (stepGt_sub hO hTW (.Lambda ps b))
    (rich_heads hO hTW (stepGt_sub hO hTW (.Lambda ps b)) hRsp hW hV) hE1 tyAgree_nil
    hΓ (fun x hx => by
      have hs := List.all_eq_true.mp hfv x (fvE_sound _ hx)
      exact ⟨hbd x, fun _ => hs⟩)
    (fun _ _ hpv hbs => knownV_pars hpv hbs <| knownV_funs (funsV_bind (capFuns_vals hO hTW hR h) hbs
      (q := fun f => !mem_id f (param_ids ps)) fun f hf hm => by
        simp [Inox.Canon.mem_id_iff.mpr hm] at hf)) (capHeads_ok hTW hR h) hl hb hL hxs
    (parsV_of_open hTW.toAnswered (parTF_ok hO hTW hD) hxs ho)
  exact ⟨n, r, fapply_of_apply hO (decides hO hRsp hTW R.program) hr⟩

/-- The terms of `valLamRefs` are at types without variables. -/
theorem valLamRefs_closed {R : InputRead} {r : TermSteps} {L : Link} :
    ∀ t ∈ valLamRefs R r L, t.tenv = [] ∧ t.ctx = [] := by
  intro t ht
  obtain ⟨⟨c, x⟩, -, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  repeat' split at ht
  all_goals first
    | (cases ht; done)
    | (cases ht; exact ⟨rfl, rfl⟩)

/-- The typings of `valLamRefs` hold. -/
theorem valLamRefs_hold [FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    {r : TermSteps} {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hit : R.InterpsTyped O)
    (hD : ByResults.on → TypesDetR O R.program)
    (hcl : L.CloSorts R (L.cloSorts R)) {env : Env}
    (hLm : LamVars O R L (env_vars env)) {M : SmtModel}
    (hM : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      env M) :
    RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (valLamRefs R r L) := by
  intro t ht
  obtain ⟨⟨c, x⟩, -, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next ps b h hlc hΓ =>
  split at ht
  swap
  · cases ht
  next Ts U hT =>
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
  obtain ⟨⟨-, hcap⟩, hc⟩ := hc
  obtain ⟨vs, ws, B, hcv, hj, hB, hcd, hcaps⟩ :=
    hLm c ps b h hlc fun p hp => by simpa only [and_assoc] using hcap p hp
  obtain ⟨T0, hT0, hplain, -⟩ := hcd
  rw [hT0, Option.map_some, Option.some.injEq] at hT
  have htcv := hplain.2
  rw [hT] at htcv
  have hE : ∀ p ∈ (L.la.lookup c).getD [], ∃ w, lookup_var vs p.1 = .Ok w ∧
      Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind c p.1) w := fun p hp => by
    obtain ⟨v, -, w, hw, -, hhas, -⟩ := forall₂_mem hcaps p hp
    exact ⟨w, hw, hhas⟩
  have hvk := vk_code_of (K := (L.sig R).cmap) hj hB
  exact ⟨[], trivial, _, _, hM c _ hΓ _ hcv, by simp [HasV],
    ⟨hc.elim (fun hc => lamTk_typed hO hTW hE hc htcv [])
      (fun hc => lamValued_typed hO hRsp hTW hR hcl (contractVals_ok hO hRsp hTW hit headV_arrow _) hD
        (contractTys_ok hO hRsp hTW hit _) hE hc htcv []), vk_all hvk⟩,
    hvk⟩
where
  forall₂_mem {α β : Type} {P : α → β → Prop} : ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys → ∀ x ∈ xs, ∃ y, y ∈ ys ∧ P x y
    | _, _, .cons h _, _, .head _ => ⟨_, .head _, h⟩
    | _, _, .cons _ hs, x, .tail _ hm =>
      let ⟨y, hy, h⟩ := forall₂_mem hs x hm
      ⟨y, .tail _ hy, h⟩

end Inox.Certify
