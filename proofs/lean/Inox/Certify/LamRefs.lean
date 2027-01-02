/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsmFo
public import Inox.Joined.ContractSems
public import Inox.Joined.TypedHeads
public import Inox.Joined.DecidedTypes
public import Inox.Joined.LamRuns
public import Inox.Joined.LamTyped
public import Inox.Joined.TypesLamsOf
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

/-- Lambdas of the input whose closures Inox types (`Oracle.TypesLams`), which the reading of a certificate knows from
elsewhere, as the encoding of the bags of an input does of the lambdas of this input. -/
class TypedLams where
  lams : List (List Param × Expr × List Param)

/-- Where nothing says otherwise, there are none. -/
instance (priority := low) TypedLams.none : TypedLams := ⟨[]⟩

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

/-- Whether the lambda `c` captures, by the pair `p` of `as`, the value of a variable of the input that the query also
has it from, at the same kind, and Inox types this value at the type of the variable (`givenTy`). -/
def givenCap (R : InputRead) (L : Link) (c : Id) (as : List (Id × Id)) (p : Id × Id) : Bool :=
  as.all (fun q => q.1 != p.1 || q.2 == p.2) &&
    match L.ctx R p.1, R.vars.lookup p.1 with
    | some (.Variable y, k), some T => y == p.2 && LK.eqB k ((L.sig R).lamKind c p.1) && givenTy R p.1 T
    | _, _ => false

/-- The closures of `LamVars`, with the values that the variables of the input have where the lambda captures these
(`givenCap`), which Inox types. -/
def LamVarsG (O : Oracle) (R : InputRead) (L : Link) (bs : List Binding) : Prop :=
  ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
    (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
      L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
    ∃ vs ws B, lookup_var bs c = .Ok (.IntV (L.lcCode O (linkCd O R.program) R c ps b h
        (((L.la.lookup c).getD []).map Prod.fst) ws)) ∧
      codesAt (linkCT O (linkCd O R.program) R L) h (codesT O R.program (linkCd O R.program))
        (L.lcCode O (linkCd O R.program) R c ps b h (((L.la.lookup c).getD []).map Prod.fst) ws) = some B ∧
      B (.ClosureV ps b (.Env [] vs)) ∧ CodeTy O R L h (.ClosureV ps b (.Env [] vs)) ∧
      List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧ lookup_var bs p.2 = .Ok v ∧
        CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c) p.1 w v) ((L.la.lookup c).getD []) ws ∧
      ∀ p ∈ (L.la.lookup c).getD [], givenCap R L c ((L.la.lookup c).getD []) p = true →
        ∃ T w, R.vars.lookup p.1 = some T ∧ lookup_var vs p.1 = .Ok w ∧
          ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true

/-- `LamVarsG` reads of a link only what these equations are about. -/
theorem LamVarsG.link {O : Oracle} {R : InputRead} {L L' : Link} {bs : List Binding}
    (H : LamVarsG O R L bs) (hlc : L.lc = L'.lc) (hla : L.la = L'.la) (hg : L.ωg = L'.ωg)
    (hcap : ∀ c p, L.capOk R c p = L'.capOk R c p) (hm : (L.sig R).cmap = (L'.sig R).cmap)
    (hk : (L.sig R).kinds = (L'.sig R).kinds) (hl : ∀ c, (L.sig R).lamKind c = (L'.sig R).lamKind c)
    (hCd : CodeTy O R L = CodeTy O R L')
    (hCT : linkCT O (linkCd O R.program) R L = linkCT O (linkCd O R.program) R L')
    (hcode : ∀ c ps b h xs, L.lcCode O (linkCd O R.program) R c ps b h xs =
      L'.lcCode O (linkCd O R.program) R c ps b h xs)
    (hctx : L.ctx R = L'.ctx R) : LamVarsG O R L' bs := by
  intro c ps b h h1 h2
  rw [← hlc] at h1
  simp only [← hla, ← hg, ← hcap] at h2
  have := H c ps b h h1 h2
  unfold CapVal givenCap at this ⊢
  rw [hCd, hCT, hcode, hla, hl, hm, hk, hctx] at this
  exact this

omit [ByResults] in
theorem lookup_over {f : Id → Value} {vs : List Binding} {x : Id} : ∀ {as : List (Id × Id)},
    lookup_var (append_env (as.map fun p => .Binding p.1 (f p.1)) vs) x =
      if as.any (·.1 == x) then .Ok (f x) else lookup_var vs x
  | [] => by simp [append_env]
  | p :: as => by
    have ih := lookup_over (f := f) (vs := vs) (x := x) (as := as)
    simp only [List.map_cons, append_env, lookup_var, List.any_cons]
    by_cases h : x = p.1
    · subst h; simp
    · have h' : (p.1 == x) = false := by simpa using fun e => h e.symm
      simp only [h, dite_false, h', Bool.false_or]
      exact ih

/-- What the link gives of the lambdas of the query, with the values of the variables of the input. -/
theorem lamVarsG_of_linked {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) : LamVarsG O R L0 bs := by
  have H : LamVarsG O R L bs := fun c ps b h h1 h2 => by
    obtain ⟨⟨vs0, ws, B, hc, hj, hB, hcd, hcaps⟩, hall⟩ := hL.vars bs hbs c ps b h h1 h2
    obtain ⟨bsI, B0, hEnv, hg⟩ := hL.given bs hbs
    generalize has : (L.la.lookup c).getD [] = as at *
    have : Nonempty Value := ⟨.UnitV⟩
    let val : Id → Value := fun x => match lookup_var bsI x with | .Ok v => v | _ => .UnitV
    let As := as.filter (givenCap R L c as)
    -- a captured variable of the input has there the value that the query has the lowering of
    have hgiv : ∀ p ∈ as, givenCap R L c as p = true → (∃ T, R.vars.lookup p.1 = some T ∧
        ∀ E, O.has_type R.program (.Env [] E) (val p.1) (erase T) = true) ∧ ∀ v, lookup_var bs p.2 = .Ok v →
        CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c) p.1 (val p.1) v := by
      intro p hp hq
      unfold givenCap at hq
      obtain ⟨-, hq⟩ := Bool.and_eq_true_iff.mp hq
      split at hq
      swap
      · cases hq
      next y k T hctx hT =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨⟨rfl, hk⟩, hgt⟩ := hq
      have hk := LK.eqB_eq _ _ hk
      obtain ⟨w, hw, ht⟩ := hg _ _ hT hgt
      obtain ⟨w', hw', hh, v', hvk, hev⟩ := hEnv _ _ _ hctx
      simp only [env_vars] at hw'
      rw [hw] at hw'; cases hw'
      have hval : val p.1 = w := by simp only [val, hw]
      rw [hval]
      refine ⟨⟨T, hT, ht⟩, fun v hv => ?_⟩
      have hev := hev (max B0 1) (le_max_left _ _)
      simp only [fevalA, env_vars] at hev
      rw [hv] at hev
      cases hev
      exact ⟨hk ▸ hh, hk ▸ hvk⟩
    have huniq : ∀ p ∈ as, (As.any (·.1 == p.1)) = true → givenCap R L c as p = true := by
      intro p hp h
      obtain ⟨q, hq, he⟩ := List.any_eq_true.mp h
      obtain ⟨hq, hG⟩ := List.mem_filter.mp hq
      have he : q.1 = p.1 := by simpa using he
      have h3 := (Bool.and_eq_true_iff.mp hG).1
      have := List.all_eq_true.mp h3 p hp
      simp only [he, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
      rw [show p = q from Prod.ext he.symm this]; exact hG
    have hlu : ∀ p ∈ as, ∀ w v, lookup_var vs0 p.1 = .Ok w → lookup_var bs p.2 = .Ok v →
        CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c) p.1 w v →
        ∃ w', lookup_var (append_env (As.map fun p => .Binding p.1 (val p.1)) vs0) p.1 = .Ok w' ∧
          CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
            (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c) p.1 w' v := by
      intro p hp w v hw hv hcv
      rw [lookup_over]
      by_cases h : As.any (·.1 == p.1) = true
      · simp only [h, ite_true]
        exact ⟨_, rfl, (hgiv p hp (huniq p hp h)).2 v hv⟩
      · simp only [h]
        exact ⟨w, hw, hcv⟩
    have h1' : List.Forall₂ (fun p v => lookup_var bs p.2 = .Ok v) as ws :=
      hcaps.imp fun _ _ ⟨_, _, h, _⟩ => h
    obtain ⟨B', hj', hB', hcd'⟩ := hall (append_env (As.map fun p => .Binding p.1 (val p.1)) vs0) ws ws h1'
      (forall₂_mem_imp hcaps fun p hp v ⟨w, hw, hv, hcv⟩ => hlu p hp w v hw hv hcv) rfl
    refine ⟨_, ws, B', hc, hj', hB', hcd', forall₂_mem_imp hcaps fun p hp v ⟨w, hw, hv, hcv⟩ => ?_, fun p hp hG => ?_⟩
    · obtain ⟨w', h3, h4⟩ := hlu p hp w v hw hv hcv
      exact ⟨w', by rw [Inox.Canon.lookup_sort_trim (h2 p hp).1]; exact h3, hv, h4⟩
    · obtain ⟨⟨T, hT, ht⟩, -⟩ := hgiv p hp hG
      refine ⟨T, val p.1, hT, ?_, ht⟩
      rw [Inox.Canon.lookup_sort_trim (h2 p hp).1, lookup_over]
      have : As.any (·.1 == p.1) = true := List.any_eq_true.mpr ⟨p, List.mem_filter.mpr ⟨hp, hG⟩, by simp⟩
      simp only [this, ite_true]
  have hcap := capOk_link hL.link
  obtain ⟨Bs, h | h⟩ := hL.link <;> clear hL hbs <;>
    refine H.link ?_ ?_ ?_ hcap ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> rw [h] <;> rfl
where
  forall₂_mem_imp {α β : Type} {P Q : α → β → Prop} : ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys → (∀ x ∈ xs, ∀ y, P x y → Q x y) → List.Forall₂ Q xs ys
    | _, _, .nil, _ => .nil
    | _, _, .cons h hs, hf => .cons (hf _ (.head _) _ h) (forall₂_mem_imp hs fun x hx => hf x (.tail _ hx))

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
    exact ((hR hg.1).1 _ hg.2 E w).2 ⟨hpl.2, hper⟩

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
  (capVTy R L c x k).any (fun T => foTy R.sorts (foSorts R.ctors R.sorts) (erase T) ||
      compTy (compSorts R.ctors R.sorts) (erase T)) ||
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
    withSems R (fun C => typedAs W V (parTF R) R.funs R.ctors R.sorts (R.stepGt (.Lambda ps b))
      (typedHeads R W V (R.stepGt (.Lambda ps b))) R.admits 200 (capHeads R L c kd as) []
      { funs := capFuns R L kd as, calls := C } Γ (capTyped R L kd as) (.Lambda ps b) (.FunctionType Ts U)) &&
    lamNeed R L c kd as ps b

/-- The value that the lambda `c` captures by the pair `p` of `as` is of the type `T`, and of this type as Inox types
it: values of the type are, or the link shows it of the function value, or `told` says so, as of the values of
variables of the input. -/
def capAtTy (R : InputRead) (L : Link) (told : Id × Id → Option Ty) (c : Id) (kd : Id → LK) (as : List (Id × Id)) (p : Id × Id) (T : Ty) : Bool :=
  (capVTy R L c p.1 (kd p.1)).any (fun U => ebeq (erase U) T) &&
    (totalTy R.ctors R.sorts T || ((capTyped R L kd as).lookup p.1).any (ebeq · T) ||
      (told p).any fun U => ebeq (erase U) T)

/-- The lambda of the parameters `ps`, of the types `Ts`, and the body `b`, of the type `U`, is one of `TypedLams`, and
the values that it captures, `as`, are of the types of their variables. `told` gives types of some of them. -/
def lamTold [TypedLams] (R : InputRead) (L : Link) (told : Id × Id → Option Ty) (c : Id) (kd : Id → LK) (as : List (Id × Id))
    (ps : List Param) (b : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  TypedLams.lams.any fun (qs, b', ctx) => paramsBeq ps qs && exprBeq b b' &&
    (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
    ebeqs (erase_all Ts) Ts && ebeq (erase U) U && ebeqs (erase_all (param_types ps)) Ts &&
    (tcE R.ctors R.sorts (R.stepGt (.Lambda ps b)) [] (lamCtx ps (ctxL ctx)) b).any (ebeq · U) &&
    (fvE (.Lambda ps b)).all fun x => as.any fun p => p.1 == x &&
      (ctx_type ctx x).any fun T => capAtTy R L told c kd as p (erase T)

/-- The body `b` of a lambda of the parameters `ps`, which captures `as`, has values at arguments of the
types `Ts` (`lam_applies`). -/
def lamRuns (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (c : Id)
    (kd : Id → LK) (as : List (Id × Id)) (ps : List Param) (b : Expr) (Ts : List Ty) : Bool :=
  let Γ := capTys R L c kd as
  (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
    tcvTys R.sorts (tcvSorts R.ctors R.sorts) Ts && decide ((param_ids ps).length = Ts.length) &&
    (fvE (.Lambda ps b)).all (fun x => (ibVarTy Γ x).isSome) &&
    withSems R (fun C =>
      let F := Known.pars { funs := (capFuns R L kd as).filter fun p => !mem_id p.1 (param_ids ps), calls := C }
        (parTF R) (param_ids ps) Ts
      if C.isEmpty then
        valuedIn W R.funs R.ctors R.sorts (R.stepGt (.Lambda ps b)) (typedHeads R W V (R.stepGt (.Lambda ps b))) 200
          (capHeads R L c kd as && Ts.all (foArg R.ctors R.sorts)) [] F ((param_ids ps).zip Ts ++ Γ) b
      else valuedS R.funs R.ctors R.sorts (R.stepGt (.Lambda ps b)) 1000 [] (semVars ((param_ids ps).zip Ts ++ Γ)
        (parTyped R.funs R.ctors R.sorts (param_ids ps) Ts ++ (capTyped R L kd as).filter fun p => !mem_id p.1 (param_ids ps)) b)
        F ((param_ids ps).zip Ts ++ Γ) b) &&
    lamsPure R.ctors R.sorts (R.stepGt (.Lambda ps b)) [] ((param_ids ps).zip Ts ++ Γ) b

/-- The body `b` of a lambda of integers and Booleans has values, by `tk`, where the oracle has no opaque closures. -/
def lamTk (R : InputRead) (kd : Id → LK) (as : List (Id × Id)) (ps : List Param) (b : Expr)
    (Ts : List Ty) (U : Ty) : Bool :=
  match Ts.mapM skOf, skOf U with
  | some ks, some k => !R.exact && (param_ids ps).length == ks.length &&
      ((tk false (fkOf false R.program) ((param_ids ps).zip ks ++ capKinds kd as) b).map (·.1)) ==
        some k
  | _, _ => false

/-- The type that Inox gives to the value that the lambda `c` captures by the pair `p` of `as`, where it is that of a
variable of the input (`givenCap`). -/
def givenCapTy (R : InputRead) (L : Link) (c : Id) (as : List (Id × Id)) (p : Id × Id) : Option Ty :=
  if givenCap R L c as p then R.vars.lookup p.1 else none

/-- The variables of the query that name lambdas whose applications have values, at the types of these
lambdas: those whose closures Inox doesn't type whatever their bodies are (`codeTyped`). -/
def valLamRefs [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List TRef :=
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
            (lamTk R kd as ps b Ts U || lamValued R L W V c kd as ps b Ts U || lamTold R L (givenCapTy R L c as) c kd as ps b Ts U) then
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
  simp only [lamValued, capHeads, capTys, capVTy_interps, lamNeed_interps, typedHeads_interps, withSems_interps]
  rfl

theorem lamRuns_interps {R : InputRead} {is : List Interpretation} {L : Link} :
    lamRuns { R with interps := is } L = lamRuns R L := by
  funext W V c kd as ps b Ts
  simp only [lamRuns, capHeads, capTys, capVTy_interps, typedHeads_interps, withSems_interps]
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

theorem lamTold_interps [TypedLams] {R : InputRead} {is : List Interpretation} {L : Link} :
    lamTold { R with interps := is } L = lamTold R L := by
  have h1 : ∀ g c kd as p T, capAtTy { R with interps := is } L g c kd as p T = capAtTy R L g c kd as p T :=
    fun g c kd as p T => by
      simp only [capAtTy, capVTy_interps]
      rfl
  funext g c kd as ps b Ts U
  simp only [lamTold, h1]
  rfl

theorem lamTold_inBs [TypedLams] (R : InputRead) (L : Link) (bs : List Binding) :
    lamTold R (L.withInBs bs) = lamTold R L := by
  have h1 : ∀ g c kd as p T, capAtTy R (L.withInBs bs) g c kd as p T = capAtTy R L g c kd as p T :=
    fun g c kd as p T => by
      simp only [capAtTy, capVTy_inBs]
      rfl
  funext g c kd as ps b Ts U
  simp only [lamTold, h1]
  rfl

theorem valLamRefs_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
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
  have h7 : ∀ c as, givenCapTy { R with interps := is } L c as = givenCapTy R L c as := fun _ _ => rfl
  simp only [h1, h2, h3, h4, h5, h6, h7, lamTold_interps, contractVals_interps, contractTys_interps]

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
theorem lamTk_typed {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program)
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
  obtain ⟨⟨hx, hl⟩, n, hb⟩ := hc
  exact typed_lam hO hTW (InterpsOk.noOpaque (by simpa using hx)) htcv (mapM_skOf hks) hk (fkOf_ok false _) (envK_capKinds h) hl hb E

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
  by_cases hN : O.AdmitsAny R.program ∨ progPartial R.program = true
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
  · have hv := tcv_valTy (capVTy_typed hS hcl hT hh)
    exact hF.elim (noAsmV_of_fo · hv) fun hF => noAsmV_of_noFn _ (comp_no_closure hF hv)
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
    (hW : CallsV O R.program (HeadV O R) W) (hD : ByResults.on → partFns R.program = false → TypesDetR O R.program) {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hc : lamValued R L W V c kd as ps b Ts U = true)
    (htcv : TCV O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs))) (E : List Binding) :
    O.has_type R.program (.Env [] E) (.ClosureV ps b (.Env [] vs)) (.FunctionType Ts U) = true := by
  simp only [lamValued, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hS, hT, hU⟩, hfv⟩, hb⟩, hnd⟩ := hc
  obtain ⟨hΓ, hbd⟩ := capTys_typed hcl hS h
  obtain ⟨C, hb, hCv, hCt⟩ := withSems_ok hO hRsp hTW hb
  exact hTW.detC _ _ (typedAs_clo hO hRsp hTW hW (stepGt_sub hO hTW (.Lambda ps b))
    (rich_heads hO hTW (stepGt_sub hO hTW (.Lambda ps b)) hRsp hW hV) (fun _ _ _ => HeadV.typed) InterpsOk.admits hV
    (parTF_ok hO hTW hD) 200 tyAgree_nil
    hb (by rw [erase, ebeqs_sound hT, ebeq_sound hU]) hΓ
    (fun x hx => by
      have hs := List.all_eq_true.mp hfv x (fvE_sound _ hx)
      exact ⟨hbd x, fun _ => hs⟩)
    (knownV_calls (capFuns_vals hO hTW hR h) hCv) (capHeads_ok hTW hR h) (capTyped_ok hTW hR h) hCt htcv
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
    (hD : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {ps : List Param} {b : Expr} {Ts : List Ty} (hE1 : erase_all Ts = Ts)
    (hc : lamRuns R L W V c kd as ps b Ts = true) :
    AppsDet O R.program (.ClosureV ps b (.Env [] vs)) Ts := by
  simp only [lamRuns, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hS, hTs⟩, hl⟩, hfv⟩, hb⟩, hL⟩ := hc
  obtain ⟨hΓ, hbd⟩ := capTys_typed hcl hS h
  obtain ⟨C, hb, hCv, hCt⟩ := withSems_ok hO hRsp hTW hb
  intro E xs ho
  have hxs : TCVL O R.program Ts xs := hE1 ▸ tcvl_of_open hO hTW (hE1.symm ▸ hTs) ho
  obtain ⟨n, r, hr⟩ := lam_appliesS hO hTW hW (stepGt_sub hO hTW (.Lambda ps b))
    (rich_heads hO hTW (stepGt_sub hO hTW (.Lambda ps b)) hRsp hW hV) hE1 tyAgree_nil
    hΓ (fun x hx => by
      have hs := List.all_eq_true.mp hfv x (fvE_sound _ hx)
      exact ⟨hbd x, fun _ => hs⟩)
    (fun _ _ hpv hbs => knownV_pars hpv hbs <| knownV_calls (funsV_bind (capFuns_vals hO hTW hR h) hbs
      (q := fun f => !mem_id f (param_ids ps)) fun f hf hm => by
        simp [Inox.Canon.mem_id_iff.mpr hm] at hf) hCv) (capHeads_ok hTW hR h) hl
    (fun _ bs hbs => varsT_bind (capTyped_ok hTW hR h) hbs (q := fun f => !mem_id f (param_ids ps)) fun f hf hm => by
      simp [Inox.Canon.mem_id_iff.mpr hm] at hf)
    (by
      split at hb
      · exact .inl hb
      · next hC => exact .inr ⟨hCt fun h => hC (by simp [h]), hb⟩) hL hxs
    (parsV_of_open hTW.toAnswered (parTF_ok hO hTW hD) hxs ho) ho
  exact ⟨n, r, fapply_of_apply hO (decides hO hRsp hTW R.program) hr⟩

/-- The terms of `valLamRefs` are at types without variables. -/
theorem valLamRefs_closed [TypedLams] {R : InputRead} {r : TermSteps} {L : Link} :
    ∀ t ∈ valLamRefs R r L, t.tenv = [] ∧ t.ctx = [] := by
  intro t ht
  obtain ⟨⟨c, x⟩, -, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  repeat' split at ht
  all_goals first
    | (cases ht; done)
    | (cases ht; exact ⟨rfl, rfl⟩)

omit [ByResults] in
/-- A value of type-checked closures is admissible at its type. -/
theorem admissible_of_tcv' {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {T : Ty} {v : Value}
    (h : TCV O P (erase T) v) : admissible O P (O.lambdas P) T v = true :=
  admissible_of_tcad (distinctEv_of_respecting hO.toSoundRest hTW.respecting) h

/-- The lambdas of `lamTold` are of their types. -/
theorem lamTold_typed [FunTyping] [TypedLams] {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTl : O.TypesLams R.program TypedLams.lams)
    (hR : ByResults.on → ResTold O R.program) (hcl : L.CloSorts R (L.cloSorts R))
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {told : Id × Id → Option Ty} (hg : ∀ p ∈ as, ∀ T, told p = some T → ∃ w, lookup_var vs p.1 = .Ok w ∧
      ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true)
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} (hc : lamTold R L told c kd as ps b Ts U = true)
    (htcv : TCV O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs))) (E : List Binding) :
    O.has_type R.program (.Env [] E) (.ClosureV ps b (.Env [] vs)) (.FunctionType Ts U) = true := by
  obtain ⟨⟨qs, b', ctx⟩, hm, hc⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hq, hb⟩, hS⟩, hT⟩, hU⟩, hpT⟩, hbt⟩, hfv⟩ := hc
  obtain rfl := paramsBeq_eq hq
  obtain rfl := exprBeq_eq _ _ hb
  have eT := ebeqs_sound hT
  have eU := ebeq_sound hU
  -- the captured values, of the types of their variables
  have cap : ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, ctx_type ctx x = some T ∧ lookup_var vs x = .Ok w ∧
      TCV O R.program (erase T) w ∧ ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true := by
    intro x hx
    obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hfv x (fvE_sound _ hx))
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at hc
    obtain ⟨rfl, T, hT, hc⟩ := hc
    obtain ⟨w, hw, hh⟩ := h p hp
    simp only [capAtTy, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at hc
    obtain ⟨⟨V, hV, he⟩, hc⟩ := hc
    have hv : TCV O R.program (erase T) w := ebeq_sound he ▸ capVTy_typed hS hcl hV hh
    refine ⟨T, w, hT, hw, hv, fun E => ?_⟩
    rcases hc with (hc | ⟨V, hV, he⟩) | ⟨V, hV, he⟩
    · exact hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr hc) (erase_erase T) E hv)
    · exact hTW.detC _ _ (ebeq_sound he ▸ capTyped_ok hTW hR h _ _ w hV hw E)
    · obtain ⟨w', hw', ht⟩ := hg p hp V hV
      rw [hw] at hw'; cases hw'
      exact ebeq_sound he ▸ ht E
  have := hTl ps b ctx hm vs Ts U
    (fun x hx => let ⟨T, w, h1, h2, _, h4⟩ := cap x hx; ⟨T, w, h1, h2, h4⟩)
    (fun x hx => let ⟨T, w, h1, h2, h3, _⟩ := cap x hx
      ⟨T, w, h1, h2, admissible_of_tcv' hO hTW (by rw [erase_erase]; exact h3)⟩)
    (by rw [ebeqs_sound hpT, eT])
    (by
      obtain ⟨GT, hGT, hA⟩ := stepGt_sub hO hTW (R := R) (.Lambda ps b)
      obtain ⟨V, hV, he⟩ := Option.any_eq_true .. |>.mp hbt
      obtain rfl := ebeq_sound he
      exact ⟨GT, hGT, by rw [eU]; exact tcE_mono hA _ _ _ hV⟩)
    (admissible_of_tcv' hO hTW (by simp only [erase, eT, eU]; exact htcv)) E
  rwa [eT, eU] at this

/-- The typings of `valLamRefs` hold. -/
theorem valLamRefs_hold [FunTyping] [TypedLams] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    {r : TermSteps} {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hit : R.InterpsTyped O)
    (hD : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    (hcl : L.CloSorts R (L.cloSorts R)) {env : Env}
    (hTl : O.TypesLams R.program TypedLams.lams)
    (hLm : LamVarsG O R L (env_vars env)) {M : SmtModel}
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
  obtain ⟨vs, ws, B, hcv, hj, hB, hcd, hcaps, hgiv⟩ :=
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
    ⟨(or_assoc.mp hc).elim (fun hc => lamTk_typed hO hTW hE hc htcv []) fun hc => hc.elim
      (fun hc => lamValued_typed hO hRsp hTW hR hcl (contractVals_ok hO hRsp hTW hit headV_arrow _) hD
        (contractTys_ok hO hRsp hTW hit _) hE hc htcv [])
      fun hc => lamTold_typed hO hTW hTl hR hcl hE (fun p hp T h => by
        unfold givenCapTy at h
        split at h
        · next hG => obtain ⟨T', w, h1, h2, h3⟩ := hgiv p hp hG; rw [h1] at h; cases h; exact ⟨w, h2, h3⟩
        · cases h) hc htcv [], vk_all hvk⟩,
    hvk⟩
where
  forall₂_mem {α β : Type} {P : α → β → Prop} : ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys → ∀ x ∈ xs, ∃ y, y ∈ ys ∧ P x y
    | _, _, .cons h _, _, .head _ => ⟨_, .head _, h⟩
    | _, _, .cons _ hs, x, .tail _ hm =>
      let ⟨y, hy, h⟩ := forall₂_mem hs x hm
      ⟨y, .tail _ hy, h⟩

end Inox.Certify
