/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamInner
public import Inox.Joined.ApplyLams
public import Inox.Joined.SameAt
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Terms of captured variables in lambdas inside of a lambda

`LamSrc.Coded.lift` takes the terms of the captured variables of scalars out of the body of a lambda, where
evaluation of the body reaches them. Here they are also taken out of the lambdas in the body, however deep:
`fun x => fun y => h x + y + 2 * n` has the code of the lambda that captures the value of `2 * n`.
Evaluation of the body then gives closures that capture other values, and these are of one class as their
results are, level by level (`nestOk_same`): at arguments of the outer lambda, the closures of the lambdas
of its body are of one class, and what is left of the body has results of one class in environments of
values of the same classes.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! ## The check -/

/-- The type of the expression `e`, as its lambdas type check in `Γ`. -/
def lamTy (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) : Option Ty :=
  tcE R.ctors R.sorts (instL (lamGtU R e)) [] (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e

/-- Lambdas in the same place of a template and of its two sides, the variable `x` that stands for them, and
their type. -/
structure NestLam where
  x : Id
  T : Ty
  l0 : Expr
  l1 : Expr
  l2 : Expr

/-- The lambdas in the same places of `e0`, `e1` and `e2`, with names of the depth `k`. -/
def nestLams (R : InputRead) (Γ : List (Id × Ty)) (k : Nat) (e0 e1 e2 : Expr) : Option (List NestLam) :=
  let ls := (topLams 1000 e0).zip ((topLams 1000 e1).zip (topLams 1000 e2))
  let ls := ls.foldl (fun acc (l0, l1, l2) => if acc.any fun q => exprEq 1000 q.1 l0 && exprEq 1000 q.2.1 l1 &&
    exprEq 1000 q.2.2 l2 then acc else acc ++ [(l0, l1, l2)]) []
  ls.zipIdx.mapM fun ((l0, l1, l2), i) => (lamTy R Γ l2).map fun T =>
    ⟨"nest$" ++ toString k ++ "$" ++ toString i, T, l0, l1, l2⟩

/-- What `cutBy` asks of the variables `H`, in the body of a lambda of the parameters `ps`: they are of
lambdas, and neither parameters nor free in these. -/
def nestCutOk (ps : List Param) (H : List (Id × Expr)) : Bool :=
  H.all fun p => !(param_ids ps).contains p.1 && (p.2 matches .Lambda _ _) &&
    H.all fun q => !occurs_free q.1 p.2

section
variable [ByResults]

/-- The lambdas of the parameters `ps` and of the bodies `e1` and `e2`, the two sides of the template `e0`
with the holes `σ` at any depth, are of the type `Ts → U` in `Γ`, and of one class in the environments that
give the terms of each hole one value (`nestOk_same`). -/
def nestOk (R : InputRead) (σ : List (Id × Expr × Expr)) :
    Nat → List (Id × Ty) → List Param → List Ty → Ty → Expr → Expr → Expr → Bool
  | 0, _, _, _, _, _, _, _ => false
  | k + 1, Γ, ps, Ts, U, e0, e1, e2 =>
    let Γ' := (param_ids ps).zip Ts ++ Γ
    match nestLams R Γ' k e0 e1 e2 with
    | none => false
    | some Hs =>
      let X := Hs.map NestLam.x
      let H1 := Hs.map fun h => (h.x, h.l1)
      let H2 := Hs.map fun h => (h.x, h.l2)
      match cutBy (Hs.map fun h => (h.x, h.l0)) e0, cutBy H1 e1, cutBy H2 e2 with
      | some t0, some t1, some t2 =>
        exprEq 1000 t1 (cutE (cut1 σ) t0) && exprEq 1000 t2 (cutE (cut2 σ) t0) &&
        noBind (fun x => decide (x ∈ cutKeys σ)) t0 &&
        ((cutHs σ).all fun x => !occurs_free x (cutE (cut1 σ) t0)) &&
        ((param_ids ps ++ X).all fun x => !decide (x ∈ cutKeys σ)) &&
        decide X.Nodup && nestCutOk ps H1 && nestCutOk ps H2 && resOkB R U &&
        lamWfC R Γ (.Lambda ps e1) (.FunctionType Ts U) &&
        lamWfC R Γ (.Lambda ps e2) (.FunctionType Ts U) &&
        lamWfC R (Hs.map (fun h => (h.x, h.T)) ++ Γ) (.Lambda ps t2) (.FunctionType Ts U) &&
        Hs.all fun h => match h.l0, h.l1, h.l2, h.T with
          | .Lambda _ c0, .Lambda _ c1, .Lambda qs c2, .FunctionType Ts' U' =>
            exprEq 1000 h.l1 (.Lambda qs c1) && nestOk R σ k Γ' qs Ts' U' c0 c1 c2
          | _, _, _, _ => false
      | _, _, _ => false

end

/-! ## Soundness -/

section
variable [inst : Inox.Bridge.FunTyping] [ByResults]
variable {O : Oracle}

/-- An expression has the value of the one with variables in the place of lambdas, where the variables
have the values of these. -/
theorem cutBy_evalW {P : Program} {ps : List Param} {H : List (Id × Expr)} {e t : Expr} (h : cutBy H e = some t)
    (hok : nestCutOk ps H = true) {vs : List Binding} {φ : Id → Value} (hφ : ∀ p ∈ H, φ p.1 = lamVal vs p.2)
    {W : Oracle} (hW : World O P W) (n : Int) :
    eval W P true n (.Env [] vs) e = eval W P true n (.Env [] (bindBy φ (H.map Prod.fst) vs)) t := by
  obtain ⟨qa, rfl⟩ := world_answers hW
  simp only [nestCutOk, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hok
  simp only [eval_withAnswers_eq]
  refine cutBy_eval (answerAsm_local (P := P) qa) h (fun p hp q hq => (hok p hp).2 q hq) fun p hp => ?_
  have hl := (hok p hp).1.2
  rw [hφ p hp]
  split at hl
  · next ps b hb => rw [hb, feval_lam, lamVal]
  · cases hl

theorem bind_lookup_mem {ids : List Id} {xs : List Value} {bx : List Binding} (h : bind_all ids xs = .Ok bx)
    (V V' : List Binding) {z : Id} (hz : z ∈ ids) :
    lookup_var (append_env bx V) z = lookup_var (append_env bx V') z := by
  rw [Inox.Closures.lookup_append _ _ h, Inox.Closures.lookup_append _ _ h, ite_eq_left hz, ite_eq_left hz]

/-- Values of one class at the types of parameters, bound to these. -/
theorem envSame_params {P : Program} [EvalAdmits (.admitted O P) P] {Γ : List (Id × Ty)} {V : List Binding} (hV : EnvSame O P Γ V V) :
    ∀ {is : List Id} {Ts : List Ty} {xs : List Value} {bx : List Binding}, SelfTs O P (erase_all Ts) xs →
      bind_all is xs = .Ok bx → EnvSame O P (is.zip Ts ++ Γ) (append_env bx V) (append_env bx V)
  | [], Ts, [], bx, _, hb => by
    simp only [bind_all, Result.Ok.injEq] at hb
    subst hb
    simpa [append_env] using hV
  | [], _, _ :: _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, _, [], _, _, hb => by simp [bind_all] at hb
  | i :: is, [], _ :: _, _, hx, _ => by cases hx.1
  | i :: is, T :: Ts, x :: xs, bx, hx, hb => by
    simp only [erase_all] at hx
    obtain ⟨hx, hxs⟩ := selfTs_consW hx
    simp only [bind_all] at hb
    split at hb <;> cases hb
    next bs hbs =>
    intro z T' hz
    simp only [List.zip_cons_cons, List.cons_append, ibVarTy] at hz
    split at hz
    · next h =>
      cases hz
      subst h
      exact .inl ⟨x, x, by simp [append_env, lookup_var], by simp [append_env, lookup_var], .step (cstep_self hx)⟩
    · next h =>
      have := envSame_params hV hxs hbs z T' hz
      simpa [append_env, lookup_var, h] using this

theorem params_bound {Γ : List (Id × Ty)} {V : List Binding} (hb : ∀ p ∈ Γ, ∃ a, lookup_var V p.1 = .Ok a)
    {is : List Id} {xs : List Value} {bx : List Binding} (h : bind_all is xs = .Ok bx) (Ts : List Ty) :
    ∀ p ∈ is.zip Ts ++ Γ, ∃ a, lookup_var (append_env bx V) p.1 = .Ok a := by
  have key : ∀ z ∈ is, ∃ a, lookup_var (append_env bx V) z = .Ok a := by
    clear hb
    induction is generalizing xs bx with
    | nil => simp
    | cons i is ih =>
      cases xs with
      | nil => simp [bind_all] at h
      | cons x xs =>
        simp only [bind_all] at h
        split at h <;> cases h
        next bs hbs =>
        intro z hz
        by_cases hzi : z = i
        · exact ⟨x, by simp [append_env, lookup_var, hzi]⟩
        · obtain ⟨a, ha⟩ := ih hbs z (by simpa [hzi] using hz)
          exact ⟨a, by simpa [append_env, lookup_var, hzi] using ha⟩
  intro p hp
  by_cases hz : p.1 ∈ is
  · exact key _ hz
  · rcases List.mem_append.mp hp with hp | hp
    · exact absurd (List.of_mem_zip hp).1 hz
    · rw [lookup_bind_not _ h hz]
      exact hb p hp

/-- The body of a lambda has in what the lambda captures of an environment the value that it has in this. -/
theorem eval_captured {P : Program} {W : Oracle} {ps : List Param} {xs : List Value} {bx : List Binding}
    (hb : bind_all (param_ids ps) xs = .Ok bx) {V : List Binding} {b : Expr} {n : Int} :
    eval W P true n (.Env [] (append_env bx (sort_bindings (trim_vars (.Lambda ps b) [] V)))) b =
      eval W P true n (.Env [] (append_env bx V)) b := by
  refine Inox.Local.eval_local (fun z hz => ?_) n
  by_cases hp : z ∈ param_ids ps
  · exact bind_lookup_mem hb _ _ hp
  · rw [lookup_bind_not _ hb hp, lookup_bind_not _ hb hp]
    exact Inox.Canon.lookup_sort_trim (by
      simp only [occurs_free, hz]
      simp [mt Inox.Canon.mem_id_iff.mp hp]) V

/-- What evaluation of `b` in `V` and of `b'` in `V'` have in common, after the arguments of `ps`, the
closures of the lambdas of these bodies have. -/
theorem apply_lamVal {P : Program} {W : Oracle} {ps : List Param} {b b' : Expr} {V V' : List Binding}
    {xs : List Value} {bx : List Binding} (hb : bind_all (param_ids ps) xs = .Ok bx) {n : Int}
    (h : eval W P true (n - 1) (.Env [] (append_env bx V)) b = eval W P true (n - 1) (.Env [] (append_env bx V')) b') :
    apply W P true n (lamVal V (.Lambda ps b)) xs = apply W P true n (lamVal V' (.Lambda ps b')) xs := by
  simp only [lamVal, capture]
  rw [apply, apply]
  split
  · rfl
  · rw [hb]
    dsimp only
    rw [eval_captured hb, eval_captured hb, h]

/-- **The closures of the two sides of a template, with holes in lambdas at any depth, are of one class** in the
environments that give the terms of each hole one value, with enough fuel. -/
theorem nestOk_same (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {σ : List (Id × Expr × Expr)} {N : Int} : ∀ {k : Nat} {Γ : List (Id × Ty)} {ps : List Param} {Ts : List Ty} {U : Ty}
    {e0 e1 e2 : Expr}, nestOk R σ k Γ ps Ts U e0 e1 e2 = true → ∀ {V : List Binding},
    EnvSame O R.program Γ V V → (∀ p ∈ Γ, ∃ a, lookup_var V p.1 = .Ok a) →
    (∀ {W : Oracle}, World O R.program W → ∀ n, N ≤ n → ∀ p ∈ σ,
      eval W R.program true n (.Env [] V) p.2.1 = eval W R.program true n (.Env [] V) p.2.2) →
    CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (lamVal V (.Lambda ps e1))
      (lamVal V (.Lambda ps e2)) := by
  intro k
  induction k with
  | zero => intro Γ ps Ts U e0 e1 e2 h; simp [nestOk] at h
  | succ k ih =>
  intro Γ ps Ts U e0 e1 e2 h V hV hVb hσ
  rw [nestOk] at h
  dsimp only at h
  split at h
  · cases h
  next Hs hHs =>
  split at h
  swap
  · cases h
  next t0 t1 t2 hc0 hc1 hc2 =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht1, ht2⟩, hnb⟩, hho⟩, hkeys⟩, hnd⟩, hk1⟩, hk2⟩, hU⟩, hw1⟩, hw2⟩, hw⟩, hrec⟩ := h
  have ht1 := Inox.Lowered.exprEq_eq _ _ _ ht1
  have ht2 := Inox.Lowered.exprEq_eq _ _ _ ht2
  rw [List.all_eq_true] at hho hkeys hrec
  have hw1 := lamWfC_spec hw1
  have hw2 := lamWfC_spec hw2
  have hw := lamWfC_spec hw
  have self : ∀ {Γ : List (Id × Ty)} {V : List Binding} {e : Expr}, LamWf R Γ (.Lambda ps e) (.FunctionType Ts U) →
      EnvSame O R.program Γ V V → (∀ p ∈ Γ, ∃ a, lookup_var V p.1 = .Ok a) →
      SelfT O R.program (.FunctionType (erase_all Ts) (erase U)) (lamVal V (.Lambda ps e)) := by
    intro Γ V e hw hV hVb
    obtain ⟨⟨h1, h2⟩, -⟩ := lamWf_letsFn (ds := []) hO hTW hR hw hw hVb hV
    rw [letsFn_nil hO] at h1 h2
    exact selfT_of_tcv h1.2 h2
  refine csame_of_at hO hTW (resOkB_spec hU) (self hw1 hV hVb) (self hw2 hV hVb)
    fun xs hxs => ?_
  by_cases hbx : ∃ bx, bind_all (param_ids ps) xs = .Ok bx
  swap
  · refine ⟨_, _, 0, .step (cstep_self (self hw1 hV hVb)), fun w n _ => ⟨rfl, ?_⟩⟩
    simp only [lamVal, capture]
    rw [apply, apply]
    split
    · rfl
    · split
      · next bx h => exact absurd ⟨bx, h⟩ hbx
      · rfl
      · rfl
  obtain ⟨bx, hbx⟩ := hbx
  have hV' := envSame_params hV hxs hbx
  have hVb' := params_bound hVb hbx Ts
  have hkey : ∀ x ∈ cutKeys σ, x ∉ param_ids ps ∧ x ∉ Hs.map NestLam.x := fun x hx => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [hx] using hkeys x (List.mem_append_left _ h)
    · simpa [hx] using hkeys x (List.mem_append_right _ h)
  have hσ' : ∀ {W : Oracle}, World O R.program W → ∀ n, N ≤ n → ∀ p ∈ σ,
      eval W R.program true n (.Env [] (append_env bx V)) p.2.1 =
        eval W R.program true n (.Env [] (append_env bx V)) p.2.2 := fun w n hn p hp => by
    rw [Inox.Local.eval_local (e := p.2.1) (v2 := V) (fun z hz => ?_),
      Inox.Local.eval_local (e := p.2.2) (v2 := V) (fun z hz => ?_)]
    · exact hσ w n hn p hp
    · exact lookup_bind_not _ hbx (hkey z (mem_cutKeys_fv hp (.inr (fvE_sound _ hz)))).1
    · exact lookup_bind_not _ hbx (hkey z (mem_cutKeys_fv hp (.inl (fvE_sound _ hz)))).1
  -- the closures of the lambdas of the bodies
  have hholes : ∀ h ∈ Hs, CSame O R.program (erase h.T) (lamVal (append_env bx V) h.l1)
      (lamVal (append_env bx V) h.l2) := by
    intro h hm
    have := hrec h hm
    split at this
    swap
    · cases this
    next _ c0 _ c1 qs c2 Ts' U' h0 h1 h2 hT =>
    simp only [Bool.and_eq_true] at this
    have he := Inox.Lowered.exprEq_eq _ _ _ this.1
    rw [he, h2, hT]
    simp only [erase]
    exact ih this.2 hV' hVb' hσ'
  let φ (f : NestLam → Expr) (x : Id) : Value :=
    ((Hs.find? fun h => h.x == x).map fun h => lamVal (append_env bx V) (f h)).getD .UnitV
  have hφ : ∀ f, ∀ h ∈ Hs, φ f h.x = lamVal (append_env bx V) (f h) := fun f h hm => by
    have : Hs.find? (fun q => q.x == h.x) = some h := by
      cases hf : Hs.find? (fun q => q.x == h.x) with
      | none => exact absurd (List.find?_eq_none.mp hf h hm) (by simp)
      | some h' =>
        have h1 := List.find?_some hf
        exact congrArg _ (List.inj_on_of_nodup_map hnd (List.mem_of_find?_eq_some hf) hm (by simpa using h1))
    simp only [φ, this, Option.map_some, Option.getD_some]
  let X := Hs.map NestLam.x
  have hlk : ∀ f, ∀ h ∈ Hs, ∀ V, lookup_var (bindBy (φ f) X V) h.x = .Ok (φ f h.x) := fun f h hm V => by
    simp only [lookup_bindBy, X, List.mem_map_of_mem (f := NestLam.x) hm, ite_true]
  have hln : ∀ f V x, x ∉ X → lookup_var (bindBy (φ f) X V) x = lookup_var V x := fun f V x hx => by
    simp only [lookup_bindBy, hx, ite_false]
  -- what is left of the bodies, in environments of the values of these
  have hΓ : ∀ f g, (∀ h ∈ Hs, CSame O R.program (erase h.T) (φ f h.x) (φ g h.x)) →
      EnvSame O R.program (Hs.map (fun h => (h.x, h.T)) ++ Γ) (bindBy (φ f) X V) (bindBy (φ g) X V) := by
    intro f g hfg x T hx
    rw [ibVarTy_append] at hx
    by_cases hxX : x ∈ X
    · obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hxX
      cases hi : ibVarTy (Hs.map fun h => (h.x, h.T)) h.x with
      | none =>
        obtain ⟨T', hT'⟩ := Option.isSome_iff_exists.mp (ibVarTy_append_some (D := Hs.map fun h => (h.x, h.T)) []
          (x := h.x) (by simpa [List.map_map, Function.comp_def] using List.mem_map_of_mem (f := NestLam.x) hm))
        rw [List.append_nil, hi] at hT'
        cases hT'
      | some T' =>
        rw [hi, Option.some_or] at hx
        cases hx
        obtain ⟨h', hm', he⟩ := List.mem_map.mp (ibVarTy_pair hi)
        simp only [Prod.mk.injEq] at he
        obtain ⟨he, rfl⟩ := he
        rw [← he]
        exact .inl ⟨_, _, hlk f h' hm' V, hlk g h' hm' V, hfg h' hm'⟩
    · rw [← ibVarTy_append, ibVarTy_append_not _ (by simpa [List.map_map, Function.comp_def, X] using hxX)] at hx
      rw [hln f V x hxX, hln g V x hxX]
      exact hV x T hx
  have hΓb : ∀ f, ∀ p ∈ Hs.map (fun h => (h.x, h.T)) ++ Γ, ∃ a, lookup_var (bindBy (φ f) X V) p.1 = .Ok a := by
    intro f p hp
    by_cases hx : p.1 ∈ X
    · obtain ⟨h, hm, he⟩ := List.mem_map.mp hx
      rw [← he]
      exact ⟨_, hlk f h hm V⟩
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hp
        exact absurd (List.mem_map_of_mem hm) hx
      · rw [hln f V _ hx]
        exact hVb p hp
  have hsame : ∀ h ∈ Hs, CSame O R.program (erase h.T) (φ NestLam.l1 h.x) (φ NestLam.l2 h.x) := fun h hm => by
    rw [hφ _ h hm, hφ _ h hm]
    exact hholes h hm
  have hs11 := hΓ NestLam.l1 NestLam.l1 fun h hm => .trans (hsame h hm) (.symm (hsame h hm))
  have hs22 := hΓ NestLam.l2 NestLam.l2 fun h hm => .trans (.symm (hsame h hm)) (hsame h hm)
  have hs12 := hΓ NestLam.l1 NestLam.l2 hsame
  have G1 : SelfT O R.program (erase (.FunctionType Ts U)) (lamVal (bindBy (φ NestLam.l1) X V) (.Lambda ps t2)) := by
    simp only [erase]; exact self hw hs11 (hΓb _)
  have G2 : SelfT O R.program (erase (.FunctionType Ts U)) (lamVal (bindBy (φ NestLam.l2) X V) (.Lambda ps t2)) := by
    simp only [erase]; exact self hw hs22 (hΓb _)
  obtain ⟨-, hcode⟩ := lamWf_letsFn (ds := []) hO hTW hR hw hw (hΓb _) hs12
  rw [letsFn_nil hO, letsFn_nil hO] at hcode
  have mid := chainCodeT_inv hO.toSoundRest (erase_erase _) (erase_erase _) (erase_erase _) hcode G1 G2
  simp only [erase] at mid
  -- the binding of the lambdas of the bodies goes around that of the arguments
  have hswap : ∀ {W : Oracle} (f : NestLam → Expr), nestCutOk ps (Hs.map fun h => (h.x, f h)) = true → ∀ (e : Expr) n,
      eval W R.program true n (.Env [] (bindBy (φ f) X (append_env bx V))) e =
        eval W R.program true n (.Env [] (append_env bx (bindBy (φ f) X V))) e := fun f hk e n => by
    refine Inox.Local.eval_local (fun z _ => ?_) n
    by_cases hz : z ∈ X
    · obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hz
      simp only [nestCutOk, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
      have := (hk _ (List.mem_map_of_mem hm)).1.1
      rw [lookup_bind_not _ hbx (by simpa using this), hlk f h hm, hlk f h hm]
    · rw [hln _ _ _ hz]
      by_cases hp : z ∈ param_ids ps
      · exact bind_lookup_mem hbx _ _ hp
      · rw [lookup_bind_not _ hbx hp, lookup_bind_not _ hbx hp, hln _ _ _ hz]
  have hfst : ∀ f : NestLam → Expr, (Hs.map fun h => (h.x, f h)).map Prod.fst = X := fun f => by
    simp [X, List.map_map, Function.comp_def]
  refine ⟨_, _, N + 1, mid, fun {W} w n hn => ⟨?_, ?_⟩⟩
  · refine apply_lamVal hbx ?_
    rw [cutBy_evalW hc1 hk1 (φ := φ NestLam.l1) (fun p hp => ?_) w, hfst, ← hswap _ hk1, ht1, ht2]
    · refine cut_eval hnb (fun _ _ _ => rfl) (fun x hx => by simpa using hho x hx) fun p hp => ?_
      rw [Inox.Local.eval_local (e := p.2.1) (v2 := append_env bx V) (fun z hz => ?_),
        Inox.Local.eval_local (e := p.2.2) (v2 := append_env bx V) (fun z hz => ?_)]
      · exact hσ' w _ (by omega) p hp
      · exact hln _ _ _ (hkey z (mem_cutKeys_fv hp (.inr (fvE_sound _ hz)))).2
      · exact hln _ _ _ (hkey z (mem_cutKeys_fv hp (.inl (fvE_sound _ hz)))).2
    · obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hp
      exact hφ _ h hm
  · refine apply_lamVal hbx ?_
    rw [cutBy_evalW hc2 hk2 (φ := φ NestLam.l2) (fun p hp => ?_) w, hfst, ← hswap _ hk2]
    obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hp
    exact hφ _ h hm

end

/-! ## The templates of a body with lambdas -/

/-- A template of the body of a lambda with holes at any depth. `b1` is the template with the terms in the
holes. -/
structure NestTemplate extends Template where
  b1 : Expr

/-- What the largest terms of the captured variables of scalars in an expression become, inside of its lambdas,
`k` deep, too: `ret` tells this from the number of the term and the term, as one of the copies `cps` that `σ`
gives the variables. -/
def nestAbs (cps : List (Id × LiftCap)) (σ : List (Id × Expr)) (ret : Nat → Expr → Expr) :
    Nat → Expr → StateM (List Hole) (Option Expr)
  | k + 1, .Lambda ps b => do
    if (param_ids ps).any fun x => (σ.lookup x).isSome then return none
    return some (.Lambda ps (← absE (nestAbs cps σ ret k) b))
  | _, e => do
    if !(fvE e).all fun x => (σ.lookup x).isSome then return none
    let t := cutE σ e
    match infer [] [] (cpCtx cps) t with
    | some T =>
      if !termOk cps t T.ty then return none
      let i := (← get).length
      modify fun hs => ⟨"hole!" ++ toString i, t, "term!" ++ toString i, T.ty⟩ :: hs
      return some (ret i t)
    | none => return none

section
variable [ByResults]

/-- The template of the body `c` of the lambda `s` whose holes are the largest terms of the captured
variables of scalars alone, in lambdas too. -/
def nestTemplateOf (s : LamSrc) (c : Expr) : NestTemplate :=
  let cp := (s.caps.filter fun p => selfK (s.kd p.src) && (scalarK p.ty).isSome &&
    !decide (p.src ∈ param_ids s.ps)).map fun p => ("copy!" ++ p.src, p.src)
  let σ := cp.map fun p => (p.2, Expr.Variable p.1)
  let cps := Template.cps ⟨c, c, [], cp⟩ s
  let of (ret : Nat → Expr → Expr) := (absE (nestAbs cps σ ret 20) c).run []
  let (e0, hs) := of fun i _ => .Variable ("hole!" ++ toString i)
  ⟨⟨e0, (of fun i _ => .Variable ("term!" ++ toString i)).1, hs.reverse, cp⟩, (of fun _ t => t).1⟩

namespace NestTemplate

/-- The type of the variable `x` where the template of the lambda `s` is evaluated: that of a copy, of the
value of a term, or of a variable that `s` captures. -/
def ty (t : NestTemplate) (R : InputRead) (L : Link) (s : LamSrc) (x : Id) : Option Ty :=
  match (t.cps s).lookup x with
  | some p => capKTy R L (s.kd p.src)
  | none => match t.hole x with
    | some h => (scalarK h.T).bind (capKTy R L)
    | none => (s.caps.find? (·.src == x)).bind fun p => capKTy R L (s.kd p.src)

/-- The types of the variables of the template. -/
def ctx (t : NestTemplate) (R : InputRead) (L : Link) (s : LamSrc) : List (Id × Ty) :=
  ((t.cps s).map Prod.fst ++ t.hs.map Hole.c ++ s.caps.map LiftCap.src).filterMap fun x =>
    (t.ty R L s x).map (x, ·)

/-- The template `t` is of the body `c` of the lambda `s`, whose arguments are of the types `Ts` and whose
results are of the type `U`. -/
def ok (t : NestTemplate) (R : InputRead) (L : Link) (s : LamSrc) (Ts : List Ty) (U : Ty) (c : Expr) : Bool :=
  s.okB && (t.lift s).okB && cpOk (t.cps s) && (t.hs.all fun h => termOk (t.cps s) h.t h.T) &&
  ((t.cps s).all fun p => selfK (s.kd p.2.src)) && resOkB R U &&
  (t.hs.all fun h => ((t.cps s).lookup h.c).isNone) &&
  ((fvE (.Lambda s.ps t.body)).all fun z => (t.hole z).isSome ||
    ((t.cps s).lookup z).isNone && s.caps.any fun p => p.src == z) &&
  (match lamPairsOf (.Lambda s.ps c) (.Lambda s.ps t.b1) with
    | some xs => xs.all fun | .IdPair x y => match (t.cps s).lookup y with
        | some p => p.src == x
        | none => y == x && (t.hole x).isNone && s.caps.any fun p => p.src == x
    | none => false) &&
  (t.lift s).typedB R L Ts U && nestOk R t.cut 20 (t.ctx R L s) s.ps Ts U t.e0 t.b1 t.body

end NestTemplate

/-- The lambdas that capture the values of the terms of the bodies of `s`, of the lambdas in these too, with
what these are. -/
def LamSrc.nestLifts (R : InputRead) (L : Link) (s : LamSrc) : List (List HoleKind × LamSrc) :=
  match L.appTy R s.h with
  | some (.FunctionType Ts U) =>
    (s.bodies R L Ts).filterMap fun c =>
      if (topLams 1000 c).isEmpty then none else
        let t := nestTemplateOf s c
        if t.ok R L s Ts U c then some (t.kinds, t.lift s) else none
  | _ => []

/-- `liftPairs`, with the terms in the lambdas of the bodies too. -/
def nestPairs (R : InputRead) (L : Link) (D : List Data) (s1 s2 : LamSrc) :
    List (List (SmtTerm × SmtTerm)) :=
  let l2 := s2.nestLifts R L
  (s1.nestLifts R L).flatMap fun (_, t1) => l2.flatMap fun (_, t2) =>
    (srcPairs R L D (fun s _ => [s.b]) t1 t2).map fun ts => (ts.filter fun t => t.1 != t.2).eraseDups

/-- `nestPairs` of the lambdas that `n1` and `n2` name. -/
def nestRefs (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) (n1 n2 : LamRef) :
    List (List (SmtTerm × SmtTerm)) :=
  match letSrc? R L D Γ n1, letSrc? R L D Γ n2 with
  | some s1, some s2 =>
    if s1.okB && !L.jfTy (erase (L.dTy R s1.h)) && (s2.okB && !L.jfTy (erase (L.dTy R s2.h))) then
      nestPairs R L D s1 s2 else []
  | _, _ => []

end

section
variable [inst : Inox.Bridge.FunTyping] [ByResults]

/-- `LamSrc.Coded.lift`, for the terms in the lambdas of the body too. -/
theorem LamSrc.Coded.nestLift {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program) {L : Link} [CloOk R L]
    {D : List Data} (hD : DataOk D) (hty : LogosTyping) {bs : List Binding} {M : SmtModel} (hw : model_wf M)
    {s : LamSrc} {u : SmtTerm} (h : s.Coded R L O D bs M u) {Ts : List Ty} {U : Ty}
    (hT : L.appTy R s.h = some (.FunctionType Ts U))
    {c : Expr} (hc : c ∈ sameBodies R (s.tys R L Ts) (s.facts R L Ts) s.ps s.b) {t : NestTemplate}
    (ht : t.ok R L s Ts U c = true) : (t.lift s).Coded R L O D bs M u := by
  simp only [NestTemplate.ok, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, hcp⟩, hts⟩, hsk⟩, hU⟩, hhc⟩, hfv⟩, hxs⟩, htc⟩, hn⟩ := ht
  refine h.liftBy hO hTW hD hty hw hT ok2 hcp hts hsk htc fun v ws w' hws hvals hvT hs1 hself => ?_
  rw [List.all_eq_true] at hts hhc hfv
  have hU := resOkB_spec hU
  have hcpm : ∀ q ∈ t.cps s, q.2 ∈ s.caps := fun q hq => by
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp hq
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
    exact List.mem_of_find?_eq_some hp'
  have hhole : ∀ h ∈ t.hs, t.hole h.c = some h := fun h hh => by
    have := ok2
    simp only [LamSrc.okB, Bool.and_eq_true, decide_eq_true_eq] at this
    have := this.1.2
    simp only [Template.lift, List.map_append, List.map_map] at this
    exact hole_of_mem (List.nodup_append.mp this).1 hh
  -- the environment of the copies, of the values of the terms, and of what `s` captures
  let val (h : Hole) : Value := w' ⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩
  let φ (x : Id) : Value := ((t.hole x).map val).getD .UnitV
  let V : List Binding := cpEnv (t.cps s) v ++ bindBy φ (t.hs.map Hole.c) (s.vars ws)
  have hmem : ∀ x h, t.hole x = some h → h ∈ t.hs ∧ h.c = x := fun x h hx =>
    ⟨List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩
  have V1 : ∀ x p, (t.cps s).lookup x = some p → lookup_var V x = .Ok (ws p) := fun x p hp => by
    rw [hvals.copy _ (lookup_memP hp)]
    simp only [V]
    rw [cpEnv_lookup, hp]
  have V2 : ∀ x h, (t.cps s).lookup x = none → t.hole x = some h → lookup_var V x = .Ok (val h) := fun x h hx hh => by
    simp only [V]
    rw [cpEnv_lookup, hx]
    obtain ⟨hm, he⟩ := hmem x h hh
    simp only [lookup_bindBy, ← he, List.mem_map_of_mem hm, ite_true, φ]
    rw [he, hh]
    rfl
  have V3 : ∀ x, (t.cps s).lookup x = none → t.hole x = none → lookup_var V x = lookup_var (s.vars ws) x :=
    fun x hx hh => by
      simp only [V]
      rw [cpEnv_lookup, hx]
      have : x ∉ t.hs.map Hole.c := fun hm => by
        obtain ⟨h, hm', rfl⟩ := List.mem_map.mp hm
        exact absurd (List.find?_eq_none.mp hh h hm') (by simp)
      simp only [lookup_bindBy, this, ite_false]
  have hself' : ∀ x T, t.ty R L s x = some T → ∃ a, lookup_var V x = .Ok a ∧ SelfT O R.program (erase T) a := by
    intro x T hx
    unfold NestTemplate.ty at hx
    split at hx
    · next p hp => exact ⟨_, V1 x p hp, self_of_kind hx (hws p (hcpm _ (lookup_memP hp)))⟩
    next hn1 =>
    split at hx
    · next h hh =>
      obtain ⟨k, hk, hx⟩ := Option.bind_eq_some_iff.mp hx
      exact ⟨_, V2 x h hn1 hh, self_of_kind hx ((scalar_val hk (hvals.term h (hmem x h hh).1).1).1 _
        (codesT O R.program (linkCd O R.program)) _ (linkCT O (linkCd O R.program) R L)).1⟩
    next hn2 =>
    obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.mp hx
    have hm := List.mem_of_find?_eq_some hp
    obtain rfl : p.src = x := by simpa using List.find?_some hp
    exact ⟨_, (V3 _ hn1 hn2).trans (LamSrc.lookup_vars ok1 ws p hm), self_of_kind hk (hws p hm)⟩
  have hΓ : EnvSame O R.program (t.ctx R L s) V V := by
    intro x T hx
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp (ibVarTy_pair hx)
    obtain ⟨T', hT', he⟩ := Option.map_eq_some_iff.mp hy
    cases he
    obtain ⟨a, ha, hs⟩ := hself' _ _ hT'
    exact .inl ⟨a, a, ha, ha, .step (cstep_self hs)⟩
  have hΓb : ∀ p ∈ t.ctx R L s, ∃ a, lookup_var V p.1 = .Ok a := by
    intro p hp
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hp
    obtain ⟨T', hT', rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨a, ha, -⟩ := hself' _ _ hT'
    exact ⟨a, ha⟩
  -- the two sides of the template
  have mid := nestOk_same (N := 0) hO hTW hR hn hΓ hΓb fun {W} w n _ p hp => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
    have hc := hhc h hh
    simp only [Option.isNone_iff_eq_none] at hc
    dsimp only
    rw [(hvals.term h hh).2 W (runs_world hO hTW w).rest _ _ _ fun x hx => ?_, eval, env_vars, V2 _ _ hc (hhole h hh)]
    have := hts h hh
    simp only [termOk, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (this.2 x (fvE_sound _ hx))
    have e := cpEnv_lookup (v := v) (V := []) (x := x) (t.cps s)
    rw [List.append_nil] at e
    rw [V1 x p hp, e, hp, hvals.copy _ (lookup_memP hp)]
  obtain ⟨m1, m2⟩ := csame_self mid
  refine .trans ?_ (.trans mid ?_)
  · split at hxs
    swap
    · cases hxs
    next xs hxs' =>
    rw [List.all_eq_true] at hxs
    have hpe := lamPairsOf_eq hxs'
    refine csame_of_evals hO hTW (fun e => stepGt_ext (instsOf_ok hO hTW) e) hU hc hpe (V1 := V) hs1 m1.1
      (fun ys hys bx hbx => LamSrc.ctxH ok1 hws hys hbx)
      (fun ys hys bx hbx => LamSrc.factsH ok1 hws hys hbx) (fun x y hm => ?_) fun W hW ys bx hbx n => ?_
    · have h := hxs _ hm
      dsimp only at h
      split at h
      · next p hp =>
        have := LamSrc.lookup_captured ok1 ws p (hcpm _ (lookup_memP hp))
        simp only [capture, env_vars] at this
        rw [← beq_iff_eq.mp h, this, V1 _ _ hp]
        exact rr_refl _
      · next hp =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.any_eq_true] at h
        obtain ⟨⟨rfl, h1⟩, p, hpm, rfl⟩ := h
        have := LamSrc.lookup_captured ok1 ws p hpm
        simp only [capture, env_vars] at this
        rw [this, V3 _ hp h1, LamSrc.lookup_vars ok1 ws p hpm]
        exact rr_refl _
    · exact (eval_captured hbx).symm
  · have hev : Inox.Equivalent.EV (lamVal V (.Lambda s.ps t.body)) ((t.lift s).closure w') := by
      refine clo_ev fun z hz => ?_
      rw [Inox.Canon.lookup_sort_trim hz]
      have h := hfv z (fvE_sound _ hz)
      have key : ∀ p ∈ (t.lift s).caps, lookup_var (sort_bindings (trim_vars (.Lambda (t.lift s).ps (t.lift s).b) []
          ((t.lift s).vars w'))) p.src = .Ok (w' p) := LamSrc.lookup_captured ok2 w'
      simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true, beq_iff_eq] at h
      rcases h' : t.hole z with _ | h0
      · rw [h'] at h
        obtain ⟨h1, p, hp, rfl⟩ := h.resolve_left (by simp)
        rw [V3 _ h1 h', LamSrc.lookup_vars ok1 ws p hp, ← hvals.other p hp h' hz]
        have := key p (hvals.capO p hp h' hz)
        rw [show lookup_var _ p.src = _ from this]
        exact rr_refl _
      · obtain ⟨hm, rfl⟩ := hmem z h0 h'
        have hc := hhc h0 hm
        simp only [Option.isNone_iff_eq_none] at hc
        rw [V2 _ _ hc h']
        have := key _ (hvals.capT h0 hm)
        rw [show lookup_var _ h0.c = _ from this]
        exact rr_refl _
    exact csame_of_ev_results hO hTW hU m2 hself (fun w _ _ _ _ hr => ⟨_, apply_equiv hO hTW w hev hr⟩)
      fun w _ _ _ _ hr => ⟨_, apply_equiv hO hTW w (Inox.Equivalent.eqv_symm hev) hr⟩

/-- The lambdas of `nestLifts` have the code of the lambda. -/
theorem LamSrc.Coded.nestLifts {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {L : Link} [CloOk R L] {D : List Data} (hD : DataOk D) (hty : LogosTyping)
    {bs : List Binding} {M : SmtModel} (hw : model_wf M) {s : LamSrc} {u : SmtTerm}
    (h : s.Coded R L O D bs M u) {q : List HoleKind × LamSrc} (hq : q ∈ s.nestLifts R L) :
    q.2.Coded R L O D bs M u := by
  unfold LamSrc.nestLifts at hq
  split at hq
  swap
  · cases hq
  next Ts U hT =>
  obtain ⟨c, hc, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  · cases hq
  split at hq
  swap
  · cases hq
  next ht =>
  cases hq
  exact h.nestLift hO hTW hR hD hty hw hT hc ht

/-- **Lambdas whose terms of `nestPairs` are equal have one code.** -/
theorem nestPairs_eq {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {L : Link} [CloOk R L] {D : List Data} (hD : DataOk D) (hty : LogosTyping)
    {bs : List Binding} {M : SmtModel} (hw : model_wf M) {s1 s2 : LamSrc} {u1 u2 : SmtTerm}
    (h1 : s1.Coded R L O D bs M u1) (h2 : s2.Coded R L O D bs M u2)
    {ts : List (SmtTerm × SmtTerm)} (hts : ts ∈ nestPairs R L D s1 s2)
    (ht : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
  obtain ⟨⟨k1, t1⟩, hm1, hts⟩ := List.mem_flatMap.mp hts
  obtain ⟨⟨k2, t2⟩, hm2, hts⟩ := List.mem_flatMap.mp hts
  obtain ⟨ts', hts', rfl⟩ := List.mem_map.mp hts
  refine srcPairs_eq hO hTW hD (h1.nestLifts hO hTW hR hD hty hw hm1)
    (h2.nestLifts hO hTW hR hD hty hw hm2) (fun s Ts c hc => ?_)
    hts' fun t hm hr => ?_
  · rw [List.mem_singleton.mp hc]
    exact .head _
  · by_cases he : t.1 = t.2
    · rw [he]
    · exact ht t (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hm, by simpa using he⟩)) hr

end

section
variable [ByResults]

theorem nestLifts_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (h2 : L'.κ = L.κ) (h3 : L'.instTargs R = L.instTargs R) (h4 : capDTy R L' = capDTy R L)
    (h5 : L'.appTy R = L.appTy R) : LamSrc.nestLifts R L' = LamSrc.nestLifts R L := by
  have hf : ∀ s : LamSrc, s.facts R L' = s.facts R L := fun s => by
    funext Ts
    simp only [LamSrc.facts, LamSrc.tys, h4, kindClass_congr h1 h2 h3]
  have hb : LamSrc.bodies R L' = LamSrc.bodies R L := by
    funext s Ts
    simp only [LamSrc.bodies, LamSrc.tys, hf, h4]
  have hc : ∀ s Ts U, LamSrc.typedB s R L' Ts U = LamSrc.typedB s R L Ts U := fun s Ts U => by
    simp only [LamSrc.typedB, LamSrc.ctx, h4]
  have hk : capKTy R L' = capKTy R L := by
    funext k
    simp only [capKTy, h4]
  have hx : ∀ t s, NestTemplate.ctx t R L' s = NestTemplate.ctx t R L s := fun t s => by
    simp only [NestTemplate.ctx, NestTemplate.ty, hk]
  have ho : ∀ t s Ts U c, NestTemplate.ok t R L' s Ts U c = NestTemplate.ok t R L s Ts U c := fun t s Ts U c => by
    simp only [NestTemplate.ok, hc, hx]
  funext s
  simp only [LamSrc.nestLifts, hb, h5, ho]

theorem nestRefs_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (h2 : L'.κ = L.κ) (h3 : L'.instTargs R = L.instTargs R) (h4 : capDTy R L' = capDTy R L)
    (h5 : L'.appTy R = L.appTy R) (h6 : L'.jfTy = L.jfTy) (h7 : L'.dTy R = L.dTy R)
    (hs : letSrc? R L' = letSrc? R L) (D : List Data) : nestRefs R L' D = nestRefs R L D := by
  have hl := nestLifts_congr h1 h2 h3 h4 h5
  funext Γ n1 n2
  simp only [nestRefs, nestPairs, srcPairs, hs, hl, h5, h6, h7]

theorem nestLifts_interps (R : InputRead) (is : List Interpretation) (L : Link) (s : LamSrc) :
    s.nestLifts { R with interps := is } L = s.nestLifts R L := by
  have h : ∀ (s : LamSrc) (Ts : List Ty),
      s.bodies { R with interps := is } L Ts = s.bodies R L Ts := fun s Ts => by
    simp only [LamSrc.bodies, sameBodies_interps, facts_interps, tys_interps]
  have hc : ∀ (t : NestTemplate) (s : LamSrc), t.ctx { R with interps := is } L s = t.ctx R L s := fun t s => by
    simp only [NestTemplate.ctx, NestTemplate.ty, capKTy_interps]
  have ho : ∀ (t : NestTemplate) (s : LamSrc) Ts U c, t.ok { R with interps := is } L s Ts U c = t.ok R L s Ts U c :=
    fun t s Ts U c => by
      simp only [NestTemplate.ok, hc]
      rfl
  simp only [LamSrc.nestLifts, h, ho]
  rfl

theorem nestRefs_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data) :
    nestRefs { R with interps := is } L D = nestRefs R L D := by
  funext Γ n1 n2
  simp only [nestRefs, nestPairs, nestLifts_interps]
  rfl

/-! ## The lambdas that the query names -/

/-- The lambdas that the query names and the link accepts (`srcOk2`). -/
def namedSrcs (R : InputRead) (r : TermSteps) (L : Link) : List NamedSrc :=
  (lamNames R r L).filterMap fun n => if srcOk2 R r L n.ref then
    ((lamSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n.ref).filter
      (·.okB)).map (⟨n, ·⟩) else none

/-- `refPairs`, and, where none of them are the same terms, `innerPairs` by the lambdas `Ns` and `nestRefs`: `x + c` and
`c + x` in a lambda match where `x` is `c`, and where the sums are equal. -/
def namePairsWith (R : InputRead) (r : TermSteps) (L : Link) (Ns : List NamedSrc) (n1 n2 : LamRef) :
    List (List (SmtTerm × SmtTerm)) :=
  let ps := refPairs R r L n1 n2
  if !ps.any (·.all fun t => t.1 == t.2) && srcOk2 R r L n1 && srcOk2 R r L n2 then
    let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
    ps ++ ((match lamSrc? R L (dataOf r) Γ n1, lamSrc? R L (dataOf r) Γ n2 with
      | some s1, some s2 => innerPairs R L (dataOf r) Ns s1 s2
      | _, _ => []) ++ nestRefs R L (dataOf r) Γ n1 n2)
  else ps

/-- The lists of pairs of terms whose equalities make the lambdas that `n1` and `n2` name equal: of what
they capture (`refPairs`), or also of the lambdas in their bodies or of the terms in these. -/
def namePairs (R : InputRead) (r : TermSteps) (L : Link) :
    LamRef → LamRef → List (List (SmtTerm × SmtTerm)) :=
  namePairsWith R r L (namedSrcs R r L)

theorem lamSrc_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data)
    (Γ : List (Id × Ty)) : lamSrc? { R with interps := is } L D Γ = lamSrc? R L D Γ := by
  funext n
  cases n <;> rfl

theorem namePairs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    namePairs { R with interps := is } r L = namePairs R r L := by
  have h2 : srcOk2 { R with interps := is } r L = srcOk2 R r L := by
    funext n
    simp only [srcOk2_interps]
  have hn : lamNames { R with interps := is } r L = lamNames R r L := lamNames_interps R is r L
  funext n1 n2
  simp only [namePairs, namePairsWith, namedSrcs, refPairs_interps, h2, hn, innerPairs_interps,
    lamSrc_interps, nestRefs_interps]


end

end Inox.Certify
