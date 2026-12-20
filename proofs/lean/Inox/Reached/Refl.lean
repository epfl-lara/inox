/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Total
import Inox.Reached.ReflCheck

/-!
# The functions of several parameters whose calls give values

`totalFns` accepts functions of one parameter. The equality of the encoder of bags calls functions
of several parameters (`get`, `sameOn`), each recursive on its first parameter, whose other
parameters the recursive calls pass on as they are. `totalStrata` accepts such functions, in an
order where a function calls the ones before it at any arguments it accepts, and itself at the
fields of its first parameter: their calls give values at every value of the types of their
parameters (`strata_call`), by induction on the order, and then on the size of the first
argument.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Strata

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem andGuard_eq {x : Id} {g : Expr} {k : Id} (h : andGuard x g = some k) :
    ∃ rest, g = .And (.IsConstructor (.Variable x) k :: rest) := by
  unfold andGuard at h
  split at h
  · obtain ⟨rest, rfl⟩ := andCtx_eq h
    exact ⟨rest, rfl⟩
  · cases h

/-- Arguments that give values give their list of values. -/
theorem evalList (hO : O.Sound) {Gs : Graph → Prop} {env : Env} :
    ∀ {args : List Expr} {tys : List Ty}, args.length = tys.length →
    (∀ p ∈ args.zip tys, ∃ n r, (∀ G, Gs G → feval G O P n env p.1 = .Ok r) ∧ HasV D r p.2) →
    ∃ n ws, (∀ m, n ≤ m → ∀ G, Gs G → feval_listA (asmC G O P) G O P m env args = .Ok ws) ∧
      List.Forall₂ (HasV D) ws tys
  | [], [], _, _ => ⟨0, [], fun m _ G _ => by rw [feval_listA.eq_def], .nil⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | a :: args, T :: tys, hl, h => by
    obtain ⟨n0, r, hr, hrT⟩ := h (a, T) (by simp)
    obtain ⟨n1, ws, hws, hwsT⟩ := evalList hO (args := args) (tys := tys) (by simpa using hl)
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    refine ⟨max n0 n1, r :: ws, fun m hm G hG => ?_, .cons hrT hwsT⟩
    rw [feval_listA.eq_def]
    simp only [ev_mono hO (le_trans (le_max_left n0 n1) hm) (hr G hG),
      hws m (le_trans (le_max_right n0 n1) hm) G hG]


/-- The type that `totT` gives a body is its type. -/
theorem totT_ty {done : List Id} {self x : Id} {ys : List Id} {Γ0 : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Γ = Γ0 → ∀ c A, totT D S done self x ys Γ0 c e = some A → A = T := by
  induction h with
  | var hl _ =>
    intro hΓe c A ht
    subst hΓe
    simp only [totT] at ht
    rw [hl] at ht
    exact (Option.some.inj ht).symm
  | ite _ _ _ _ iha _ =>
    intro hΓe c A ht
    simp only [totT] at ht
    repeat' split at ht
    all_goals first | exact iha hΓe _ _ ht | cases ht
  | sel hs _ _ =>
    intro hΓe c A ht
    simp only [totT] at ht
    split at ht
    · rw [hs] at ht
      exact (Option.some.inj ht).symm
    · cases ht
  | invoke hfind _ _ _ =>
    intro hΓe c A ht
    simp only [totT, hfind, List.isEmpty_nil, ite_true] at ht
    repeat' split at ht
    all_goals first | (cases ht; done) | exact (Option.some.inj ht).symm
  | bvPlus _ _ iha _ | bvMinus _ _ iha _ | rPlus _ _ iha _ | rMinus _ _ iha _ =>
    intro hΓe c A ht
    simp only [totT] at ht
    split at ht
    · next ha _ => cases iha hΓe _ _ ha
    · cases ht
  | _ =>
    intro hΓe c A ht
    simp only [totT] at ht
    repeat' split at ht
    all_goals first | (cases ht; done) | (simp only [Option.map_eq_some_iff] at ht; obtain ⟨_, _, rfl⟩ := ht; rfl) | (exact (Option.some.inj ht).symm) | (simp at ht)

/-- A body that `totT` accepts gives a value of its type, where its parameters `Γ0` have values
of their types, the first, `x`, the value `v`, of the constructor that `c` names, if it names one,
and where the calls of the functions `done` give values at values of their types, and those of
`self` at the fields of `v` and values of the types of its other parameters. -/
theorem totT_eval (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) (hF : FoData D)
    {Gs : Graph → Prop} (hGs : ∃ G, Gs G) {done : List Id} {self x : Id} {ys : List Id}
    {Γ0 : List (Id × Ty)} {env : Env} {v : Value}
    (hΓ : ∀ y T, Γ0.lookup y = some T → ∃ w, lookup_var (env_vars env) y = .Ok w ∧ HasV D w T)
    (hx : lookup_var (env_vars env) x = .Ok v)
    (hdone : ∀ s ∈ S, s.name ∈ done → ∀ ws,
      List.Forall₂ (HasV D) ws (s.params.map Prod.snd) →
      ∃ n r, (∀ G, Gs G → fcall G O P n s.name [] (env_types env) ws = .Ok r) ∧ HasV D r s.ret)
    (hself : ∀ s ∈ S, s.name = self → ∀ k vs, v = .ADTV k [] vs → ∀ w ∈ vs, ∀ ws,
      List.Forall₂ (HasV D) (w :: ws) (s.params.map Prod.snd) →
      ∃ n r, (∀ G, Gs G → fcall G O P n s.name [] (env_types env) (w :: ws) = .Ok r) ∧
        HasV D r s.ret)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Γ = Γ0 → ∀ c A, totT D S done self x ys Γ0 c e = some A →
      (∀ k, c = some k → ∃ vs, v = .ADTV k [] vs) →
      ∃ n r, (∀ G, Gs G → feval G O P n env e = .Ok r) ∧ HasV D r T := by
  -- the value of `x` is of its type
  have hxv : ∀ A, Γ0.lookup x = some A → HasV D v A := fun A hA => by
    obtain ⟨w, hw, hwA⟩ := hΓ x A hA
    rw [hx] at hw
    cases hw
    exact hwA
  -- a test of the constructor of `x`
  have hxk : ∀ k, HasTy D S Γ0 (.IsConstructor (.Variable x) k) .BooleanType →
      ∃ k' vs, v = .ADTV k' [] vs ∧ ∀ (G : Graph) n,
        feval G O P n env (.IsConstructor (.Variable x) k) = .Ok (.BoolV (decide (k = k'))) := by
    intro k hk
    cases hk with
    | isCons _ hxT =>
      cases hxT with
      | var hl _ =>
        obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data (hxv _ hl)
        exact ⟨k', vs, rfl, fun G n => by rw [fevalA]; simp only [fevalA, hx]⟩
  induction h
  case var Γ y T hl _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    obtain ⟨w, hw, hwT⟩ := hΓ y _ hl
    exact ⟨0, w, fun _ _ => by rw [fevalA]; exact hw, hwT⟩
  case int Γ i => intro _ _ _ _ _; exact ⟨0, .IntV i, fun _ _ => by rw [fevalA], trivial⟩
  case bool Γ b => intro _ _ _ _ _; exact ⟨0, .BoolV b, fun _ _ => by rw [fevalA], trivial⟩
  case ite Γ g a b T hg _ _ ihg iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    -- the condition gives a Boolean, and the branch it picks a value
    have hgen : (totT D S done self x ys Γ c g).isSome = true →
        (totT D S done self x ys Γ c b).isSome = true → totT D S done self x ys Γ c a = some A →
        ∃ n r, (∀ G, Gs G → feval G O P n env (.IfExpr g a b) = .Ok r) ∧ HasV D r T := by
      intro hg' hb' ha'
      obtain ⟨Bg, hBg⟩ := Option.isSome_iff_exists.mp hg'
      obtain ⟨Bb, hBb⟩ := Option.isSome_iff_exists.mp hb'
      obtain ⟨n0, rg, hge, hgr⟩ := ihg rfl c Bg hBg hc
      obtain ⟨bg, rfl⟩ : ∃ bg, rg = .BoolV bg := by
        cases rg <;> first | exact ⟨_, rfl⟩ | exact hgr.elim
      cases bg
      · obtain ⟨n1, r, he, hr⟩ := ihb rfl c Bb hBb hc
        refine ⟨max n0 n1, r, fun G hG => ?_, hr⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G hG)]
        exact ev_mono hO (le_max_right n0 n1) (he G hG)
      · obtain ⟨n1, r, he, hr⟩ := iha rfl c A ha' hc
        refine ⟨max n0 n1, r, fun G hG => ?_, hr⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G hG), dite_true]
        exact ev_mono hO (le_max_right n0 n1) (he G hG)
    simp only [totT] at ht
    split at ht
    · next a' k hct =>
      have hg' := ctorTest_eq hct
      subst hg'
      split at ht
      · next hxa =>
        have ha' := isVarOf_eq hxa
        subst ha'
        split at ht
        · next hf =>
          obtain ⟨k', vs, hvk, hge⟩ := hxk k hg
          by_cases hk : k = k'
          · subst hk
            obtain ⟨n, r, he, hr⟩ := iha rfl (some k) A ht
              (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
            refine ⟨n, r, fun G hG => ?_, hr⟩
            rw [fevalA]
            simp only [feval_boolA, hge G, decide_true, dite_true]
            exact he G hG
          · obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hf
            obtain ⟨n, r, he, hr⟩ := ihb rfl c B hB hc
            refine ⟨n, r, fun G hG => ?_, hr⟩
            rw [fevalA]
            simp only [feval_boolA, hge G, hk, decide_false]
            exact he G hG
        · cases ht
      · split at ht
        · next hgf =>
          simp only [Bool.and_eq_true] at hgf
          exact hgen hgf.1 hgf.2 ht
        · cases ht
    · split at ht
      · next k hag =>
        split at ht
        · next hgf =>
          simp only [Bool.and_eq_true] at hgf
          obtain ⟨rest, rfl⟩ := andGuard_eq hag
          have hk0 : HasTy D S Γ (.IsConstructor (.Variable x) k) .BooleanType := by
            cases hg with
            | and hes => exact hes _ (List.Mem.head _)
          obtain ⟨k', vs, hvk, hge⟩ := hxk k hk0
          obtain ⟨Bg, hBg⟩ := Option.isSome_iff_exists.mp hgf.1
          obtain ⟨Bb, hBb⟩ := Option.isSome_iff_exists.mp hgf.2
          obtain ⟨n0, rg, hgv, hgr⟩ := ihg rfl c Bg hBg hc
          obtain ⟨bg, rfl⟩ : ∃ bg, rg = .BoolV bg := by
            cases rg <;> first | exact ⟨_, rfl⟩ | exact hgr.elim
          cases bg
          · obtain ⟨n1, r, he, hr⟩ := ihb rfl c Bb hBb hc
            refine ⟨max n0 n1, r, fun G hG => ?_, hr⟩
            rw [fevalA]
            simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hgv G hG)]
            exact ev_mono hO (le_max_right n0 n1) (he G hG)
          · -- the conjunction holds, so its first conjunct does
            by_cases hk : k = k'
            · subst hk
              obtain ⟨n1, r, he, hr⟩ := iha rfl (some k) A ht
                (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
              refine ⟨max n0 n1, r, fun G hG => ?_, hr⟩
              rw [fevalA]
              simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hgv G hG), dite_true]
              exact ev_mono hO (le_max_right n0 n1) (he G hG)
            · exfalso
              obtain ⟨G0, hG0⟩ := hGs
              have h1 := hgv G0 hG0
              rw [fevalA, feval_andA] at h1
              simp only [feval_boolA, hge G0, hk, decide_false] at h1
              cases h1
        · cases ht
      · split at ht
        · next hgf =>
          simp only [Bool.and_eq_true] at hgf
          exact hgen hgf.1 hgf.2 ht
        · cases ht
  case and Γ es hes ih =>
    intro hΓe c A ht hc
    subst hΓe
    have hallP : (es.attach.all fun ⟨e, _⟩ => (totT D S done self x ys Γ c e).isSome) = true →
        ∃ n r, (∀ G, Gs G → feval G O P n env (.And es) = .Ok r) ∧
          HasV D r .BooleanType := by
      intro hall
      obtain ⟨n, b, hb⟩ := andA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO (es := es)
        fun e he => by
          obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp
            (List.all_eq_true.mp hall ⟨e, he⟩ (List.mem_attach _ _))
          obtain ⟨n, r, hr, hrT⟩ := ih e he rfl c B hB hc
          obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
            cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
          exact ⟨n, b, hr⟩
      exact ⟨n, .BoolV b, fun G hG => by rw [fevalA]; exact hb G hG, trivial⟩
    unfold totT at ht
    cases hac : andCtx x es with
    | none =>
      simp only [hac, Bool.or_false] at ht
      split at ht
      · next hall => exact hallP hall
      · cases ht
    | some k =>
      simp only [hac] at ht
      split at ht
      · next hcond =>
        rcases Bool.or_eq_true_iff.mp hcond with hall | hctx
        · exact hallP hall
        have hct := hac
        obtain ⟨rest, rfl⟩ := andCtx_eq hct
        obtain ⟨k', vs, hvk, hge⟩ := hxk k (hes _ (List.Mem.head _))
        by_cases hk : k = k'
        · subst hk
          obtain ⟨n, b, hb⟩ := andA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO
            (es := rest) fun e he => by
              have hm : e ∈ Expr.IsConstructor (.Variable x) k :: rest := List.mem_cons_of_mem _ he
              obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp
                (List.all_eq_true.mp hctx ⟨e, hm⟩ (List.mem_attach _ _))
              obtain ⟨n, r, hr, hrT⟩ := ih e hm rfl (some k) B hB
                (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
              obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
                cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
              exact ⟨n, b, hr⟩
          refine ⟨n, .BoolV b, fun G hG => ?_, trivial⟩
          rw [fevalA, feval_andA]
          simp only [feval_boolA, hge G, decide_true, dite_true]
          exact hb G hG
        · refine ⟨0, .BoolV false, fun G _ => ?_, trivial⟩
          rw [fevalA, feval_andA]
          simp only [feval_boolA, hge G, hk, decide_false]
          rfl
      · cases ht
  case or Γ es hes ih =>
    intro hΓe c A ht hc
    subst hΓe
    have hallP : (es.attach.all fun ⟨e, _⟩ => (totT D S done self x ys Γ c e).isSome) = true →
        ∃ n r, (∀ G, Gs G → feval G O P n env (.Or es) = .Ok r) ∧
          HasV D r .BooleanType := by
      intro hall
      obtain ⟨n, b, hb⟩ := orA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO (es := es)
        fun e he => by
          obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp
            (List.all_eq_true.mp hall ⟨e, he⟩ (List.mem_attach _ _))
          obtain ⟨n, r, hr, hrT⟩ := ih e he rfl c B hB hc
          obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
            cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
          exact ⟨n, b, hr⟩
      exact ⟨n, .BoolV b, fun G hG => by rw [fevalA]; exact hb G hG, trivial⟩
    unfold totT at ht
    cases hac : orCtx x es with
    | none =>
      simp only [hac, Bool.or_false] at ht
      split at ht
      · next hall => exact hallP hall
      · cases ht
    | some k =>
      simp only [hac] at ht
      split at ht
      · next hcond =>
        rcases Bool.or_eq_true_iff.mp hcond with hall | hctx
        · exact hallP hall
        have hct := hac
        obtain ⟨rest, rfl⟩ := orCtx_eq hct
        have hgT := hes _ (List.Mem.head _)
        cases hgT with
        | not hgT =>
        obtain ⟨k', vs, hvk, hge⟩ := hxk k hgT
        by_cases hk : k = k'
        · subst hk
          obtain ⟨n, b, hb⟩ := orA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO
            (es := rest) fun e he => by
              have hm : e ∈ Expr.Not (.IsConstructor (.Variable x) k) :: rest :=
                List.mem_cons_of_mem _ he
              obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp
                (List.all_eq_true.mp hctx ⟨e, hm⟩ (List.mem_attach _ _))
              obtain ⟨n, r, hr, hrT⟩ := ih e hm rfl (some k) B hB
                (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
              obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
                cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
              exact ⟨n, b, hr⟩
          refine ⟨n, .BoolV b, fun G hG => ?_, trivial⟩
          rw [fevalA, feval_orA]
          simp only [feval_boolA, fevalA, hge G, decide_true]
          exact hb G hG
        · refine ⟨0, .BoolV true, fun G _ => ?_, trivial⟩
          rw [fevalA, feval_orA]
          simp only [feval_boolA, fevalA, hge G, hk, decide_false]
          rfl
      · cases ht
  case not Γ a _ iha =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT, Option.map_eq_some_iff] at ht
    obtain ⟨B, hB, -⟩ := ht
    obtain ⟨n, r, hr, hrT⟩ := iha rfl c B hB hc
    obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
      cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
    exact ⟨n, .BoolV !b, fun G hG => by rw [fevalA]; simp only [feval_boolA, hr G hG], trivial⟩
  case lt Γ a b _ _ iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next ha hb =>
      obtain ⟨n0, ra, hea, hra⟩ := iha rfl c _ ha hc
      obtain ⟨n1, rb, heb, hrb⟩ := ihb rfl c _ hb hc
      obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
        cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
      obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
        cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
      exact ⟨max n0 n1, .BoolV (decide (i < j)), fun G hG => by
        rw [fevalA, ev_mono hO (le_max_left n0 n1) (hea G hG),
          ev_mono hO (le_max_right n0 n1) (heb G hG)]
        rfl,
        trivial⟩
    · cases ht
  case gt Γ a b _ _ iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next ha hb =>
      obtain ⟨n0, ra, hea, hra⟩ := iha rfl c _ ha hc
      obtain ⟨n1, rb, heb, hrb⟩ := ihb rfl c _ hb hc
      obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
        cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
      obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
        cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
      exact ⟨max n0 n1, .BoolV (decide (j < i)), fun G hG => by
        rw [fevalA, ev_mono hO (le_max_left n0 n1) (hea G hG),
          ev_mono hO (le_max_right n0 n1) (heb G hG)]
        rfl,
        trivial⟩
    · cases ht
  case le Γ a b _ _ iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next ha hb =>
      obtain ⟨n0, ra, hea, hra⟩ := iha rfl c _ ha hc
      obtain ⟨n1, rb, heb, hrb⟩ := ihb rfl c _ hb hc
      obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
        cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
      obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
        cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
      exact ⟨max n0 n1, .BoolV (!decide (j < i)), fun G hG => by
        rw [fevalA, ev_mono hO (le_max_left n0 n1) (hea G hG),
          ev_mono hO (le_max_right n0 n1) (heb G hG)]
        rfl,
        trivial⟩
    · cases ht
  case ge Γ a b _ _ iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next ha hb =>
      obtain ⟨n0, ra, hea, hra⟩ := iha rfl c _ ha hc
      obtain ⟨n1, rb, heb, hrb⟩ := ihb rfl c _ hb hc
      obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
        cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
      obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
        cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
      exact ⟨max n0 n1, .BoolV (!decide (i < j)), fun G hG => by
        rw [fevalA, ev_mono hO (le_max_left n0 n1) (hea G hG),
          ev_mono hO (le_max_right n0 n1) (heb G hG)]
        rfl,
        trivial⟩
    · cases ht
  case plus Γ a b _ _ iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next ha hb =>
      obtain ⟨n0, ra, hea, hra⟩ := iha rfl c _ ha hc
      obtain ⟨n1, rb, heb, hrb⟩ := ihb rfl c _ hb hc
      obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
        cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
      obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
        cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
      exact ⟨max n0 n1, .IntV (i + j), fun G hG => by
        rw [fevalA, ev_mono hO (le_max_left n0 n1) (hea G hG),
          ev_mono hO (le_max_right n0 n1) (heb G hG)]
        rfl,
        trivial⟩
    · cases ht
  case minus Γ a b _ _ iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next ha hb =>
      obtain ⟨n0, ra, hea, hra⟩ := iha rfl c _ ha hc
      obtain ⟨n1, rb, heb, hrb⟩ := ihb rfl c _ hb hc
      obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
        cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
      obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
        cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
      exact ⟨max n0 n1, .IntV (i - j), fun G hG => by
        rw [fevalA, ev_mono hO (le_max_left n0 n1) (hea G hG),
          ev_mono hO (le_max_right n0 n1) (heb G hG)]
        rfl,
        trivial⟩
    · cases ht
  case bvLt ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case bvGt ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case bvLe ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case bvGe ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case sLt ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case sGt ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case sLe ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case sGe ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case rLt ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case rGt ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case rLe ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case rGe ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case bvPlus ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case bvMinus ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case rPlus ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case rMinus ha _ _ _ =>
    intro hΓe c A ht _
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next h1 _ => cases totT_ty ha rfl _ _ h1
    · cases ht
  case equals Γ a b T0 ha hb _ iha ihb =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next A' hA' =>
      split at ht
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨Bb, hBb⟩ := Option.isSome_iff_exists.mp hcond.1
        have hAT := totT_ty ha rfl c A' hA'
        subst hAT
        obtain ⟨n0, ra, hea, hra⟩ := iha rfl c _ hA' hc
        obtain ⟨n1, rb, heb, hrb⟩ := ihb rfl c Bb hBb hc
        obtain ⟨h1, h2⟩ := foInB_spec hcond.2
        have hE : EqTy D A' := ⟨h1, .inr ⟨hF, h2⟩⟩
        refine ⟨max n0 n1, .BoolV (decide (trV D ra = trV D rb)), fun G hG => ?_, trivial⟩
        rw [fevalA, ev_mono hO (le_max_left n0 n1) (hea G hG),
          ev_mono hO (le_max_right n0 n1) (heb G hG)]
        simp only [value_eq_hasV hS.data hO P hPD hE hra hrb]
      · cases ht
    · cases ht
  case isCons Γ a k d i fs' _ _ iha =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT, Option.map_eq_some_iff] at ht
    obtain ⟨B, hB, -⟩ := ht
    obtain ⟨n, r, hr, hrT⟩ := iha rfl c B hB hc
    obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data hrT
    exact ⟨n, .BoolV (decide (k = k')), fun G hG => by rw [fevalA]; simp only [hr G hG], trivial⟩
  case sel Γ a s d i j T hs ha _ =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT] at ht
    split at ht
    · next hsel =>
      simp only [selOfVar, Bool.and_eq_true] at hsel
      obtain ⟨hxa, hck⟩ := hsel
      have ha' := isVarOf_eq hxa
      subst ha'
      cases hcc : c with
      | none => rw [hcc] at hck; cases hck
      | some k =>
        rw [hcc] at hck
        obtain ⟨vs, hvk⟩ := hc k hcc
        cases ha with
        | var hl _ =>
          obtain ⟨w, _, he, hw⟩ := sel_eval (O := O) hS hPD hx hvk (hxv _ hl) hck hs
          exact ⟨0, w, fun G _ => he G 0, hw⟩
    · cases ht
  case invoke Γ s args hfind hlen hargs hprop ih =>
    intro hΓe c A ht hc
    subst hΓe
    simp only [totT, hfind, List.isEmpty_nil, ite_true, hprop, Bool.false_eq_true, ite_false]
      at ht
    split at ht
    · next hdn =>
      split at ht
      · next hall =>
        obtain ⟨n0, ws, hws, hwsT⟩ := evalList (D := D) hO (Gs := Gs) (env := env) (args := args)
          (tys := s.params.map Prod.snd) (by simpa using hlen) fun p hp => by
            obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp
              (List.all_eq_true.mp hall ⟨p.1, (List.of_mem_zip hp).1⟩ (List.mem_attach _ _))
            exact ih p hp rfl c B hB hc
        obtain ⟨n1, r, hr, hrT⟩ := hdone s (findSig_spec hfind).1 (List.contains_iff_mem.mp hdn)
          ws hwsT
        refine ⟨max n0 n1, r, fun G hG => ?_, hrT⟩
        rw [fevalA]
        simp only [hws (max n0 n1) (le_max_left _ _) G hG]
        exact (fcall_mono_all hO (le_max_right n0 n1) s.name [] (env_types env) ws).ok (hr G hG)
      · cases ht
    · split at ht
      · next hsf =>
        split at ht
        · next a rest =>
          split at ht
          · next hcond =>
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hsel, hvars⟩ := hcond
            have hrest := varsAre_eq hvars
            subst hrest
            obtain ⟨B0, Bs, hBs⟩ : ∃ B0 Bs, s.params.map Prod.snd = B0 :: Bs := by
              match hps : s.params.map Prod.snd, hlen with
              | B0 :: Bs, _ => exact ⟨B0, Bs, rfl⟩
              | [], h => simp [← List.length_map (f := Prod.snd), hps] at h
            have hzip : ∀ p ∈ (ys.map Expr.Variable).zip Bs,
                p ∈ (a :: ys.map Expr.Variable).zip (s.params.map Prod.snd) := by
              intro p hp
              rw [hBs, List.zip_cons_cons]
              exact List.mem_cons_of_mem _ hp
            have hlen' : (ys.map Expr.Variable).length = Bs.length := by
              have := hlen
              rw [← List.length_map (f := Prod.snd), hBs] at this
              simpa using this
            obtain ⟨n0, ws, hws, hwsT⟩ := evalList (D := D) hO (Gs := Gs) (env := env)
              (args := ys.map Expr.Variable) (tys := Bs) hlen' fun p hp => by
                have hty := hargs p (hzip p hp)
                obtain ⟨y, -, hy⟩ := List.mem_map.mp (List.of_mem_zip hp).1
                have hp1 : p.1 = Expr.Variable y := hy.symm
                rw [hp1] at hty
                cases hty with
                | var hl _ =>
                  have ht' : totT D S done self x ys Γ c p.1 = some p.2 := by
                    rw [hp1]; simp only [totT, hl]
                  exact ih p (hzip p hp) rfl c p.2 ht' hc
            have ha0 := hargs (a, B0) (by rw [hBs, List.zip_cons_cons]; exact List.mem_cons_self)
            cases a with
            | ADTSelector a0 sl =>
              simp only [selOfVar, Bool.and_eq_true] at hsel
              obtain ⟨hxa, hck⟩ := hsel
              have ha' := isVarOf_eq hxa
              subst ha'
              cases hcc : c with
              | none => rw [hcc] at hck; cases hck
              | some k =>
                rw [hcc] at hck
                obtain ⟨vs, hvk⟩ := hc k hcc
                cases ha0 with
                | sel hs hxT =>
                  cases hxT with
                  | var hl _ =>
                    obtain ⟨w, hwm, he, hwB⟩ := sel_eval (O := O) hS hPD hx hvk (hxv _ hl) hck hs
                    have hsn : s.name = self := by simpa using hsf
                    obtain ⟨n1, r, hr, hrT⟩ := hself s (findSig_spec hfind).1 hsn k vs hvk w hwm ws
                      (by rw [hBs]; exact .cons hwB hwsT)
                    refine ⟨max n0 n1, r, fun G hG => ?_, hrT⟩
                    rw [fevalA, feval_listA.eq_def]
                    simp only [he G, hws (max n0 n1) (le_max_left _ _) G hG]
                    exact (fcall_mono_all hO (le_max_right n0 n1) s.name [] (env_types env)
                      (w :: ws)).ok (hr G hG)
            | _ => simp [selOfVar] at hsel
          · cases ht
        · cases ht
      · cases ht
  all_goals
    intro hΓe c A ht _
    subst hΓe
    simp [totT] at ht

/-- The parameters `ps` bound to values `ws` of their types have values of their types. -/
theorem bind_lookup_hasV : ∀ {ps : List (Id × Ty)} {ws : List Value} {bs : List Binding},
    List.Forall₂ (HasV D) ws (ps.map Prod.snd) → bind_all (ps.map Prod.fst) ws = .Ok bs →
    ∀ y T, ps.lookup y = some T → ∃ w, lookup_var bs y = .Ok w ∧ HasV D w T
  | [], _, _, _, _, y, T, hl => by simp at hl
  | (y', U) :: ps, w :: ws, bs, .cons hw hws, hb, y, T, hl => by
    simp only [List.map_cons] at hb
    rw [bind_all] at hb
    ok_split hb
    rename_i bs' hbs'
    cases hb
    by_cases hy : y = y'
    · subst hy
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      exact ⟨w, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hw⟩
    · have hl' : ps.lookup y = some T := by
        have hb' : (y == y') = false := beq_false_of_ne hy
        simp only [List.lookup, hb'] at hl
        exact hl
      obtain ⟨w', hw', hwT⟩ := bind_lookup_hasV hws hbs' y T hl'
      exact ⟨w', by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hy)]; exact hw', hwT⟩

theorem bind_lookup_head {y : Id} {ids : List Id} {w : Value} {ws : List Value} {bs : List Binding}
    (hb : bind_all (y :: ids) (w :: ws) = .Ok bs) : lookup_var bs y = .Ok w := by
  rw [bind_all] at hb
  ok_split hb
  cases hb
  rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)]

/-- The calls of the functions that `strataOk` accepts give values of their types at the values of
the types of their parameters. -/
theorem strata_call (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) (hF : FoData D)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) :
    ∀ fs : List Id, strataOk D S eqs fs = true → ∀ s ∈ S, s.name ∈ fs → ∀ ws,
      List.Forall₂ (HasV D) ws (s.params.map Prod.snd) → ∀ tenv,
      ∃ n r, (∀ G', (∀ f ∈ fs, G' f = none) → fcall G' O P n s.name [] tenv ws = .Ok r) ∧
        HasV D r s.ret
  | [], _, _, _, h, _, _, _ => by cases h
  | f :: fs, hok, s, hs, hfn, ws, hws, tenv => by
    simp only [strataOk, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hok
    obtain ⟨hok, e, he, hname, htot⟩ := hok
    have ih := strata_call hO hS hPD hF hE fs hok
    rcases List.mem_cons.mp hfn with hfn | hfn
    swap
    · obtain ⟨n, r, hr, hrT⟩ := ih s hs hfn ws hws tenv
      exact ⟨n, r, fun G' hG' => hr G' fun g hg => hG' g (List.mem_cons_of_mem _ hg), hrT⟩
    obtain ⟨hes, hbody, hty, -, -, -⟩ := hE e he
    have hse : sigOf e = s := sig_eq_of_name hS.nodup hes hs (hname.trans hfn.symm)
    subst hse
    unfold totEqN at htot
    split at htot
    swap
    · cases htot
    next x A ys hps =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at htot
    obtain ⟨⟨_, hnd⟩, hT⟩ := htot
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hT
    -- by induction on the size of the first argument
    have key : ∀ (N : Nat) (w : Value) (ws : List Value), sizeOf w < N →
        List.Forall₂ (HasV D) (w :: ws) ((sigOf e).params.map Prod.snd) → ∀ tenv,
        ∃ n r, (∀ G', (∀ g ∈ f :: fs, G' g = none) →
          fcall G' O P n (sigOf e).name [] tenv (w :: ws) = .Ok r) ∧ HasV D r (sigOf e).ret := by
      intro N
      induction N with
      | zero => intro w _ h; exact absurd h (Nat.not_lt_zero _)
      | succ N ihN =>
        intro w ws hN hws tenv
        obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := w :: ws)
          (by simpa using hws.length_eq.symm)
        let env := Env.Env (bind_types [] [] tenv) bs
        have hΓ : ∀ y T, (sigOf e).params.lookup y = some T →
            ∃ w', lookup_var (env_vars env) y = .Ok w' ∧ HasV D w' T :=
          bind_lookup_hasV hws hbs
        have hx : lookup_var (env_vars env) x = .Ok w := by
          rw [hps] at hbs
          exact bind_lookup_head hbs
        obtain ⟨n0, r, hr, hrT⟩ := totT_eval (Gs := fun G' => ∀ g ∈ f :: fs, G' g = none)
          (O := O) (P := P) hO hS hPD hF ⟨fun _ => none, fun _ _ => rfl⟩ hΓ hx
          (fun s' hs' hfn' ws' hws' => by
            obtain ⟨n, r, hr, hrT⟩ := ih s' hs' hfn' ws' hws' (env_types env)
            exact ⟨n, r, fun G' hG' => hr G' fun g hg => hG' g (List.mem_cons_of_mem _ hg), hrT⟩)
          (fun s' hs' hsn k vs hvk w' hw' ws' hws' => by
            have hse : s' = sigOf e := sig_eq_of_name hS.nodup hs' hes hsn
            subst hse
            have := sizeOf_field hvk hw'
            exact ihN w' ws' (by omega) hws' (env_types env))
          hty rfl none B hB (fun _ h => by cases h)
        refine ⟨max n0 0 + 1, r, fun G' hG' => ?_, hrT⟩
        have hb' : HasBody G' P (sigOf e) (bodyOf e) :=
          ⟨hG' _ (hfn ▸ hname ▸ List.mem_cons_self), hbody.2⟩
        rw [fcall_body hb' (by omega), hbs]
        exact ev_mono hO (by omega) (hr G' hG')
    rw [hps] at hws
    cases hws with
    | cons hw hws' =>
      obtain ⟨n, r, hr, hrT⟩ := key (sizeOf _ + 1) _ _ (Nat.lt_succ_self _)
        (by rw [hps]; exact .cons hw hws') tenv
      exact ⟨n, r, hr, hrT⟩

theorem sameMod_shape {y1 y2 : Id} {a b : Expr} (h : sameMod y1 y2 a b = true) :
    (∃ u w, a = .Variable u ∧ b = .Variable w) ∨ (∃ i j, a = .IntegerLiteral i ∧ b = .IntegerLiteral j) ∨
    (∃ a' s b' s', a = .ADTSelector a' s ∧ b = .ADTSelector b' s') ∨
    (∃ f tps args g tps' args', a = .FunctionInvocation f tps args ∧
      b = .FunctionInvocation g tps' args') := by
  unfold sameMod at h
  split at h
  · exact .inl ⟨_, _, rfl, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, _, rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩))
  · cases h

/-- Expressions that `sameMod` relates have the same value where `y1` and `y2` do. -/
theorem sameMod_evalN {y1 y2 : Id} {env : Env}
    (hy : lookup_var (env_vars env) y1 = lookup_var (env_vars env) y2) (G : Graph) (n : Int) :
    ∀ (N : Nat) (a b : Expr), sizeOf a < N → sameMod y1 y2 a b = true →
      feval G O P n env a = feval G O P n env b
  | 0, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | N + 1, a, b, hs, h => by
    rcases sameMod_shape h with ⟨u, w, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨a', s, b', s', rfl, rfl⟩ |
      ⟨f, tps, args, g, tps', args', rfl, rfl⟩
    · simp only [sameMod, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rw [fevalA, fevalA]
      rcases h with (rfl | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · rfl
      · exact hy
      · exact hy.symm
    · simp only [sameMod, beq_iff_eq] at h
      rw [h]
    · simp only [sameMod, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      have hs' : sizeOf a' < N := by simp at hs; omega
      rw [fevalA, fevalA, sameMod_evalN hy G n N a' b' hs' h]
    · simp only [sameMod, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      have hargs : ∀ a ∈ args, sizeOf a < N := fun a ha => by
        have := List.sizeOf_lt_of_mem ha
        simp at hs
        omega
      have hl : ∀ (as bs : List Expr), (∀ a ∈ as, sizeOf a < N) → sameModL y1 y2 as bs = true →
          feval_listA (asmC G O P) G O P n env as = feval_listA (asmC G O P) G O P n env bs := by
        intro as
        induction as with
        | nil => intro bs _ h; cases bs with
          | nil => rfl
          | cons _ _ => simp [sameModL] at h
        | cons a as ih =>
          intro bs hsz h
          cases bs with
          | nil => simp [sameModL] at h
          | cons b bs =>
            simp only [sameModL, Bool.and_eq_true] at h
            rw [feval_listA.eq_def, feval_listA.eq_def]
            simp only [sameMod_evalN hy G n N a b (hsz a List.mem_cons_self) h.1,
              ih bs (fun a' ha' => hsz a' (List.mem_cons_of_mem _ ha')) h.2]
      rw [fevalA, fevalA, hl args args' hargs h]

theorem sameMod_eval {y1 y2 : Id} {env : Env}
    (hy : lookup_var (env_vars env) y1 = lookup_var (env_vars env) y2) (G : Graph) (n : Int)
    {a b : Expr} (h : sameMod y1 y2 a b = true) : feval G O P n env a = feval G O P n env b :=
  sameMod_evalN hy G n (sizeOf a + 1) a b (Nat.lt_succ_self _) h

theorem listA_get {A : Asm} {env : Env} {n : Int} : ∀ {es : List Expr} {ws : List Value},
    feval_listA A G O P n env es = .Ok ws → ∀ (i : Nat) (a : Expr), es[i]? = some a →
      ∃ w, ws[i]? = some w ∧ fevalA A G O P n env a = .Ok w
  | [], _, _, i, a, ha => by simp at ha
  | e :: es, ws, h, i, a, ha => by
    rw [feval_listA.eq_def] at h
    simp only at h
    ok_split h
    rename_i w hw
    ok_split h
    rename_i ws' hws'
    cases h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨w, rfl, hw⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at ha ⊢
      exact listA_get hws' i a ha

theorem varsList {A : Asm} {env : Env} {n : Int} : ∀ {ys : List Id} {ws : List Value},
    feval_listA A G O P n env (ys.map .Variable) = .Ok ws →
      ys.map (fun y => lookup_var (env_vars env) y) = ws.map .Ok
  | [], ws, h => by
    rw [feval_listA.eq_def] at h
    cases h
    rfl
  | y :: ys, ws, h => by
    rw [List.map_cons, feval_listA.eq_def] at h
    simp only at h
    ok_split h
    rename_i w hw
    ok_split h
    rename_i ws' hws'
    cases h
    rw [fevalA] at hw
    simp only [List.map_cons, hw, varsList hws']

theorem andA_true (hO : O.Sound) {Gs : Graph → Prop} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ n, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV true)) →
      ∃ n, ∀ G, Gs G → feval_andA (asmC G O P) G O P n env es = .Ok (.BoolV true)
  | [], _ => ⟨0, fun _ _ => by rw [feval_andA]⟩
  | e :: es, h => by
    obtain ⟨n0, he⟩ := h e (List.Mem.head _)
    obtain ⟨n1, hr⟩ := andA_true hO (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max n0 n1, fun G hG => ?_⟩
    rw [feval_andA]
    simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (he G hG), dite_true]
    exact andA_eval.andA_mono hO (le_max_right n0 n1) (hr G hG)

theorem orA_true (hO : O.Sound) {Gs : Graph → Prop} (hGs : ∃ G, Gs G) {env : Env} :
    ∀ {es : List Expr},
    (∀ e ∈ es, ∃ n b, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV b)) →
    (∃ e ∈ es, ∃ n, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV true)) →
      ∃ n, ∀ G, Gs G → feval_orA (asmC G O P) G O P n env es = .Ok (.BoolV true)
  | [], _, ⟨_, h, _⟩ => by cases h
  | e :: es, hall, ⟨e', he', n', ht⟩ => by
    obtain ⟨n0, b, he⟩ := hall e (List.Mem.head _)
    cases b
    · rcases List.mem_cons.mp he' with rfl | he'
      · exfalso
        obtain ⟨G0, hG0⟩ := hGs
        have h1 := ev_mono hO (le_max_left n0 n') (he G0 hG0)
        rw [ev_mono hO (le_max_right n0 n') (ht G0 hG0)] at h1
        cases h1
      · obtain ⟨n1, hr⟩ := orA_true hO hGs (es := es)
          (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) ⟨e', he', n', ht⟩
        refine ⟨max n0 n1, fun G hG => ?_⟩
        rw [feval_orA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (he G hG)]
        have := ev_mono (G := G) (O := O) (P := P) hO (le_max_right n0 n1) (env := env)
          (e := .Or es) (r := .BoolV true) (by rw [fevalA]; exact hr G hG)
        rw [fevalA] at this
        simpa using this
    · refine ⟨n0, fun G hG => ?_⟩
      rw [feval_orA]
      simp only [feval_boolA, he G hG]
      rfl

/-- The bodies that `reflE` accepts give `true` where `y1` and `y2` have the same value. -/
theorem reflE_eval (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) (hF : FoData D)
    {Gs : Graph → Prop} (hGs : ∃ G, Gs G) {done : List Id} {refl : List (Id × Nat × Nat)}
    {self x : Id} {ys : List Id} {y1 y2 : Id}
    {Γ0 : List (Id × Ty)} {env : Env} {v : Value}
    (hΓ : ∀ y T, Γ0.lookup y = some T → ∃ w, lookup_var (env_vars env) y = .Ok w ∧ HasV D w T)
    (hx : lookup_var (env_vars env) x = .Ok v)
    (hy : lookup_var (env_vars env) y1 = lookup_var (env_vars env) y2)
    (hdone : ∀ s ∈ S, s.name ∈ done → ∀ ws,
      List.Forall₂ (HasV D) ws (s.params.map Prod.snd) →
      ∃ n r, (∀ G, Gs G → fcall G O P n s.name [] (env_types env) ws = .Ok r) ∧ HasV D r s.ret)
    (hself : ∀ s ∈ S, s.name = self → ∀ k vs, v = .ADTV k [] vs → ∀ w ∈ vs, ∀ ws,
      List.Forall₂ (HasV D) (w :: ws) (s.params.map Prod.snd) →
      ∃ n r, (∀ G, Gs G → fcall G O P n s.name [] (env_types env) (w :: ws) = .Ok r) ∧
        HasV D r s.ret)
    (hrefl : ∀ g i j, (g, i, j) ∈ refl → ∀ s ∈ S, s.name = g → ∀ ws,
      List.Forall₂ (HasV D) ws (s.params.map Prod.snd) → (∃ w, ws[i]? = some w ∧ ws[j]? = some w) →
      ∃ n, ∀ G, Gs G → fcall G O P n s.name [] (env_types env) ws = .Ok (.BoolV true))
    (hselfR : x ≠ y1 → x ≠ y2 → ∀ s ∈ S, s.name = self → ∀ k vs, v = .ADTV k [] vs →
      ∀ w ∈ vs, ∀ ws, List.Forall₂ (HasV D) (w :: ws) (s.params.map Prod.snd) →
      ys.map (lookup_var (env_vars env)) = ws.map .Ok →
      ∃ n, ∀ G, Gs G → fcall G O P n s.name [] (env_types env) (w :: ws) = .Ok (.BoolV true))
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Γ = Γ0 → ∀ c, reflE D S done refl self x ys Γ0 y1 y2 c e = true →
      (∀ k, c = some k → ∃ vs, v = .ADTV k [] vs) →
      ∃ n, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV true) := by
  -- the totality check
  have tot : ∀ {e T}, HasTy D S Γ0 e T → ∀ c B, totT D S done self x ys Γ0 c e = some B →
      (∀ k, c = some k → ∃ vs, v = .ADTV k [] vs) →
      ∃ n r, (∀ G, Gs G → feval G O P n env e = .Ok r) ∧ HasV D r T :=
    fun he c B hB hc => totT_eval hO hS hPD hF hGs hΓ hx hdone hself he rfl c B hB hc
  have totB : ∀ {e}, HasTy D S Γ0 e .BooleanType → ∀ c,
      (totT D S done self x ys Γ0 c e).isSome = true →
      (∀ k, c = some k → ∃ vs, v = .ADTV k [] vs) →
      ∃ n b, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV b) := by
    intro e he c hs hc
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨n, r, hr, hrT⟩ := tot he c B hB hc
    obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
      cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
    exact ⟨n, b, hr⟩
  have hxv : ∀ A, Γ0.lookup x = some A → HasV D v A := fun A hA => by
    obtain ⟨w, hw, hwA⟩ := hΓ x A hA
    rw [hx] at hw
    cases hw
    exact hwA
  have hxk : ∀ k, HasTy D S Γ0 (.IsConstructor (.Variable x) k) .BooleanType →
      ∃ k' vs, v = .ADTV k' [] vs ∧ ∀ (G : Graph) n,
        feval G O P n env (.IsConstructor (.Variable x) k) = .Ok (.BoolV (decide (k = k'))) := by
    intro k hk
    cases hk with
    | isCons _ hxT =>
      cases hxT with
      | var hl _ =>
        obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data (hxv _ hl)
        exact ⟨k', vs, rfl, fun G n => by rw [fevalA]; simp only [fevalA, hx]⟩
  induction h
  case bool Γ b =>
    intro _ c hr _
    simp only [reflE] at hr
    subst hr
    exact ⟨0, fun _ _ => by rw [fevalA]⟩
  case and Γ es hes ih =>
    intro hΓe c hr hc
    subst hΓe
    simp only [reflE, List.all_eq_true] at hr
    obtain ⟨n, hn⟩ := andA_true (O := O) (P := P) (Gs := Gs) (env := env) hO (es := es)
      fun e he => ih e he rfl c (hr ⟨e, he⟩ (List.mem_attach _ _)) hc
    exact ⟨n, fun G hG => by rw [fevalA]; exact hn G hG⟩
  case or Γ es hes ih =>
    intro hΓe c hr hc
    subst hΓe
    have hgen : ∀ c', (∀ k, c' = some k → ∃ vs, v = .ADTV k [] vs) →
        (es.all fun e => (totT D S done self x ys Γ c' e).isSome) = true →
        (es.attach.any fun ⟨e, _⟩ => reflE D S done refl self x ys Γ y1 y2 c' e) = true →
        ∃ n, ∀ G, Gs G → feval G O P n env (.Or es) = .Ok (.BoolV true) := by
      intro c' hc' hall hany
      simp only [List.all_eq_true, List.any_eq_true] at hall hany
      obtain ⟨⟨e, he⟩, -, hre⟩ := hany
      obtain ⟨n, hn⟩ := orA_true (O := O) (P := P) (Gs := Gs) hO hGs (env := env) (es := es)
        (fun e he => totB (hes e he) c' (hall e he) hc')
        ⟨e, he, ih e he rfl c' hre hc'⟩
      exact ⟨n, fun G hG => by rw [fevalA]; exact hn G hG⟩
    unfold reflE at hr
    cases hac : orCtx x es with
    | none =>
      simp only [hac, Bool.and_eq_true] at hr
      exact hgen c hc hr.1 hr.2
    | some k =>
      simp only [hac, Bool.and_eq_true] at hr
      obtain ⟨rest, rfl⟩ := orCtx_eq hac
      have hgT := hes _ (List.Mem.head _)
      cases hgT with
      | not hgT =>
      obtain ⟨k', vs, hvk, hge⟩ := hxk k hgT
      by_cases hk : k = k'
      · subst hk
        exact hgen (some k) (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩) hr.1 hr.2
      · refine ⟨0, fun G _ => ?_⟩
        rw [fevalA, feval_orA]
        simp only [feval_boolA, fevalA, hge G, hk, decide_false]
        rfl
  case ite Γ g a b T hg _ _ ihg iha ihb =>
    intro hΓe c hr hc
    subst hΓe
    have hgen : (totT D S done self x ys Γ c g).isSome = true →
        reflE D S done refl self x ys Γ y1 y2 c a = true →
        reflE D S done refl self x ys Γ y1 y2 c b = true →
        ∃ n, ∀ G, Gs G → feval G O P n env (.IfExpr g a b) = .Ok (.BoolV true) := by
      intro hg' ha' hb'
      obtain ⟨n0, bg, hge⟩ := totB hg c hg' hc
      cases bg
      · obtain ⟨n1, he⟩ := ihb rfl c hb' hc
        refine ⟨max n0 n1, fun G hG => ?_⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G hG)]
        exact ev_mono hO (le_max_right n0 n1) (he G hG)
      · obtain ⟨n1, he⟩ := iha rfl c ha' hc
        refine ⟨max n0 n1, fun G hG => ?_⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G hG), dite_true]
        exact ev_mono hO (le_max_right n0 n1) (he G hG)
    unfold reflE at hr
    split at hr
    · next a' k hct =>
      have hg' := ctorTest_eq hct
      subst hg'
      split at hr
      · next hxa =>
        have ha' := isVarOf_eq hxa
        subst ha'
        simp only [Bool.and_eq_true] at hr
        obtain ⟨k', vs, hvk, hge⟩ := hxk k hg
        by_cases hk : k = k'
        · subst hk
          obtain ⟨n, he⟩ := iha rfl (some k) hr.1 (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
          refine ⟨n, fun G hG => ?_⟩
          rw [fevalA]
          simp only [feval_boolA, hge G, decide_true, dite_true]
          exact he G hG
        · obtain ⟨n, he⟩ := ihb rfl c hr.2 hc
          refine ⟨n, fun G hG => ?_⟩
          rw [fevalA]
          simp only [feval_boolA, hge G, hk, decide_false]
          exact he G hG
      · simp only [Bool.and_eq_true] at hr
        exact hgen hr.1.1 hr.1.2 hr.2
    · split at hr
      · next k hag =>
        simp only [Bool.and_eq_true] at hr
        obtain ⟨⟨hgs, hra⟩, hrb⟩ := hr
        obtain ⟨rest, rfl⟩ := andGuard_eq hag
        have hk0 : HasTy D S Γ (.IsConstructor (.Variable x) k) .BooleanType := by
          cases hg with
          | and hes => exact hes _ (List.Mem.head _)
        obtain ⟨k', vs, hvk, hge⟩ := hxk k hk0
        obtain ⟨n0, bg, hgv⟩ := totB hg c hgs hc
        cases bg
        · obtain ⟨n1, he⟩ := ihb rfl c hrb hc
          refine ⟨max n0 n1, fun G hG => ?_⟩
          rw [fevalA]
          simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hgv G hG)]
          exact ev_mono hO (le_max_right n0 n1) (he G hG)
        · by_cases hk : k = k'
          · subst hk
            obtain ⟨n1, he⟩ := iha rfl (some k) hra (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
            refine ⟨max n0 n1, fun G hG => ?_⟩
            rw [fevalA]
            simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hgv G hG), dite_true]
            exact ev_mono hO (le_max_right n0 n1) (he G hG)
          · exfalso
            obtain ⟨G0, hG0⟩ := hGs
            have h1 := hgv G0 hG0
            rw [fevalA, feval_andA] at h1
            simp only [feval_boolA, hge G0, hk, decide_false] at h1
            cases h1
      · simp only [Bool.and_eq_true] at hr
        exact hgen hr.1.1 hr.1.2 hr.2
  case equals Γ a b T0 ha hb _ _ _ =>
    intro hΓe c hr hc
    subst hΓe
    unfold reflE at hr
    split at hr
    · next A' hA' =>
      simp only [Bool.and_eq_true] at hr
      obtain ⟨⟨_, hfo⟩, hsm⟩ := hr
      have hAT := totT_ty ha rfl c A' hA'
      subst hAT
      obtain ⟨n0, ra, hea, hra⟩ := tot ha c _ hA' hc
      obtain ⟨h1, h2⟩ := foInB_spec hfo
      have hE : EqTy D A' := ⟨h1, .inr ⟨hF, h2⟩⟩
      refine ⟨n0, fun G hG => ?_⟩
      have heb : feval G O P n0 env b = .Ok ra := (sameMod_eval hy G n0 hsm).symm.trans (hea G hG)
      rw [fevalA, hea G hG, heb]
      simp only [value_eq_hasV hS.data hO P hPD hE hra hra, decide_true]
    · cases hr
  case invoke Γ s args hfind hlen hargs hprop _ =>
    intro hΓe c hr hc
    subst hΓe
    unfold reflE at hr
    simp only [List.isEmpty_nil, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at hr
    rcases hr with ⟨hall, hany⟩ | ⟨⟨⟨hsf, hx1⟩, hx2⟩, hm⟩
    · -- a function of `refl` at arguments of the same value
      simp only [List.all_eq_true] at hall
      obtain ⟨n0, ws, hws, hwsT⟩ := evalList (D := D) hO (Gs := Gs) (env := env) (args := args)
        (tys := s.params.map Prod.snd) (by simpa using hlen) fun p hp => by
          obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp (hall p.1 (List.of_mem_zip hp).1)
          exact tot (hargs p hp) c B hB hc
      simp only [List.any_eq_true] at hany
      obtain ⟨⟨g, i, j⟩, hmem, hgij⟩ := hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hgij
      obtain ⟨rfl, hij⟩ := hgij
      split at hij
      · next ai aj hai haj =>
        obtain ⟨G0, hG0⟩ := hGs
        obtain ⟨wi, hwi, hei⟩ := listA_get (hws n0 le_rfl G0 hG0) i ai hai
        obtain ⟨wj, hwj, hej⟩ := listA_get (hws n0 le_rfl G0 hG0) j aj haj
        have hsame : wi = wj := by
          have := (sameMod_eval hy G0 n0 hij).trans hej
          rw [this] at hei
          cases hei
          rfl
        subst hsame
        obtain ⟨n1, hr⟩ := hrefl _ i j hmem s (findSig_spec hfind).1 rfl ws hwsT ⟨wi, hwi, hwj⟩
        refine ⟨max n0 n1, fun G hG => ?_⟩
        rw [fevalA]
        simp only [hws (max n0 n1) (le_max_left _ _) G hG]
        exact (fcall_mono_all hO (le_max_right n0 n1) s.name [] (env_types env) ws).ok (hr G hG)
      · cases hij
    · -- the function itself at a field of `x` and the other parameters
      simp only [bne_iff_ne, ne_eq] at hx1 hx2
      have hsn : s.name = self := by simpa using hsf
      split at hm
      · next _ a rest _ =>
        simp only [Bool.and_eq_true] at hm
        obtain ⟨hsel, hvars⟩ := hm
        have hrest := varsAre_eq hvars
        subst hrest
        obtain ⟨B0, Bs, hBs⟩ : ∃ B0 Bs, s.params.map Prod.snd = B0 :: Bs := by
          match hps : s.params.map Prod.snd, hlen with
          | B0 :: Bs, _ => exact ⟨B0, Bs, rfl⟩
          | [], h => simp [← List.length_map (f := Prod.snd), hps] at h
        have hzip : ∀ p ∈ (ys.map Expr.Variable).zip Bs,
            p ∈ (a :: ys.map Expr.Variable).zip (s.params.map Prod.snd) := by
          intro p hp
          rw [hBs, List.zip_cons_cons]
          exact List.mem_cons_of_mem _ hp
        have hlen' : (ys.map Expr.Variable).length = Bs.length := by
          have := hlen
          rw [← List.length_map (f := Prod.snd), hBs] at this
          simpa using this
        obtain ⟨n0, ws, hws, hwsT⟩ := evalList (D := D) hO (Gs := Gs) (env := env)
          (args := ys.map Expr.Variable) (tys := Bs) hlen' fun p hp => by
            have hty := hargs p (hzip p hp)
            obtain ⟨y, -, hy⟩ := List.mem_map.mp (List.of_mem_zip hp).1
            have hp1 : p.1 = Expr.Variable y := hy.symm
            rw [hp1] at hty
            cases hty with
            | var hl _ =>
              have ht' : totT D S done self x ys Γ c p.1 = some p.2 := by
                rw [hp1]; simp only [totT, hl]
              exact tot (hargs p (hzip p hp)) c p.2 ht' hc
        have hysv : ys.map (lookup_var (env_vars env)) = ws.map .Ok := by
          obtain ⟨G0, hG0⟩ := hGs
          exact varsList (hws n0 le_rfl G0 hG0)
        have ha0 := hargs (a, B0) (by rw [hBs, List.zip_cons_cons]; exact List.mem_cons_self)
        cases a with
        | ADTSelector a0 sl =>
          simp only [selOfVar, Bool.and_eq_true] at hsel
          obtain ⟨hxa, hck⟩ := hsel
          have ha' := isVarOf_eq hxa
          subst ha'
          cases hcc : c with
          | none => rw [hcc] at hck; cases hck
          | some k =>
            rw [hcc] at hck
            obtain ⟨vs, hvk⟩ := hc k hcc
            cases ha0 with
            | sel hs hxT =>
              cases hxT with
              | var hl _ =>
                obtain ⟨w, hwm, he, hwB⟩ := sel_eval (O := O) hS hPD hx hvk (hxv _ hl) hck hs
                obtain ⟨n1, hr⟩ := hselfR hx1 hx2 s (findSig_spec hfind).1 hsn k vs hvk w hwm ws
                  (by rw [hBs]; exact .cons hwB hwsT) hysv
                refine ⟨max n0 n1, fun G hG => ?_⟩
                rw [fevalA, feval_listA.eq_def]
                simp only [he G, hws (max n0 n1) (le_max_left _ _) G hG]
                exact (fcall_mono_all hO (le_max_right n0 n1) s.name [] (env_types env)
                  (w :: ws)).ok (hr G hG)
        | _ => simp [selOfVar] at hsel
      · cases hm
  all_goals
    intro hΓe c hr _
    subst hΓe
    simp [reflE] at hr

/-- Distinct parameters bound to values have those values. -/
theorem bind_lookup_all : ∀ {ids : List Id} {ws : List Value} {bs : List Binding},
    ids.Nodup → bind_all ids ws = .Ok bs → ids.map (lookup_var bs) = ws.map .Ok
  | [], ws, bs, _, hb => by
    cases ws with
    | nil => rfl
    | cons _ _ => simp [bind_all] at hb
  | y :: ids, [], bs, _, hb => by simp [bind_all] at hb
  | y :: ids, w :: ws, bs, hnd, hb => by
    rw [bind_all] at hb
    ok_split hb
    rename_i bs' hbs'
    cases hb
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := bind_lookup_all hnd' hbs'
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], ?_⟩
    rw [← ih]
    apply List.map_congr_left
    intro y' hy'
    have hne : y' ≠ y := fun h => hy (h ▸ hy')
    rw [lookup_var, dite_eq_right_of_eq_false (eq_false hne)]

theorem bind_lookup_idx {ids : List Id} {ws : List Value} {bs : List Binding} (hnd : ids.Nodup)
    (hb : bind_all ids ws = .Ok bs) {i : Nat} {y : Id} {w : Value} (hy : ids[i]? = some y)
    (hw : ws[i]? = some w) : lookup_var bs y = .Ok w := by
  have h := congrArg (·[i]?) (bind_lookup_all hnd hb)
  simp only [List.getElem?_map, hy, hw, Option.map_some, Option.some.injEq] at h
  exact h

/-- The calls of the functions of `reflOk` give `true` at arguments of their types with the same
value at their two positions. -/
theorem refl_call (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) (hF : FoData D)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) {done : List Id}
    (hdn : strataOk D S eqs done = true) :
    ∀ R : List (Id × Nat × Nat), reflOk D S eqs done R = true → ∀ g i j, (g, i, j) ∈ R →
      ∀ s ∈ S, s.name = g → ∀ ws, List.Forall₂ (HasV D) ws (s.params.map Prod.snd) →
      (∃ w, ws[i]? = some w ∧ ws[j]? = some w) → ∀ tenv,
      ∃ n, ∀ G', (∀ f ∈ done, G' f = none) → fcall G' O P n s.name [] tenv ws = .Ok (.BoolV true)
  | [], _, _, _, _, h, _, _, _, _, _, _, _ => by cases h
  | (f, i0, j0) :: R, hok, g, i, j, hmem, s, hs, hsg, ws, hws, hij, tenv => by
    simp only [reflOk, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hok
    obtain ⟨hok, e, he, hname, hre⟩ := hok
    have ih := refl_call hO hS hPD hF hE hdn R hok
    rcases List.mem_cons.mp hmem with hmem | hmem
    swap
    · exact ih g i j hmem s hs hsg ws hws hij tenv
    simp only [Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl, rfl⟩ := hmem
    obtain ⟨hes, hbody, hty, -, -, -⟩ := hE e he
    have hse : sigOf e = s := sig_eq_of_name hS.nodup hes hs (hname.trans hsg.symm)
    subst hse
    unfold reflEqN at hre
    split at hre
    swap
    · cases hre
    next x A ys hps =>
    split at hre
    swap
    · cases hre
    next y1 B1 y2 B2 hp1 hp2 =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hre
    obtain ⟨⟨⟨_, hnd⟩, hdc⟩, hR⟩ := hre
    have hsd : (sigOf e).name ∈ done := List.contains_iff_mem.mp hdc
    let Gs : Graph → Prop := fun G' => ∀ f ∈ done, G' f = none
    have hGs : ∃ G', Gs G' := ⟨fun _ => none, fun _ _ => rfl⟩
    have hdone : ∀ tenv, ∀ s ∈ S, s.name ∈ done → ∀ ws,
        List.Forall₂ (HasV D) ws (s.params.map Prod.snd) →
        ∃ n r, (∀ G', Gs G' → fcall G' O P n s.name [] tenv ws = .Ok r) ∧ HasV D r s.ret :=
      fun tenv s hs hsn ws hws => strata_call hO hS hPD hF hE done hdn s hs hsn ws hws tenv
    have hnames : ((sigOf e).params.map Prod.fst) = x :: ys.map Prod.fst := by rw [hps]; rfl
    -- by induction on the size of the first argument
    have key : ∀ (N : Nat) (w : Value) (ws : List Value), sizeOf w < N →
        List.Forall₂ (HasV D) (w :: ws) ((sigOf e).params.map Prod.snd) →
        (∃ u, (w :: ws)[i]? = some u ∧ (w :: ws)[j]? = some u) → ∀ tenv,
        ∃ n, ∀ G', Gs G' → fcall G' O P n (sigOf e).name [] tenv (w :: ws) = .Ok (.BoolV true) := by
      intro N
      induction N with
      | zero => intro w _ h; exact absurd h (Nat.not_lt_zero _)
      | succ N ihN =>
        intro w ws hN hws hij tenv
        obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := w :: ws)
          (by simpa using hws.length_eq.symm)
        let env := Env.Env (bind_types [] [] tenv) bs
        have hΓ : ∀ y T, (sigOf e).params.lookup y = some T →
            ∃ w', lookup_var (env_vars env) y = .Ok w' ∧ HasV D w' T :=
          bind_lookup_hasV hws hbs
        have hx : lookup_var (env_vars env) x = .Ok w := by
          rw [hps] at hbs
          exact bind_lookup_head hbs
        obtain ⟨u, hui, huj⟩ := hij
        have hy : lookup_var (env_vars env) y1 = lookup_var (env_vars env) y2 := by
          show lookup_var bs y1 = lookup_var bs y2
          rw [bind_lookup_idx hnd hbs (by simp [hp1]) hui,
            bind_lookup_idx hnd hbs (by simp [hp2]) huj]
        have hysv : (ys.map Prod.fst).map (lookup_var (env_vars env)) = ws.map .Ok := by
          have h := bind_lookup_all hnd hbs
          rw [hnames] at h
          simp only [List.map_cons, List.cons.injEq] at h
          exact h.2
        obtain ⟨n0, hr⟩ := reflE_eval (Gs := Gs) (O := O) (P := P) hO hS hPD hF hGs hΓ hx hy
          (hdone (env_types env))
          (fun s' hs' hsn k vs _ w' _ ws' hws' => by
            exact hdone (env_types env) s' hs' (hsn ▸ hsd) (w' :: ws') hws')
          (fun g' i' j' hm s' hs' hsg' ws' hws' hij' => by
            obtain ⟨n, hn⟩ := ih g' i' j' hm s' hs' hsg' ws' hws' hij' (env_types env)
            exact ⟨n, hn⟩)
          (fun hx1 hx2 s' hs' hsn k vs hvk w' hw' ws' hws' hys' => by
            have hse : s' = sigOf e := sig_eq_of_name hS.nodup hs' hes hsn
            subst hse
            have hws'eq : ws' = ws := by
              have := hys'.symm.trans hysv
              exact List.map_injective_iff.mpr (fun a b h => by cases h; rfl) this
            subst hws'eq
            have := sizeOf_field hvk hw'
            -- the positions are past the first, of `x`
            have hi0 : i ≠ 0 := by
              rintro rfl
              rw [hps] at hp1
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp1
              exact hx1 hp1.1
            have hj0 : j ≠ 0 := by
              rintro rfl
              rw [hps] at hp2
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp2
              exact hx2 hp2.1
            obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            exact ihN w' ws' (by omega) hws' ⟨u, by simpa using hui, by simpa using huj⟩
              (env_types env))
          hty rfl none hR (fun _ h => by cases h)
        refine ⟨max n0 0 + 1, fun G' hG' => ?_⟩
        have hb' : HasBody G' P (sigOf e) (bodyOf e) := ⟨hG' _ hsd, hbody.2⟩
        rw [fcall_body hb' (by omega), hbs]
        exact ev_mono hO (by omega) (hr G' hG')
    rw [hps] at hws
    cases hws with
    | cons hw hws' =>
      obtain ⟨n, hn⟩ := key (sizeOf _ + 1) _ _ (Nat.lt_succ_self _)
        (by rw [hps]; exact .cons hw hws') hij tenv
      exact ⟨n, hn⟩

end Strata

end Inox.Bridge
