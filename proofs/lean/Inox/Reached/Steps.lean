/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Sound
public import Inox.Reached.Total
public import Inox.Reached.Refl
public import Inox.Reached.PredSound
public import Inox.Reached.BodyInst2Sound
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

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]
variable {fe : FunctionEquality}

/-! ## The steps of a certificate -/

section Steps
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The models that the check is about: those where the calls of the functions and of the
predicates and the variables of the query agree. -/
def Agrees (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (M : SmtModel) : Prop :=
  (∀ m, CallsOk G O P D S m M) ∧ VarsOk D Γ env M ∧ ∀ m, PCallsOk G O P D S m M

theorem applyAll_setConst (s : native_String) (T : SmtType) (M : SmtModel) (v : SmtValue) :
    ∀ fv ws, applyAll (setConst s T M v) fv ws = applyAll M fv ws
  | _, [] => rfl
  | fv, w :: ws => by
    simp only [applyAll]
    rw [model_eval_apply_setConst]
    exact applyAll_setConst s T M v _ ws

theorem eval_uconst_setConst {s a : native_String} {T A : SmtType} (M : SmtModel) (v : SmtValue)
    (h : ¬ (a = s ∧ A = T)) :
    __smtx_model_eval (setConst s T M v) (.UConst a A) = __smtx_model_eval M (.UConst a A) := by
  simp only [__smtx_model_eval, native_model_lookup, setConst]
  split
  · next hk =>
    simp only [model_key, SmtModelKey.mk.injEq, true_and] at hk
    exact absurd hk h
  · rfl

/-- Reinterpreting a constant that is no function and no variable of the query keeps the models where
the calls and the variables agree. -/
theorem agrees_keeps {Γ : List (Id × Ty)} {env : Env} {s : native_String} {T : SmtType}
    (h1 : ∀ s' ∈ S, ¬(nm s'.name = s ∧ (s'.toDef D).ty = T))
    (h2 : ∀ p ∈ Γ, ¬(nm p.1 = s ∧ trT D p.2 = T)) : Keeps (Agrees G O P D S Γ env) s T := by
  intro M v ⟨hcalls, hvars, hpcalls⟩
  refine ⟨fun m => (hcalls m).of_same fun s' hs' ws => ?_, fun x T' hx w hw => ?_,
    fun m s' hs' hpr tenv vs b hvs hp => ?_⟩
  · rw [applyAll_setConst, eval_uconst_setConst M v (h1 s' hs')]
  · have hmem : (x, T') ∈ Γ := by
      obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hx
      simp
    rw [eval_uconst_setConst M v (h2 (x, T') hmem)]
    exact hvars x T' hx w hw
  · rw [applyAll_setConst, eval_uconst_setConst M v (h1 s' hs')]
    exact hpcalls m s' hs' hpr tenv vs b hvs hp

/-- Reinterpreting a fresh symbol keeps the models where the calls and the variables agree, when
the fresh symbols are apart from them. -/
theorem keeps_of_apart {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (h : apart D S Γ r = true) : ∀ st ∈ r.fresh, KeepsConst (Agrees G O P D S Γ env) st.const := by
  intro st hst s T hc
  have h := List.all_eq_true.mp h st hst
  simp only [hc, asConst, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact agrees_keeps h.1 h.2

/-- The universal quantifiers that an expression of the fragment that has a value assumes are
assumptions of the query that hold. -/
theorem assumedAlls_hasTy (hO : O.Sound) {Γ : List (Id × Ty)} {env : Env} : ∀ {e : Expr} {T : Ty},
    HasTy D S Γ e T → ∀ {n : Int} {v : Value}, feval G O P n env e = .Ok v → ∀ f ∈ assumedAlls e,
      ∃ ps q, f = .Forall ps q ∧ (trackB D S Γ f = true → Formula D S Γ f) ∧
        asmC G O P env ps q = some true := by
  intro e
  induction e using assumedAlls.induct with
  | case1 p b ih =>
    intro T h n v he f hf
    cases h with
    | @assumeAll _ x T' _ q _ hB hq hsq hb =>
      obtain ⟨hasm, he⟩ := Inox.FMono.feval_assume_inv hO he
      simp only [assumedAlls, List.singleton_append, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨_, _, rfl, fun _ => .forall_ hB hq, hasm⟩
      · exact ih hb he f hf
    | @assumeAlls _ ps _ q _ hl hB hn hq hsq hb =>
      obtain ⟨hasm, he⟩ := Inox.FMono.feval_assume_inv hO he
      simp only [assumedAlls, List.singleton_append, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨_, _, rfl, fun _ => .foralls (List.ne_nil_of_length_pos (by omega)) hB hn hq, hasm⟩
      · exact ih hb he f hf
    | assumeP hp hb =>
      have hb' := Inox.FMono.feval_propAssume_body he
      simp only [assumedAlls, List.mem_append] at hf
      rcases hf with hf | hf
      · split at hf
        · next ps q =>
          cases List.mem_singleton.mp hf
          refine ⟨ps, q, rfl, fun h => ?_, (Inox.FMono.feval_assume_inv hO he).1⟩
          rw [hp] at h
          cases h
        · cases hf
      · exact ih hb hb' f hf
  | case2 p b ih =>
    intro T h n v he f hf
    cases h with
    | assume hp hb =>
      rw [fevalA] at he
      ok_split he
      rename_i x hx
      cases x
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
        cases he
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact ih hb he f (by simpa [assumedAlls] using hf)
  | case3 e es ih =>
    intro T h n v he f hf
    cases h with
    | and hs =>
      rw [fevalA, feval_andA] at he
      ok_split he
      rename_i b hb
      exact ih (hs e (by simp)) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | case4 e es ih =>
    intro T h n v he f hf
    cases h with
    | or hs =>
      rw [fevalA, feval_orA] at he
      ok_split he
      rename_i b hb
      exact ih (hs e (by simp)) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | case5 a ih =>
    intro T h n v he f hf
    cases h with
    | not h =>
      rw [fevalA] at he
      ok_split he
      rename_i b hb
      exact ih h (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | case6 e h1 h2 h3 h4 h5 =>
    intro T _ n v _ f hf
    rw [assumedAlls.eq_def] at hf
    split at hf <;> simp_all

/-- The universal quantifiers that an expression of the query that has a value assumes are
assumptions of the query that hold. -/
theorem assumedAlls_sound (hO : O.Sound) {Γ : List (Id × Ty)} {env : Env} {e e' : Expr} (h : QTy D S Γ e e') :
    ∀ {n : Int} {v : Value}, feval G O P n env e = .Ok v → ∀ f ∈ assumedAlls e,
      ∃ ps q, f = .Forall ps q ∧ (trackB D S Γ f = true → Formula D S Γ f) ∧
        asmC G O P env ps q = some true := by
  induction h with
  | leaf h =>
    intro n v he f hf
    exact assumedAlls_hasTy hO h he f hf
  | @assume p b b' hp _ ih =>
    intro n v he f hf
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    exact ih he f (by simpa [assumedAlls] using hf)
  | @assumeQ ps q b b' hp _ ih =>
    intro n v he f hf
    obtain ⟨hq, he⟩ := Inox.FMono.feval_assume_inv hO he
    simp only [assumedAlls, List.singleton_append, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨ps, q, rfl, fun _ => hp, hq⟩
    · exact ih he f hf
  | ite => intro n v _ f hf; simp [assumedAlls] at hf
  | @and es es' hl _ ih =>
    intro n v he f hf
    cases es with
    | nil => simp [assumedAlls] at hf
    | cons e es =>
      cases es' with
      | nil => simp at hl
      | cons e' es' =>
        rw [fevalA, feval_andA] at he
        ok_split he
        rename_i b hb
        exact ih (e, e') (by simp) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | @or es es' hl _ ih =>
    intro n v he f hf
    cases es with
    | nil => simp [assumedAlls] at hf
    | cons e es =>
      cases es' with
      | nil => simp at hl
      | cons e' es' =>
        rw [fevalA, feval_orA] at he
        ok_split he
        rename_i b hb
        exact ih (e, e') (by simp) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | not _ ih =>
    intro n v he f hf
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    exact ih (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | implies => intro n v _ f hf; simp [assumedAlls] at hf

/-- The parts of an expression of the query that holds are expressions of the query that hold. -/
theorem trueParts_ok {Γ : List (Id × Ty)} {env : Env} {n : Int} : ∀ {e : Expr},
    (∃ e', QTy D S Γ e e') → feval G O P n env e = .Ok (.BoolV true) →
      ∀ c ∈ trueParts e, (∃ c', QTy D S Γ c c') ∧ feval G O P n env c = .Ok (.BoolV true) := by
  intro e
  induction e using trueParts.induct with
  | case1 es ih =>
    intro ⟨e', h⟩ he c hc
    rw [trueParts, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨⟨e', h⟩, he⟩
    obtain ⟨⟨a, ha⟩, -, hc⟩ := List.mem_flatMap.mp hc
    have hs : ∃ a', QTy D S Γ a a' := by
      cases h with
      | leaf h =>
        cases h with
        | and hs => exact ⟨a, .leaf (hs a ha)⟩
      | and hl hs =>
        obtain ⟨a', ha'⟩ := exists_zip_left hl ha
        exact ⟨a', hs _ ha'⟩
    refine ih a ha hs ?_ c hc
    rw [fevalA] at he
    exact and_true_mem he a ha
  | case2 p b ih =>
    intro ⟨e', h⟩ he c hc
    rw [trueParts, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨⟨e', h⟩, he⟩
    have hb : ∃ b', QTy D S Γ b b' := by
      cases h with
      | leaf h =>
        cases h with
        | assume _ hb => exact ⟨b, .leaf hb⟩
      | assume _ hb => exact ⟨_, hb⟩
    refine ih hb ?_ c hc
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    rwa [dite_eq_left_of_eq_true (eq_true rfl)] at he
  | case3 p b ih =>
    intro ⟨e', h⟩ he c hc
    rw [trueParts, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨⟨e', h⟩, he⟩
    have hb : ∃ b', QTy D S Γ b b' := by
      cases h with
      | leaf h =>
        cases h with
        | assumeAll _ _ _ hb => exact ⟨b, .leaf hb⟩
        | assumeAlls _ _ _ _ _ hb => exact ⟨b, .leaf hb⟩
        | assumeP _ hb => exact ⟨b, .leaf hb⟩
      | assumeQ _ hb => exact ⟨_, hb⟩
    exact ih hb (Inox.FMono.feval_propAssume_body he) c hc
  | case4 e h1 h2 h3 =>
    intro h he c hc
    rw [trueParts.eq_def] at hc
    split at hc <;> simp_all

theorem guardedBy_spec {S : List Sig} {gs : List Id} {x : Id} {T : Ty} {b : Expr}
    (h : guardedBy S gs x T b = true) : ∃ s ∈ S, ∃ y b', gs.contains s.name = true ∧
      s.params = [(y, T)] ∧ b = .Implies (.FunctionInvocation s.name [] [.Variable x]) b' := by
  unfold guardedBy at h
  split at h
  · next g z b' =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨⟨rfl, hg⟩, s, hs, hn, hp⟩ := h
    refine ⟨s, hs, ?_⟩
    split at hp
    · next y A hps =>
      exact ⟨y, b', hn ▸ hg, by rw [hps, Inox.Input.tyEq_eq hp], by rw [hn]⟩
    · cases hp
  · cases h

/-- The bodies of the universal quantifiers that the expressions of the query that hold
assume are those of quantifiers of the query that hold, over types that the program gives their
values (`QTyped`), or guarded by the call of a typing symbol of `gs` at their variable, which is a
guard of `GuardOk` (`QGuarded`). -/
theorem allBodies_ok (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {Γ : List (Id × Ty)}
    {env : Env} {qs : List Expr} {gs : List Id}
    (hgs : GuardsOk G O P D S env gs)
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n, feval G O P n env q = .Ok (.BoolV true)) :
    ∀ a ∈ allBodies D S Γ qs gs, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ safeB D S ((x, T) :: Γ) b = true ∧
      asmC G O P env [.Param x T] b = some true := by
  have hq : ∀ x T b, QBinder D S x T → (dataFree T || guardedBy S gs x T b) = true →
      QTyped O P D T ∨ QGuarded G O P D env x T b := by
    intro x T b hB h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (hB.typed_dataFree hO hD hPD h)
    · obtain ⟨s, hs, y, b', hc, hp, rfl⟩ := guardedBy_spec h
      exact .inr ⟨_, b', rfl, hgs s hs hc y T hp x⟩
  intro a ha
  simp only [allBodies, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap] at ha
  obtain ⟨q, ⟨q0, hq0, hq'⟩, f, hf, ha⟩ := ha
  obtain ⟨hT, n, hv0⟩ := hqs q0 hq0
  obtain ⟨⟨q', hq''⟩, hv⟩ := trueParts_ok hT hv0 q hq'
  obtain ⟨ps, b, rfl, hF, hasm⟩ := assumedAlls_sound hO hq'' hv f hf
  replace hF := hF <| by
    match ps, ha with
    | [.Param x T], ha =>
      dsimp only at ha
      split at ha
      · next hT => exact (Bool.and_eq_true_iff.mp hT).2
      · cases ha
    | [], ha => simp at ha
    | _ :: _ :: _, ha => simp at ha
  cases hF with
  | leaf h => cases h
  | @forall_ x T b' hB hb =>
    dsimp only at ha
    split at ha
    · next hT =>
      simp only [Bool.and_eq_true] at hT
      cases ha
      exact ⟨_, _, _, rfl, hq _ _ _ hB hT.1, hB, hb, hT.2, hasm⟩
    · cases ha
  | @foralls ps' b' hne hB hn hb =>
    match ps', hne, hB, hb, hasm, ha with
    | [(x, T)], _, hB, hb, hasm, ha =>
      simp only [List.map_cons, List.map_nil] at ha hasm
      have hB1 := hB (x, T) (List.mem_singleton_self _)
      split at ha
      · next hT =>
        simp only [Bool.and_eq_true] at hT
        cases ha
        exact ⟨_, _, _, rfl, hq _ _ _ hB1 hT.1, hB1, by simpa using hb, by simpa using hT.2, hasm⟩
      · cases ha
    | _ :: _ :: _, _, _, _, _, ha => simp at ha

/-- A clause of an instance has the value of the clause with the definitions of the local symbols
in place, in the models of the definitions. -/
theorem eval_of_substituted (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm} (hq : q ∈ substituted r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2 := by
  simp only [substituted, List.mem_flatMap, List.mem_map, List.mem_filter] at hq
  obtain ⟨⟨defs, cs⟩, _, c', ⟨_, hnb⟩, rfl⟩ := hq
  have hσ : ∀ e ∈
      ((defs ++ r.typingCalls).filter (Std.HashSet.ofList (extend r.base r.fresh)).contains).filterMap defBinding,
      (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he
    obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp he
    simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
    exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))
  exact (eval_subst2 hσ hnb).symm

theorem gvar_spec {D : List Data} {Γ : List (Id × Ty)} {t : SmtTerm} {x : Id} {A : Ty}
    (h : gvar D Γ t = some (x, A)) : Γ.lookup x = some A ∧ t = .UConst (nm x) (trT D A) := by
  unfold gvar at h
  obtain ⟨q, _, hq⟩ := List.exists_of_findSome?_eq_some h
  split at hq
  · next B hB =>
    split at hq
    · next ht => cases hq; exact ⟨hB, ht⟩
    · cases hq
  · cases hq

theorem gvars_spec {D : List Data} {Γ : List (Id × Ty)} :
    ∀ {ts : List SmtTerm} {qs : List (Id × Ty)}, ts.mapM (gvar D Γ) = some qs →
      ∀ q ∈ qs, Γ.lookup q.1 = some q.2
  | [], qs, h => by simp at h; subst h; simp
  | t :: ts, qs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨q, hq, qs', hqs', rfl⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (gvar_spec hq).1
    · exact gvars_spec hqs' p hp

/-- The applications of `AppOk` have values: the constraints of the query that need them hold. -/
def AppOkV (G : Graph) (O : Oracle) (P : Program) (env : Env) (As : List AppOk) : Prop :=
  ∀ a ∈ As, ∃ cf, lookup_var (env_vars env) a.2.1.1 = .Ok cf ∧
    ∃ n x, fapply G O P n cf (a.2.2.map .BoolV) = .Ok x

/-- The function of `s` gives `x` for the value `c` and the arguments `cs`: the closure `c` does, where
`s` applies function values, or the call of the function with the code `c`. -/
def Gives (G : Graph) (O : Oracle) (P : Program) (s : Sig) (c : Value) (cs : List Value)
    (x : Value) : Prop :=
  (s.app = true ∧ ∃ n, fapply G O P n c cs = .Ok x) ∨
    ∃ n tenv, fcall G O P n s.name [] tenv (c :: cs) = .Ok x

/-- The function of `s` says for the value `c` and the arguments `cs` whether the application of `c`
to them fails, by `b`: where `s` is a function of failures, the closure `c` has no value at them just
where `b` is true, or the call of the function with the code `c` gives `b`. -/
def TellsFail (G : Graph) (O : Oracle) (P : Program) (s : Sig) (c : Value) (cs : List Value)
    (b : Bool) : Prop :=
  (s.fail = true ∧ (Fails G O P c cs ↔ b = true)) ∨
    ∃ n tenv, fcall G O P n s.name [] tenv (c :: cs) = .Ok (.BoolV b)

/-- The values of the variables of the witnesses with failures whose `d` is a step are witnesses:
where the two function values differ, one has a value at the values of the arguments and the other
has none (`TellsFail`), or both have one, and these values differ. -/
def WitVF (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env)
    (Ws : List WitF) : Prop :=
  ∀ w ∈ Ws, ∃ ca cb cs, lookup_var (env_vars env) w.2.2.1.1 = .Ok ca ∧
    lookup_var (env_vars env) w.2.2.2.1.1 = .Ok cb ∧
    List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.2 cs ∧
    ∃ ba bb, TellsFail G O P w.1 ca cs ba ∧ TellsFail G O P w.1 cb cs bb ∧
      (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧
        ∃ x y, Gives G O P w.2.1 ca cs x ∧ Gives G O P w.2.1 cb cs y ∧ trV D x ≠ trV D y)

/-- The values of the expressions and of the variables of the witness `w` are a witness, where the
function values exist (`witGuard`): where the two
function values differ, both have a value at the values of the arguments, and these values differ, if
functions are total (`tot`), and, for the codes of function values, otherwise one of them may also have a value where the other has none. -/
def WitVT (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env) (tot : Bool) (w : WitT) : Prop :=
  ∃ n0 bg, feval G O P n0 env (witGuard D w) = .Ok (.BoolV bg) ∧ (bg = true → ∃ n ca cb cs, feval G O P n env w.a = .Ok ca ∧ feval G O P n env w.b = .Ok cb ∧
    List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.ws cs ∧
    (trV D ca ≠ trV D cb →
      (w.app.app = false →
        ((∃ n x, SRes G O P n w.app (ca :: cs) x) ∧ ¬∃ n x, SRes G O P n w.app (cb :: cs) x) ∨
        ((¬∃ n x, SRes G O P n w.app (ca :: cs) x) ∧ ∃ n x, SRes G O P n w.app (cb :: cs) x) ∨
        ∃ n x m y, SRes G O P n w.app (ca :: cs) x ∧ SRes G O P m w.app (cb :: cs) y ∧
          trV D x ≠ trV D y) ∧
      (tot = true → ∃ n x m y, SRes G O P n w.app (ca :: cs) x ∧ SRes G O P m w.app (cb :: cs) y ∧
        trV D x ≠ trV D y)))

/-- The values of the variables of the witnesses with failures of `r` are witnesses (`WitVF`), and the
applications that the constraints of the query need have values (`AppOkV`). -/
def WitsV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) : Prop :=
  AppOkV G O P env (appOksOf r D S Γ) ∧
    WitVF G O P D env (witFsC r D S Γ)

theorem appOksOf_spec {r : TermSteps} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {a : AppOk} (h : a ∈ appOksOf r D S Γ) :
    a.1 ∈ S ∧ a.1.fail = true ∧ Γ.lookup a.2.1.1 = some a.2.1.2 ∧
      a.1.params.map Prod.snd = a.2.1.2 :: a.2.2.map fun _ => .BooleanType := by
  simp only [appOksOf, List.mem_flatMap] at h
  obtain ⟨q, -, hq⟩ := h
  obtain ⟨⟨f, cs⟩, -, hp⟩ := List.mem_filterMap.mp hq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hp
  obtain ⟨T, hT, s, hs, rfl⟩ := hp
  have hm := List.mem_of_find?_eq_some hs
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true] at hp
  exact ⟨hm, hp.1, hT, tysEqB_eq hp.2⟩

theorem appOkClause_sound {Γ : List (Id × Ty)} {env : Env} {S : List Sig}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {a : AppOk}
    (hs : a.1 ∈ S) (hf : a.1.fail = true) (hΓ : Γ.lookup a.2.1.1 = some a.2.1.2)
    (ht : a.1.params.map Prod.snd = a.2.1.2 :: a.2.2.map fun _ => .BooleanType)
    (h : ∃ cf, lookup_var (env_vars env) a.2.1.1 = .Ok cf ∧
      ∃ n x, fapply G O P n cf (a.2.2.map .BoolV) = .Ok x) :
    __smtx_model_eval M (appOkClause D a) = SmtValue.Boolean true := by
  obtain ⟨cf, hcf, n, x, hx⟩ := h
  have hc : __smtx_model_eval M (gconst D a.2.1) = trV D cf := hA.2.1 a.2.1.1 a.2.1.2 hΓ cf hcf
  have hcv := hE a.2.1.1 a.2.1.2 hΓ cf hcf
  have hbs : (a.2.2.map SmtTerm.Boolean).map (__smtx_model_eval M) =
      (a.2.2.map Value.BoolV).map (trV D) := by
    simp only [List.map_map]
    congr 1
  have hargs : List.Forall₂ (HasV D) (cf :: a.2.2.map Value.BoolV) (a.1.params.map Prod.snd) := by
    rw [ht]
    refine .cons hcv ?_
    clear hbs
    induction a.2.2 with
    | nil => exact .nil
    | cons c cs ih => exact .cons (by simp [HasV]) ih
  have hF := (hA.1 0).2.2.1 a.1 hs hf cf (a.2.2.map Value.BoolV) hargs
  have hnf : decide (Fails G O P cf (a.2.2.map Value.BoolV)) = false :=
    decide_eq_false fun hfl => hfl n x hx
  simp only [appOkClause, __smtx_model_eval]
  rw [eval_spine _ _ _ rfl, List.map_cons, hc, hbs, ← List.map_cons, hF, hnf]
  rfl

/-- What `witFOf` and `witTOf` check of a witness. -/
structure WitFSpec (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : WitF) : Prop where
  sig : w.1 ∈ S
  noPropS : w.1.prop = false
  app : w.2.1 ∈ S
  noProp : w.2.1.prop = false
  a : Γ.lookup w.2.2.1.1 = some w.2.2.1.2
  b : Γ.lookup w.2.2.2.1.1 = some w.2.2.2.1.2
  ws : ∀ q ∈ w.2.2.2.2, Γ.lookup q.1 = some q.2
  tys : w.1.params.map Prod.snd = w.2.2.1.2 :: w.2.2.2.2.map Prod.snd
  ttys : w.2.1.params.map Prod.snd = w.2.2.1.2 :: w.2.2.2.2.map Prod.snd
  ab : w.2.2.2.1.2 = w.2.2.1.2

theorem witFOfDefs_spec {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {FA FB A : SmtTerm} {w : WitF} (h : witFOfDefs D S Γ FA FB A = some w) :
    WitFSpec D S Γ w := by
  unfold witFOfDefs at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, t, ht, av, ha, bv, hb, ws, hws, h⟩ := h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, ⟨⟨⟨⟨hsp, hprop⟩, htys⟩, httys⟩, hab⟩⟩ := hc
      exact ⟨List.mem_of_find?_eq_some hs, by simpa using hsp, List.mem_of_find?_eq_some ht, by simpa using hprop, (gvar_spec ha).1,
        (gvar_spec hb).1, gvars_spec hws, tysEqB_eq htys, tysEqB_eq httys, tyEqB_eq hab⟩
    · cases h
  · cases h

theorem witFOf_spec {r : TermSteps} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {φ : SmtTerm} {w : WitF} (h : witFOf r D S Γ φ = some w) :
    WitFSpec D S Γ w := by
  unfold witFOf at h
  split at h
  · split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, δ, _, h⟩ := h
      split at h
      · exact witFOfDefs_spec h
      · cases h
    · cases h
  · cases h

/-- What `witTOf` checks of a witness. -/
structure WitTSpec (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : WitT) : Prop where
  app : w.app ∈ S
  a : sideOk D S Γ w.ty w.a = true
  b : sideOk D S Γ w.ty w.b = true
  g : sideOk D S Γ .BooleanType (witGuard D w) = true
  ws : ∀ q ∈ w.ws, Γ.lookup q.1 = some q.2
  tys : w.app.params.map Prod.snd = w.ty :: w.ws.map Prod.snd

theorem witTsOf_spec {r : TermSteps} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {w : WitT}
    (h : w ∈ witTsOf r D S Γ) : WitTSpec D S Γ w := by
  obtain ⟨φ, -, h⟩ := List.mem_flatMap.mp h
  unfold witsTOf at h
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  obtain ⟨a', -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b', -, h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h
  simp only [witTOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, ws, hws, h⟩ := h
  split at h
  rotate_left
  · cases h
  next y T ps hp =>
  split at h
  rotate_left
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true] at hc
  exact ⟨List.mem_of_find?_eq_some ht, hc.1.1.2, hc.1.2, hc.2, gvars_spec hws, by
    simp only [hp, List.map_cons, tysEqB_eq hc.1.1.1.2]⟩

/-- The equality of the SMT values of two values is whether they are equal. -/
theorem eval_eq_trV' (D : List Data) (x y : Value) :
    __smtx_model_eval_eq (trV D x) (trV D y) = .Boolean (decide (trV D x = trV D y)) := by
  cases h : trV D x <;>
    first
    | exact absurd h (trV_ne_regLanV D x _)
    | simp [__smtx_model_eval_eq, native_veq]

/-- The values of the constants of variables of the query, from those of each. -/
theorem gconsts_eval {D : List Data} {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2) :
    ∀ {qs : List (Id × Ty)} {cs : List Value}, (∀ q ∈ qs, Γ.lookup q.1 = some q.2) →
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) qs cs →
      (qs.map (gconst D)).map (__smtx_model_eval M) = cs.map (trV D) ∧
        List.Forall₂ (HasV D) cs (qs.map Prod.snd) := by
  intro qs cs hq h
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | @cons q c qs cs hc _ ih =>
    obtain ⟨ih1, ih2⟩ := ih fun p hp => hq p (.tail _ hp)
    obtain ⟨h1, h2⟩ := hconst q c (hq q (.head _)) hc
    exact ⟨by simp only [List.map_cons, h1, ← ih1, List.map_map], .cons h2 ih2⟩

/-- The function of `s` has the value that `Gives` says in the models where the calls agree. -/
theorem gives_eval {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) {s : Sig} (hs : s ∈ S) (hp : s.prop = false) {c : Value}
    {cs : List Value} {x : Value} (hcv : List.Forall₂ (HasV D) (c :: cs) (s.params.map Prod.snd))
    (hx : Gives G O P s c cs x) :
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty))
      (trV D c :: cs.map (trV D)) = trV D x := by
  rcases hx with ⟨happ, n, hx⟩ | ⟨n, tenv, hx⟩
  · exact (hA.1 n).2.1 s hs happ c cs x hcv hx
  · exact (hA.1 n).1 s hs hp tenv (c :: cs) x hcv hx

/-- The clause of a witness with failures holds where its values are a witness. -/
theorem witClauseF_sound {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {w : WitF}
    (hs : WitFSpec D S Γ w)
    (h : ∃ ca cb cs, lookup_var (env_vars env) w.2.2.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.2 cs ∧
      ∃ ba bb, TellsFail G O P w.1 ca cs ba ∧ TellsFail G O P w.1 cb cs bb ∧
        (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧
          ∃ x y, Gives G O P w.2.1 ca cs x ∧ Gives G O P w.2.1 cb cs y ∧ trV D x ≠ trV D y)) :
    __smtx_model_eval M (witClauseF D w) = SmtValue.Boolean true := by
  obtain ⟨ca, cb, cs, hca, hcb, hcs, ba, bb, hta, htb, himp⟩ := h
  have hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2 :=
    fun q c hq hc => ⟨hA.2.1 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩
  obtain ⟨hcs1, hcs2⟩ := gconsts_eval hconst hs.ws hcs
  obtain ⟨ha1, ha2⟩ := hconst _ ca hs.a hca
  obtain ⟨hb1, hb2⟩ := hconst _ cb hs.b hcb
  rw [hs.ab] at hb2
  have hfl : ∀ (q : Id × Ty) c b, __smtx_model_eval M (gconst D q) = trV D c →
      HasV D c w.2.2.1.2 → TellsFail G O P w.1 c cs b →
      __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
        (gconst D q :: w.2.2.2.2.map (gconst D))) = .Boolean b := by
    intro q c b hq hc hb
    rw [eval_spine _ _ _ rfl, List.map_cons, hq, hcs1]
    have hcv : List.Forall₂ (HasV D) (c :: cs) (w.1.params.map Prod.snd) := by
      rw [hs.tys]; exact .cons hc hcs2
    rcases hb with ⟨hfail, hb⟩ | ⟨n, tenv, hb⟩
    · refine ((hA.1 0).2.2.1 w.1 hs.sig hfail c cs hcv).trans ?_
      rw [show decide (Fails G O P c cs) = b by simp only [hb, Bool.decide_eq_true]]
    · exact (hA.1 n).1 w.1 hs.sig hs.noPropS tenv (c :: cs) (.BoolV b) hcv hb
  have hap : ∀ (q : Id × Ty) c x, __smtx_model_eval M (gconst D q) = trV D c →
      HasV D c w.2.2.1.2 → Gives G O P w.2.1 c cs x →
      __smtx_model_eval M (spine (.UConst (nm w.2.1.name) (w.2.1.toDef D).ty)
        (gconst D q :: w.2.2.2.2.map (gconst D))) = trV D x := by
    intro q c x hq hc hx
    rw [eval_spine _ _ _ rfl, List.map_cons, hq, hcs1]
    exact gives_eval hA hs.app hs.noProp (by rw [hs.ttys]; exact .cons hc hcs2) hx
  have hFA := hfl _ ca ba ha1 ha2 hta
  have hFB := hfl _ cb bb hb1 hb2 htb
  obtain ⟨e, he⟩ : ∃ e, __smtx_model_eval_eq
      (__smtx_model_eval M (spine (.UConst (nm w.2.1.name) (w.2.1.toDef D).ty)
        (gconst D w.2.2.1 :: w.2.2.2.2.map (gconst D))))
      (__smtx_model_eval M (spine (.UConst (nm w.2.1.name) (w.2.1.toDef D).ty)
        (gconst D w.2.2.2.1 :: w.2.2.2.2.map (gconst D)))) = .Boolean e := by
    unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩
  have hbeq : ∀ x y : Bool, __smtx_model_eval_eq (.Boolean x) (.Boolean y) =
      .Boolean (decide (x = y)) := by
    intro x y; simp [__smtx_model_eval_eq, native_veq]
  have hab := eval_eq_trV' D ca cb
  rw [← ha1, ← hb1] at hab
  simp only [witClauseF, __smtx_model_eval, hFA, hFB, he, hab, hbeq]
  rw [ha1, hb1]
  by_cases heq : trV D ca = trV D cb
  · cases ba <;> cases bb <;> cases e <;>
      simp [heq, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
        __smtx_model_eval_and, native_not, native_or, native_and]
  have key : ba ≠ bb ∨ ba = false ∧ bb = false ∧ e = false := by
    refine (himp heq).imp_right fun ⟨h1, h2, x, y, hx, hy, hxy⟩ => ⟨h1, h2, ?_⟩
    rw [hap _ ca x ha1 ha2 hx, hap _ cb y hb1 hb2 hy, eval_eq_trV' D x y] at he
    simp only [SmtValue.Boolean.injEq] at he
    rw [← he]; simp [hxy]
  cases ba <;> cases bb <;> cases e <;>
    simp_all [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
      __smtx_model_eval_and, native_not, native_or, native_and]

/-- The value of an expression of `sideOk` is of its type, and that of its term. -/
theorem sideT_eval [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
    (hwf : model_wf M) (hA : Agrees G O P D S Γ env M) {T : Ty} {e : Expr}
    (he : sideOk D S Γ T e = true) {n : Int} {c : Value} (hc : feval G O P n env e = .Ok c) :
    __smtx_model_eval M (sideT D S Γ T e) = trV D c ∧ HasV D c T := by
  unfold sideOk at he
  split at he
  · next y =>
    split at he
    · next U hU =>
      obtain rfl := tyEqB_eq he
      simp only [fevalA] at hc
      exact ⟨hA.2.1 y U hU c hc, hE y U hU c hc⟩
    · cases he
  · next hne =>
    split at he
    · next k hk =>
      obtain rfl := tyEqB_eq he
      obtain ⟨h1, h2⟩ := val_ty hO hty hS hP hE hwf hA.1 hA.2.1 (infer_sound hS.data hF S Γ e k hk) hc
      refine ⟨?_, h1⟩
      unfold sideT
      split
      · exact absurd rfl (hne _)
      · exact h2
    · cases he

/-- A clause under a condition holds where it does if the condition holds. -/
theorem underGuard_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {g c : SmtTerm}
    {b : Bool} (hg : __smtx_model_eval M g = SmtValue.Boolean b)
    (hc : b = true → __smtx_model_eval M c = SmtValue.Boolean true) :
    __smtx_model_eval M (underGuard g c) = SmtValue.Boolean true := by
  unfold underGuard
  split
  · next h =>
    subst h
    simp only [__smtx_model_eval, SmtValue.Boolean.injEq] at hg
    exact hc hg.symm
  · split
    · next h =>
      obtain ⟨d, hd⟩ := Inox.Extend.eval_bool hty hwf h
      cases b
      · simp [__smtx_model_eval, hg, hd, __smtx_model_eval_imp, __smtx_model_eval_or,
          __smtx_model_eval_not, native_not, native_or]
      · simp [__smtx_model_eval, hg, hc rfl, __smtx_model_eval_imp, __smtx_model_eval_or,
          __smtx_model_eval_not, native_not, native_or]
    · simp only [__smtx_model_eval]

/-- The clause of a witness without failures whose `d` is a step holds where its values are a
witness. -/
theorem witClauseT_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
    (hwf : model_wf M) (hA : Agrees G O P D S Γ env M) {w : WitT}
    (hs : WitTSpec D S Γ w) (h : WitVT G O P D env true w) :
    __smtx_model_eval M (witClauseT D S Γ w) = SmtValue.Boolean true := by
  obtain ⟨n0, bg, hbg, h⟩ := h
  refine underGuard_sound hty hwf (sideT_eval hO hty hS hF hP hE hwf hA hs.g hbg).1 fun hb => ?_
  obtain ⟨f, ca, cb, cs, hca, hcb, hcs, himp⟩ := h hb
  have hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2 :=
    fun q c hq hc => ⟨hA.2.1 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩
  obtain ⟨hcs1, hcs2⟩ := gconsts_eval hconst hs.ws hcs
  obtain ⟨ha1, ha2⟩ := sideT_eval hO hty hS hF hP hE hwf hA hs.a hca
  obtain ⟨hb1, hb2⟩ := sideT_eval hO hty hS hF hP hE hwf hA hs.b hcb
  have hap : ∀ (t : SmtTerm) c n x, __smtx_model_eval M t = trV D c →
      HasV D c w.ty → SRes G O P n w.app (c :: cs) x →
      __smtx_model_eval M (spine (.UConst (nm w.app.name) (w.app.toDef D).ty)
        (t :: w.ws.map (gconst D))) = trV D x := by
    intro q c n x hq hc hx
    rw [eval_spine _ _ _ rfl, List.map_cons, hq, hcs1]
    have hT : List.Forall₂ (HasV D) (c :: cs) (w.app.params.map Prod.snd) := by
      rw [hs.tys]; exact .cons hc hcs2
    rcases hx with ⟨hp, hx⟩ | ⟨happ, f, xs, he, hx⟩
    · exact (hA.1 n).1 w.app hs.app hp [] _ x hT hx
    · cases he
      exact (hA.1 n).2.1 w.app hs.app happ c cs x hT hx
  obtain ⟨e, he⟩ : ∃ e, __smtx_model_eval_eq
      (__smtx_model_eval M (spine (.UConst (nm w.app.name) (w.app.toDef D).ty)
        (sideT D S Γ w.ty w.a :: w.ws.map (gconst D))))
      (__smtx_model_eval M (spine (.UConst (nm w.app.name) (w.app.toDef D).ty)
        (sideT D S Γ w.ty w.b :: w.ws.map (gconst D)))) = .Boolean e := by
    unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩
  simp only [__smtx_model_eval, he, ha1, hb1, eval_eq_trV']
  by_cases heq : trV D ca = trV D cb
  · simp [heq, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_not,
      native_or]
  · obtain ⟨n, x, m, y, hx, hy, hxy⟩ := (himp heq).2 rfl
    rw [hap _ ca n x ha1 ha2 hx, hap _ cb m y hb1 hb2 hy, eval_eq_trV' D x y] at he
    simp only [SmtValue.Boolean.injEq] at he
    simp [heq, ← he, hxy, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
      native_not, native_or]

/-- The clauses of `witClausesV` hold where the values of the variables of the witnesses are
witnesses: the function of failures says where the applications have no value (`FailSig`). -/
theorem witClausesV_sound {Γ : List (Id × Ty)}
    {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) {r : TermSteps} {wit : Bool}
    (hW : wit = true → WitsV G O P D S Γ env r) :
    ∀ c ∈ witClausesV r D S Γ wit, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold witClausesV at hc
  split at hc
  swap
  · simp at hc
  next hwit =>
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
    have hw'' := (List.mem_filter.mp hw').1
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw''
    exact witClauseF_sound hE hA (witFOf_spec hφ) ((hW hwit).2 w hw')
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3, h4⟩ := appOksOf_spec ha
  exact appOkClause_sound hE hA h1 h2 h3 h4 ((hW hwit).1 a ha)

theorem simpleV_hasV {D : List Data} {v : Value} {T : Ty} (h : SimpleV v T) : HasV D v T := by
  cases v <;> cases T <;> simp_all [SimpleV, HasV]

theorem map_eq_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ (fun a b => f a = g b) as bs →
      as.map f = bs.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [List.map_cons, h, map_eq_of_forall₂ hs]

theorem eval_eq_isBool (x y : SmtValue) : ∃ b, __smtx_model_eval_eq x y = .Boolean b := by
  unfold __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

/-- Terms of the sorts of integers and Booleans have values of those types. -/
theorem args_vals (hty : LogosTyping) {D : List Data} {M : SmtModel} (hw : model_wf M) :
    ∀ {ps : List (Id × Ty)} {ts : List SmtTerm}, ps.length = ts.length →
      (ps.zip ts).all (fun q => argOk q.1.2 q.2) = true →
      ∃ vs, List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) ts vs ∧
        List.Forall₂ SimpleV vs (ps.map Prod.snd)
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | (x, T) :: ps, t :: ts, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, h1, h2⟩ := args_vals hty hw (by simpa using hl) h.2
    have hT := h.1
    cases T <;> simp only [argOk, decide_eq_true_eq, Bool.false_eq_true] at hT
    case IntegerType =>
      have hv := (hty.1 M t hw (by rw [hT]; simp)).1
      rw [hT] at hv
      obtain ⟨i, hi⟩ := int_value_canonical hv
      exact ⟨.IntV i :: vs, .cons (by simp [hi, trV]) h1, .cons trivial h2⟩
    case BooleanType =>
      obtain ⟨b, hb⟩ := eval_bool hty hw hT
      exact ⟨.BoolV b :: vs, .cons (by simp [hb, trV]) h1, .cons trivial h2⟩

theorem argBv_spec {T : Ty} {u : SmtTerm} (h : argBv T u = true) :
    ∃ s w x, T = .BVType s w ∧ u = .Binary w x ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  unfold argBv at h
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    exact ⟨_, _, _, rfl, rfl, h1, h2, h3⟩
  · cases h

/-- Terms of the sorts of integers and Booleans, literals of bit vectors and the constants of the
variables of the query have values of their types. -/
theorem args_valsV (hty : LogosTyping) {D : List Data} {M : SmtModel} (hw : model_wf M)
    {Γ : List (Id × Ty)} {env : Env} (hV : VarsOk D Γ env M) (hE : EnvTy D Γ env)
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) :
    ∀ {ps : List (Id × Ty)} {ts : List SmtTerm}, ps.length = ts.length →
      (ps.zip ts).all (fun q => argOkV D Γ q.1.2 q.2) = true →
      ∃ vs, List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) ts vs ∧
        List.Forall₂ (fun v p => HasV D v p.2) vs ps
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | (x, T) :: ps, t :: ts, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, h1, h2⟩ := args_valsV hty hw hV hE hvals (by simpa using hl) h.2
    have hT := h.1
    simp only [argOkV, Bool.or_eq_true] at hT
    rcases hT with (hT | hT) | hT
    · obtain ⟨ws, hw1, hw2⟩ := args_vals (D := D) hty hw (ps := [(x, T)]) (ts := [t]) rfl
        (by simpa using hT)
      cases hw1 with
      | cons hu hnil =>
        cases hnil
        cases hw2 with
        | cons hs _ => exact ⟨_ :: vs, .cons hu h1, .cons (simpleV_hasV hs) h2⟩
    · obtain ⟨s, w, n, rfl, rfl, hw0, h0, hn⟩ := argBv_spec hT
      exact ⟨.BVV s w n :: vs, .cons (by simp [__smtx_model_eval, trV]) h1,
        .cons (hasV_bv_of hw0 h0 hn) h2⟩
    · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hT
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨hu, hq⟩ := hq
      split at hq
      swap
      · cases hq
      next T' hT' =>
      have := tyEqB_eq hq
      subst this
      obtain ⟨v, hv⟩ := hvals _ _ hT'
      exact ⟨v :: vs, .cons (by rw [hu]; exact hV _ _ hT' v hv) h1, .cons (hE _ _ hT' v hv) h2⟩

/-- The application of the closure of a lambda with fuel is the evaluation of its body where its
parameters are the arguments. -/
theorem fapply_closure [G.Unfolds] {xs : List (Id × Ty)} {body : Expr} {tys : List TypeBinding}
    {vars bs : List Binding} {ws : List Value} (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs)
    {n : Int} (hn : ¬n ≤ 0) :
    fapply G O P n (.ClosureV (lamParams xs) body (.Env tys vars)) ws =
      feval G O P (n - 1) (.Env tys (append_env bs vars)) body := by
  rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false hn), param_ids_lamParams, hbs]

/-- What the failure terms `app xs` of the applications of codes in the body of the lambda of `e`,
of the parameters `xs`, are in its context `Γe` and its environment `enve`, with the parameters bound
to arguments of their types, in the model `M` where the parameters are these arguments
(`AppSpec`). -/
def LamApps (G : Graph) (O : Oracle) (P : Program) (D : List Data)
    (app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm) (Γe : List (Id × Ty))
    (enve : Env) (e : Equation) (M : SmtModel) : Prop :=
  ∀ (c : Id) (C : Ty) (xs : List (Id × Ty)) (ws : List Value) (bs : List Binding)
    (tys : List TypeBinding) (vars : List Binding),
    (sigOf e).params = (c, C) :: xs → enve = .Env tys vars →
    List.Forall₂ (fun u p => HasV D u p.2) ws xs → bind_all (xs.map Prod.fst) ws = .Ok bs →
    AppSpec G O P D (app xs) (xs ++ Γe) (.Env tys (append_env bs vars))
      (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws).map (trV D))))

/-- A clause of `closFailClause` holds: the function of failures says whether the application of
the closure of the lambda has no value, which is whether its body has none. -/
theorem closFailClause_sound [G.Reads] [G.Unfolds] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} {Γe : List (Id × Ty)} {enve : Env} (hL : LamClos D S Γ env M Γe enve e)
    {app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm}
    (hap : LamApps G O P D app Γe enve e M) {t φ : SmtTerm}
    (h : closFailClause D S call app Γ Γe e t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨⟨c, C, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩, hI⟩ := hL
  unfold closFailClause at h
  simp only [hps] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨sF, hsF, ⟨hfail, hhF⟩, htys⟩, hparams⟩, hlen⟩, hargs⟩ := hc
  have hFp := tysBeq_eq _ _ htys
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  generalize (smtArgs t).tail = us at *
  obtain ⟨ws, hws, hxs⟩ := args_valsV (D := D) hty hw hA.2.1 hE (hI.vals hvals) hlen hargs
  have hmap : us.map (__smtx_model_eval M) = ws.map (trV D) := map_eq_of_forall₂ hws
  obtain ⟨b, hb⟩ : ∃ b, decide (Fails G O P (.ClosureV (lamParams xs) (bodyOf e) enve) ws) = b :=
    ⟨_, rfl⟩
  have hbt : b = true ↔ ∀ n a, fapply G O P n (.ClosureV (lamParams xs) (bodyOf e) enve) ws ≠ .Ok a :=
    hb ▸ decide_eq_true_iff
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) enve :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  have hcF := (hA.1 1).2.2.1 sF hsF hfail (.ClosureV (lamParams xs) (bodyOf e) enve) ws
    (by rw [hFp, ← hps]; exact hvs')
  rw [hb] at hcF
  have hlhs : __smtx_model_eval M (spine (smtHead t) (.UConst (nm c) (trT D C) :: us)) =
      SmtValue.Boolean b := by
    rw [hhF, eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [hcM, hmap]
    exact hcF
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
  rw [hps] at hwf' hcallsT
  have hrhs : __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) enve :: ws).map (trV D)))) ft := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  rw [eval_eq_term, hlhs, hrhs]
  have hEe := hI.ty
  have hVe := hI.vars
  cases enve with
  | Env tys vars =>
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  have htot : ∀ x T, (xs ++ Γe).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hA.1 m)) hV1 (hap c C xs ws bs tys vars hps rfl hxs hbs) hft
  rw [hb']
  have hiff : (∀ n a, fapply G O P n (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) ws ≠
      .Ok a) ↔ ¬Val G O P (.Env tys (append_env bs vars)) (bodyOf e) := by
    constructor
    · rintro h ⟨k, v, hk⟩
      refine h (max k 0 + 1) v ?_
      rw [fapply_closure hbs (by omega)]
      have := (Inox.FMono.feval_mono_all hO (G := G) (O := O) (P := P) (n := k)
        (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk
      exact this
    · intro h n a hna
      by_cases hn : n ≤ 0
      · rw [fapplyA_closure, dite_eq_left hn] at hna
        cases hna
      · rw [fapply_closure hbs hn] at hna
        exact h ⟨_, _, hna⟩
  have hbb : b = b' := by
    by_cases hv : Val G O P (.Env tys (append_env bs vars)) (bodyOf e)
    · rw [hbf.mpr hv]
      cases b
      · rfl
      · exact absurd hv (hiff.mp (hbt.mp rfl))
    · rw [hbt.mpr (hiff.mpr hv)]
      cases b'
      · exact absurd (hbf.mp rfl) hv
      · rfl
  subst hbb
  cases b <;> rfl

theorem trivF_eval {M : SmtModel} : ∀ {t : SmtTerm}, trivF t = true →
    __smtx_model_eval M t = .Boolean false
  | .Boolean false, _ => by simp [__smtx_model_eval]
  | .or a b, h => by
    simp only [trivF, Bool.and_eq_true] at h
    simp [__smtx_model_eval, trivF_eval h.1, trivF_eval h.2, __smtx_model_eval_or, native_or]
  | .Boolean true, h => by simp [trivF] at h

/-- A clause of `closValClause` holds: where the body of the lambda has a value at the arguments,
it is the value of the application of its closure, which the dispatcher has in the model. -/
theorem closValClause_sound [G.Reads] [G.Unfolds] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} {Γe : List (Id × Ty)} {enve : Env} (hL : LamClos D S Γ env M Γe enve e)
    {app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm}
    (hap : LamApps G O P D app Γe enve e M) {t φ : SmtTerm}
    (h : closValClause D S call app Γ Γe e t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨⟨c, C, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩, hI⟩ := hL
  unfold closValClause at h
  simp only [hps] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  simp only [Bool.and_eq_true] at hnb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hhd, hparams⟩, hlen⟩, hargs⟩ := hc
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  generalize (smtArgs t).tail = us at *
  obtain ⟨ws, hws, hxs⟩ := args_valsV (D := D) hty hw hA.2.1 hE (hI.vals hvals) hlen hargs
  have hmap : us.map (__smtx_model_eval M) = ws.map (trV D) := map_eq_of_forall₂ hws
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) enve :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
  rw [hps] at hwf' hcallsT
  have hsub : ∀ u, noBinder u = true →
      __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) u) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) enve :: ws).map (trV D)))) u := by
    intro u hu
    rw [eval_subst hσ M _ hu, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  have hEe := hI.ty
  have hVe := hI.vars
  cases enve with
  | Env tys vars =>
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  have htot : ∀ x T, (xs ++ Γe).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hA.1 m)) hV1 (hap c C xs ws bs tys vars hps rfl hxs hbs) hft
  have heq : b' = false → __smtx_model_eval M (.eq
      (spine (smtHead t) (.UConst (nm c) (trT D C) :: us))
      (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
        (tr D S (xs ++ Γe) (bodyOf e)))) = SmtValue.Boolean true := by
    intro hbv
    obtain ⟨k, v, hk⟩ := hbf.mp hbv
    have hap : fapply G O P (max k 0 + 1) (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) ws =
        .Ok v := by
      rw [fapply_closure hbs (by omega)]
      exact (Inox.FMono.feval_mono_all hO (G := G) (O := O) (P := P) (n := k)
        (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk
    have hcA := (hA.1 (max k 0 + 1)).2.1 s0 hs0 happ _ ws v (by rw [hs0p]; exact hvs') hap
    simp only [List.map_cons] at hcA
    obtain ⟨hvT, hev⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP k) hbty _ v hEb hk
    have hrhs := hev _ hwf' (hcallsT k (hA.1 k)) hV1
    have hhd' : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
        .UConst (nm s0.name) (s0.toDef D).ty := by
      rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
    rw [eval_eq_term, hsub _ hnb.2, hrhs, hhd, hhd', eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [hcM, hmap, hcA, eval_eq_trV hS.data hvT]
    simp [trV]
  split at h
  · cases h
    exact heq (by
      have := trivF_eval (M := setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws).map (trV D)))) ‹_›
      rw [hb'] at this
      cases this; rfl)
  · cases h
    simp only [__smtx_model_eval]
    rw [hsub _ hnb.1, hb']
    cases b'
    · have := heq rfl
      rw [eval_eq_term] at this
      rw [this]
      rfl
    · obtain ⟨x, hx⟩ := eval_eq_isBool
        (__smtx_model_eval M (spine (smtHead t) (.UConst (nm c) (trT D C) :: us)))
        (__smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
          (tr D S (xs ++ Γe) (bodyOf e))))
      rw [hx]
      rfl

/-- A value of a function type is a closure. -/
theorem closure_of_hasV {v : Value} {As : List Ty} {B : Ty} (h : HasV D v (.FunctionType As B)) :
    ∃ ps b e, v = .ClosureV ps b e := by
  cases v <;> simp [HasV] at h
  exact ⟨_, _, _, rfl⟩

/-- The clause that a captured function value comes before the lambda (`ordClause`) holds where
the calls and the variables agree, and the lambda is the closure of its body (`LamClos`): the
orders are a rank of the codes that decreases along captures (`OrdOk`). -/
theorem ordClause_sound (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {e : Equation}
    {Γe : List (Id × Ty)} {enve : Env}
    (hL : LamClos D S Γ env M Γe enve e) {o o' : Sig} (ho : o ∈ S) (ho' : o' ∈ S) {y : Id} {c : SmtTerm}
    (h : ordClause D Γ e o o' y = some c) : __smtx_model_eval M c = SmtValue.Boolean true := by
  obtain ⟨⟨l, L, xs, s, hps, -, -, -, -, -, -, -, -, -, -, hvars, hcl, hl, -⟩, hI⟩ := hL
  unfold ordClause at h
  rw [hps] at h
  rcases hpo : o.params with _ | ⟨⟨pn, T⟩, _ | ⟨_, _⟩⟩ <;> rw [hpo] at h <;> try (cases h)
  rcases hpo' : o'.params with _ | ⟨⟨pn', T'⟩, _ | ⟨_, _⟩⟩ <;> rw [hpo'] at h <;> try (cases h)
  rcases hΓy : Γ.lookup y with _ | Y <;> rw [hΓy] at h
  · cases h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hoo, hoo'⟩, hTY⟩, hTL⟩, hY⟩, hLf⟩, hcap⟩ := hc
  have hTY := tyBeq_eq _ _ hTY
  have hTL := tyBeq_eq _ _ hTL
  subst hTY hTL
  -- the values of the captured variable and of the lambda
  obtain ⟨w, hw⟩ := hvars y _ (hI.sub y _ hΓy)
  have hw0 : lookup_var (env_vars env) y = .Ok w := by rw [← hI.agree y _ hΓy]; exact hw
  have hwT := hE y _ hΓy w hw0
  have hcvT := hcl
  obtain ⟨As, B, rfl⟩ : ∃ As B, T = .FunctionType As B := by
    cases T <;> simp [isFnTyB] at hY; exact ⟨_, _, rfl⟩
  obtain ⟨As', B', rfl⟩ : ∃ As B, T' = .FunctionType As B := by
    cases T' <;> simp [isFnTyB] at hLf; exact ⟨_, _, rfl⟩
  obtain ⟨wp, wb, we, rfl⟩ := closure_of_hasV hwT
  -- the orders are the rank of the codes
  obtain ⟨rank, hrank⟩ := hP.ords
  obtain ⟨hdec, g, hg, hgv⟩ := hrank o ho hoo
  obtain ⟨-, g', hg', hgv'⟩ := hrank o' ho' hoo'
  have happ : ∀ (q : Sig) (gq : List Value → Result Value), q ∈ S → G q.name = some gq →
      (∀ v, gq [v] = .Ok (.IntV (rank (funCode v)))) → ∀ (v : Value) (pn : Id) (U : Ty),
      q.params = [(pn, U)] → HasV D v U →
      applyAll M (__smtx_model_eval M (.UConst (nm q.name) (q.toDef D).ty)) [trV D v] =
        .Numeral (rank (funCode v)) := by
    intro q gq hq hgq hgqv v pn U hqp hv
    have hcall := hA.1 1 |>.1 q hq (hP.prop_of_graph hq hgq) [] [v] (.IntV (rank (funCode v)))
      (by rw [hqp]; exact .cons hv .nil)
      (by rw [fcall_graph hgq (by omega)]; exact hgqv v)
    simpa [trV] using hcall
  have hy := hA.2.1 y _ hΓy _ hw0
  have h1 := happ o g ho hg hgv _ _ _ hpo hwT
  have h2 := happ o' g' ho' hg' hgv' _ _ _ hpo' hcvT
  simp only [applyAll, __smtx_model_eval] at hy hl h1 h2 ⊢
  rw [hy, hl, h1, h2]
  -- the closure captures the value of `y`, which is a closure
  obtain ⟨tys, vars⟩ := enve
  have hcapt : Captures (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) (.ClosureV wp wb we) := by
    simp only [capturesB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq] at hcap
    refine ⟨_, _, _, _, y, rfl, ?_, hcap.2, hw⟩
    rw [param_ids_lamParams]
    intro hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hcap.1 p hp rfl
  have hlt := hdec _ _ wp wb we hcapt (.refl _)
  simp [__smtx_model_eval_lt, native_zlt, hlt]

/-- A condition of `condB` gets a Boolean value wherever its variables have values. -/
theorem condB_eval (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {Γ : List (Id × Ty)}
    {env : Env}
    (hb : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (n : Int) : ∀ (q : Expr), HasTy D S Γ q .BooleanType → condB q = true →
      ∃ b, feval G O P n env q = .Ok (.BoolV b)
  | q, h, hc => by
    cases q with
    | BooleanLiteral b => exact ⟨b, by rw [fevalA]⟩
    | Not a =>
      cases h with
      | not ha =>
        simp only [condB] at hc
        obtain ⟨b, hb'⟩ := condB_eval hO hD hPD hb n a ha hc
        exact ⟨!b, by rw [fevalA]; simp only [feval_boolA, hb']⟩
    | Equals a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      rename_i i
      cases h with
      | equals ha hi _ =>
        cases hi
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        have hiT : HasV D (.IntV i) .IntegerType := trivial
        have hq := value_eq_hasV (fuel := n) hD hO P hPD (T := .IntegerType) ⟨trivial, .inl trivial⟩
          hvaT hiT
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, hq]; rfl⟩
    | LessThan a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case lt ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | GreaterThan a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case gt ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | LessEquals a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case le ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt, arith_le]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | GreaterEquals a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case ge ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt, arith_le]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | _ => simp [condB] at hc

/-- A call whose guard makes the condition of the equation of its function true at its argument
(`Paths.condAt`) gives a value, with one unit of fuel. -/
theorem condAt_val [G.Reads] {r : TermSteps} {p : Paths} (hO : O.Sound) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M) {d u : SmtTerm}
    (hd : __smtx_model_eval M d = SmtValue.Boolean true) {e : Equation}
    (heb : EqBody G O P (dataOf r) (sigsR r) e)
    (hg : p.condAt (dataOf r) (sigsR r) d u e = true) :
    ∃ x A v w, (sigOf e).params = [(x, A)] ∧ HasV (dataOf r) v A ∧
      __smtx_model_eval M u = trV (dataOf r) v ∧
      fcall G O P 1 (sigOf e).name [] [] [v] = .Ok w := by
  unfold Paths.condAt at hg
  split at hg
  swap
  · cases hg
  rename_i A cnd hcb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hnr, hut⟩, hne⟩, hpar⟩, hred⟩ := hg
  unfold condBody at hcb
  split at hcb
  swap
  · cases hcb
  rename_i x0 A0 q0 b0 hps hbody
  split at hcb
  swap
  · cases hcb
  rename_i hcnd
  simp only [Option.some.injEq, Prod.mk.injEq] at hcb
  obtain ⟨-, hA, hc⟩ := hcb
  subst hA hc
  simp only [Bool.and_eq_true] at hcnd
  obtain ⟨⟨⟨hqc, hbt⟩, hret⟩, hre⟩ := hcnd
  obtain ⟨hes, hbd, hbty, hpe, -, hprop⟩ := heb
  replace hbd := hasBody_of_unfolds hbd hre
  -- the argument is the term of a value of the type of the parameter
  have hfA : FragTy (dataOf r) A0 := hS.params _ hes (x0, A0) (by rw [hps]; exact .head _)
  have hT := hty.1 M u hM.wf hne
  rw [hut] at hT
  obtain ⟨v, hv, hvu⟩ := typed_invB hS.data hfA hnr hT.1 hT.2
  have hvs : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
    rw [hps]; exact .cons hv .nil
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hes hM.wf hvs
  have hbs : bind_all ((sigOf e).params.map Prod.fst) [v] = .Ok [.Binding x0 v] := by
    rw [hps]; rfl
  have hlk : ∀ y T, (sigOf e).params.lookup y = some T →
      ∃ w, lookup_var (env_vars (Env.Env (bind_types [] [] []) [.Binding x0 v])) y = .Ok w ∧
        HasV (dataOf r) w T := by
    intro y T hy
    rw [hps] at hy
    simp only [List.lookup] at hy
    split at hy
    · next hyx =>
      simp only [Option.some.injEq] at hy
      subst hy
      have : y = x0 := by simpa using hyx
      subst this
      exact ⟨v, by simp [env_vars, lookup_var], hv⟩
    · cases hy
  have hEnv : EnvTy (dataOf r) (sigOf e).params (Env.Env (bind_types [] [] []) [.Binding x0 v]) := by
    intro y T hy w hw
    obtain ⟨w', hw', hwT⟩ := hlk y T hy
    rw [hw] at hw'
    cases hw'
    exact hwT
  rw [hbody] at hbty
  cases hbty with
  | assume hqty hbty' =>
  -- the condition holds of the value
  obtain ⟨bc, hbc⟩ := condB_eval (G := G) (O := O) (P := P) hO hS.data hP.data hlk 0 q0 hqty hqc
  have hK : KSound M (p.under d) := kSound_under hty hM.wf
    (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
      (lits_sound d true hd)) hM.known)
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hpar
  have hus : [u].map (__smtx_model_eval M) = [v].map (trV (dataOf r)) := by simp [hvu]
  have hM' : setConsts M (bindingValues M (bindParams e.params [u])) =
      setConsts M (bindValues (ptys (dataOf r) (sigOf e).params) ([v].map (trV (dataOf r)))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hval := (ev hO hty hS hP.data (call_ty' hO hty hS hP 0) hqty _ _ hEnv hbc).2 _ hw'
    (hc0' 0 (hM.calls 0)) (hV' _ hbs)
  rw [← hM', ← eval_subst hσ M _ (noBinder_tr hqty), ← eval_red hty hM.wf hK, hred] at hval
  simp only [__smtx_model_eval, trV, SmtValue.Boolean.injEq] at hval
  subst hval
  -- the body gives a value
  obtain ⟨w, hw, -⟩ := total_eval (G := G) (O := O) (P := P) hlk 0 hbty' hbt
    (by cases hrt : (sigOf e).ret <;> simp_all [intBool])
  have hcall : fcall G O P 1 (sigOf e).name [] [] [v] = .Ok w := by
    rw [fcall_body hbd (by omega), hbs, hbody]
    show feval G O P 0 _ (.Assume q0 b0) = _
    rw [fevalA]
    simp only [feval_boolA, hbc, hw, dite_true]
  exact ⟨x0, A0, v, w, hps, hv, hvu, hcall⟩

/-- The calls of `condCalls` give values where their guards hold. -/
theorem inv_condCalls [G.Reads] {r : TermSteps} {p : Paths} (hO : O.Sound) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P (dataOf r) (sigsR r) M (condCalls r p cands) := by
  intro q hq hd
  unfold condCalls at hq
  have hg := (List.mem_filter.mp hq).2
  obtain ⟨d, c⟩ := q
  simp only [Paths.condGuards, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨-, hg⟩ := hg
  split at hg
  swap
  · cases hg
  rename_i h u
  obtain ⟨e, he, hg1⟩ := List.any_eq_true.mp hg
  clear hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1
  obtain ⟨hh, hor⟩ := hg1
  subst hh
  obtain ⟨hes, hbd, -, -, -, hprop⟩ := hE e he
  rcases Bool.or_eq_true_iff.mp hor with hg | hg
  · obtain ⟨x, A, v, w, hps, hv, hvu, hcall⟩ := condAt_val hO hty hP hS hM hd (hE e he) hg
    have hvs : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
      rw [hps]; exact .cons hv .nil
    exact ⟨sigOf e, hes, [u], [v], rfl, by simp [hvu], hvs, 1, w, .inl ⟨hprop, hcall⟩⟩
  · obtain ⟨e', he', hg⟩ := List.any_eq_true.mp hg
    simp only [Bool.and_eq_true] at hg
    obtain ⟨hth, hg'⟩ := hg
    obtain ⟨x', A', v, w, hps', hv, hvu, hcall⟩ :=
      condAt_val hO hty hP hS hM hd (hE e' he') hg'
    unfold callsThrough at hth
    split at hth
    swap
    · cases hth
    rename_i x A x2 A2 g y hps hps2 hbody
    simp only [Bool.and_eq_true, beq_iff_eq] at hth
    obtain ⟨⟨⟨rfl, rfl⟩, hA⟩, hre⟩ := hth
    replace hbd := hasBody_of_unfolds hbd hre
    have hA' : A = A2 := by
      revert hA; cases A <;> cases A2 <;> simp
    rw [hps'] at hps2
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hps2
    obtain ⟨-, rfl⟩ := hps2
    subst hA'
    have hvs : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
      rw [hps]; exact .cons hv .nil
    have hcall2 : fcall G O P 2 (sigOf e).name [] [] [v] = .Ok w := by
      rw [fcall_body hbd (by omega), hps]
      show feval G O P 1 _ (bodyOf e) = _
      rw [hbody, fevalA]
      simp only [feval_listA, fevalA, env_vars, lookup_var]
      exact hcall
    exact ⟨sigOf e, hes, [u], [v], rfl, by simp [hvu], hvs, 2, w, .inl ⟨hprop, hcall2⟩⟩

/-- The call of a function whose body calls the function `s` at its parameter gives a value
where the call of `s` at the same argument does. -/
theorem called_fwd {r : TermSteps} (hO : O.Sound)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    {M : SmtModel} {e : Equation} (heb : EqBody G O P (dataOf r) (sigsR r) e) {g : Id}
    (hfw : fwdOf e = some g) {s0 : Sig} (hf0 : findSig (sigsR r) g = some s0)
    (hna : s0.app = false) {u : SmtTerm} {T0 : SmtType}
    (hC : Called G O P (dataOf r) (sigsR r) M (.Apply (.UConst (nm s0.name) T0) u)) :
    Called G O P (dataOf r) (sigsR r) M
      (.Apply (.UConst (nm (sigOf e).name) ((sigOf e).toDef (dataOf r)).ty) u) := by
  obtain ⟨hes, hbd, hbty, -, -, hprop⟩ := heb
  unfold fwdOf at hfw
  split at hfw
  swap
  · cases hfw
  rename_i x A g' y hps hbody
  split at hfw
  swap
  · cases hfw
  rename_i hyx
  simp only [Option.some.injEq] at hfw
  subst hfw
  simp only [Bool.and_eq_true, beq_iff_eq] at hyx
  replace hbd := hasBody_of_unfolds hbd hyx.2
  have hyx : y = x := hyx.1
  subst hyx
  rw [hbody] at hbty
  generalize (sigOf e).ret = R at hbty
  generalize hΓ0 : (sigOf e).params = Γ0 at hbty
  cases hbty with
  | invoke hf hlen hargs' hpr' =>
  rename_i s'
  subst hΓ0
  obtain ⟨hs'S, hs'n⟩ := findSig_spec hf
  have hs0 : s' = s0 := Option.some.inj (hf.symm.trans hf0)
  subst hs0
  obtain ⟨B, hB⟩ : ∃ B, s'.params.map Prod.snd = [B] := by
    cases hp : s'.params.map Prod.snd with
    | nil => rw [← List.length_map (f := Prod.snd), hp] at hlen; simp at hlen
    | cons B Bs => cases Bs with
      | nil => exact ⟨B, rfl⟩
      | cons _ _ => rw [← List.length_map (f := Prod.snd), hp] at hlen; simp at hlen
  have hxB := hargs' (.Variable y, B) (by simp [hB])
  rw [hps] at hxB
  cases hxB with
  | var hlk _ =>
  simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk
  subst hlk
  obtain ⟨s, hs, us, vs, hl, hus, hvs, n, w, hres⟩ := hC
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  subst hargs
  have hss : s' = s := sig_eq_of_name hS.nodup hs'S hs (nm_inj (uconst_inj hhead))
  subst hss
  rcases sres_cases hP hs hres with ⟨-, -, hcall⟩ | ⟨hA, -⟩
  swap
  · rw [hA.1] at hna; cases hna
  rw [hB] at hvs
  cases hvs with
  | cons hv hnil =>
  cases hnil
  rename_i v
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  have hvs' : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
    rw [hps]; exact .cons hv .nil
  have hcall' := (Inox.FMono.fcall_mono_all hO (le_max_left n 1) _ _ _ _).ok hcall
  have hcall2 : fcall G O P (max n 1 + 1) (sigOf e).name [] [] [v] = .Ok w := by
    rw [fcall_body hbd (by omega), hps]
    show feval G O P (max n 1 + 1 - 1) _ (bodyOf e) = _
    rw [hbody, fevalA]
    simp only [feval_listA, fevalA, env_vars, lookup_var, add_sub_cancel_right]
    exact hcall'
  exact ⟨sigOf e, hes, [u], [v], rfl, by simp [hus], hvs', _, w, .inl ⟨hprop, hcall2⟩⟩

set_option linter.internalConstructors false in
/-- The calls that `Paths.fwdCalled` accepts give values where their guards hold, given that
those of `J` do. -/
theorem called_fwdCalled [G.Reads] {r : TermSteps} {p : Paths} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hEnv : EnvTy (dataOf r) Γ env)
    (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) {d : SmtTerm}
    (hd : __smtx_model_eval M d = SmtValue.Boolean true) :
    ∀ (n : Nat) (c : SmtTerm), p.fwdCalled (dataOf r) (sigsR r) (funEqs r) J d n c = true →
      Called G O P (dataOf r) (sigsR r) M c
  | 0, _, hg => by simp [Paths.fwdCalled] at hg
  | n + 1, c, hg => by
    cases c with
    | Apply h u =>
      simp only [Paths.fwdCalled] at hg
      obtain ⟨e, he, hg1⟩ := List.any_eq_true.mp hg
      clear hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1
      obtain ⟨hh, hg2⟩ := hg1
      subst hh
      split at hg2
      swap
      · cases hg2
      rename_i g hfw
      split at hg2
      swap
      · cases hg2
      rename_i s0 hf0
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hg2
      obtain ⟨hna, hg3⟩ := hg2
      have hK : KSound M (p.under d) := kSound_under hty hM.wf
        (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
          (lits_sound d true hd)) hM.known)
      have hC : Called G O P (dataOf r) (sigsR r) M
          (.Apply (.UConst (nm s0.name) (s0.toDef (dataOf r)).ty) u) := by
        rcases hg3 with (hg3 | hg3) | hg3
        · obtain ⟨⟨d', c'⟩, hq', hg4⟩ := List.any_eq_true.mp hg3
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg4
          obtain ⟨rfl, hgd⟩ := hg4
          have hd' : __smtx_model_eval M d' = SmtValue.Boolean true := by
            rcases hgd with h1 | h1
            · rw [h1]; exact hd
            · exact hK _ h1
          exact hJ _ hq' hd'
        · exact called_of_reachedBy hO hTW hty hS hP hEnv hM hJ hK hg3
        · exact called_fwdCalled hO hTW hty hP hS hE hEnv hM hJ hd n _ hg3
      exact called_fwd hO hP hS (hE e he) hfw hf0 hna hC
    | _ => simp [Paths.fwdCalled] at hg

/-- The calls that `Paths.fwdGuards` accepts give values where their guards hold, given that
those of `J` do. -/
theorem inv_fwd [G.Reads] {r : TermSteps} {p : Paths} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hEnv : EnvTy (dataOf r) Γ env)
    (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P (dataOf r) (sigsR r) M
      (cands.filter (p.fwdGuards (dataOf r) (sigsR r) (funEqs r) J)) := by
  intro q hq hd
  exact called_fwdCalled hO hTW hty hP hS hE hEnv hM hJ hd 4 q.2 (List.mem_filter.mp hq).2

theorem inv_fwdIter [G.Reads] {r : TermSteps} {p : Paths} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hEnv : EnvTy (dataOf r) Γ env)
    (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    (cands : List (SmtTerm × SmtTerm)) :
    ∀ (n : Nat) {J : List (SmtTerm × SmtTerm)}, Inv G O P (dataOf r) (sigsR r) M J →
      Inv G O P (dataOf r) (sigsR r) M (fwdIter r p cands n J)
  | 0, _, hJ => hJ
  | n + 1, _, hJ => inv_fwdIter hO hTW hty hP hS hE hEnv hM cands n
      (inv_append hJ (inv_fwd hO hTW hty hP hS hE hEnv hM hJ cands))

/-- The guards of `guardedCallsOn` imply that their calls give values, where those of `J` do. -/
theorem inv_guardedCallsOn [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {r : TermSteps} {p : Paths} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hEq : ∀ e ∈ funEqs r, EqBody G O P D S e) {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    Inv G O P D S M (guardedCallsOn r p J) := by
  unfold guardedCallsOn
  subst hDr hSr
  refine inv_fwdIter hO hTW hty hP hS hEq hE hM _ 3
    (inv_append (inv_append (inv_append (inv_calls hO hTW hty hS hP hE hM _ hJ) ?_) ?_) ?_)
  · exact inv_totalCalls hO hty hP hS hEq hM.wf _
  · exact inv_condCalls hO hty hP hS hEq hM _
  · exact inv_flatCalls hO hty hS hEq hM.wf _

/-- The disjunction of the testers of the constructors `is` of a term whose value is the
constructor of index `i` is whether `i` is one of them. -/
theorem eval_exhaustOr {M : SmtModel} {s : native_String} {dd : SmtDatatypeDecl} {x : SmtTerm}
    {i : Nat} (hx : __smtx_apply_head_value (__smtx_model_eval M x) = .DtCons s dd i) :
    ∀ is : List Nat, __smtx_model_eval M (exhaustOr s dd x is) = .Boolean (decide (i ∈ is))
  | [] => by simp [exhaustOr, __smtx_model_eval]
  | j :: is => by
    have hr := eval_exhaustOr hx is
    simp only [exhaustOr, __smtx_model_eval] at hr ⊢
    rw [hr]
    simp only [__smtx_model_eval_dt_tester, hx, native_veq, __smtx_model_eval_or, native_or,
      SmtValue.DtCons.injEq, true_and, List.mem_cons, SmtValue.Boolean.injEq]
    by_cases h : i = j <;> simp [h]

/-- The exhaustion clauses hold. -/
theorem eval_exhaustClauses (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {D : List Data}
    (hD : DataOk D) (ts : List SmtTerm) :
    ∀ c ∈ exhaustClauses D ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨⟨s, dd, x⟩, _, hc⟩ := List.mem_filterMap.mp hc
  simp only at hc
  split at hc
  · next d hfd =>
    split at hc
    · next hx =>
      cases hc
      have hp := List.find?_some hfd
      simp only [decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hd := List.mem_of_find?_eq_some hfd
      have hv := (hty.1 M x hwf (by rw [hx]; simp)).1
      rw [hx] at hv
      obtain ⟨s', dd', i, as, Vs, hw, hc, _⟩ :=
        spine_of_typeof (s0 := nm d.name) (dd0 := d.decl) (__smtx_model_eval M x) [] hv
      simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc
      cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd') dd') i with
      | none =>
        rw [hcf] at hc
        exact absurd hc.symm (chainT_ne (by simp) Vs)
      | some Fs =>
        rw [hcf] at hc
        obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc
        rw [ctorFields_data hD hd] at hcf
        have hi : i < d.ctors.length := by
          cases hci : d.ctors[i]? with
          | none => rw [hci] at hcf; cases hcf
          | some _ => exact (List.getElem?_eq_some_iff.mp hci).1
        have hx' : __smtx_apply_head_value (__smtx_model_eval M x) =
            .DtCons (nm d.name) d.decl i := by
          rw [hw, head_applyVs]; rfl
        rw [eval_exhaustOr hx']
        simpa using hi
    · cases hc
  · cases hc

/-- Putting definitions that hold in place, `n` times, keeps the value of a term. -/
theorem eval_substN {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm), substNB σ n t = true →
      __smtx_model_eval M (substN σ n t) = __smtx_model_eval M t
  | 0, _, _ => rfl
  | n + 1, t, h => by
    simp only [substNB, Bool.and_eq_true] at h
    have hself : setConsts M (bindingValues M σ) = M := by
      apply setConsts_self
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hσ e' he').2
    have h1 := eval_subst (fun e he => (hσ e he).1) M _ h.1
    rw [hself] at h1
    simp only [substN]
    rw [eval_substN hσ n _ h.2, h1]

/-- What `guardedSubst` accepts holds where the clauses of the steps and `C` do. -/
theorem guardedSubst_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : Term}
    (h : guardedSubst r.fresh C K t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold guardedSubst at h
  split at h
  · next g φ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, hg⟩, hφ⟩, hnb⟩, hent⟩ := h
    have he : __smtx_model_eval M (.imp (__eo_to_smt g) (substN (guardedBindings r.fresh g)
        ((guardedBindings r.fresh g).length + 1) (__eo_to_smt φ))) = SmtValue.Boolean true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hent
      rcases hent with hent | ⟨-, hent⟩
      · exact entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
      · have := entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
        simpa only [__smtx_model_eval, eval_selAll hty hsat.1] using this
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hg
    obtain ⟨bφ, hbφ⟩ := eval_bool hty hsat.1 hφ
    show __smtx_model_eval M (__eo_to_smt (mkImp g φ)) = _
    rw [eo_to_smt_mkImp]
    cases bg
    · simp only [__smtx_model_eval, hbg, hbφ]
      cases bφ <;> rfl
    · have hσ : ∀ e ∈ guardedBindings r.fresh g, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
          M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
        intro e he'
        obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp he'
        cases st <;> simp only [reduceCtorEq] at hb
        rename_i c g' u
        split at hb
        · next hgg =>
          have hgg : g' = g := beq_iff_eq.mp hgg
          subst hgg
          have hcl := hsat.2 _ (hsub (clause_mem_extend
            (t := Extend.mkImp g' (Extend.mkEq c u)) hst (List.mem_singleton.mpr rfl)))
          rw [eo_to_smt_mkImp] at hcl
          simp only [__smtx_model_eval, hbg] at hcl
          rcases imp_true hcl with h' | h'
          · cases h'
          · exact defBinding_sound hty hsat.1 hb (by rw [eo_to_smt_mkEq]; exact h')
        · cases hb
      have hs := eval_substN hσ _ _ hnb
      simp only [__smtx_model_eval, hbg, hs, hbφ] at he ⊢
      exact he
  · cases h

/-- What `plainSubst` accepts holds where the clauses of the steps and `C` do. -/
theorem plainSubst_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : Term}
    (h : plainSubst r.fresh C K t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [plainSubst, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, hnb⟩, hent⟩ := h
  have he : __smtx_model_eval M (substN (valueBindings r.fresh) 4 (__eo_to_smt t)) =
      SmtValue.Boolean true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hent
    rcases hent with hent | ⟨-, hent⟩
    · exact entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
    · rw [← eval_selAll hty hsat.1]
      exact entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
  have hσ : ∀ e ∈ valueBindings r.fresh, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he'
    obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp (List.mem_filter.mp he').1
    cases st <;> simp only [reduceCtorEq] at hb
    rename_i c u
    exact defBinding_sound hty hsat.1 hb
      (hsat.2 _ (hsub (clause_mem_extend (t := Extend.mkEq c u) hst (List.mem_singleton.mpr rfl))))
  rw [← eval_substN hσ _ _ hnb]
  exact he

/-- The typing of the result of an application that `typedApp` accepts holds where the terms that
`ok` accepts do, and the constants of the steps hold only as their steps say. -/
theorem typedApp_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hO : ∀ st ∈ fresh, isEnablesStep st = false → st.Only M) {ok : Term → Bool}
    (hR : ∀ t, ok t = true → __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    {res : SmtTerm} (h : typedApp fresh ok res = true) :
    __smtx_model_eval M res = SmtValue.Boolean true := by
  obtain ⟨st, hst, h⟩ := List.any_eq_true.mp h
  cases st <;> simp only [reduceCtorEq] at h
  rename_i c tb u
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hres⟩, htb⟩, hok⟩ := h
  obtain ⟨bg, hbg⟩ := eval_bool hty hwf htb
  rw [← hc]
  cases bg
  · exact hO _ hst rfl (by rw [hc]; exact hres) hbg
  · have h' := hR _ hok
    rw [eo_to_smt_mkImp] at h'
    simp only [__smtx_model_eval, hbg] at h'
    exact (imp_true h').resolve_left (by simp)

/-- What `typedChain` accepts holds where the clauses of the steps, the definitions `defs`, the
literals `K` and the terms that `ok` accepts do. -/
theorem typedChain_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hO : ∀ st ∈ fresh, isEnablesStep st = false → st.Only M) {defs : List (SmtTerm × SmtTerm)}
    (hD : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ok : Term → Bool}
    (hR : ∀ t, ok t = true → __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true) :
    ∀ (n : Nat) (t : SmtTerm), typedChain fresh defs K ok n t = true →
      __smtx_model_eval M t = SmtValue.Boolean true
  | 0, _, h => by simp [typedChain] at h
  | n + 1, t, h => by
    have ih := typedChain_sound hty hwf hO hD hK hR n
    unfold typedChain at h
    split at h
    · next x y =>
      simp only [Bool.and_eq_true] at h
      simp only [__smtx_model_eval, ih x h.1, ih y h.2]
      rfl
    · next a c =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨ba, hba⟩ := eval_bool hty hwf h.1
      have hc : __smtx_model_eval M c = SmtValue.Boolean true := by
        rcases h.2 with h' | h'
        · exact typedApp_sound hty hwf hO hR h'
        · exact ih c h'
      simp only [__smtx_model_eval, hba, hc]
      cases ba <;> rfl
    · simp [__smtx_model_eval]
    · next c _ _ _ =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | ⟨d, hd, hdc, h⟩
      · exact hK _ (known_mem h)
      · exact typedApp_sound hty hwf hO hR h
      · subst hdc
        exact Inox.eval_eq_bool (hD d hd) (ih _ h)

/-- The typing of a variable of function values that `typedFn` accepts holds. -/
theorem typedFn_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hcl : ∀ st ∈ fresh, ∀ t ∈ st.clauses,
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hO : ∀ st ∈ fresh, isEnablesStep st = false → st.Only M) {defs : List (SmtTerm × SmtTerm)}
    (hD : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ok : Term → Bool}
    (hR : ∀ t, ok t = true → __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true) {t : Term}
    (h : typedFn fresh defs K ok t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold typedFn at h
  split at h
  · next s tp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hs, htp⟩, st, hst, h⟩ := h
    cases st <;> simp only [reduceCtorEq] at h
    rename_i c g rhs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hc, hg⟩, hch⟩ := h
    subst hc hg
    obtain ⟨bs, hbs⟩ := eval_bool hty hwf hs
    obtain ⟨bt, hbt⟩ := eval_bool hty hwf htp
    show __smtx_model_eval M (__eo_to_smt (mkImp g c)) = _
    rw [eo_to_smt_mkImp]
    cases bs
    · simp only [__smtx_model_eval, hbs, hbt]
      cases bt <;> rfl
    · have hcl' := hcl _ hst (Extend.mkImp g (Extend.mkEq c rhs)) (List.mem_singleton.mpr rfl)
      rw [eo_to_smt_mkImp, eo_to_smt_mkEq] at hcl'
      simp only [__smtx_model_eval, hbs] at hcl'
      rcases imp_true hcl' with h' | h'
      · cases h'
      · have hr := typedChain_sound hty hwf hO hD hK hR _ _ hch
        have hc := Inox.eval_eq_bool (x := __eo_to_smt c) (y := __eo_to_smt rhs)
          (by simpa only [__smtx_model_eval] using h') hr
        simp only [__smtx_model_eval, hbs, hc]
        rfl
  · cases h

end Steps

end Inox.Bridge
