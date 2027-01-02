/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DefinedFns
public import Inox.Joined.WfTypes
public import Inox.Bridge.Complete
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Propositions that hold or fail

A proposition holds, fails, or has no answer: where an expression in it gets stuck or doesn't terminate, or where the
semantics doesn't determine whether a value is of the type of a parameter. One whose expressions always have a value
(`valuedIn`) and whose quantifiers are over types whose typing is well-founded holds or fails (`decidedB_ok`), wherever it
is in the constraints, and also where these hold whatever it does, as in a disjunction after an operand that
holds.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

/-- The types of variables for the semantics, `S`, with those of the parameters `ps`, where functions are total (`tot`) and no
type of these has refinements. -/
def bindTys (tot : Bool) (ps : List Param) (S : List (Id × Ty)) : List (Id × Ty) :=
  if tot then
    (if (param_types ps).all fun T => tyBeq (erase T) T then (param_ids ps).zip (param_types ps) else []) ++
      S.filter fun p => !mem_id p.1 (param_ids ps)
  else []

/-- The Boolean expression `e` has a value where the variables have values of the types `Γ` of which `K` says more: the functions
that it calls have values at every argument (`sideCalls`), or have bodies with values. Where the variables are first-order, function
values that it applies or passes to functions may be ones that have values at their arguments (`defdE`). -/
def boolValued (R : InputRead) (K : Known) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  let GT := R.stepGt e
  let W := (sideCalls R GT).filter fun q => !q.2.2.any arrowTy
  isTy .BooleanType (tcE R.ctors R.sorts GT [] Γ e) && lamsPure R.ctors R.sorts GT [] Γ e &&
    valuedIn W R.funs R.ctors R.sorts GT (defdRich W R.funs R.ctors R.sorts GT 8) 1000
      (Γ.all fun p => foTy R.sorts (foSorts R.ctors R.sorts) (erase p.2)) [] K Γ e

/-- Whether the proposition `e` holds or fails where the variables have values of the types `Γ` of which `K` says more, `n`
deep: it is made of connectives of propositions, of quantifiers over types whose typing is well-founded (`wfTyB`), and of
Boolean expressions that have a value (`valuedS`, `valuedIn`). `S` gives types of the variables for the semantics, and `GT` those
of the functions. -/
def decidedB (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → Known → List (Id × Ty) → List (Id × Ty) → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, K, S, Γ, e => match e with
    | .Forall ps b => (param_types ps).all (wfTyB (wfSorts R.ctors R.sorts) 100) && hasTyFieldsB R.program &&
        (param_types ps).all (fun T => HasTyOk R.sorts T && eqCovB R.program (erase T)) &&
        decidedB R GT n (K.keep fun x => !mem_id x (param_ids ps)) (bindTys R.total ps S)
          ((param_ids ps).zip (erase_all (param_types ps)) ++ Γ) b
    | .PropAnd es | .PropOr es => es.all (decidedB R GT n K S Γ)
    | .PropNot a => decidedB R GT n K S Γ a
    | .PropImplies a b | .PropEquals a b => decidedB R GT n K S Γ a && decidedB R GT n K S Γ b
    | .PropIf c a b => decidedB R GT n K S Γ c && decidedB R GT n K S Γ a && decidedB R GT n K S Γ b
    | e => !propForm e && (isTy .BooleanType (tcE R.ctors R.sorts GT [] Γ e) &&
        valuedS R.funs R.ctors R.sorts GT 1000 [] S K Γ e ||
      boolValued R K Γ e)

section
variable {O : Oracle}

/-- The values of parameters are of the erased types of these. -/
theorem params_tcvl (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) (hF : HasTyFields P) :
    ∀ {ps : List Param} {vs : List Value} {E : List Binding},
      (∀ T ∈ param_types ps, HasTyOk (pSs P) T = true ∧ EqCov P (erase T)) →
      O.params_have_types P (.Env [] E) vs ps = true → TCVL O P (erase_all (param_types ps)) vs
  | [], [], _, _, _ => by simp only [param_types, erase_all]; exact .nil
  | [], _ :: _, _, _, h | .Param _ _ :: _, [], _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param x T :: ps, v :: vs, E, he, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true, env_bind] at h
    obtain ⟨h1, h2⟩ := he T (by simp [param_types])
    simp only [param_types, erase_all]
    exact .cons (tcv_of_has_type_nil hO hTW hF h1 h2 h.1)
      (params_tcvl hO hTW hF (fun T hT => he T (by simp [param_types, hT])) h.2)

theorem param_ids_len : ∀ ps : List Param, (param_ids ps).length = (erase_all (param_types ps)).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, param_ids_len ps]

/-- Propositions that each hold or fail do so with one fuel. -/
theorem ftruth_list (hO : O.Sound) {P : Program} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ c m, ftruth noGraph O P m env e = .Ok c) →
    (∃ c m, ftruth_all noGraph O P m env es = .Ok c) ∧ ∃ c m, ftruth_any noGraph O P m env es = .Ok c
  | [], _ => ⟨⟨true, 0, by rw [ftruth_allA]⟩, false, 0, by rw [ftruth_anyA]⟩
  | e :: es, h => by
    obtain ⟨c, m, hm⟩ := h e List.mem_cons_self
    obtain ⟨⟨c1, m1, h1⟩, c2, m2, h2⟩ := ftruth_list hO fun e he => h e (List.mem_cons_of_mem _ he)
    have up : ∀ k, m ≤ k → ftruth noGraph O P k env e = .Ok c := fun k hk =>
      (ftruth_mono_allA hO (Asm.Le.refl _) hk e env).ok hm
    refine ⟨?_, ?_⟩
    · cases c
      · exact ⟨false, m, by rw [ftruth_allA, hm]; rfl⟩
      · refine ⟨c1, max m m1, ?_⟩
        rw [ftruth_allA, up _ (le_max_left _ _)]
        exact (le_tall fun a _ => ftruth_mono_allA hO (Asm.Le.refl _) (le_max_right _ _) a env).ok h1
    · cases c
      · refine ⟨c2, max m m2, ?_⟩
        rw [ftruth_anyA, up _ (le_max_left _ _)]
        exact (le_tany fun a _ => ftruth_mono_allA hO (Asm.Le.refl _) (le_max_right _ _) a env).ok h2
      · exact ⟨true, m, by rw [ftruth_anyA, hm]; rfl⟩

/-- The values of parameters are of the types of `bindTys` for the semantics. -/
theorem tysV_bindTys (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {tot : Bool} (htot : tot = true → TotalFns P)
    {ps : List Param} {S : List (Id × Ty)} {vs bs : List Binding} {xs : List Value} {E : List Binding}
    (hS : TysV O P S vs) (hxs : O.params_have_types P (.Env [] E) xs ps = true)
    (hbs : bind_all (param_ids ps) xs = .Ok bs) :
    TysV O P (bindTys tot ps S) (append_env bs vs) := by
  unfold bindTys
  split
  swap
  · exact tysV_nil
  next ht =>
  refine ⟨fun _ => ⟨hO, hTW, htot ht⟩, fun x T hx => ?_⟩
  have bound : ∀ {bs : List Binding} {v : Value}, lookup_var bs x = .Ok v → lookup_var (append_env bs vs) x = .Ok v := by
    intro bs
    induction bs with
    | nil => intro v h; simp [lookup_var] at h
    | cons b bs ih =>
      intro v h
      cases b with | Binding y w =>
      rw [append_env]
      rw [lookup_var] at h ⊢
      split at h
      · next hy => rw [dite_eq_left hy]; exact h
      · next hy => rw [dite_eq_right hy]; exact ih h
  have typed : ∀ {ps : List Param} {xs : List Value} {E : List Binding}, O.params_have_types P (.Env [] E) xs ps = true →
      List.Forall₂ (fun v T => erase T = T → O.has_type P (.Env [] []) v T = true) xs (param_types ps) := by
    intro ps
    induction ps with
    | nil =>
      intro xs E h
      cases xs with
      | nil => exact .nil
      | cons _ _ => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
    | cons p ps ih =>
      intro xs E h
      cases p with | Param y T =>
      cases xs with
      | nil => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
      | cons v xs =>
        (rw [(hTW.so hO).params_have_types] at h <;> try twf)
        simp only [Bool.and_eq_true, env_bind] at h
        refine .cons (fun he => ?_) (ih h.2)
        have := hTW.respecting _ _ (sq_erased (P := P) he [] E v)
        simp only [Oracle.answer] at this
        rw [this]; exact h.1
  have hids : ∀ qs : List Param, (param_ids qs).length = (param_types qs).length := fun qs => by
    induction qs with
    | nil => rfl
    | cons p qs ih => cases p; simp [param_ids, param_types, ih]
  rw [List.lookup_append] at hx
  cases hp : ((if (param_types ps).all fun T => tyBeq (erase T) T then (param_ids ps).zip (param_types ps) else []).lookup x) with
  | some U =>
    rw [hp] at hx; cases hx
    split at hp
    swap
    · cases hp
    next hall =>
    obtain ⟨v, hv, hQ⟩ := bind_lookup_typed ((param_ids ps).zip (param_types ps)) xs bs
      (by rw [List.map_fst_zip (hids ps).le]; exact hbs)
      (by rw [List.map_snd_zip (hids ps).ge]; exact typed hxs) x T hp
    refine ⟨v, bound hv, hQ (tyBeq_eq _ _ (List.all_eq_true.mp hall T ?_))⟩
    exact (List.of_mem_zip (Inox.Lowered.mem_of_lookup hp)).2
  | none =>
    rw [hp, Option.none_or] at hx
    obtain ⟨h1, h2⟩ := lookup_filter_some (q := fun x => !mem_id x (param_ids ps)) hx
    obtain ⟨v, hv, hT⟩ := hS.2 x T h2
    refine ⟨v, ?_, hT⟩
    rw [Inox.Bridge.lookup_bind_not _ hbs fun hm => by rw [Inox.Canon.mem_id_iff.mpr hm] at h1; cases h1]
    exact hv

theorem boolValued_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {K : Known} {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} (h : boolValued R K Γ e = true)
    (hV : CtxV O R.program Γ vs) (hB : CtxBound Γ vs e) (hK : KnownV (.none O) O R.program [] K vs) :
    ∃ c m, eval O R.program true m (.Env [] vs) e = .Ok (.BoolV c) := by
  simp only [boolValued, Bool.and_eq_true] at h
  obtain ⟨⟨hty, hp⟩, hv⟩ := h
  have hGT := stepGt_sub hO hTW e
  have hW := callsV_noArrow (R' := DefdV O R.program) (sideCalls_ok hO hTW hGT)
  exact val_bool (P := R.program) hty <| valuedIn_sound (evalOk_of_sound hO) hW hGT
    (defdRich_ok hO hGT hW 8) _ _ ⟨.inr rfl, fun _ => rfl⟩ tyAgree_nil _ _ e vs hv
    ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil)) rooted_self hV hB
    ⟨fun f As w hf hw xs hx => hK.funs f As w hf hw xs hx.weak, hK.vals, hK.trues, hK.lams, hK.calls, hK.tvals⟩
    fun h => defdEnv_fo (P := R.program) h

/-- The instances of a quantifier of `decidedB` at values of the types of its parameters hold or fail, where its body does
wherever `decidedB` says so. -/
theorem decidedB_inst (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {GT : List (Callee × List Ty × List Ty × Ty)} {n : Nat}
    (ih : ∀ {K : Known} {S Γ : List (Id × Ty)} {vs : List Binding} {e : Expr}, decidedB R GT n K S Γ e = true →
      CtxV O R.program Γ vs → CtxBound Γ vs e → KnownV (.none O) O R.program [] K vs →
      TysV O R.program S vs → ∃ c m, ftruth noGraph O R.program m (.Env [] vs) e = .Ok c)
    {K : Known} {S Γ : List (Id × Ty)} {vs : List Binding} {ps : List Param} {b : Expr}
    (h : decidedB R GT (n + 1) K S Γ (.Forall ps b) = true) (hV : CtxV O R.program Γ vs) (hB : CtxBound Γ vs (.Forall ps b))
    (hK : KnownV (.none O) O R.program [] K vs) (hS : TysV O R.program S vs) {xs : List Value}
    (hxs : O.params_have_types R.program (capture (.Env [] vs) (.Forall ps (.BooleanLiteral true))) xs ps = true) :
    ∃ c m, ftinstance noGraph O R.program m (.Env [] vs) ps xs b = .Ok c := by
  simp only [decidedB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hF⟩, hTs⟩, hb⟩ := h
  have hc := params_tcvl hO hTW (hasTyFieldsB_ok hF) (fun T hT => by
    have := List.all_eq_true.mp hTs T hT
    rw [Bool.and_eq_true] at this
    exact ⟨this.1, eqCovB_ok this.2⟩) hxs
  have hlen := (param_ids_len ps).trans (tcvl_length hc)
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' hlen
  obtain ⟨c, m, hm⟩ := ih hb
    (ctxV_bind hV (by rw [erase_all_erase_all]; exact hc) hbs)
    (CtxBound.bind (param_ids_len ps) hbs fun x h1 h2 => hB x (by simp [occurs_free, h1, h2]))
    (knownV_keep hK fun x hx => Inox.Bridge.lookup_bind_not _ hbs fun hm => by
      rw [Inox.Canon.mem_id_iff.mpr hm] at hx; cases hx)
    (tysV_bindTys hO hTW (fun h => by simp [InputRead.program, TotalFns, h]) hS hxs hbs)
  exact ⟨c, m, by simp only [ftinstanceA, hbs]; exact hm⟩

/-- **A proposition of `decidedB` holds or fails.** -/
theorem decidedB_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT0 : GTSub R.program GT) :
    ∀ (n : Nat) {K : Known} {S Γ : List (Id × Ty)} {vs : List Binding} {e : Expr}, decidedB R GT n K S Γ e = true →
      CtxV O R.program Γ vs → CtxBound Γ vs e → KnownV (.none O) O R.program [] K vs →
      TysV O R.program S vs → ∃ c m, ftruth noGraph O R.program m (.Env [] vs) e = .Ok c
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [decidedB] at h
  | n + 1, K, S, Γ, vs, e, h, hV, hB, hK, hS => by
    have IH : ∀ {a : Expr}, decidedB R GT n K S Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        ∃ c m, ftruth noGraph O R.program m (.Env [] vs) a = .Ok c :=
      fun ha hx => decidedB_ok hO hRsp hTW hGT0 n ha hV (fun x h => hB x (hx x h)) hK hS
    have up : ∀ {a : Expr} {c : Bool} {m k : Int}, ftruth noGraph O R.program m (.Env [] vs) a = .Ok c → m ≤ k →
        ftruth noGraph O R.program k (.Env [] vs) a = .Ok c := fun ha hk =>
      (ftruth_mono_allA hO (Asm.Le.refl _) hk _ _).ok ha
    have hl : ∀ es : List Expr, es.all (decidedB R GT n K S Γ) = true →
        (∀ a ∈ es, ∀ x, occurs_free x a = true → occurs_free x e = true) → _ := fun es hes hx =>
      ftruth_list (P := R.program) (env := .Env [] vs) hO (es := es) fun a ha => IH (List.all_eq_true.mp hes a ha) (hx a ha)
    by_cases hpf : propForm e = false
    · -- a Boolean expression
      have hleaf : (!propForm e && (isTy .BooleanType (tcE R.ctors R.sorts GT [] Γ e) &&
            valuedS R.funs R.ctors R.sorts GT 1000 [] S K Γ e ||
          boolValued R K Γ e)) = true := by
        cases e <;> simp only [propForm, Bool.true_eq_false] at hpf <;> exact h
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hleaf).2 with hleaf | hleaf
      · simp only [Bool.and_eq_true] at hleaf
        obtain ⟨c, m, hm⟩ := val_bool (P := R.program) hleaf.1 <| valuedS_sound (A := .none O) (evalOk_of_sound hO) hGT0 _ tyAgree_nil
          (.inl fun _ _ _ => trivial) _ _ _ e vs hleaf.2 ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self
          (fun x T a hx ha => (hV x T a hx ha).weak) hB hK hS
        exact ⟨c, m, ftruth_of_bool (Inox.Complete.feval_of_eval hO hRsp hTW.toAnswered hm)⟩
      obtain ⟨c, m, hm⟩ := boolValued_ok hO hTW hleaf hV hB hK
      exact ⟨c, m, ftruth_of_bool (Inox.Complete.feval_of_eval hO hRsp hTW.toAnswered hm)⟩
    cases e <;> simp only [propForm, not_true_eq_false] at hpf <;>
      simp only [decidedB, propForm, Bool.not_true, Bool.false_and, Bool.and_eq_true, Bool.false_eq_true] at h
    case PropAnd es =>
      obtain ⟨⟨c, m, h1⟩, -⟩ := hl es h fun a ha x hx => by
        simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha
      exact ⟨c, m, by rw [ftruthA]; exact h1⟩
    case PropOr es =>
      obtain ⟨-, c, m, h1⟩ := hl es h fun a ha x hx => by
        simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha
      exact ⟨c, m, by rw [ftruthA]; exact h1⟩
    case PropNot a =>
      obtain ⟨c, m, h1⟩ := IH h fun x hx => by simpa [occurs_free] using hx
      exact ⟨!c, m, by rw [ftruthA, h1]⟩
    case PropImplies a b =>
      obtain ⟨c, m, h1⟩ := IH h.1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨d, k, h2⟩ := IH h.2 fun x hx => by simp [occurs_free, hx]
      refine ⟨!c || d, max m k, ?_⟩
      rw [ftruthA, up h1 (le_max_left _ _), up h2 (le_max_right _ _)]
      cases c <;> rfl
    case PropEquals a b =>
      obtain ⟨c, m, h1⟩ := IH h.1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨d, k, h2⟩ := IH h.2 fun x hx => by simp [occurs_free, hx]
      exact ⟨c == d, max m k, by rw [ftruthA, up h1 (le_max_left _ _), up h2 (le_max_right _ _)]⟩
    case PropIf c a b =>
      obtain ⟨c0, m, h1⟩ := IH h.1.1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨d, k, h2⟩ := IH h.1.2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨d', k', h3⟩ := IH h.2 fun x hx => by simp [occurs_free, hx]
      refine ⟨if c0 then d else d', max m (max k k'), ?_⟩
      rw [ftruthA, up h1 (le_max_left _ _), up h2 ((le_max_left _ _).trans (le_max_right _ _)),
        up h3 ((le_max_right _ _).trans (le_max_right _ _))]
      cases c0 <;> rfl
    case Forall ps b =>
      have h0 := h
      obtain ⟨⟨⟨hw, -⟩, -⟩, -⟩ := h
      have hw' := fun xs => hTW.toAnswered.wfc (q := .params_have_types R.program (capture (.Env [] vs) (.Forall ps (.BooleanLiteral true))) xs ps)
        (wf_params_wfTy R.program hw _ xs)
      -- each instance at values of the types of the parameters holds or fails
      have inst : ∀ xs, O.params_have_types R.program (capture (.Env [] vs) (.Forall ps (.BooleanLiteral true))) xs ps = true →
          ∃ c m, ftinstance noGraph O R.program m (.Env [] vs) ps xs b = .Ok c := fun xs hxs =>
        decidedB_inst hO hTW (fun h => decidedB_ok hO hRsp hTW hGT0 n h)
          (by simp only [decidedB, Bool.and_eq_true]; exact h0) hV hB hK hS hxs
      by_cases hf : ∃ xs, O.params_have_types R.program (capture (.Env [] vs) (.Forall ps (.BooleanLiteral true))) xs ps = true ∧
          ∃ m, ftinstance noGraph O R.program m (.Env [] vs) ps xs b = .Ok false
      · obtain ⟨xs, hxs, m, hm⟩ := hf
        exact ⟨false, 0, (ftruth_forall _ _ _ _ _ _ _ _).2 ((Inox.FLocal.asmC_false_iff hO).2 ⟨xs, hw' xs, hxs, m, hm⟩)⟩
      · refine ⟨true, 0, (ftruth_forall _ _ _ _ _ _ _ _).2 ((Inox.FLocal.asmC_true_iff hO).2 fun xs hxs _ => ?_)⟩
        obtain ⟨c, m, hm⟩ := inst xs (hxs (hw' xs))
        cases c
        · exact absurd ⟨xs, hxs (hw' xs), m, hm⟩ hf
        · exact ⟨m, hm⟩

/-- What the input says of the values of the variables of `e`, and of the lambdas of `e` where functions are total. -/
def decidedKnown (R : InputRead) (e : Expr) : Known :=
  let K := sideKnown R (.BooleanLiteral true) e
  if R.total then semKnown R (instL (lamGtU R e)) 3 { K with calls := unintSems R } else K

/-- Whether the proposition `e` of the input holds or fails in every solution (`decidedB`). -/
def InputRead.decided (R : InputRead) (e : Expr) : Bool :=
  sideVars R e && decidedB R (instL (lamGtU R e)) 1000 (decidedKnown R e) (if R.total then sideTys R e else [])
    (sideCtx R e) e

theorem decidedB_interps (R : InputRead) (is : List Interpretation) (GT : List (Callee × List Ty × List Ty × Ty)) :
    ∀ (n : Nat) (K : Known) (S Γ : List (Id × Ty)) (e : Expr),
      decidedB { R with interps := is } GT n K S Γ e = decidedB R GT n K S Γ e
  | 0, _, _, _, _ => rfl
  | n + 1, K, S, Γ, e => by
    have ih : decidedB { R with interps := is } GT n = decidedB R GT n := by
      funext K S Γ e; exact decidedB_interps R is GT n K S Γ e
    unfold decidedB
    simp only [ih]
    rfl

/-- `InputRead.decided` doesn't read the interpretations of the input. -/
theorem decided_interps (R : InputRead) (is : List Interpretation) :
    { R with interps := is }.decided = R.decided := by
  funext e
  unfold InputRead.decided
  simp only [decidedB_interps]
  rfl

/-- What `decidedB` needs of the variables of the input, in a solution. -/
theorem decided_vars (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (he : sideVars R e = true) :
    GTSub R.program (instL (lamGtU R e)) ∧ CtxV O R.program (sideCtx R e) bs ∧ CtxBound (sideCtx R e) bs e ∧
      KnownV (.none O) O R.program [] (decidedKnown R e) bs ∧ TysV O R.program (if R.total then sideTys R e else []) bs := by
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs he
  obtain ⟨gt, hgt, hA, -⟩ := lamGtU_ext (instsOf_ok hO hTW) e
  have hGT : GTSub R.program (instL (lamGtU R e)) := ⟨_, gtOk_of_instances_ok hgt, hA⟩
  have hK := sideKnown_ok hO hTW h hbs (c := .BooleanLiteral true) ⟨0, by rw [fevalA]⟩ e
  refine ⟨hGT, hV, hB, ?_, ?_⟩
  · unfold decidedKnown
    dsimp only
    split
    · next htot =>
      exact semKnown_ok hO hRsp hTW htot hGT 3
        ⟨hK.funs, hK.vals, hK.trues, hK.lams, unintSems_ok hO hTW htot InterpsOk.typed, hK.tvals⟩
    · exact hK
  · split
    · next ht => exact sideTys_ok hO hTW ht h hbs e
    · exact tysV_nil

theorem decided_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (he : R.decided e = true) :
    ∃ c m, ftruth noGraph O R.program m (.Env [] bs) e = .Ok c := by
  simp only [InputRead.decided, Bool.and_eq_true] at he
  obtain ⟨hGT, hV, hB, hK, hS⟩ := decided_vars hO hRsp hTW h hbs he.1
  exact decidedB_ok hO hRsp hTW hGT _ he.2 hV hB hK hS

/-- The instances of a quantifier that `InputRead.decided` accepts don't get stuck. -/
theorem decided_inst (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {ps : List Param} {b : Expr} (he : R.decided (.Forall ps b) = true)
    {xs : List Value}
    (hxs : O.params_have_types R.program (capture (.Env [] bs) (.Forall ps (.BooleanLiteral true))) xs ps = true) (m : Int) :
    finstance noGraph O R.program m (.Env [] bs) ps xs b ≠ .Stuck := by
  simp only [InputRead.decided, Bool.and_eq_true] at he
  obtain ⟨hGT, hV, hB, hK, hS⟩ := decided_vars hO hRsp hTW h hbs he.1
  obtain ⟨c, k, hk⟩ := decidedB_inst hO hTW (fun h => decidedB_ok hO hRsp hTW hGT 999 h) he.2 hV hB hK hS hxs
  intro hm
  simp only [ftinstanceA] at hk
  simp only [finstanceA] at hm
  split at hk
  · next cs hcs =>
    simp only [hcs] at hm
    by_cases hp : propForm b = true
    · rw [feval_propForm hp] at hm; cases hm
    rw [Bool.not_eq_true] at hp
    have h1 := (ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left k m) _ _).ok hk
    have h2 := (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) (le_max_right k m) b _).stuck hm
    rw [ftruthA_leaf _ _ _ _ _ _ hp, h2] at h1
    cases h1
  all_goals cases hk

end

end Inox.Joined
