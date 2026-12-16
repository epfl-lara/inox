/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamRen
import Inox.Canon
import Inox.Founded

/-!
# Renaming the parameters of a quantifier in propositions with lambdas

`prenex` renames the parameters of the quantifiers that it lifts, and Inox's simplifier gives the
parameters of the lambdas of their bodies new names too. `Quant.renames` compares the bodies by
`substs`, which doesn't go under lambdas, so it doesn't relate such bodies. Here the bodies are
compared through the connectives of propositions (`renP`): their operands that aren't
propositions by `substs`, and the operands of their extensional equalities by `substs` or, for
lambdas, as lambdas whose parameters are renamed and whose captured variables are renamed as the
pairs say (`lamRenS`).

In an environment where the variables of each pair have the same value, the closures of such
lambdas have the same results at the same arguments (`apply_lamRenS`), so the oracle answers their
extensional equalities alike, and determines them alike (`ext_equal_same`): the definition of the
question reads the closures only through their results and the types of their parameters. The
bodies then hold or fail alike (`renP_truth`), and the instances of the quantifier and of its
renaming too, where neither body reads the other's names (`inst_renamesP`).
-/

namespace Inox.Steps.RenameLam

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Steps.Quant Inox.Steps.Drop Inox.Scoped Inox.Merged
open Inox.Joined (capsOf esubsts_eval bind_all_length not_mem_capsOf)
open Inox.Lowered (exprEq exprEq_eq)

/-- The parameters `ps'` are those of `ps` renamed, of the same types, and the body `b'` is `b`
with them renamed and with its captured variables renamed by the pairs `prs`, where neither
lambda reads the other's parameters, the pairs don't name the parameters, and both bodies are of
`inScope` of their parameters and the variables that they capture. -/
def lamRenS (prs : List (Id × Id)) (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) :
    Bool :=
  let xs := param_ids ps
  let ys := param_ids ps'
  let C := capsOf ps b
  let C' := capsOf ps' b'
  ys.length == xs.length && Inox.Lowered.tysEqB (param_types ps') (param_types ps) &&
    decide xs.Nodup && decide ys.Nodup &&
    ys.all (fun y => !xs.contains y && !C.contains y) && xs.all (fun x => !C'.contains x) &&
    prs.all (fun p => !xs.contains p.1 && !ys.contains p.1 && !xs.contains p.2 &&
      !ys.contains p.2) &&
    (substs (xs.zip ys ++ prs) b).any (fun e => exprEq 1000 e b') &&
    inScope (xs ++ C) b && inScope (ys ++ C') b' &&
    C.all (fun x => occurs_free x (.Lambda ps b)) && C'.all (fun x => occurs_free x (.Lambda ps' b'))

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}

/-- The closures of a lambda and of its renaming in the same environment have the same results at
the same arguments, where the variables of each pair have the same value. -/
theorem apply_lamRenS (hO : O.Sound) {prs : List (Id × Id)} {ps ps' : List Param} {b b' : Expr}
    (h : lamRenS prs ps b ps' b' = true) {tys : List TypeBinding} {V : List Binding}
    (hp : ∀ p ∈ prs, lookup_var V p.1 = lookup_var V p.2) (ws : List Value) (r : Value) :
    apply_with O qa P true n (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b))) ws = .Ok r ↔
      apply_with O qa P true n (.ClosureV ps' b' (capture (.Env tys V) (.Lambda ps' b'))) ws = .Ok r := by
  unfold lamRenS at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hly, -⟩, hnd⟩, hnd'⟩, hdis⟩, hdis'⟩, hpr⟩, hsb⟩, hsc⟩, hsc'⟩, hfr⟩,
    hfr'⟩ := h
  replace hdis : ∀ y ∈ param_ids ps', y ∉ param_ids ps ∧ y ∉ capsOf ps b := fun y hy => by
    simpa using hdis y hy
  replace hdis' : ∀ x ∈ param_ids ps, x ∉ capsOf ps' b' := fun x hx => by
    simpa using hdis' x hx
  replace hpr : ∀ p ∈ prs, p.1 ∉ param_ids ps ∧ p.1 ∉ param_ids ps' ∧ p.2 ∉ param_ids ps ∧
      p.2 ∉ param_ids ps' := fun p hp => by
    simpa [and_assoc] using hpr p hp
  have hv1 : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (by simpa using hfr x hx) V
  have hv2 : ∀ x ∈ capsOf ps' b',
      lookup_var (sort_bindings (trim_vars (.Lambda ps' b') [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (by simpa using hfr' x hx) V
  simp only [capture]
  generalize sort_bindings (trim_vars (.Lambda ps b) [] V) = vs1 at hv1
  generalize sort_bindings (trim_vars (.Lambda ps' b') [] V) = vs2 at hv2
  rw [apply_with, apply_with]
  split
  · exact Iff.rfl
  by_cases hl : ws.length = (param_ids ps).length
  · obtain ⟨cs, hcs⟩ := bind_of_length (param_ids ps) ws hl
    obtain ⟨cs', hcs'⟩ := bind_of_length (param_ids ps') ws (by rw [hly]; exact hl)
    simp only [hcs, hcs']
    have hk : bkeys cs = param_ids ps := bind_all_keys hcs
    have hk' : bkeys cs' = param_ids ps' := bind_all_keys hcs'
    cases hs : substs ((param_ids ps).zip (param_ids ps') ++ prs) b with
    | none => simp [hs] at hsb
    | some e1 =>
    have he : exprEq 1000 e1 b' = true := by simpa [hs] using hsb
    rw [← exprEq_eq _ _ _ he] at hsc' hdis' hv2 ⊢
    -- the body of the lambda has its value in the environment of both parameters
    have h1 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hsc (tys := env_types (.Env tys vs1))
      (tys' := tys) (vs := append_env cs vs1) (vs' := append_env cs (append_env cs' V))
      (fun x hx => by
        rw [← hk] at hx
        exact lookup_append_eq (X := capsOf ps b) (fun y hy => by
          rw [hv1 y hy]
          exact (Inox.Steps.Drop.lookup_append_out cs' V y (by
            rw [hk']; exact fun hm => (hdis y hm).2 hy)).symm) cs x hx) r
    -- where the parameters and their new names, and the variables of each pair, have the same
    -- values, it has the value of `e1`
    have h2 : eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' V))) b =
        eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' V))) e1 := by
      refine esubsts_eval _ (fun p hmem => ?_) b e1 hs
      simp only [env_vars]
      rcases List.mem_append.mp hmem with hq | hq
      · obtain ⟨w, hw1, hw2⟩ := zip_pair (by rw [← hl]) (by rw [hly, ← hl]) hq
        have hp2 : p.2 ∉ param_ids ps := (hdis p.2 (List.of_mem_zip hq).2).1
        rw [lookup_bind_mem _ hcs hnd hw1, Inox.Steps.Drop.lookup_append_out cs _ _
          (by rw [hk]; exact hp2), lookup_bind_mem _ hcs' hnd' hw2]
      · obtain ⟨h1x, h1y, h2x, h2y⟩ := hpr p hq
        rw [Inox.Steps.Drop.lookup_append_out cs _ _ (by rw [hk]; exact h1x),
          Inox.Steps.Drop.lookup_append_out cs' _ _ (by rw [hk']; exact h1y),
          Inox.Steps.Drop.lookup_append_out cs _ _ (by rw [hk]; exact h2x),
          Inox.Steps.Drop.lookup_append_out cs' _ _ (by rw [hk']; exact h2y)]
        exact hp p hq
    -- the renamed body has its value in the environment of its parameters
    have h3 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hsc' (tys := tys)
      (tys' := env_types (.Env tys vs2))
      (vs := append_env cs (append_env cs' V)) (vs' := append_env cs' vs2) (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · rw [Inox.Steps.Drop.lookup_append_out cs _ _ (by rw [hk]; exact (hdis x hx).1)]
          rw [← hk'] at hx
          exact lookup_append_eq (X := []) (fun _ h => by simp at h) cs' x (List.mem_append_left _ hx)
        · have hxs : x ∉ param_ids ps := fun hm => hdis' x hm hx
          have hxs' : x ∉ param_ids ps' := not_mem_capsOf hx
          rw [Inox.Steps.Drop.lookup_append_out cs _ _ (by rw [hk]; exact hxs),
            Inox.Steps.Drop.lookup_append_out cs' _ _ (by rw [hk']; exact hxs'),
            Inox.Steps.Drop.lookup_append_out cs' _ _ (by rw [hk']; exact hxs'), hv2 x hx]) r
    simp only [env_types] at h1 h3
    rw [h1, h2, h3]
  · have hn : ∀ {ids : List Id}, ws.length ≠ ids.length → ∀ {X : Result (List Binding)},
        bind_all ids ws = X → ∀ bs, X ≠ .Ok bs := fun hne _ hX bs hb =>
      hne (bind_all_length (hX.trans hb))
    split
    · next bs hb => exact absurd hb (hn hl rfl bs)
    · split
      · next bs hb => exact absurd hb (hn (by rw [hly]; exact hl) rfl bs)
      · simp
      · simp
    · split
      · next bs hb => exact absurd hb (hn (by rw [hly]; exact hl) rfl bs)
      · simp
      · simp

theorem lamRenS_types {prs : List (Id × Id)} {ps ps' : List Param} {b b' : Expr}
    (h : lamRenS prs ps b ps' b' = true) : param_types ps = param_types ps' := by
  unfold lamRenS at h
  simp only [Bool.and_eq_true] at h
  exact (Inox.Lowered.tysEqB_eq h.1.1.1.1.1.1.1.1.1.1.2).symm

end

/-! ## Values that the extensional equality compares alike -/

/-- The same values, or closures of parameters of the same types, in environments of the same
types, with the same results at the same arguments and fuel. -/
def AppSame (O : Oracle) (P : Program) (a a' : Value) : Prop :=
  a = a' ∨ ∃ ps b e ps' b' e', a = .ClosureV ps b e ∧ a' = .ClosureV ps' b' e' ∧
    param_types ps = param_types ps' ∧ env_types e = env_types e' ∧
    ∀ qa n ws r, apply_with O qa P true n a ws = .Ok r ↔ apply_with O qa P true n a' ws = .Ok r

section
variable {O : Oracle} {P : Program}

/-- The semantics doesn't compare a value with a closure by `value_eq`. -/
theorem value_eq_clo (hO : O.Sound) (a : Value) (ps : List Param) (b : Expr) (e : Env)
    (ps' : List Param) (b' : Expr) (e' : Env) (n : Int) :
    O.value_eq P n a (.ClosureV ps b e) = O.value_eq P n a (.ClosureV ps' b' e') := by
  rw [hO.value_eq, hO.value_eq]

theorem rhs_left (_hO : O.Sound) {a a' : Value} (ha : AppSame O P a a') (c : Value)
    (qa : Question → Bool) :
    O.rhsWith qa (.ext_equal P a c) = O.rhsWith qa (.ext_equal P a' c) := by
  rcases ha with rfl | ⟨ps, b, e, ps', b', e', rfl, rfl, hpt, het, hap⟩
  · rfl
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  cases c <;> try rfl
  cases eq
  · rfl
  · simp only [Oracle.rhsWith]
    congr 1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, hap qa, hpt, het]

open Classical in
theorem rhs_right (hO : O.Sound) (a : Value) {c c' : Value} (hc : AppSame O P c c')
    (qa : Question → Bool) :
    O.rhsWith qa (.ext_equal P a c) = O.rhsWith qa (.ext_equal P a c') := by
  rcases hc with rfl | ⟨ps, b, e, ps', b', e', rfl, rfl, -, -, hap⟩
  · rfl
  have hv := fun n => value_eq_clo (P := P) hO a ps b e ps' b' e' n
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  cases a <;> simp only [Oracle.rhsWith, hv]
  case ClosureV =>
    cases eq
    · rfl
    · simp only [hap qa]

theorem rhs_ext_equal (hO : O.Sound) {a a' c c' : Value} (ha : AppSame O P a a')
    (hc : AppSame O P c c') (qa : Question → Bool) :
    O.rhsWith qa (.ext_equal P a c) = O.rhsWith qa (.ext_equal P a' c') :=
  (rhs_left hO ha c qa).trans (rhs_right hO a' hc qa)

/-- The extensional equalities of values that it compares alike are determined alike, with the
same answers. -/
theorem ext_equal_same (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {a a' c c' : Value}
    (ha : AppSame O P a a') (hc : AppSame O P c c') :
    (O.Det (.ext_equal P a c) (O.ext_equal P a c) ↔
      O.Det (.ext_equal P a' c') (O.ext_equal P a' c')) ∧
    (O.WFC (.ext_equal P a c) ↔ O.WFC (.ext_equal P a' c')) ∧
    (O.Det (.ext_equal P a c) (O.ext_equal P a c) ∨ O.WFC (.ext_equal P a c) →
      O.ext_equal P a c = O.ext_equal P a' c') := by
  have hr := rhs_ext_equal hO ha hc
  have fwd : O.Det (.ext_equal P a c) (O.ext_equal P a c) →
      O.ext_equal P a' c' = O.ext_equal P a c := fun hd =>
    hO.det (hd.of_rhs fun qa => (hr qa).symm)
  have hw : O.WFC (.ext_equal P a c) → O.WFC (.ext_equal P a' c') := fun ⟨β, h⟩ =>
    ⟨β, h.of_rhs fun qa => (hr qa).symm⟩
  refine ⟨⟨fun hd => ?_, fun hd => ?_⟩, ⟨hw, fun ⟨β, h⟩ => ⟨β, h.of_rhs hr⟩⟩, ?_⟩
  · rw [fwd hd]; exact hd.of_rhs fun qa => (hr qa).symm
  · have he : O.ext_equal P a c = O.ext_equal P a' c' := hO.det (hd.of_rhs hr)
    rw [he]; exact hd.of_rhs hr
  · rintro (hd | ⟨β, h⟩)
    · exact (fwd hd).symm
    · have h1 : O.ext_equal P a c = β := hTW.detC _ _ h
      have h2 : O.ext_equal P a' c' = β := hTW.detC _ _ (h.of_rhs fun qa => (hr qa).symm)
      rw [h1, h2]

/-- Results that are the same, or values that the extensional equality compares alike. -/
def RelR (O : Oracle) (P : Program) (R R' : Result Value) : Prop :=
  R = R' ∨ ∃ v v', R = .Ok v ∧ R' = .Ok v' ∧ AppSame O P v v'

theorem relR_ok {R R' : Result Value} (h : RelR O P R R') {v : Value} (hv : R = .Ok v) :
    ∃ v', R' = .Ok v' ∧ AppSame O P v v' := by
  rcases h with rfl | ⟨w, w', h1, h2, hs⟩
  · exact ⟨v, hv, .inl rfl⟩
  · rw [hv] at h1; cases h1; exact ⟨w', h2, hs⟩

theorem relR_stuck {R R' : Result Value} (h : RelR O P R R') (hv : R = .Stuck) : R' = .Stuck := by
  rcases h with rfl | ⟨w, w', h1, h2, hs⟩
  · exact hv
  · rw [hv] at h1; cases h1

theorem relR_oof {R R' : Result Value} (h : RelR O P R R') (hv : R = .OutOfFuel) :
    R' = .OutOfFuel := by
  rcases h with rfl | ⟨w, w', h1, h2, hs⟩
  · exact hv
  · rw [hv] at h1; cases h1

/-- An extensional equality of operands whose results are related holds or fails as the other. -/
theorem ftruth_extEq_same (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {A : Asm} {G : Graph} {m : Int} {env : Env}
    {l r l' r' : Expr} (hl : RelR O P (fevalA A G O P m env l) (fevalA A G O P m env l'))
    (hr : RelR O P (fevalA A G O P m env r) (fevalA A G O P m env r')) :
    ftruthA A G O P m env (.ExtEquals l r) = ftruthA A G O P m env (.ExtEquals l' r') := by
  rw [ftruthA, ftruthA]
  cases hL : fevalA A G O P m env l with
  | Stuck => rw [relR_stuck hl hL]
  | OutOfFuel => rw [relR_oof hl hL]
  | Ok a =>
  obtain ⟨a', hL', ha⟩ := relR_ok hl hL
  rw [hL']
  cases hR : fevalA A G O P m env r with
  | Stuck => rw [relR_stuck hr hR]
  | OutOfFuel => rw [relR_oof hr hR]
  | Ok c =>
  obtain ⟨c', hR', hc⟩ := relR_ok hr hR
  rw [hR']
  simp only []
  obtain ⟨hiff, hiffW, heq⟩ := ext_equal_same hO hTW ha hc
  by_cases hd : O.Det (.ext_equal P a c) (O.ext_equal P a c) ∨ O.WFC (.ext_equal P a c)
  · rw [dite_eq_left_of_eq_true (eq_true hd),
      dite_eq_left_of_eq_true (eq_true (hd.imp hiff.1 hiffW.1)), heq hd]
  · rw [dite_eq_right_of_eq_false (eq_false hd),
      dite_eq_right_of_eq_false (eq_false (fun h => hd (h.imp hiff.2 hiffW.2)))]

end

/-! ## Bodies of propositions with lambdas, renamed -/

/-- The operand `a'` of an extensional equality is `a` renamed by the pairs `prs`: by `substs`,
or as a lambda renamed (`lamRenS`). -/
def renV (prs : List (Id × Id)) : Expr → Expr → Bool
  | .Lambda ps b, .Lambda ps' b' => lamRenS prs ps b ps' b'
  | a, a' => (substs prs a).any (fun e => exprEq 1000 e a')

/-- The proposition `e'` is `e` renamed by the pairs `prs`, through the connectives of
propositions, with extensional equalities of operands of `renV`, and operands that aren't
propositions renamed by `substs`, `n` deep. -/
def renP (prs : List (Id × Id)) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Bool :=
      es.length == es'.length && (es.zip es').all fun p => renP prs n p.1 p.2
    match e, e' with
    | .PropAnd es, .PropAnd es' => all es es'
    | .PropOr es, .PropOr es' => all es es'
    | .PropNot a, .PropNot a' => renP prs n a a'
    | .PropImplies a c, .PropImplies a' c' => renP prs n a a' && renP prs n c c'
    | .ExtEquals l r, .ExtEquals l' r' => renV prs l l' && renV prs r r'
    | a, a' => !Inox.FMono.propForm a && !Inox.FMono.propForm a' &&
      (substs prs a).any (fun e => exprEq 1000 e a')

section
variable {O : Oracle} {P : Program}

theorem renV_rel (hO : O.Sound) {prs : List (Id × Id)} {tys : List TypeBinding}
    {V : List Binding} (hp : ∀ p ∈ prs, lookup_var V p.1 = lookup_var V p.2) {m : Int}
    {a a' : Expr} (h : renV prs a a' = true) :
    RelR O P (feval noGraph O P m (.Env tys V) a) (feval noGraph O P m (.Env tys V) a') := by
  unfold renV at h
  split at h
  · next ps b ps' b' =>
    rw [fevalA, fevalA]
    refine .inr ⟨_, _, rfl, rfl, .inr ⟨ps, b, _, ps', b', _, rfl, rfl, lamRenS_types h, rfl,
      fun qa n ws r => ?_⟩⟩
    exact apply_lamRenS (qa := qa) hO h hp ws r
  · cases hs : substs prs a with
    | none => simp [hs] at h
    | some e1 =>
      have he : exprEq 1000 e1 a' = true := by simpa [hs] using h
      rw [← exprEq_eq _ _ _ he]
      exact .inl (substs_eval (env := .Env tys V) prs (fun p hm => hp p hm) a e1 hs)

theorem renP_truth (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {prs : List (Id × Id)} {tys : List TypeBinding}
    {V : List Binding} (hp : ∀ p ∈ prs, lookup_var V p.1 = lookup_var V p.2) :
    ∀ (n : Nat) (e e' : Expr), renP prs n e e' = true → ∀ m,
      ftruth noGraph O P m (.Env tys V) e = ftruth noGraph O P m (.Env tys V) e'
  | 0, _, _, h, _ => by simp [renP] at h
  | n + 1, e, e', h, m => by
    have ih := renP_truth (tys := tys) hO hTW hp n
    -- the connectives over lists of operands that are renamed position by position
    have hl : ∀ (es es' : List Expr), es.length = es'.length →
        (∀ p ∈ es.zip es', renP prs n p.1 p.2 = true) →
        ftruth_all noGraph O P m (.Env tys V) es = ftruth_all noGraph O P m (.Env tys V) es' ∧
        ftruth_any noGraph O P m (.Env tys V) es = ftruth_any noGraph O P m (.Env tys V) es' := by
      intro es
      induction es with
      | nil => intro es' hlen _; cases es' with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => simp at hlen
      | cons a as iha =>
        intro es' hlen hall
        cases es' with
        | nil => simp at hlen
        | cons a' as' =>
          have h1 := ih a a' (hall (a, a') (by simp)) m
          have h2 := iha as' (by simpa using hlen) (fun p hp => hall p (by simp [hp]))
          rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA, h1, h2.1, h2.2]
          exact ⟨rfl, rfl⟩
    unfold renP at h
    split at h
    · next es es' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rw [ftruthA, ftruthA]
      exact (hl es es' h.1 h.2).1
    · next es es' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rw [ftruthA, ftruthA]
      exact (hl es es' h.1 h.2).2
    · next a a' =>
      rw [ftruthA, ftruthA, ih a a' h m]
    · next a c a' c' =>
      simp only [Bool.and_eq_true] at h
      rw [ftruthA, ftruthA, ih a a' h.1 m, ih c c' h.2 m]
    · next l r l' r' =>
      simp only [Bool.and_eq_true] at h
      exact ftruth_extEq_same hO hTW (renV_rel hO hp h.1) (renV_rel hO hp h.2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hf, hf'⟩, hs⟩ := h
      cases hsb : substs prs e with
      | none => simp [hsb] at hs
      | some e1 =>
        have he : exprEq 1000 e1 e' = true := by simpa [hsb] using hs
        rw [← exprEq_eq _ _ _ he] at hf' ⊢
        rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf',
          substs_eval (env := .Env tys V) prs (fun p hm => hp p hm) e e1 hsb]

end

/-- `e` with the variables of the pairs `prs` renamed, through the connectives of propositions,
and in the bodies of the lambdas of their extensional equalities, whose parameters get new names
(with a `'`), so that the renaming doesn't capture them: what `renP` then compares with `e`, `n`
deep. -/
def rsubsts (prs : List (Id × Id)) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    let lam : Expr → Option Expr := fun
      | .Lambda ps b =>
        let ps' := ps.map fun | .Param x T => .Param (x ++ "'") T
        (substs ((param_ids ps).zip (param_ids ps') ++ prs) b).map (.Lambda ps')
      | a => substs prs a
    match e with
    | .PropAnd es => (es.mapM (rsubsts prs n)).map .PropAnd
    | .PropOr es => (es.mapM (rsubsts prs n)).map .PropOr
    | .PropNot a => (rsubsts prs n a).map .PropNot
    | .PropImplies a c => do pure (.PropImplies (← rsubsts prs n a) (← rsubsts prs n c))
    | .ExtEquals l r => do pure (.ExtEquals (← lam l) (← lam r))
    | a => substs prs a

/-! ## Instances of a quantifier and of its renaming -/

/-- The renaming of the parameters `zs` into `ys` of `b` into `b'` (`renP`), where neither reads
the other's names. -/
def renamesP (zs : List Param) (ys : List Id) (b b' : Expr) : Bool :=
  ys.length == zs.length && (param_ids zs).Nodup && ys.Nodup &&
    ys.all (fun y => !(param_ids zs).contains y) &&
    renP ((param_ids zs).zip ys) 1000 b b' && offX ys b && offX (param_ids zs) b'

/-- The renamings of `Quant.renames`, and those of `renamesP`. -/
def renOK (zs : List Param) (ys : List Id) (b b' : Expr) : Bool :=
  renames zs ys b b' || renamesP zs ys b b'

theorem renOK_len {zs : List Param} {ys : List Id} {b b' : Expr} (h : renOK zs ys b b' = true) :
    ys.length = zs.length := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact renames_len h
  · unfold renamesP at h
    simp only [Bool.and_eq_true] at h
    simpa using h.1.1.1.1.1.1

section
variable {O : Oracle} {P : Program}

/-- The environments of `X`: the truth of an expression in which no variable of `X` is free
doesn't depend on their values. -/
theorem ftruth_offX {X : List Id} {e : Expr} (he : offX X e = true) {m : Int}
    {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ y, y ∉ X → lookup_var vs y = lookup_var vs' y) :
    ftruth noGraph O P m (.Env tys vs) e = ftruth noGraph O P m (.Env tys vs') e :=
  (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 e (Nat.lt_succ_self _) m tys _ _
    fun z hz => h z fun hzX => by
      have := List.all_eq_true.mp he z hzX
      rw [hz] at this; cases this

theorem inst_renamesP (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {zs : List Param} {ys : List Id} {b b' : Expr}
    (hn : renamesP zs ys b b' = true) {E : Env} {ws : List Value} (hl : ws.length = zs.length)
    {m : Int} {c : Bool} (h : ftinstance noGraph O P m E zs ws b = .Ok c) :
    ftinstance noGraph O P m E (rn zs ys) ws b' = .Ok c := by
  unfold renamesP at hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨⟨hly, hnd⟩, hnd'⟩, hdis⟩, hrn⟩, hof⟩, hof'⟩ := hn
  have hly : ys.length = zs.length := by simpa using hly
  have hnd : (param_ids zs).Nodup := by simpa using hnd
  have hnd' : ys.Nodup := by simpa using hnd'
  have hdis := all_not_contains hdis
  have hids : param_ids (rn zs ys) = ys := rn_ids zs ys hly
  cases E with
  | Env tys V =>
  obtain ⟨cs, hcs⟩ := bind_of_length (param_ids zs) ws (by rw [param_ids_length]; exact hl)
  obtain ⟨cs', hcs'⟩ := bind_of_length ys ws (by rw [hly]; exact hl)
  simp only [ftinstanceA, hcs] at h
  simp only [ftinstanceA, hids, hcs']
  have hk : bkeys cs = param_ids zs := bind_all_keys hcs
  have hk' : bkeys cs' = ys := bind_all_keys hcs'
  -- `b` holds or fails alike in the environment that binds both the parameters and their names
  have h1 : ftruth noGraph O P m (.Env tys (append_env cs V)) b =
      ftruth noGraph O P m (.Env tys (append_env cs (append_env cs' V))) b :=
    ftruth_offX hof (lookup_append_congr (X := ys) (fun y hy =>
      (lookup_append_out cs' V y (by rw [hk']; exact hy)).symm) cs)
  -- where the parameters and their new names have the same values, `b` holds as `b'`
  have h2 : ftruth noGraph O P m (.Env tys (append_env cs (append_env cs' V))) b =
      ftruth noGraph O P m (.Env tys (append_env cs (append_env cs' V))) b' := by
    refine renP_truth hO hTW (fun p hp => ?_) 1000 b b' hrn m
    obtain ⟨w, hw1, hw2⟩ := zip_pair (by rw [param_ids_length]; exact hl.symm)
      (by rw [hly]; exact hl.symm) hp
    have hp2 : p.2 ∉ param_ids zs := hdis p.2 (List.of_mem_zip hp).2
    rw [lookup_bind_mem _ hcs hnd hw1, lookup_append_out cs _ _ (by rw [hk]; exact hp2),
      lookup_bind_mem _ hcs' hnd' hw2]
  have h3 : ftruth noGraph O P m (.Env tys (append_env cs (append_env cs' V))) b' =
      ftruth noGraph O P m (.Env tys (append_env cs' V)) b' :=
    ftruth_offX (X := param_ids zs) hof' (fun y hy => lookup_append_out cs _ y (by rw [hk]; exact hy))
  rw [← h3, ← h2, ← h1]
  exact h

theorem inst_renOK (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {zs : List Param} {ys : List Id} {b b' : Expr}
    (hn : renOK zs ys b b' = true) {E : Env} {ws : List Value} (hl : ws.length = zs.length)
    {m : Int} {c : Bool} (h : ftinstance noGraph O P m E zs ws b = .Ok c) :
    ftinstance noGraph O P m E (rn zs ys) ws b' = .Ok c := by
  rcases Bool.or_eq_true_iff.mp hn with hn | hn
  · exact inst_rename hn hl h
  · exact inst_renamesP hO hTW hn hl h

end

end Inox.Steps.RenameLam
