/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Prenex
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Steps of the rule `prenex` where functions are partial

Under `PartialFunctions`, a quantifier holds whatever its instances that get stuck are. Inox's
simplifier then lifts a quantifier only out of the last operand of a disjunction and out of the
conclusion of an implication: where the operands before it don't decide the connective, an instance
of the connective is one of the lifted quantifier, and gets stuck where that one does. This holds of
the connectives of Booleans, whose value is that of their operands. A connective of propositions is
a value whatever its operands are, so it is no instance that gets stuck, and `prenexPart` takes the
lifts whose result is a connective of Booleans.
-/

namespace Inox.Steps.Prenex

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged Inox.Steps.Quant
open Inox.Steps.RenameLam

/-- The parameters of the quantifier that comes out of `body`, a disjunction or an implication, with
the first of the names `names`, and the connective without it. -/
def liftPart (body : Expr) (names : List Id) : Option (List Param × Expr) :=
  match body with
  | .PropOr es =>
    match es.reverse with
    | .Forall zs b :: rpre =>
      let ys := names.take zs.length
      match substBody zs ys b with
      | some b' =>
        if rnTys zs ys && renStep zs ys b b' && rpre.all (tav ys) then
          some (rn zs ys, .PropOr (rpre.reverse ++ [b']))
        else none
      | none => none
    | _ => none
  | .PropImplies a (.Forall zs b) =>
    let ys := names.take zs.length
    match substBody zs ys b with
    | some b' =>
      if rnTys zs ys && renStep zs ys b b' && tav ys a then some (rn zs ys, .PropImplies a b')
      else none
    | none => none
  | _ => none

/-- `prenex` where functions may be partial: a quantifier comes out of the last operand of a
disjunction or out of the conclusion of an implication, which is the body of the quantifier `t`, or
`t` itself, and the connective becomes the one of Booleans. -/
def prenexPart (Fs : List Fact) (t t' : Expr) : Bool :=
  match t' with
  | .Forall ps' _ =>
    let V := (primVars Fs).filter fun x => !(param_ids ps').contains x
    match t with
    | .Forall (.Param x T :: xr) S =>
      match liftPart S ((param_ids ps').drop (xr.length + 1)) with
      | some (qs, R) => sep (.Param x T :: xr) qs && !qs.isEmpty &&
          (param_ids (.Param x T :: xr)).all (fun y => !(param_ids qs).contains y) &&
          (toBool V R).any fun B => exprEq 1000 (.Forall (.Param x T :: (xr ++ qs)) B) t'
      | none => false
    | S =>
      match liftPart S (param_ids ps') with
      | some (qs, R) => (toBool V R).any fun B => exprEq 1000 (.Forall qs B) t'
      | none => false
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The variables of `V` have primitive values. -/
def Prims (V : List Id) (E : Env) : Prop :=
  ∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true

/-- `inst_env`, with the values of the instances and those of the other variables. -/
theorem inst_envF (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {zs : List Param}
    {ys : List Id} (hly : ys.length = zs.length) (E : Env) {ws : List Value}
    (hl : ws.length = zs.length) :
    ∃ E'', (∀ n e, ftinstance noGraph O P n E (rn zs ys) ws e = ftruth noGraph O P n E'' e) ∧
      (∀ n e, finstance noGraph O P n E (rn zs ys) ws e = feval noGraph O P n E'' e) ∧
      (∀ a n c, tav ys a = true → ftruth noGraph O P n E a = .Ok c →
        ftruth noGraph O P n E'' a = .Ok c) ∧
      ∀ V, Prims V E → (∀ x ∈ V, x ∉ ys) → Prims V E'' := by
  cases E with
  | Env tys U =>
  obtain ⟨cs, hcs⟩ := bind_of_length ys ws (by rw [hly]; exact hl)
  have hout : ∀ y, y ∉ ys → lookup_var (append_env cs U) y = lookup_var U y := fun y hy =>
    lookup_append_out cs U y (by rw [Inox.Scoped.bind_all_keys hcs]; exact hy)
  refine ⟨.Env tys (append_env cs U), fun n e => by simp only [ftinstanceA, rn_ids zs ys hly, hcs],
    fun n e => by simp only [finstanceA, rn_ids zs ys hly, hcs], fun a n c ha h => ?_,
    fun V hV hd x hx => ?_⟩
  · exact tav_transfer hO hTW (fun y hy => (hout y hy).symm) ha h
  · obtain ⟨w, hw, hp⟩ := hV x hx
    exact ⟨w, by simp only [env_vars] at hw ⊢; rw [hout x (hd x hx)]; exact hw, hp⟩

/-- An expression that gets stuck does neither hold nor fail. -/
theorem truth_stuck {m : Int} {E : Env} {e : Expr} (h : feval noGraph O P m E e = .Stuck) :
    ftruth noGraph O P m E e = .Stuck := by
  have hf : Inox.FMono.propForm e = false := by
    cases e <;> first | rfl | (rw [fevalA] at h; cases h)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, h]
  rfl

/-- An operand of `bsh V` gets stuck as a Boolean where its truth does. -/
theorem bsh_stuck {V : List Id} {m : Int} {E : Env} (hV : Prims V E) {e : Expr}
    (he : bsh V e = true) (h : ftruth noGraph O P m E e = .Stuck) :
    feval_bool noGraph O P m E e = .Stuck := by
  unfold bsh at he
  rcases Bool.or_eq_true_iff.mp he with hs | hv
  · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (boolShaped_leaf hs)] at h
    rw [feval_boolA]
    cases hf : fevalA (asmC noGraph O P) noGraph O P m E e with
    | Ok v =>
      obtain ⟨b, rfl⟩ := boolShaped_bool m E 1000 e hs hf
      rw [hf] at h
      cases h
    | Stuck => rfl
    | OutOfFuel => rw [hf] at h; cases h
  · split at hv
    · next x =>
      obtain ⟨w, hl, hp⟩ := hV x (by simpa using hv)
      have hf : feval noGraph O P m E (.Variable x) = .Ok w := by simp [fevalA, hl]
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (rfl : Inox.FMono.propForm (.Variable x) = false),
        hf] at h
      rw [feval_boolA, hf]
      cases w <;> simp [primValue] at hp <;> first | rfl | cases h
    · simp at hv

theorem tstuck_mono (hO : O.Sound) {n m : Int} (hle : n ≤ m) {E : Env} {e : Expr}
    (h : ftruth noGraph O P n E e = .Stuck) : ftruth noGraph O P m E e = .Stuck :=
  (Inox.FMono.ftruth_mono_allA (G := noGraph) hO (Asm.Le.refl _) hle e E).stuck h

/-- The operands before the last one of a disjunction that holds don't leave it undecided. -/
theorem anyA_before {m : Int} {E : Env} : ∀ {pre : List Expr} {q : Expr} {c : Bool},
    ftruth_any noGraph O P m E (pre ++ [q]) = .Ok c →
      ftruth_any noGraph O P m E pre = .Ok true ∨ ftruth_any noGraph O P m E pre = .Ok false
  | [], _, _, _ => .inr (by rw [ftruth_anyA])
  | e :: pre, q, c, h => by
    rw [List.cons_append, ftruth_anyA] at h
    rw [ftruth_anyA]
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E e with
    | Ok b =>
      cases b with
      | true => exact .inl (by simp)
      | false => simp only [hv, Bool.false_eq_true, ↓reduceDIte] at h ⊢; exact anyA_before h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

/-- A disjunction whose last operand gets stuck where those before it are false gets stuck. -/
theorem or_stuck {m : Int} {E : Env} {q : Expr} (hq : feval_bool noGraph O P m E q = .Stuck) :
    ∀ {pre : List Expr}, feval_or noGraph O P m E pre = .Ok (.BoolV false) →
      feval_or noGraph O P m E (pre ++ [q]) = .Stuck
  | [], _ => by rw [List.nil_append, feval_orA, hq]
  | e :: pre, h => by
    rw [feval_orA] at h
    rw [List.cons_append, feval_orA]
    cases hv : feval_boolA (asmC noGraph O P) noGraph O P m E e with
    | Ok b =>
      cases b with
      | true => simp [hv] at h
      | false => simp only [hv, Bool.false_eq_true, ↓reduceDIte] at h ⊢; exact or_stuck hq h
    | Stuck => rfl
    | OutOfFuel => simp [hv] at h

/-- What a lift makes of the connective `S`: where `S` holds, so does `B` for all values of the
parameters `qs` for which it doesn't get stuck, and where `S` fails, so does `B` for some. -/
structure Lifts (O : Oracle) (P : Program) (V : List Id) (S : Expr) (qs : List Param) (B : Expr) :
    Prop where
  value : ∀ m E, feval noGraph O P m E S ≠ .Stuck
  holds : ∀ m E, Prims V E → ftruth noGraph O P m E S = .Ok true → ∀ ws,
    Open O P E ws qs →
    (partialFns P = true → ¬ ∃ k, finstance noGraph O P k E qs ws B = .Stuck) →
    ∃ m', ftinstance noGraph O P m' E qs ws B = .Ok true
  fails : ∀ m E, Prims V E → ftruth noGraph O P m E S = .Ok false → ∃ ws,
    O.params_have_types P E ws qs = true ∧ ∃ m', ftinstance noGraph O P m' E qs ws B = .Ok false

/-- An instance of a quantifier that holds is true, or gets stuck. -/
theorem forall_inst (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {zs : List Param}
    {b : Expr} {m : Int} {E : Env} (h : ftruth noGraph O P m E (.Forall zs b) = .Ok true)
    {ws : List Value} (hws : Open O P E ws zs) :
    (∃ k, ftinstance noGraph O P k E zs ws b = .Ok true) ∨
      partialFns P = true ∧ ∃ k, ftinstance noGraph O P k E zs ws b = .Stuck := by
  rw [Inox.FMono.ftruth_forall] at h
  by_cases hst : partialFns P = true ∧ ∃ k, finstance noGraph O P k E zs ws b = .Stuck
  · obtain ⟨hp, k, hk⟩ := hst
    refine .inr ⟨hp, k, ?_⟩
    cases E with
    | Env tys U =>
    obtain ⟨cs, hcs⟩ := bind_of_length (param_ids zs) ws
      (by rw [param_ids_length]; exact open_length hTW hws)
    simp only [finstanceA, hcs] at hk
    simp only [ftinstanceA, hcs]
    exact truth_stuck hk
  · exact .inl ((Inox.FLocal.asmC_true_iff hO).1 h ws ((open_iff hTW).2 hws)
      fun hp _ hk => hst ⟨hp, hk⟩)

/-- A quantifier that comes out of the last operand of a disjunction. -/
theorem or_lifts (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {pre : List Expr}
    {zs : List Param} {ys : List Id} {b b' : Expr} {V : List Id}
    (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true) (hpp : ∀ a ∈ pre, tav ys a = true)
    (hV : ∀ x ∈ V, x ∉ ys) (hb : ∀ a ∈ pre ++ [b'], bsh V a = true) :
    Lifts O P V (.PropOr (pre ++ [.Forall zs b])) (rn zs ys) (.Or (pre ++ [b'])) := by
  have hly := renStep_len hn
  have htb : toBool V (.PropOr (pre ++ [b'])) = some (.Or (pre ++ [b'])) := by
    rw [toBool, ite_eq_left (List.all_eq_true.mpr hb)]
  refine ⟨fun m E h => (by rw [fevalA] at h; cases h), ?_, ?_⟩
  · intro m E hE0 h ws hws hns
    have hws0 : Open O P E ws zs := (pht_rnT hO hTW hrt hly E ws).2.1 hws
    have hl := open_length hTW hws0
    obtain ⟨E'', hE, hEf, htr, hVE⟩ := inst_envF (P := P) hO hTW hly E hl
    have hVE := hVE V hE0 hV
    have fin : ∀ m', ftruth noGraph O P m' E'' (.PropOr (pre ++ [b'])) = .Ok true →
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.Or (pre ++ [b'])) = .Ok true :=
      fun m' h' => ⟨m', by rw [hE]; exact toBool_truth htb hVE h'⟩
    rw [ftruthA] at h
    have hpre : ∀ {c}, ftruth_any noGraph O P m E pre = .Ok c →
        ftruth_any noGraph O P m E'' pre = .Ok c :=
      anyA_rel (forall2_self fun a ha c hc => htr a m c (hpp a ha) hc)
    rcases anyA_before h with ht | hf
    · exact fin m (by rw [ftruthA]; exact anyA_append_true _ (hpre ht))
    have hq : ftruth noGraph O P m E (.Forall zs b) = .Ok true := by
      by_contra hq
      rw [anyA_init h hq] at hf
      cases hf
    rcases forall_inst hO hTW hq hws0 with ⟨k, hk⟩ | ⟨hp, k, hk⟩
    · rw [inst_renStep_eq hO hTW hn hl, hE] at hk
      refine fin (max m k) ?_
      rw [ftruthA]
      exact anyA_rel (f2_mid (post := []) (fun a ha c hc =>
          tmono hO (show m ≤ max m k by omega) (htr a m c (hpp a (by simpa using ha)) hc))
        (fun c hc => by
          rw [hq] at hc
          cases hc
          exact tmono hO (show k ≤ max m k by omega) hk)) h
    · rw [inst_renStep_eq hO hTW hn hl, hE] at hk
      refine absurd ⟨max m k, ?_⟩ (hns hp)
      rw [hEf, fevalA]
      refine or_stuck (bsh_stuck hVE (hb b' (by simp))
        (tstuck_mono hO (show k ≤ max m k by omega) hk)) ?_
      have := anyA_or (O := O) (P := P) (m := max m k) (E := E'') (es := pre)
        (fun a ha _ hd => bsh_bool hVE (hb a (by simp [ha])) hd)
        (anyA_rel (forall2_self fun a ha c hc =>
          tmono hO (show m ≤ max m k by omega) (htr a m c (hpp a ha) hc)) hf)
      rwa [fevalA] at this
  · intro m E hE0 h
    obtain ⟨ws, hws, m', hm'⟩ := or_lift_false hO hTW hn hrt hpp m E h
    have hws0 : O.params_have_types P E ws zs = true :=
      (pht_rnT hO hTW hrt hly E ws).1.symm.trans hws
    obtain ⟨E'', hE, -, -, hVE⟩ := inst_envF (P := P) hO hTW hly E (params_length hO hws0)
    rw [hE] at hm'
    exact ⟨ws, hws, m', by rw [hE]; exact toBool_truth htb (hVE V hE0 hV) hm'⟩

/-- A quantifier that comes out of the conclusion of an implication. -/
theorem imp_lifts (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {a : Expr}
    {zs : List Param} {ys : List Id} {b b' : Expr} {V : List Id}
    (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true) (ha : tav ys a = true)
    (hV : ∀ x ∈ V, x ∉ ys) (hba : bsh V a = true) (hbb : bsh V b' = true) :
    Lifts O P V (.PropImplies a (.Forall zs b)) (rn zs ys) (.Implies a b') := by
  have hly := renStep_len hn
  have htb : toBool V (.PropImplies a b') = some (.Implies a b') := by
    rw [toBool, ite_eq_left (by rw [hba, hbb]; rfl)]
  refine ⟨fun m E h => (by rw [fevalA] at h; cases h), ?_, ?_⟩
  · intro m E hE0 h ws hws hns
    have hws0 : Open O P E ws zs := (pht_rnT hO hTW hrt hly E ws).2.1 hws
    have hl := open_length hTW hws0
    obtain ⟨E'', hE, hEf, htr, hVE⟩ := inst_envF (P := P) hO hTW hly E hl
    have hVE := hVE V hE0 hV
    have fin : ∀ m', ftruth noGraph O P m' E'' (.PropImplies a b') = .Ok true →
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.Implies a b') = .Ok true :=
      fun m' h' => ⟨m', by rw [hE]; exact toBool_truth htb hVE h'⟩
    rw [ftruthA] at h
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
    | Ok d =>
      have hd := htr a m d ha hv
      cases d with
      | false => exact fin m (by rw [ftruthA, hd]; simp)
      | true =>
        simp only [hv, ↓reduceDIte] at h
        rcases forall_inst hO hTW h hws0 with ⟨k, hk⟩ | ⟨hp, k, hk⟩
        · rw [inst_renStep_eq hO hTW hn hl, hE] at hk
          refine fin (max m k) ?_
          rw [ftruthA, tmono hO (show m ≤ max m k by omega) hd]
          simp only [↓reduceDIte]
          exact tmono hO (show k ≤ max m k by omega) hk
        · rw [inst_renStep_eq hO hTW hn hl, hE] at hk
          refine absurd ⟨max m k, ?_⟩ (hns hp)
          have h1 := bsh_bool hVE hba (tmono hO (show m ≤ max m k by omega) hd)
          rw [hEf, fevalA, feval_boolA, h1]
          simp only [↓reduceDIte]
          rw [bsh_stuck hVE hbb (tstuck_mono hO (show k ≤ max m k by omega) hk)]
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h
  · intro m E hE0 h
    obtain ⟨ws, hws, m', hm'⟩ := imp_lift_false hO hTW hn hrt ha m E h
    have hws0 : O.params_have_types P E ws zs = true :=
      (pht_rnT hO hTW hrt hly E ws).1.symm.trans hws
    obtain ⟨E'', hE, -, -, hVE⟩ := inst_envF (P := P) hO hTW hly E (params_length hO hws0)
    rw [hE] at hm'
    exact ⟨ws, hws, m', by rw [hE]; exact toBool_truth htb (hVE V hE0 hV) hm'⟩

theorem liftPart_lifts (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {S R B : Expr}
    {names : List Id} {qs : List Param} {V : List Id} (h : liftPart S names = some (qs, R))
    (hB : toBool V R = some B) (hV : ∀ x ∈ V, x ∉ param_ids qs) : Lifts O P V S qs B := by
  unfold liftPart at h
  split at h
  · next es =>
    split at h
    · next zs b rpre hrev =>
      dsimp only at h
      split at h
      · next b' _ =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨hrt, hn⟩, hpp⟩ := hc
          have hes : es = rpre.reverse ++ [.Forall zs b] := by
            rw [← List.reverse_reverse es, hrev, List.reverse_cons]
          rw [toBool] at hB
          split at hB
          · next hbs =>
            cases hB
            rw [hes]
            rw [rn_ids zs _ (renStep_len hn)] at hV
            exact or_lifts hO hTW hn hrt
              (fun a ha => List.all_eq_true.mp hpp a (List.mem_reverse.mp ha)) hV
              (List.all_eq_true.mp hbs)
          · cases hB
        · cases h
      · cases h
    · cases h
  · next a zs b =>
    dsimp only at h
    split at h
    · next b' _ =>
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hrt, hn⟩, ha⟩ := hc
        rw [toBool] at hB
        split at hB
        · next hbs =>
          cases hB
          simp only [Bool.and_eq_true] at hbs
          rw [rn_ids zs _ (renStep_len hn)] at hV
          exact imp_lifts hO hTW hn hrt ha hV hbs.1 hbs.2
        · cases hB
      · cases h
    · cases h
  · cases h

/-- The variables that the facts say have primitive values. -/
theorem primVars_prims {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds O P fuel env) : Prims (primVars Fs) env := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := List.mem_filterMap.mp hx
  cases f with
  | prim y =>
    simp only [Option.some.injEq] at hfx
    subst hfx
    exact hFs _ hf
  | typed y T =>
    obtain ⟨w, hl, ht⟩ := hFs _ hf
    have hp : primValue w = true := by
      cases T <;> simp at hfx <;> cases ht <;> rfl
    have hyx : y = x := by cases T <;> simp at hfx <;> exact hfx
    subst hyx
    exact ⟨w, hl, hp⟩
  | _ => simp at hfx

theorem prenexPart_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {Fs : List Fact}
    {t t' : Expr} (h : prenexPart Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r hFs ht
  have hprims := primVars_prims hFs
  unfold prenexPart at h
  split at h
  swap
  · cases h
  next ps' b0 =>
  dsimp only at h
  have hmem : ∀ x ∈ (primVars Fs).filter (fun x => !(param_ids ps').contains x),
      x ∈ primVars Fs ∧ x ∉ param_ids ps' := fun x hx => by simpa using List.mem_filter.mp hx
  split at h
  · next x T xr S =>
    split at h
    swap
    · cases h
    next qs R hl =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hsep, _⟩, hd⟩, h⟩ := h
    obtain ⟨B, hB, he⟩ := any_some h
    have he := exprEq_eq _ _ _ he
    have hps : ps' = .Param x T :: (xr ++ qs) := by injection he with h1 _; exact h1.symm
    rw [← he]
    have L := liftPart_lifts (O := O) (P := P) hO hTW hl hB fun y hy hq =>
      (hmem y hy).2 (by rw [hps]; simp [param_ids, param_ids_append, hq])
    refine qextQ hO hTW (Q := Prims _) hsep (all_not_contains hd) (envInv B) L.holds
      (fun _ m E _ hs => absurd hs (L.value m E)) L.fails (fun tys vars Bs he hk y hy => ?_) ht
    subst he
    obtain ⟨w, hw, hp⟩ := hprims y (hmem y hy).1
    refine ⟨w, ?_, hp⟩
    simp only [env_vars] at hw ⊢
    rw [lookup_append_out Bs vars _ (by
      rw [hk]
      intro hc
      refine (hmem y hy).2 ?_
      rw [hps]
      simp only [param_ids, param_ids_append, List.mem_cons, List.mem_append] at hc ⊢
      tauto)]
    exact hw
  · split at h
    swap
    · cases h
    next qs R hl =>
    obtain ⟨B, hB, he⟩ := any_some h
    have he := exprEq_eq _ _ _ he
    have hps : ps' = qs := by injection he with h1 _; exact h1.symm
    rw [← he]
    have L := liftPart_lifts (O := O) (P := P) hO hTW hl hB fun y hy hq =>
      (hmem y hy).2 (by rw [hps]; exact hq)
    have hV : Prims ((primVars Fs).filter fun x => !(param_ids ps').contains x) env :=
      fun y hy => hprims y (hmem y hy).1
    refine ⟨fuel, ?_⟩
    rw [Inox.FMono.ftruth_forall]
    cases r with
    | false =>
      obtain ⟨ws, hws, m, hm⟩ := L.fails fuel env hV ht
      rw [← pht_capture (E := env) hO hTW] at hws
      exact (Inox.FLocal.asmC_false_iff hO).2 ⟨ws, hTW.wf (q := .params_have_types _ _ _ _) hws, hws,
        m, hm⟩
    | true =>
      refine (Inox.FLocal.asmC_true_iff hO).2 fun ws hws hns => ?_
      have hl := hTW.length_of_open hws
      refine L.holds fuel env hV ht ws ((open_iff hTW).1 hws) fun hp hk => hns hp ?_ hk
      exact bind_of_length _ _ (by rw [param_ids_length]; exact hl)

end

end Inox.Steps.Prenex
