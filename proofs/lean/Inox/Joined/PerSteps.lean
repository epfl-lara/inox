/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChainCodes
public import Inox.Joined.PerClass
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
# Values one step from values that are the same as functions

Where the classes go by results, a value is of a class if it is the same as itself as a function
(`PerS`). What a relation of values that applications keep (`Steps`) relates to such a value is one, too
(`per_moved`), and so is a function whose results are equivalent to those of such a function
(`selfT_of_ev_results`): no check of its body is needed.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program} {S : FnSpec O P}

/-- `Steps` whose relation is of admitted values, functions of what `S` asks if one side is, and relates
the elements of sets. -/
structure StepsTo (S : FnSpec O P) (R : Ty → Value → Value → Prop) : Prop extends Steps S R where
  sets : ∀ {T t xs t' ys}, ¬ foI P (.SetType T) →
    R (.SetType T) (.SetV t xs) (.SetV t' ys) → SetR (R T) xs ys
  tcv : ∀ {T a b}, R T a b → TCV O P T b
  adm : ∀ {Ts U f g}, R (.FunctionType Ts U) f g → S.adm (.FunctionType Ts U) f →
    S.adm (.FunctionType Ts U) g

/-- The values that `R` relates to two that are the same as functions. -/
def MovedRel (S : FnSpec O P) (R : Ty → Value → Value → Prop) (T : Ty) (b c : Value) : Prop :=
  ∃ a a', PerT S T a a' ∧ R T a b ∧ R T a' c

theorem relL_moved {R : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {as as' bs cs : List Value}, PerL S Ts as as' → TCVL O P Ts bs → TCVL O P Ts cs →
      List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) Ts (as.zip bs) →
      List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) Ts (as'.zip cs) →
      RelL (MovedRel S R) Ts bs cs
  | [], [], [], _, _, _, .nil, .nil, _, _ => trivial
  | [], _ :: _, _, _, _, h, _, _, _, _ | [], [], _ :: _, _, _, h, _, _, _, _ => by simp [PerL] at h
  | _ :: _, [], _, _, _, h, _, _, _, _ | _ :: _, _ :: _, [], _, _, h, _, _, _, _ => by simp [PerL] at h
  | _ :: _, _ :: _, _ :: _, _, _, h, .cons _ t1, .cons _ t2, h1, h2 => by
    simp only [List.zip_cons_cons, List.forall₂_cons] at h1 h2
    exact ⟨⟨_, _, h.1, h1.1, h2.1⟩, relL_moved h.2 t1 t2 h1.2 h2.2⟩

/-- **What a step relates to values that are the same as functions are the same as functions.** -/
theorem per_moved {R : Ty → Value → Value → Prop} (hR : StepsTo S R) {T : Ty} {a a' b c : Value}
    (h : PerT S T a a') (h1 : R T a b) (h2 : R T a' c) : PerT S T b c := by
  refine perT_coind (MovedRel S R) (fun _ _ _ ⟨_, _, _, h1, h2⟩ => ⟨hR.tcv h1, hR.tcv h2⟩)
    (fun T b c h => ?_) ⟨a, a', h, h1, h2⟩
  obtain ⟨a, a', h, h1, h2⟩ := h
  have tb := hR.tcv h1
  have tc := hR.tcv h2
  refine ⟨h.1, ?_⟩
  cases T
  case FunctionType Ts U =>
    obtain ⟨p1, p2, p⟩ := perT_fn h
    simp only [PerF]
    refine ⟨hR.adm h1 p1, hR.adm h2 p2, fun xs ys hl => ?_⟩
    have hl := perL_iff_relL.2 hl
    have hx := perL_tcvl hl
    have hy := perL_tcvl_right hl
    obtain ⟨p0, p1, p2⟩ := p xs ys hl
    refine ⟨fun ht => ?_, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨n, r, hr⟩ := p0 ht
      obtain ⟨m, s, hs, -⟩ := hR.app h1 hx hr
      exact ⟨m, s, hs⟩
    · obtain ⟨n1, r1, hr1, e1⟩ := hR.app (hR.symm h1) hx hr
      obtain ⟨m1, s1, hs1, e⟩ := p1 n1 r1 hr1
      obtain ⟨m, s, hs, e2⟩ := hR.app h2 hy hs1
      exact ⟨m, s, hs, r1, s1, e, hR.symm e1, e2⟩
    · obtain ⟨m1, s1, hs1, e2⟩ := hR.app (hR.symm h2) hy hs
      obtain ⟨n1, r1, hr1, e⟩ := p2 m1 s1 hs1
      obtain ⟨n, r, hr, e1⟩ := hR.app h1 hx hr1
      exact ⟨n, r, hr, r1, s1, e, e1, hR.symm e2⟩
  case TupleType Ts =>
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := perT_tuple.1 h
    simp only [PerF]
    cases tb with
    | base h => simp [baseV] at h
    | tuple tb =>
    cases tc with
    | base h => simp [baseV] at h
    | tuple tc => exact ⟨_, _, rfl, rfl, relL_moved hl tb tc (hR.tuple h1) (hR.tuple h2)⟩
  case ADTType s tps =>
    simp only [PerF]
    rcases (em (foI P (.ADTType s tps))).symm with hf | hf
    · obtain ⟨hp, c, xs, ys, Fs, rfl, rfl, hF, hl⟩ := (perT_adt hf).1 h
      cases tb with
      | base h => simp [baseV] at h
      | adt hF1 tb _ hta1 =>
      cases tc with
      | base h => simp [baseV] at h
      | adt hF2 tc _ hta2 =>
      cases hta1; cases hta2
      obtain ⟨rfl, e1⟩ := hR.adt hf hp h1 hF
      obtain ⟨rfl, e2⟩ := hR.adt hf hp h2 hF
      rw [hF] at hF1 hF2
      cases hF1; cases hF2
      exact .inr ⟨hf, _, _, _, _, rfl, rfl, hF, relL_moved hl tb tc e1 e2⟩
    · have h := perT_foI hf (fun _ h => by cases h) h
      exact .inl ⟨hf, tcv_valTy tb, tcv_valTy tc,
        (hR.fo hf (tcv_valTy h.1.1) (tcv_valTy tb) h1).symm.trans
          (h.2.trans (hR.fo hf (tcv_valTy h.1.2) (tcv_valTy tc) h2))⟩
  case SetType T =>
    simp only [PerF]
    rcases (em (foI P (.SetType T))).symm with hf | hf
    · obtain ⟨-, -, t1, xs, t2, ys, rfl, rfl, hs⟩ := (perT_set hf).1 h
      obtain ⟨t3, zs, rfl, -⟩ := tcv_set tb
      obtain ⟨t4, ws, rfl, -⟩ := tcv_set tc
      refine .inr ⟨hf, t3, zs, t4, ws, rfl, rfl, setR_comp (R1 := R T)
        (R2 := fun x z => ∃ y, PerT S T x y ∧ R T y z) (fun _ x _ h ⟨y, h', h''⟩ => ⟨x, y, h', hR.symm h, h''⟩)
        (hR.sets hf (hR.symm h1)) (setR_comp (fun _ y _ h h' => ⟨y, h, h'⟩) hs (hR.sets hf h2))⟩
    · have h := perT_foI hf (fun _ h => by cases h) h
      exact .inl ⟨hf, tcv_valTy tb, tcv_valTy tc,
        (hR.fo hf (tcv_valTy h.1.1) (tcv_valTy tb) h1).symm.trans
          (h.2.trans (hR.fo hf (tcv_valTy h.1.2) (tcv_valTy tc) h2))⟩
  case MapType K V =>
    simp only [PerF]
    rcases (em (foI P (.MapType K V))).symm with hf | hf
    · obtain ⟨-, hp, hK, k1, t1, xs, d, k2, t2, ys, d', rfl, rfl, hd, hok, hc⟩ := (perT_map hf).1 h
      have hKc := (perTy_rk_map hp (perFo_false hf)).2.2.2
      have hKp := perFo_key hK hKc
      obtain ⟨k3, t3, zs, e, rfl, -, -, s1, s2⟩ := tcv_map tb
      obtain ⟨k4, t4, ws, e', rfl, -, -, s3, s4⟩ := tcv_map tc
      obtain ⟨r1, c1⟩ := hR.map hf hp hKp (hR.symm h1)
      obtain ⟨r2, c2⟩ := hR.map hf hp hKp h2
      refine .inr ⟨hf, hK, hKc, k3, t3, zs, e, k4, t4, ws, e', rfl, rfl, ⟨d, d', hd, hR.symm r1, r2⟩,
        ⟨⟨s1, s3⟩, s2, s4⟩, fun κ => ?_⟩
      refine relC_comp (R1 := R) (R2 := fun T x z => ∃ y, PerT S T x y ∧ R T y z) (R3 := MovedRel S R)
        (fun _ x _ h ⟨y, h', h''⟩ => ⟨x, y, h', hR.symm h, h''⟩) r1 ⟨d', hd, r2⟩
        (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hKp (c1 κ) ?_
      exact relC_comp (R1 := PerT S) (R2 := R) (fun _ y _ h h' => ⟨y, h, h'⟩) hd r2
        (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hKp (hc κ) (c2 κ)
    · have h := perT_foI hf (fun _ h => by cases h) h
      exact .inl ⟨hf, tcv_valTy tb, tcv_valTy tc,
        (hR.fo hf (tcv_valTy h.1.1) (tcv_valTy tb) h1).symm.trans
          (h.2.trans (hR.fo hf (tcv_valTy h.1.2) (tcv_valTy tc) h2))⟩
  all_goals
    have h := ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)).1 h).2
    simp only [PerF]
    exact ⟨h.1, tcv_valTy tb, tcv_valTy tc, (hR.fo (perFo_foI h.1) h.2.1 (tcv_valTy tb) h1).symm.trans
      (h.2.2.2.trans (hR.fo (perFo_foI h.1) h.2.2.1 (tcv_valTy tc) h2))⟩

theorem forall2_evA {A : Ask} : ∀ {Ts : List Ty} {xs ys : List Value}, TCVLA A P Ts xs → TCVLA A P Ts ys →
    Inox.Equivalent.EVs xs ys →
    List.Forall₂ (fun T (p : Value × Value) =>
      TCVA A P T p.1 ∧ TCVA A P T p.2 ∧ Inox.Equivalent.EV p.1 p.2) Ts (xs.zip ys)
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp h
    exact .cons ⟨h1, h2, h⟩ (forall2_evA t1 t2 t)

/-- The elements of equivalent sets of admitted values are related by their equivalence. -/
theorem setR_evA {A : Ask} {T : Ty} : ∀ {xs ys : List Value}, (∀ x ∈ xs, TCVA A P T x) →
    (∀ y ∈ ys, TCVA A P T y) → Inox.Equivalent.EVs xs ys →
    SetR (fun a b => TCVA A P T a ∧ TCVA A P T b ∧ Inox.Equivalent.EV a b) xs ys
  | [], [], _, _, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
    replace h : equiv_values _ _ = true := h
    simp at h
  | x :: xs, y :: ys, h1, h2, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp h
    have hr := setR_evA (fun x h => h1 x (.tail _ h)) (fun y h => h2 y (.tail _ h)) t
    have h0 := And.intro (h1 x (.head _)) (And.intro (h2 y (.head _)) h)
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, .head _, h0⟩
      · obtain ⟨b, hb, h⟩ := hr.1 a ha
        exact ⟨b, .tail _ hb, h⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨x, .head _, h0⟩
      · obtain ⟨a, ha, h⟩ := hr.2 b hb
        exact ⟨a, .tail _ ha, h⟩

/-- Equivalence of admitted values is a step. -/
theorem stepsTo_ev [KeepsAdmitted O P] (hO : Runs O P) (lo : Ty → Bool) :
    StepsTo (fnSpecL lo O P) fun T a b => TCV O P T a ∧ TCV O P T b ∧ Inox.Equivalent.EV a b := by
  have hsets : ∀ {T t xs t' ys}, (TCV O P (.SetType T) (.SetV t xs) ∧ TCV O P (.SetType T) (.SetV t' ys) ∧
      Inox.Equivalent.EV (.SetV t xs) (.SetV t' ys)) →
      SetR (fun a b => TCV O P T a ∧ TCV O P T b ∧ Inox.Equivalent.EV a b) xs ys := fun ⟨h1, h2, h⟩ => by
    obtain ⟨_, _, e1, hx⟩ := tcv_set h1
    obtain ⟨_, _, e2, hy⟩ := tcv_set h2
    cases e1; cases e2
    obtain ⟨_, _, e, -, h⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    exact setR_evA hx.1 hy.1 h
  refine ⟨⟨fun h => ⟨h.2.1, h.1, Inox.Equivalent.eqv_symm h.2.2⟩, fun h => ?_, fun hf _ h hF => ?_,
      fun _ _ hK h => ?_, fun _ h => setR_imp (fun _ _ h => .inl h) (hsets h), fun hT _ _ h => canonD_ev (foVal_of_tcv h.1 hT.1) h.2.2, fun h hx hr => ?_⟩,
    fun _ h => hsets h, fun h => h.2.1, fun h hf => ⟨hf.1, hf.2.1, h.2.1⟩⟩
  · obtain ⟨h1, h2, h⟩ := h
    cases h1 with
    | base h => simp [baseV] at h
    | tuple h1 =>
    cases h2 with
    | base h => simp [baseV] at h
    | tuple h2 =>
    obtain ⟨_, e, h'⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    exact forall2_evA h1 h2 h'
  · obtain ⟨h1, h2, h⟩ := h
    obtain ⟨_, e, h'⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [Value.ADTV.injEq] at e
    obtain ⟨rfl, -, rfl⟩ := e
    cases h1 with
    | base h => simp [baseV] at h
    | adt hF1 k1 _ _ =>
    cases h2 with
    | base h => simp [baseV] at h
    | adt hF2 k2 _ _ =>
    rw [hF] at hF1 hF2
    cases hF1; cases hF2
    exact ⟨rfl, forall2_evA k1 k2 h'⟩
  · obtain ⟨h1, h2, h⟩ := h
    obtain ⟨_, _, _, _, e1, hx, hd, -⟩ := tcv_map h1
    obtain ⟨_, _, _, _, e2, hy, hd', -⟩ := tcv_map h2
    cases e1; cases e2
    obtain ⟨_, _, _, _, e, -, -, hm, hdd⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    exact ⟨⟨hd, hd', hdd⟩, fun κ => .inl (relM_cls κ (em_rel hK hx hy hm))⟩
  · obtain ⟨b, hb, hab⟩ := (hO.ev h.2.2 (Inox.Equivalent.values_refl' _)).ok hr
    exact ⟨_, b, hb, tcva_apply (fun _ => tcva_eval_at hO.rest hO.mono _) h.1 hx hr,
      tcva_apply (fun _ => tcva_eval_at hO.rest hO.mono _) h.2.1 hx hb, hab⟩

/-- **A function whose results are equivalent to those of a value of a class is of one.** -/
theorem selfT_of_ev_results [ByResults] [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {Ts : List Ty} {U : Ty} {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f)
    (hg : TCV O P (.FunctionType Ts U) g)
    (h1 : ∀ {n : Int} {xs : List Value} {r : Value}, TCVL O P Ts xs →
      apply O P true n f xs = .Ok r → ∃ m r', apply O P true m g xs = .Ok r' ∧ Inox.Equivalent.EV r r')
    (h2 : ∀ {n : Int} {xs : List Value} {r : Value}, TCVL O P Ts xs →
      apply O P true n g xs = .Ok r → ∃ m r', apply O P true m f xs = .Ok r' ∧ Inox.Equivalent.EV r r') :
    SelfT O P (.FunctionType Ts U) g := by
  refine selfT_of_tcv hg fun on => ?_
  have hRun : Runs O P := runs_of_sound hO hTW
  have hT := (hf.per on).1
  obtain ⟨p1, -, p⟩ := perT_fn (hf.per on)
  have tr := fun {n : Int} {f : Value} {xs : List Value} {r : Value} (hf : TCV O P (.FunctionType Ts U) f)
      (hx : TCVL O P Ts xs) (hr : apply O P true n f xs = .Ok r) =>
    tcva_apply (fun _ => tcva_eval_at hRun.rest hRun.mono _) hf hx hr
  have ad : (fnSpec O P).adm (.FunctionType Ts U) g := ⟨p1.1, p1.2.1, hg⟩
  refine perT_fn_intro hT ad ad fun xs ys hl => ?_
  have hx := perL_tcvl hl
  have hy := perL_tcvl_right hl
  obtain ⟨p0, p1, p2⟩ := p xs ys hl
  have hs := stepsTo_ev hRun ByResults.looseT
  refine ⟨fun ht => ?_, fun n r hr => ?_, fun m s hs' => ?_⟩
  · obtain ⟨n, r, hr⟩ := p0 ht
    obtain ⟨m, s, hs, -⟩ := h1 hx hr
    exact ⟨m, s, hs⟩
  · obtain ⟨n1, r1, hr1, e1⟩ := h2 hx hr
    obtain ⟨m1, s1, hs1, e⟩ := p1 n1 r1 hr1
    obtain ⟨m, s, hs', e2⟩ := h1 hy hs1
    exact ⟨m, s, hs', per_moved hs e ⟨tr hf.1 hx hr1, tr hg hx hr, Inox.Equivalent.eqv_symm e1⟩
      ⟨tr hf.1 hy hs1, tr hg hy hs', e2⟩⟩
  · obtain ⟨m1, s1, hs1, e2⟩ := h2 hy hs'
    obtain ⟨n1, r1, hr1, e⟩ := p2 m1 s1 hs1
    obtain ⟨n, r, hr, e1⟩ := h1 hx hr1
    exact ⟨n, r, hr, per_moved hs e ⟨tr hf.1 hx hr1, tr hg hx hr, e1⟩
      ⟨tr hf.1 hy hs1, tr hg hy hs', Inox.Equivalent.eqv_symm e2⟩⟩

end Inox.Joined
