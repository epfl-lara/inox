/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.FpToInt
public import Inox.TypedTerms.PredKinds
public import Inox.TypedTerms.Clauses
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
# The typing of values without parts

The values of the input that have no others in them are typed where they are of the range of their
type (`leafAlts_ok`): every value of the query of the sort that reals, strings, characters, the unit,
signed bit-vectors and uninterpreted sorts are lowered to is the lowering of one of them, and the bits
that floating-point numbers and rounding modes are lowered to are those of one where they are not of a
NaN other than the one of the semantics, or beyond the codes of the modes.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-- The conditions under which the bits `z` of a floating-point number of `e` and `s` bits may be those
of a NaN other than that of the semantics: they are above those of an infinity, of either sign. -/
def nanConds (e s : Int) (z : SmtTerm) : List SmtTerm :=
  let inf := fp_max_exp e * pow2 (s - 1)
  let sgn := pow2 (e + s - 1)
  let lit := SmtTerm.Binary (e + s)
  [.and (.not (.eq z (lit (fp_nan_bits e s)))) (.and (.bvugt z (lit inf)) (.bvugt (lit sgn) z)),
    .bvugt z (lit (sgn + inf))]

/-- The conditions under which `z`, a value of the type `A` of the query, may not be the lowering at
the kind `k` of a value of the type `T` of the input, for the types of values without parts. -/
def leafAlts (D : List Data) (z : SmtTerm) (k : LK) (T A : Ty) : List (List SmtTerm) :=
  match T, A with
  | .RealType, .RealType => if Sub .real k then [[]] else []
  | .StringType, .StringType => if Sub .str k then [[]] else []
  | .CharType, .BVType false w => if w = 16 ∧ Sub .char k = true then [[]] else []
  | .UnitType, .TupleType [] => if Sub .unit k then [[]] else []
  | .BVType true w, .BVType false w' => if w = w' ∧ Sub (.sbv w) k = true then [[]] else []
  | .FPType e s, .BVType false w =>
    if (1 ≤ e ∧ 2 ≤ s) ∧ w = e + s ∧ Sub (.fp e s) k = true then [nanConds e s z] else []
  | .RoundingModeType, .BVType false w =>
    if w = 3 ∧ Sub .rm k = true then [[.bvugt z (.Binary 3 4)]] else []
  | .TypeParameter x, .ADTType n [] => match (findData D n).map (·.ctors) with
    | some [(c, [(_, Ty.IntegerType)])] => if Sub (.wrap (x, c)) k then [[]] else []
    | _ => []
  | _, _ => []

theorem valid_chars_of : ∀ {cs : List Int}, (∀ c ∈ cs, 0 ≤ c ∧ c < 196608) → valid_chars cs = true
  | [], _ => rfl
  | c :: cs, h => by
    have := h c (.head _)
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨this.1, by omega⟩, valid_chars_of fun c hc => h c (.tail _ hc)⟩

/-- Bits that none of the conditions holds of are those of a floating-point number. -/
theorem fp_canonical_of {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (h0 : 0 ≤ x) (h1 : x < pow2 (e + s))
    (h2 : ¬ (x ≠ fp_nan_bits e s ∧ fp_max_exp e * pow2 (s - 1) < x ∧ x < pow2 (e + s - 1)))
    (h3 : ¬ pow2 (e + s - 1) + fp_max_exp e * pow2 (s - 1) < x) : x = fp_canonical e s x := by
  unfold fp_canonical
  split
  swap
  · rfl
  next hn =>
  by_contra hne
  simp only [fp_nan, fp_exp, fp_frac, Bool.and_eq_true, Bool.not_eq_true'] at hn
  obtain ⟨hq, hr⟩ := hn
  replace hq := of_decide_eq_true hq
  replace hr := of_decide_eq_false hr
  have h2 := fun h => h2 ⟨hne, h⟩
  clear hne
  have hP := FpRange.pow2_pos (s - 1)
  have hE := FpRange.pow2_pos e
  have hS : pow2 (e + s - 1) = pow2 e * pow2 (s - 1) := by
    rw [← FpRange.pow2_add (by omega) (by omega)]; congr 1; omega
  have hT := FpRange.pow2_sub_one (n := e + s) (by omega)
  simp only [fp_max_exp] at hq h2 h3
  rw [hS] at h2 h3 hT
  rw [hT] at h1
  clear hS hT
  generalize pow2 (s - 1) = p at *
  generalize pow2 e = E at *
  have hx := Int.emod_add_mul_ediv x p
  have hrp := Int.emod_nonneg x (Int.ne_of_gt hP)
  have hrm := Int.emod_lt_of_pos x hP
  generalize x % p = r at *
  have hq0 : 0 ≤ x / p := Int.ediv_nonneg h0 (Int.le_of_lt hP)
  have hq2 : x / p < 2 * E := Int.ediv_lt_of_lt_mul hP (by nlinarith)
  generalize x / p = q at *
  have hd := Int.emod_add_mul_ediv q E
  rw [hq] at hd
  have ht0 : 0 ≤ q / E := Int.ediv_nonneg hq0 (Int.le_of_lt hE)
  have ht2 : q / E < 2 := Int.ediv_lt_of_lt_mul hE (by nlinarith)
  have e1 : (E - 1) * p = E * p - p := by ring
  rw [e1] at h2 h3
  rcases (by omega : q / E = 0 ∨ q / E = 1) with ht | ht <;> rw [ht] at hd
  · have e2 : p * q = E * p - p := by rw [← hd]; ring
    exact h2 ⟨by omega, by omega⟩
  · have e2 : p * q = 2 * (E * p) - p := by rw [← hd]; ring
    exact h3 (by omega)

theorem rmCode_surj {x : Int} (h0 : 0 ≤ x) (h : ¬ 4 < x) : ∃ m, rmCode m = x := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl | rfl | rfl
  exacts [⟨.RNE, rfl⟩, ⟨.RNA, rfl⟩, ⟨.RTP, rfl⟩, ⟨.RTN, rfl⟩, ⟨.RTZ, rfl⟩]

variable [FunTyping] [FunCodes]

/-- A value of the query that none of the conditions holds of is the lowering of a value of the
type. -/
theorem leafAlts_ok {D : List Data} (hD : DataOk D) {O : Oracle} (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {P : Program} {tenv : List TypeBinding} {bs : List Binding} {K : CMap}
    {C : Codes} {M : SmtModel} {z : SmtTerm} {k : LK} {T A : Ty} {w : Value} {G : List SmtTerm}
    (hx : ∀ x, T = .TypeParameter x → lookup_type tenv x = none)
    (hw : HasV D w A) (he : __smtx_model_eval M z = trV D w) (hG : G ∈ leafAlts D z k T A) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v, O.has_type P (.Env tenv bs) v T = true ∧ ∀ CT, VK K C k v w CT := by
  unfold leafAlts at hG
  split at hG
  · split at hG
    · next hk =>
      cases w <;> try no_hasV hw
      simp only [HasV] at hw
      obtain ⟨q, rfl, rfl⟩ := hw
      have hr : RealOk q.num q.den := by
        refine ⟨by exact_mod_cast q.den_pos, ?_⟩
        have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
          unfold Inox.Semantics.abs; split <;> omega
        rw [ha, gcd_nat]; exact_mod_cast q.reduced
      refine .inr ⟨_, (has_type_prim hO hTW (by simp)).mpr ?_,
        fun CT => vk_sub hk ⟨⟨_, _, rfl, hr⟩, rfl⟩⟩
      have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
        unfold Inox.Semantics.abs; split <;> omega
      simp only [prim_has_type, ha, gcd_nat, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by exact_mod_cast q.den_pos, by exact_mod_cast q.reduced⟩
    · cases hG
  · split at hG
    · next hk =>
      cases w <;> try no_hasV hw
      simp only [HasV] at hw
      exact .inr ⟨_, (has_type_prim hO hTW (by simp)).mpr
        (by simpa only [prim_has_type] using valid_chars_of hw),
        fun CT => vk_sub hk ⟨⟨_, rfl, hw⟩, rfl⟩⟩
    · cases hG
  · split at hG
    · next h =>
      obtain ⟨rfl, hk⟩ := h
      cases w <;> try no_hasV hw
      simp only [HasV] at hw
      obtain ⟨rfl, rfl, -, h1, h2⟩ := hw
      exact .inr ⟨.CharV _, (has_type_prim hO hTW (by simp)).mpr
        (by simpa [prim_has_type] using ⟨h1, h2⟩),
        fun CT => vk_sub (k := .char) hk ⟨_, rfl, rfl, by decide, h1, h2⟩⟩
    · cases hG
  · split at hG
    · next hk =>
      cases w <;> try no_hasV hw
      next vs =>
      simp only [HasV] at hw
      cases vs with
      | nil => exact .inr ⟨.UnitV, (has_type_prim hO hTW (by simp)).mpr rfl,
          fun CT => vk_sub (k := .unit) hk ⟨rfl, rfl⟩⟩
      | cons => simp [HasVs] at hw
    · cases hG
  · split at hG
    · next h =>
      obtain ⟨rfl, hk⟩ := h
      cases w <;> try no_hasV hw
      simp only [HasV] at hw
      obtain ⟨rfl, rfl, h1, h2, h3⟩ := hw
      exact .inr ⟨.BVV true _ _, (has_type_prim hO hTW (by simp)).mpr
        (by simp [prim_has_type, pow2_toNat _ _ rfl, h2, h3]),
        fun CT => vk_sub (k := .sbv _) hk ⟨_, rfl, rfl, h1, h2, h3⟩⟩
    · cases hG
  · next e s wd =>
    split at hG
    · next h =>
      obtain ⟨⟨h1, h2⟩, rfl, hk⟩ := h
      cases w <;> try no_hasV hw
      next sg wd x =>
      simp only [HasV] at hw
      obtain ⟨rfl, rfl, h3, h4, h5⟩ := hw
      rw [← pow2_toNat _ _ rfl] at h5
      rw [List.mem_singleton.mp hG]
      by_cases c1 : x ≠ fp_nan_bits e s ∧ fp_max_exp e * pow2 (s - 1) < x ∧ x < pow2 (e + s - 1)
      · refine .inl ⟨_, .head _, ?_⟩
        simp [__smtx_model_eval, he, trV, __smtx_model_eval_eq, native_veq, __smtx_model_eval_not,
          native_not, __smtx_model_eval_and, native_and, __smtx_model_eval_bvugt, native_zlt, c1]
      by_cases c2 : pow2 (e + s - 1) + fp_max_exp e * pow2 (s - 1) < x
      · refine .inl ⟨_, .tail _ (.head _), ?_⟩
        simp [__smtx_model_eval, he, trV, __smtx_model_eval_bvugt, native_zlt, c2]
      refine .inr ⟨.FPV e s x, (has_type_prim hO hTW (by simp)).mpr ?_,
        fun CT => vk_sub (k := .fp e s) hk
          ⟨_, rfl, rfl, ⟨h4, by rwa [← pow2_toNat _ _ rfl]⟩, (fp_canonical_of h1 h2 h4 h5 c1 c2).symm⟩⟩
      simp only [prim_has_type, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h4, h5⟩, fp_canonical_of h1 h2 h4 h5 c1 c2⟩
    · cases hG
  · split at hG
    · next h =>
      obtain ⟨rfl, hk⟩ := h
      cases w <;> try no_hasV hw
      next sg wd x =>
      simp only [HasV] at hw
      obtain ⟨rfl, rfl, -, h4, -⟩ := hw
      rw [List.mem_singleton.mp hG]
      by_cases c1 : 4 < x
      · refine .inl ⟨_, .head _, ?_⟩
        simp [__smtx_model_eval, he, trV, __smtx_model_eval_bvugt, native_zlt, c1]
      · obtain ⟨m, rfl⟩ := rmCode_surj h4 c1
        exact .inr ⟨.RoundingModeV m, (has_type_prim hO hTW (by simp)).mpr rfl,
          fun CT => vk_sub (k := .rm) hk ⟨_, rfl, rfl⟩⟩
    · cases hG
  · next x n =>
    split at hG
    · next c f hfd =>
      split at hG
      · next hk =>
        obtain ⟨d, hfd, hcs⟩ := Option.map_eq_some_iff.mp hfd
        obtain ⟨hd, hdn⟩ := findData_spec hfd
        obtain ⟨c2, ws, d2, i2, fs2, rfl, hc2, hn2, hvs⟩ := hasV_data hw
        obtain ⟨hd2, hci2⟩ := findCtor_spec hc2
        have hdd : d2 = d := data_eq_of_name hD.nodup hd2 hd (hn2.trans hdn.symm)
        subst hdd
        have hm := List.mem_of_getElem? hci2
        rw [hcs, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨u, us, hu, hus, rfl⟩ := List.forall₂_cons_right_iff.mp hvs
        cases hus
        cases u <;> try no_hasV hu
        exact .inr ⟨.GenericV x _, (has_type_tparam_free hO hTW (env := .Env _ _) (hx x rfl)).mpr
          ⟨_, rfl⟩, fun CT => vk_sub (k := .wrap (x, c2)) hk ⟨_, _, rfl, rfl⟩⟩
      · cases hG
    · cases hG
  · cases hG

end Inox.TypedTerms
