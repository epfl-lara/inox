/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtFo
public import Inox.Joined.CmpSet
public import Inox.Lowered.EqKinds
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
# Extensional equality at tuples and datatypes with function values

Extensional equality of two function values of a type of `extTy` is the equality of their codes
(`Inox/Joined/ClassKinds.lean`), and that of two values of a first-order type is the equality of the semantics
(`ext_canonD`), which the lowering keeps (`eqK_of`). A tuple, and a construction of a datatype
without an equality of its own, are extensionally equal to another where their components are, and
a set where each has the elements of the other.
So wherever a type is made of these (`xk`), two of its values are extensionally equal exactly
when the query finds the values that they are lowered to equal (`xk_ext`): the query compares
the codes of the function values in them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

theorem ext_member_iff {O : Oracle} {P : Program} {xs : List Value} {v : Value} :
    ext_member O P xs v = true ↔ ∃ w ∈ xs, O.ext_equal P v w = true := by
  induction xs with
  | nil => simp [ext_member]
  | cons x rest ih => simp only [ext_member, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

theorem ext_subset_iff {O : Oracle} {P : Program} {xs ys : List Value} :
    ext_subset O P xs ys = true ↔ ∀ v ∈ xs, ext_member O P ys v = true := by
  induction xs with
  | nil => simp [ext_subset]
  | cons x rest ih => simp only [ext_subset, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

section
variable {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {P Q : Program} {E : Id → Bool}
  {br : ByResults} {Fn : Id → Ty → Bool} {D : Id → Id → List Ty → Bool}
  {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes} (hKF : KindsFn K.kinds)
  (hD : ∀ i s tps, D i s tps = true → xSort P E Fn D K.kinds s tps = true)
  (hrep : ∀ c, sort_equality P c = none → ∀ tps vs, C.rep c tps vs = vs)
  (hInj : ∀ c d tps tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hQe : ∀ c, sort_equality Q c = none)
  (hEq : ∀ k, eqLK E E k = true → ∀ {m : Int} {a a' b b' : Value} {r : Bool},
    VH K.kinds Cd K C k a a' CT → VH K.kinds Cd K C k b b' CT → O.value_eq P m a b = .Ok r →
      O.value_eq Q m a' b' = .Ok r)
  (hFn : ∀ g U v w v' w', Fn g U = true → CVal O P U v → CVal O P U w →
    VK K C (.code g) v v' CT → VK K C (.code g) w w' CT →
    ∃ i j : Int, v' = .IntV i ∧ w' = .IntV j ∧ (O.ext_equal P v w = true ↔ i = j))
include hO hEC

/-- At first-order types, the equality of the semantics is the extensional one. -/
theorem ext_value_eq {U : Ty} {v w : Value} {m : Int} (hT : FoTy P U) (hv : TCV O P U v)
    (hw : TCV O P U w) : O.value_eq P m v w = .Ok (O.ext_equal P v w) := by
  have h1 := tcv_valTy hv
  have h2 := tcv_valTy hw
  rw [value_eq_canonD hO.toSoundRest hT h1 h2]
  have := ext_canonD hO hEC (max (sizeOf v) (sizeOf w) + 1) U v w (by omega) (by omega) hT h1 h2
  cases h : O.ext_equal P v w <;> simp_all

omit hEC in
theorem contains_total {v : Value} {m : Int} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ b, O.value_eq Q m x v = .Ok b) → ∃ b, O.set_contains Q m xs v = .Ok b
  | [], _ => ⟨false, by rw [hO.set_contains]⟩
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := h x (.head _)
    obtain ⟨c, hc⟩ := contains_total fun y hy => h y (.tail _ hy)
    rw [hO.set_contains]; dsimp only; rw [hb]; dsimp only; rw [hc]
    split <;> exact ⟨_, rfl⟩

omit hEC in
/-- The query finds a lowered value in a lowered set where one of the elements of the set is
extensionally equal to the value, if it compares the lowered elements with it as this. -/
theorem contains_ext {R : Value → Value → Prop} {m : Int} {ys ys' : List Value} {x x' : Value}
    (hy : Pm R ys ys')
    (H : ∀ y ∈ ys, ∀ y', R y y' → O.value_eq Q m y' x' = .Ok (O.ext_equal P x y)) :
    O.set_contains Q m ys' x' = .Ok (ext_member O P ys x) := by
  obtain ⟨b, hb⟩ := contains_total hO (Q := Q) (m := m) (v := x') (xs := ys') fun y' hy' => by
    obtain ⟨y, hym, hyy⟩ := hy.2 y' hy'
    exact ⟨_, H y hym y' hyy⟩
  obtain ⟨h1, h2⟩ := contains_inv hO.toSoundRest hb
  rw [hb]; congr 1
  rw [Bool.eq_iff_iff, ext_member_iff]
  constructor
  · intro hbt
    obtain ⟨y', hym', he⟩ := h1 hbt
    obtain ⟨y, hym, hyy⟩ := hy.2 y' hym'
    rw [H y hym y' hyy] at he
    exact ⟨y, hym, Result.Ok.inj he⟩
  · rintro ⟨y, hym, he⟩
    obtain ⟨y', hym', hyy⟩ := hy.1 y hym
    by_contra hbf
    have h3 := h2 (by simpa using hbf) y' hym'
    rw [H y hym y' hyy, he] at h3; cases h3

omit hEC in
/-- The query finds that lowered sets are included where the extensional equality of their elements
says so, if it compares the lowered elements as it. -/
theorem subset_ext {R : Value → Value → Prop} {m : Int} {xs ys xs' ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys')
    (H : ∀ x ∈ xs, ∀ y ∈ ys, ∀ x' y', R x x' → R y y' →
      O.value_eq Q m y' x' = .Ok (O.ext_equal P x y)) :
    O.subset Q m xs' ys' = .Ok (ext_subset O P xs ys) := by
  have hc : ∀ x ∈ xs, ∀ x', R x x' → O.set_contains Q m ys' x' = .Ok (ext_member O P ys x) :=
    fun x hxm x' hxx => contains_ext hO hy fun y hym y' hyy => H x hxm y hym x' y' hxx hyy
  rw [subset_of_ok hO.toSoundRest fun x' hx' =>
    let ⟨x, hxm, hxx⟩ := hx.2 x' hx'; ⟨_, hc x hxm x' hxx⟩]
  classical
  congr 1
  cases hs : ext_subset O P xs ys with
  | true =>
    refine decide_eq_true fun x' hxm' => ?_
    obtain ⟨x, hxm, hxx⟩ := hx.2 x' hxm'
    rw [hc x hxm x' hxx, ext_subset_iff.mp hs x hxm]
  | false =>
    have hne : ¬ ∀ x ∈ xs, ext_member O P ys x = true := fun h => by
      rw [ext_subset_iff.mpr h] at hs; cases hs
    simp only [not_forall] at hne
    obtain ⟨x, hxm, hf⟩ := hne
    obtain ⟨x', hxm', hxx⟩ := hx.1 x hxm
    refine decide_eq_false fun h => hf ?_
    have := h x' hxm'
    rwa [hc x hxm x' hxx, Result.Ok.injEq] at this

include hEq in
/-- `xk_ext_both` for values of first-order types. -/
theorem fo_ext_both {k : LK} {U : Ty} {v w v' w' : Value} {m : Int} (hk : eqLK E E k = true)
    (hT : FoTy P U) (tv : TCV O P U v) (tw : TCV O P U w) (hv : Has K.kinds Cd k v)
    (hw : Has K.kinds Cd k w) (rv : VK K C k v v' CT) (rw' : VK K C k w w' CT) :
    O.value_eq Q m v' w' = .Ok (O.ext_equal P v w) ∧
      O.value_eq Q m w' v' = .Ok (O.ext_equal P v w) ∧ O.ext_equal P w v = O.ext_equal P v w := by
  have h1 := ext_value_eq hO hEC (m := m) hT tv tw
  have h2 := ext_value_eq hO hEC (m := m) hT tw tv
  have hs : O.ext_equal P w v = O.ext_equal P v w := by
    rw [value_eq_canonD hO.toSoundRest hT (tcv_valTy tv) (tcv_valTy tw)] at h1
    rw [value_eq_canonD hO.toSoundRest hT (tcv_valTy tw) (tcv_valTy tv)] at h2
    rw [← Result.Ok.inj h1, ← Result.Ok.inj h2]
    exact decide_eq_decide.mpr eq_comm
  exact ⟨hEq k hk ⟨hv, rv⟩ ⟨hw, rw'⟩ h1, hEq k hk ⟨hw, rw'⟩ ⟨hv, rv⟩ (hs ▸ h2), hs⟩

include hKF hD hrep hInj hQe hEq hFn

/-- Two values of kinds and types of `xk` are extensionally equal, in either order, exactly when
the values that they are lowered to are equal in the query, in either order. -/
theorem xk_ext_both : ∀ (n : Nat) (k : LK) (U : Ty) (v w v' w' : Value) (m : Int), sizeOf v < n →
    xk (pCs P) (pSs P) E Fn D k U = true → CVal O P U v → CVal O P U w → Has K.kinds Cd k v →
    Has K.kinds Cd k w → VK K C k v v' CT → VK K C k w w' CT →
    O.value_eq Q m v' w' = .Ok (O.ext_equal P v w) ∧
      O.value_eq Q m w' v' = .Ok (O.ext_equal P v w) ∧ O.ext_equal P w v = O.ext_equal P v w := by
  intro n
  induction n with
  | zero => intro k U v w v' w' m h; omega
  | succ n ih =>
    have hl : ∀ (m : Int) (ks : List LK) (Us : List Ty) (vs ws vs' ws' : List Value),
        (∀ v ∈ vs, sizeOf v < n) → xks (pCs P) (pSs P) E Fn D ks Us = true →
        CVals O P Us vs → CVals O P Us ws → Has K.kinds Cd (.tuple ks) (.TupleV vs) →
        Has K.kinds Cd (.tuple ks) (.TupleV ws) → VKs K C ks vs vs' CT → VKs K C ks ws ws' CT →
        O.values_eq Q m vs' ws' = .Ok (all_ext_equal O P vs ws) ∧
          O.values_eq Q m ws' vs' = .Ok (all_ext_equal O P vs ws) ∧
          all_ext_equal O P ws vs = all_ext_equal O P vs ws := by
      intro m ks
      induction ks with
      | nil =>
        intro Us vs ws vs' ws' _ _ _ _ h1 h2 r1 r2
        cases h1; cases h2
        cases vs' <;> cases ws' <;> simp only [VKs] at r1 r2
        rw [hO.values_eq]; exact ⟨rfl, rfl, rfl⟩
      | cons k ks ihs =>
        intro Us vs ws vs' ws' hs hx t1 t2 h1 h2 r1 r2
        cases Us with
        | nil => simp [xks] at hx
        | cons U Us =>
        cases h1 with
        | tupleCons h1 h1' =>
        cases h2 with
        | tupleCons h2 h2' =>
        obtain ⟨t1, t1'⟩ := vals_cons t1
        obtain ⟨t2, t2'⟩ := vals_cons t2
        cases vs' <;> simp only [VKs] at r1
        cases ws' <;> simp only [VKs] at r2
        simp only [xks, Bool.and_eq_true] at hx
        obtain ⟨e1, e2, e3⟩ := ih _ _ _ _ _ _ m (hs _ (.head _)) hx.1 t1 t2 h1 h2 r1.1 r2.1
        obtain ⟨f1, f2, f3⟩ :=
          ihs _ _ _ _ _ (fun v hv => hs v (.tail _ hv)) hx.2 t1' t2' h1' h2' r1.2 r2.2
        rw [hO.values_eq, hO.values_eq Q m (_ :: _) (_ :: _)]
        simp only [e1, e2, e3, f1, f2, f3, all_ext_equal]
        cases O.ext_equal P _ _ <;> simp
    intro k U v w v' w' m hs hx tv tw hv hw rv rw'
    have hfo : ∀ {k U}, (eqLK E E k && foTy (pSs P) (foSorts (pCs P) (pSs P)) U) = true →
        CVal O P U v → CVal O P U w → Has K.kinds Cd k v → Has K.kinds Cd k w → VK K C k v v' CT →
        VK K C k w w' CT → O.value_eq Q m v' w' = .Ok (O.ext_equal P v w) ∧
          O.value_eq Q m w' v' = .Ok (O.ext_equal P v w) ∧ O.ext_equal P w v = O.ext_equal P v w :=
      fun hx => by
        simp only [Bool.and_eq_true] at hx
        exact fun tv tw => fo_ext_both hO hEC hEq hx.1 hx.2 tv.1 tw.1
    unfold xk at hx
    split at hx
    · obtain ⟨i, j, rfl, rfl, h⟩ := hFn _ _ _ _ _ _ hx tv tw rv rw'
      obtain ⟨j', i', hj, hi, h'⟩ := hFn _ _ _ _ _ _ hx tw tv rw' rv
      cases hj; cases hi
      rw [hO.value_eq, hO.value_eq Q m (.IntV _) (.IntV _)]
      have hs : O.ext_equal P w v = O.ext_equal P v w := by
        rw [Bool.eq_iff_iff, h, h']; exact eq_comm
      refine ⟨?_, ?_, hs⟩
      · simp only [Result.Ok.injEq, Value.IntV.injEq]
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact h.symm
      · simp only [Result.Ok.injEq, Value.IntV.injEq]
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact eq_comm.trans h.symm
    · next ks Ts =>
      obtain ⟨vs, rfl, tv'⟩ := val_tuple tv
      obtain ⟨ws, rfl, tw'⟩ := val_tuple tw
      cases v' <;> simp only [VK] at rv
      cases w' <;> simp only [VK] at rw'
      rw [hO.value_eq, hO.value_eq Q m (.TupleV _) (.TupleV _), ext_rhs hEC, ext_rhs hEC]
      simp only [Oracle.rhsWith, all_ext_equal_with_answer]
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact hl m ks Ts vs ws _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx tv' tw'
        hv hw rv rw'
    · next i s tps =>
      simp only [Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · -- the constructions of a datatype
        have hf : ∀ {x x' : Value}, CVal O P (.ADTType s tps) x → Has K.kinds Cd (.data i) x →
            VK K C (.data i) x x' CT → ∃ c c' tps' xs xs' ks Fs, x = .ADTV c tps xs ∧
              x' = .ADTV c' tps' xs' ∧ K c tps = some c' ∧ sort_equality P c = none ∧
              K.kinds c tps = some (i, ks) ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
              xks (pCs P) (pSs P) E Fn D ks (erase_all Fs) = true ∧ CVals O P (erase_all Fs) xs ∧
              Has K.kinds Cd (.tuple ks) (.TupleV xs) ∧ VKs K C ks xs xs' CT := by
          intro x x' tx hx' rx
          obtain ⟨c, xs, Fs, rfl, hF, tx, -⟩ := val_adt tx
          cases hx' with
          | data hc hh _ =>
          rename_i ks _
          obtain ⟨c', tps', _, _, xs', rfl, hK, hc', hvs⟩ := vk_adt_iff.mp rx
          obtain rfl := hKF hc hc'
          rw [hc] at hc'
          cases hc'
          have hsc := hD _ _ _ hx
          simp only [xSort, List.all_eq_true] at hsc
          obtain ⟨c0, fs, hlk⟩ : ∃ c0 fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) := by
            unfold ctorTys at hF
            split at hF
            · next _ s1 fs _ _ _ _ h1 _ =>
              split at hF
              · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨_, _, h.1 ▸ h1⟩
              · cases hF
            · cases hF
          obtain ⟨hm, s1, fs1, he⟩ := Inox.Simplified.lookup_ctor_mem hlk
          cases he
          have hsc := hsc _ hm
          simp only [bne_self_eq_false, Bool.false_or, hc, hF, Bool.and_eq_true,
            Option.isNone_iff_eq_none] at hsc
          obtain ⟨hq, hxs⟩ := hsc
          rw [hrep c hq] at hvs
          exact ⟨_, _, _, _, _, _, _, rfl, rfl, hK, hq, hc, hF, hxs, tx, hh, hvs⟩
        obtain ⟨c, c', tps1, vs, vs', ks, Fs, rfl, rfl, hK, hq, hc, hF, hxs, tv, hv, rv⟩ := hf tv hv rv
        obtain ⟨d, d', tps2, ws, ws', ks2, Fs2, rfl, rfl, hK2, hq2, hc2, hF2, hxs2, tw, hw, rw'⟩ :=
          hf tw hw rw'
        rw [hO.value_eq, hO.value_eq Q m (.ADTV _ _ _) (.ADTV _ _ _), ext_rhs hEC, ext_rhs hEC]
        simp only [Oracle.rhsWith, all_ext_equal_with_answer, hQe, hq, hq2]
        by_cases hcd : c = d
        · subst hcd
          rw [hK] at hK2; cases hK2
          rw [hc] at hc2; cases hc2
          rw [hF] at hF2; cases hF2
          simp only [Value.ADTV.sizeOf_spec] at hs
          simp only [dite_true, decide_true, Bool.true_and]
          exact hl m ks _ vs ws _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hxs tv
            tw hv hw rv rw'
        · have : c' ≠ d' := fun h => hcd (hInj _ _ _ _ _ hK (h ▸ hK2))
          simp [this, hcd, Ne.symm hcd, Ne.symm this]
      · exact hfo (by simpa using hx) tv tw hv hw rv rw'
    · next A e T =>
      simp only [Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · -- the sets, each with the elements of the other
        obtain ⟨t, xs, rfl, tx, -, -⟩ := val_set tv
        obtain ⟨u, ys, rfl, ty, -, -⟩ := val_set tw
        cases v' <;> simp only [VK] at rv
        cases w' <;> simp only [VK] at rw'
        cases hv with
        | mset hv =>
        cases hw with
        | mset hw =>
        simp only [Value.SetV.sizeOf_spec] at hs
        have H := fun x hx' y hy x' y' rx ry => ih e T x y x' y' m
          (by have := List.sizeOf_lt_of_mem hx'; omega) hx (tx x hx') (ty y hy) (hv x hx') (hw y hy) rx ry
        have h1 := subset_ext hO (P := P) (Q := Q) (m := m) rv rw'
          fun x hx' y hy x' y' rx ry => (H x hx' y hy x' y' rx ry).2.1
        have h2 := subset_ext hO (P := P) (Q := Q) (m := m) rw' rv
          fun y hy x hx' y' x' ry rx => by
            obtain ⟨h1, -, h3⟩ := H x hx' y hy x' y' rx ry
            rw [h1, h3]
        rw [hO.value_eq, hO.value_eq Q m (.SetV _ _) (.SetV _ _), ext_rhs hEC, ext_rhs hEC]
        simp only [Oracle.rhsWith, ext_subset_with_answer, h1, h2]
        cases ext_subset O P xs ys <;> cases ext_subset O P ys xs <;> simp
      · exact hfo hx tv tw hv hw rv rw'
    · exact hfo hx tv tw hv hw rv rw'

/-- Two values of kinds and types of `xk` are extensionally equal exactly when the values that they
are lowered to are equal in the query. -/
theorem xk_ext (n : Nat) (k : LK) (U : Ty) (v w v' w' : Value) (m : Int) (hs : sizeOf v < n)
    (hx : xk (pCs P) (pSs P) E Fn D k U = true) (tv : CVal O P U v) (tw : CVal O P U w)
    (hv : Has K.kinds Cd k v) (hw : Has K.kinds Cd k w) (rv : VK K C k v v' CT)
    (rw' : VK K C k w w' CT) : O.value_eq Q m v' w' = .Ok (O.ext_equal P v w) :=
  (xk_ext_both hO hEC hKF hD hrep hInj hQe hEq hFn n k U v w v' w' m hs hx tv tw hv hw rv rw').1

/-- `xk_ext_both` for the elements of sets of a kind and a type of `xk`. -/
theorem xk_ext_elem {A : Option Ty} {k : LK} {T : Ty} {v w v' w' : Value} {m : Int}
    (hx : xk (pCs P) (pSs P) E Fn D (.mset A k) (.SetType T) = true) (tv : CVal O P T v)
    (tw : CVal O P T w) (hv : Has K.kinds Cd k v) (hw : Has K.kinds Cd k w) (rv : VK K C k v v' CT)
    (rw' : VK K C k w w' CT) : O.value_eq Q m v' w' = .Ok (O.ext_equal P v w) ∧
      O.value_eq Q m w' v' = .Ok (O.ext_equal P v w) ∧ O.ext_equal P w v = O.ext_equal P v w := by
  unfold xk at hx
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
  rcases hx with hx | ⟨hk, hT⟩
  · exact xk_ext_both hO hEC hKF hD hrep hInj hQe hEq hFn _ k T v w v' w' m (Nat.lt_succ_self _) hx tv tw hv
      hw rv rw'
  · exact fo_ext_both hO hEC hEq (clK_eqLK hk)
      (by simpa only [FoTy, foTy] using hT) tv.1 tw.1 hv hw rv rw'

end

end Inox.Joined
