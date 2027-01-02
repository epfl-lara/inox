/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollLow
public import Inox.PrimsDistinct
public import Inox.Joined.CollDistinct
public import Inox.Joined.MapRel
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
# Sets and maps of one class

Sets whose elements are matched, each with one of the other of the same class, are of one class
(`csame_set`), whatever functions the elements contain and in whatever order the sets list them.
So are maps of first-order keys that map each class of keys to values of one class (`csame_map`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Logos
open Inox.Equivalent (EV EVs)

/-- Each element of `xs` is one of `ys`, or the equality finds it the same as one of `ys`, where it has
no closures. -/
def CoversE (xs ys : List Value) : Prop := ∀ x ∈ xs, x ∈ ys ∨ ∃ y ∈ ys, CE x y

theorem CE.symm {x y : Value} (h : CE x y) : CE y x := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem CE.trans {x y z : Value} (h : CE x y) (h' : CE y z) : CE x z :=
  ⟨h.1.trans h'.1, h.2.1, h'.2.2⟩

theorem covers_of_mem {xs ys : List Value} (h : ∀ x ∈ xs, x ∈ ys) : CoversE xs ys :=
  fun x hx => .inl (h x hx)

theorem CoversE.trans {xs ys zs : List Value} (h : CoversE xs ys) (h' : CoversE ys zs) :
    CoversE xs zs := fun x hx => by
  rcases h x hx with hy | ⟨y, hy, he⟩
  · exact h' x hy
  · rcases h' y hy with hz | ⟨z, hz, he'⟩
    · exact .inr ⟨y, hz, he⟩
    · exact .inr ⟨z, hz, he.trans he'⟩

open Classical in
/-- The elements `xs`, with one of those without closures that the equality finds the same. -/
noncomputable def dedupV : List Value → List Value
  | [] => []
  | x :: xs => if ∃ y ∈ xs, CE x y then dedupV xs else x :: dedupV xs

theorem mem_of_dedup {a : Value} : ∀ {xs : List Value}, a ∈ dedupV xs → a ∈ xs
  | [], h => h
  | x :: xs, h => by
    rw [dedupV] at h
    split at h
    · exact .tail _ (mem_of_dedup h)
    · rcases List.mem_cons.mp h with rfl | h
      exacts [.head _, .tail _ (mem_of_dedup h)]

theorem covers_dedup : ∀ xs : List Value, CoversE xs (dedupV xs)
  | [] => fun _ h => absurd h List.not_mem_nil
  | x :: xs => fun a ha => by
    have ih := covers_dedup xs
    rw [dedupV]
    split
    · next h =>
      rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨y, hy, he⟩ := h
        rcases ih y hy with hz | ⟨z, hz, he'⟩
        exacts [.inr ⟨y, hz, he⟩, .inr ⟨z, hz, he.trans he'⟩]
      · exact ih a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact .inl (.head _)
      · exact (ih a ha).imp (.tail _) fun ⟨y, hy, he⟩ => ⟨y, .tail _ hy, he⟩

/-- The elements of `xs` are among those of `ys`, so they are where each is taken once. -/
theorem covers_dedups {xs ys : List Value} (h : ∀ x ∈ xs, x ∈ ys) : CoversE (dedupV xs) (dedupV ys) :=
  (covers_of_mem fun x hx => h x (mem_of_dedup hx)).trans (covers_dedup ys)

theorem ce_self_of_prim {x : Value} (h : eq_prim x = true) : CE x x := by
  refine ⟨rfl, ?_⟩
  cases x <;> simp_all [eq_prim, contains_function]

theorem dedupV_prims : ∀ xs : List Value, prims_distinct (dedupV xs) = true
  | [] => by simp [dedupV, prims_distinct]
  | x :: xs => by
    rw [dedupV]
    split
    · exact dedupV_prims xs
    · next h =>
      exact prims_distinct_cons (fun hp hm => h ⟨x, mem_of_dedup hm, ce_self_of_prim hp⟩)
        (dedupV_prims xs)

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {br : ByResults} {l : Leaf} {T : Ty}

theorem storedOk_dedup (xs : List Value) : storedOk T T (dedupV xs) = true := by
  simp [storedOk, dedupV_prims]

theorem dedupV_dist (hO : O.Sound) (hT : CmpTy (pCs P) (pSs P) T) : ∀ {xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → Dist O P (dedupV xs)
  | [], _ => by rw [dedupV]; exact dist_nil
  | x :: xs, hx => by
    have ih := dedupV_dist hO hT (xs := xs) fun y hy => hx y (.tail _ hy)
    rw [dedupV]
    split
    · exact ih
    · next h =>
      refine (dist_cons hO).mpr ⟨fun hc y hy hyc => ⟨0, ?_⟩, ih⟩
      have hy := mem_of_dedup hy
      rw [value_eq_cmp hO.toSoundRest hT (hx y (.tail _ hy)) (hx x (.head _)) (.inl (cfV_of_noClo hyc))]
      simp only [Result.Ok.injEq, decide_eq_false_iff_not]
      exact fun he => h ⟨y, hy, he.symm, hc, hyc⟩

theorem tre_of_all {xs : List Value} (h : ∀ x ∈ xs, TRq Ws P l T x x) : TREq Ws P l T xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem mem_zip_self {x : Value} : ∀ {xs : List Value}, x ∈ xs → (x, x) ∈ xs.zip xs
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_zip_self h)

/-- Sets of the same elements, up to those that the equality finds the same, are related. -/
theorem tr_set_mem (hT : CmpTy (pCs P) (pSs P) T) {t t' : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, TRq Ws P l T x x) (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true)
    (h : CoversE xs ys) (h' : CoversE ys xs) (h1 : storedOk T t xs = true)
    (h2 : storedOk T t' ys = true) : TRq Ws P l (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  .setS hT (valAll_iff.mpr fun x hm => tr_valTy (hx x hm)) (valAll_iff.mpr hy) (tre_of_all hx)
    ⟨fun x hm => (h x hm).elim (fun hy => ⟨x, hy, .inl (mem_zip_self hm)⟩)
        fun ⟨y, hy, he⟩ => ⟨y, hy, .inr he⟩,
      fun y hm => (h' y hm).elim (fun hx => ⟨y, hx, .inl (mem_zip_self hx)⟩)
        fun ⟨x, hx, he⟩ => ⟨x, hx, .inr he.symm⟩⟩ ⟨h1, h2⟩

/-- Values of a first-order type of `Both` are related both ways. -/
theorem Both.fo {A : Ask} (hm : Ws O) {a b : Value} (hT : ByResults.on → FoTy P T ∧ FoKeys P T) :
    Both Ws A P T a b → ∃ l : Leaf, LeafOks Ws A P l ∧ TRq Ws P l T a b ∧ TRq Ws P l T b a
  | .tr l hl h h' => ⟨l, hl, h, h'⟩
  | .per on h =>
    have h := h O hm
    have h1 := tcv_valTy (perT_tcvB h).1
    have h2 := tcv_valTy (perT_tcvB h).2
    have h3 := perT_foI_fo _ _ _ (hT on).1 (hT on).2 h
    ⟨_, leafOks_self, .perm (hT on).1 (hT on).2 h1 h2 h3, .perm (hT on).1 (hT on).2 h2 h1 h3.symm⟩

/-- Sets of values of a class, at a type of `perTy` where the classes go by results. -/
theorem selfT_set (hS : ByResults.on → perTy P (.SetType T) = true) {t : Ty} {xs : List Value}
    (h : ∀ x ∈ xs, SelfT O P T x) (hs : storedOk T t xs = true) (hd : Dist O P xs) :
    SelfT O P (.SetType T) (.SetV t xs) :=
  have ht : TCV O P (.SetType T) (.SetV t xs) :=
    .set (hA := ⟨hd⟩) (tcve_iff.2 fun x hm => (h x hm).1) hs
  ⟨ht, fun on _ hW => by
    obtain rfl := world_on on hW
    exact perS_set (hS on) ht fun x hm => (h x hm).2 on _ world_self⟩

theorem cstep_set_mem [EvalAdmits (.admitted O P) P] (hT : CmpTy (pCs P) (pSs P) T) (hS : ByResults.on → perTy P (.SetType T) = true) {t t' : Ty}
    {xs ys : List Value}
    (hx : ∀ x ∈ xs, SelfT O P T x) (hy : ∀ y ∈ ys, SelfT O P T y) (h : CoversE xs ys)
    (h' : CoversE ys xs) (h1 : storedOk T t xs = true) (h2 : storedOk T t' ys = true)
    (d1 : Dist O P xs) (d2 : Dist O P ys) :
    CStep O P (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  ⟨selfT_set hS hx h1 d1, selfT_set hS hy h2 d2,
    .inl (.tr _ leafOks_self
      (tr_set_mem hT (fun x hm => tcv_tr (hx x hm).1) (fun y hm => tcv_valTy (hy y hm).1) h h' h1 h2)
      (tr_set_mem hT (fun y hm => tcv_tr (hy y hm).1) (fun x hm => tcv_valTy (hx x hm).1) h' h h2 h1))⟩

/-- One element of a set replaced by one related to it. -/
theorem tr_set_head (hT : CmpTy (pCs P) (pSs P) T) {a b : Value} {xs : List Value}
    (hx : ∀ x ∈ xs, TRq Ws P l T x x) (ha : TRq Ws P l T a a) (hb : TRq Ws P l T b b) (h : TRq Ws P l T a b) :
    TRq Ws P l (.SetType T) (.SetV T (dedupV (a :: xs))) (.SetV T (dedupV (b :: xs))) := by
  have hv : ∀ {c}, TRq Ws P l T c c → valAll (pCs P) (pSs P) T (dedupV (c :: xs)) = true :=
    fun hc => valAll_iff.mpr fun x hm => by
      rcases List.mem_cons.mp (mem_of_dedup hm) with rfl | hm
      · exact tr_valTy hc
      · exact tr_valTy (hx x hm)
  have hce : ∀ {y}, CE a y ↔ CE b y := by
    have he := erel_of_tr h
    have hf := erel_contains_function he
    refine fun {y} => ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, hf ▸ h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, hf ▸ h2, h3⟩⟩
    · exact (erel_cf hT he (.inl (cfV_of_noClo h2))).symm.trans h1
    · exact (erel_cf hT he (.inr (cfV_of_noClo h2))).trans h1
  refine .setS hT (hv ha) (hv hb) (.cons h (tre_of_all hx)) ⟨fun x hm => ?_, fun y hm => ?_⟩
    ⟨storedOk_dedup _, storedOk_dedup _⟩
  · rcases List.mem_cons.mp (mem_of_dedup hm) with rfl | hm
    · rcases covers_dedup (b :: xs) b (.head _) with hy | ⟨y, hy, he⟩
      exacts [⟨b, hy, .inl (.head _)⟩, ⟨y, hy, .inr (hce.mpr he)⟩]
    · rcases covers_dedup (b :: xs) x (.tail _ hm) with hy | ⟨y, hy, he⟩
      exacts [⟨x, hy, .inl (.tail _ (mem_zip_self hm))⟩, ⟨y, hy, .inr he⟩]
  · rcases List.mem_cons.mp (mem_of_dedup hm) with rfl | hm
    · rcases covers_dedup (a :: xs) a (.head _) with hx | ⟨x, hx, he⟩
      exacts [⟨a, hx, .inl (.head _)⟩, ⟨x, hx, .inr (hce.mp he).symm⟩]
    · rcases covers_dedup (a :: xs) y (.tail _ hm) with hx | ⟨x, hx, he⟩
      exacts [⟨y, hx, .inl (.tail _ (mem_zip_self hm))⟩, ⟨x, hx, .inr he.symm⟩]

theorem evs_refl : ∀ xs : List Value, EVs xs xs
  | [] => by simp [EVs]
  | x :: xs => by
    have h := evs_refl xs
    simp only [EVs, equiv_values, Bool.and_eq_true] at h ⊢
    exact ⟨Inox.Equivalent.eqv_refl x, h⟩

/-- The equality finds equivalent values without closures the same as the same values. -/
theorem ce_of_ev [KeepsAdmitted O P] (hO : O.Sound) (hT : CmpTy (pCs P) (pSs P) T) {a b y : Value}
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (hy : valTy (pCs P) (pSs P) T y = true) (h : EV a b) (he : CE a y) : CE b y := by
  have hcb : contains_function b = false :=
    (Inox.Equivalent.contains_function_eqv h).symm.trans he.2.1
  refine ⟨Classical.byContradiction fun hne => ?_, hcb, he.2.2⟩
  have eq := fun {c} (hc : valTy (pCs P) (pSs P) T c = true) n => value_eq_cmp (n := n)
    hO.toSoundRest hT hy hc (.inl (cfV_of_noClo he.2.2))
  have hd : Dist O P [b, y] := (dist_cons hO).mpr ⟨fun _ z hz _ => by
    cases List.mem_singleton.mp hz
    exact ⟨0, by
      rw [eq hb]; simp only [Result.Ok.injEq, decide_eq_false_iff_not]; exact fun h => hne h.symm⟩,
    (dist_cons hO).mpr ⟨by simp, dist_nil⟩⟩
  have hev : EVs [b, y] [a, y] := by
    simp only [EVs, equiv_values, Bool.and_eq_true, Bool.and_true]
    exact ⟨Inox.Equivalent.eqv_symm h, Inox.Equivalent.eqv_refl y⟩
  obtain ⟨n, hn⟩ := ((dist_cons hO).mp (distinct_ev KeepsAdmitted.distinct hd hev)).1 he.2.1 y
    (.head _) he.2.2
  rw [eq ha] at hn
  simp only [Result.Ok.injEq, decide_eq_false_iff_not] at hn
  exact hn he.1.symm

theorem cstep_set_head [KeepsAdmitted O P] (hO : O.Sound) (hT : CmpTy (pCs P) (pSs P) T) (hS : ByResults.on → perTy P (.SetType T) = true) {a b : Value} {xs : List Value}
    (hx : ∀ x ∈ xs, SelfT O P T x) (h : CStep O P T a b) :
    CStep O P (.SetType T) (.SetV T (dedupV (a :: xs))) (.SetV T (dedupV (b :: xs))) := by
  obtain ⟨ha, hb, h⟩ := h
  have hs : ∀ {c}, SelfT O P T c → SelfT O P (.SetType T) (.SetV T (dedupV (c :: xs))) :=
    fun hc => by
      have hx : ∀ x ∈ _ :: xs, SelfT O P T x := List.forall_mem_cons.mpr ⟨hc, hx⟩
      exact selfT_set hS (fun x hm => hx x (mem_of_dedup hm)) (storedOk_dedup _)
        (dedupV_dist hO hT fun x hm => tcv_valTy (hx x hm).1)
  refine ⟨hs ha, hs hb, ?_⟩
  rcases h with h | h
  · have fo : (∃ l : Leaf, LeafOks (World O P) (.admitted O P) P l ∧ TRq (World O P) P l T a b ∧
        TRq (World O P) P l T b a) ∨ ∃ _ : ByResults.on,
          ¬ foI P (.SetType T) ∧ PerS O P T a b := by
      rcases (em (foI P (.SetType T))).symm with hf | hf
      · cases h with
        | tr l hl h1 h2 => exact .inl ⟨l, hl, h1, h2⟩
        | per on h => exact .inr ⟨on, hf, h O world_self⟩
      · exact .inl (h.fo world_self fun on =>
          ⟨by simpa only [FoTy, foTy] using hf.1, hf.2.set⟩)
    rcases fo with ⟨l, hl, h1, h2⟩ | ⟨on, hf, h⟩
    swap
    · refine .inl (.per on fun W hW => ?_)
      obtain rfl := world_on on hW
      have key : ∀ {a b}, SelfT W P T a → SelfT W P T b → PerS W P T a b →
          ∀ x ∈ dedupV (a :: xs), ∃ y ∈ dedupV (b :: xs), PerS W P T x y := by
        intro a b ha hb h x hm
        have ce : ∀ {x}, SelfT W P T x → x ∈ b :: xs → ∃ y ∈ dedupV (b :: xs), PerS W P T x y :=
          fun {x} hs hm => by
            rcases covers_dedup (b :: xs) x hm with hy | ⟨y, hy, he⟩
            · exact ⟨x, hy, hs.2 on W world_self⟩
            · have hy' : SelfT W P T y :=
                (List.forall_mem_cons.mpr ⟨hb, hx⟩ : ∀ x ∈ b :: xs, SelfT W P T x) y (mem_of_dedup hy)
              exact ⟨y, hy, perT_of_ce hO.toSoundRest h.1 ⟨hs.1, hy'.1⟩ he⟩
        rcases List.mem_cons.mp (mem_of_dedup hm) with rfl | hm
        · obtain ⟨y, hy, h'⟩ := ce hb (.head _)
          exact ⟨y, hy, perT_trans _ _ _ _ h h'⟩
        · exact ce (hx x hm) (.tail _ hm)
      exact perT_set_intro hf ⟨(hs ha).1, (hs hb).1⟩ (hS on) ⟨key ha hb h, fun y hy =>
        let ⟨x, hx, h⟩ := key hb ha (perT_symm _ _ _ h) y hy; ⟨x, hx, perT_symm _ _ _ h⟩⟩
    have := hl.takes
    have hx := fun x hm => tcv_tr (l := l) (Ws := World O P) (hx x hm).1
    have ha := tcv_tr (l := l) (Ws := World O P) ha.1
    have hb := tcv_tr (l := l) (Ws := World O P) hb.1
    exact .inl (.tr l hl (tr_set_head hT hx ha hb h1) (tr_set_head hT hx hb ha h2))
  · refine .inr (Inox.Equivalent.ev_set ?_)
    have hv := fun y hy => tcv_valTy (hx y hy).1
    have hce : (∃ y ∈ xs, CE a y) ↔ ∃ y ∈ xs, CE b y :=
      ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, ce_of_ev hO hT (tcv_valTy ha.1) (tcv_valTy hb.1) (hv y hy) h he⟩,
        fun ⟨y, hy, he⟩ => ⟨y, hy, ce_of_ev hO hT (tcv_valTy hb.1) (tcv_valTy ha.1) (hv y hy)
          (Inox.Equivalent.eqv_symm h) he⟩⟩
    rw [dedupV, dedupV]
    by_cases hy : ∃ y ∈ xs, CE a y
    · rw [ite_eq_left hy, ite_eq_left (hce.mp hy)]; exact evs_refl _
    · rw [ite_eq_right hy, ite_eq_right fun h => hy (hce.mpr h)]
      have h0 := evs_refl (dedupV xs)
      simp only [EVs, equiv_values, Bool.and_eq_true] at h0 ⊢
      exact ⟨h, h0⟩

/-- Sets of the elements `xs` and `ys`, each once, are of one class if they are the same elements. -/
theorem csame_set_dedups [EvalAdmits (.admitted O P) P] (hO : O.Sound) (hT : CmpTy (pCs P) (pSs P) T)
    (hS : ByResults.on → perTy P (.SetType T) = true) {xs ys : List Value}
    (hx : ∀ x ∈ xs, SelfT O P T x) (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    CSame O P (.SetType T) (.SetV T (dedupV xs)) (.SetV T (dedupV ys)) :=
  have hy := fun y hm => hx y ((h y).mpr hm)
  .step (cstep_set_mem hT hS (fun x hm => hx x (mem_of_dedup hm)) (fun y hm => hy y (mem_of_dedup hm))
    (covers_dedups fun x => (h x).mp) (covers_dedups fun x => (h x).mpr) (storedOk_dedup _)
    (storedOk_dedup _) (dedupV_dist hO hT fun x hm => tcv_valTy (hx x hm).1)
    (dedupV_dist hO hT fun x hm => tcv_valTy (hy x hm).1))

/-- Sets of pairwise elements of one class. -/
theorem csame_set_pairs [KeepsAdmitted O P] (hO : O.Sound) (hT : CmpTy (pCs P) (pSs P) T) (hS : ByResults.on → perTy P (.SetType T) = true) : ∀ (ps : List (Value × Value))
    (acc : List Value), (∀ p ∈ ps, CSame O P T p.1 p.2) → (∀ x ∈ acc, SelfT O P T x) →
      CSame O P (.SetType T) (.SetV T (dedupV (ps.map (·.1) ++ acc)))
        (.SetV T (dedupV (ps.map (·.2) ++ acc)))
  | [], acc, _, ha => csame_set_dedups hO hT hS (by simpa using ha) (by simp)
  | (a, b) :: ps, acc, hp, ha => by
    have hab := hp (a, b) (by simp)
    have hr : ∀ p ∈ ps, CSame O P T p.1 p.2 := fun p hm => hp p (by simp [hm])
    have h1 : ∀ x ∈ ps.map (·.1) ++ acc, SelfT O P T x := fun x hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hm; exact (csame_self (hr p hq)).1
      · exact ha x hm
    have hb : ∀ x ∈ b :: acc, SelfT O P T x := List.forall_mem_cons.mpr ⟨(csame_self hab).2, ha⟩
    have h2 : ∀ x ∈ ps.map (·.2) ++ b :: acc, SelfT O P T x := fun x hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hm; exact (csame_self (hr p hq)).2
      · exact hb x hm
    refine .trans (gen_map (fun x => Value.SetV T (dedupV (x :: (ps.map (·.1) ++ acc))))
      (fun _ _ h => cstep_set_head hO hT hS h1 h) hab) (.trans (csame_set_dedups hO hT hS
        (List.forall_mem_cons.mpr ⟨(csame_self hab).2, h1⟩) fun x => ?_)
        (.trans (csame_set_pairs hO hT hS ps (b :: acc) hr hb) (csame_set_dedups hO hT hS h2 fun x => ?_)))
    all_goals
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]; tauto

/-- Sets whose elements are matched, each with one of the other of the same class, are of one
class. -/
theorem csame_set [KeepsAdmitted O P] (hO : O.Sound) (hT : CmpTy (pCs P) (pSs P) T) (hS : ByResults.on → perTy P (.SetType T) = true) {t t' : Ty} {xs ys : List Value}
    (h1 : ∀ x ∈ xs, ∃ y ∈ ys, CSame O P T x y) (h2 : ∀ y ∈ ys, ∃ x ∈ xs, CSame O P T x y)
    (hx : storedOk T t xs = true) (hy : storedOk T t' ys = true) (d1 : Dist O P xs)
    (d2 : Dist O P ys) : CSame O P (.SetType T) (.SetV t xs) (.SetV t' ys) := by
  classical
  -- the pairs of elements of one class
  let ps := (xs.flatMap fun x => ys.map fun y => (x, y)).filter fun p => CSame O P T p.1 p.2
  have hp : ∀ {x y}, (x, y) ∈ ps ↔ (x ∈ xs ∧ y ∈ ys) ∧ CSame O P T x y := by
    intro x y; simp [ps]
  have m1 : ∀ x, x ∈ xs ↔ x ∈ ps.map (·.1) ++ [] := fun x => by
    simp only [List.append_nil, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, hp]
    exact ⟨fun hm => let ⟨y, hy, h⟩ := h1 x hm; ⟨y, ⟨hm, hy⟩, h⟩, fun ⟨_, h, _⟩ => h.1⟩
  have m2 : ∀ y, y ∈ ps.map (·.2) ++ [] ↔ y ∈ ys := fun y => by
    simp only [List.append_nil, List.mem_map, Prod.exists, exists_eq_right, hp]
    exact ⟨fun ⟨_, h, _⟩ => h.2, fun hm => let ⟨x, hx, h⟩ := h2 y hm; ⟨x, ⟨hx, hm⟩, h⟩⟩
  have r1 : ∀ x ∈ xs, SelfT O P T x := fun x hm => let ⟨_, _, h⟩ := h1 x hm; (csame_self h).1
  have r2 : ∀ y ∈ ys, SelfT O P T y := fun y hm => let ⟨_, _, h⟩ := h2 y hm; (csame_self h).2
  -- each set, with its elements each once
  have hs : ∀ {t zs}, (∀ z ∈ zs, SelfT O P T z) → storedOk T t zs = true → Dist O P zs →
      CSame O P (.SetType T) (.SetV t zs) (.SetV T (dedupV zs)) := fun {_ zs} hz ho hd =>
    .step (cstep_set_mem hT hS hz (fun z hm => hz z (mem_of_dedup hm)) (covers_dedup zs)
      (covers_of_mem fun _ => mem_of_dedup) ho (storedOk_dedup _) hd
      (dedupV_dist hO hT fun z hm => tcv_valTy (hz z hm).1))
  exact .trans (hs r1 hx d1) (.trans (csame_set_dedups hO hT hS r1 m1)
    (.trans (csame_set_pairs hO hT hS ps [] (fun p hm => (hp.mp hm).2) (by simp))
      (.trans (csame_set_dedups hO hT hS (fun y hm => r2 y ((m2 y).mp hm)) m2) (.symm (hs r2 hy d2)))))

/-! ## Maps -/

variable {K V : Ty}

/-- First-order values of different classes of the equality are distinct. -/
theorem dist_of_eqKey (hO : O.Sound) (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeys P K) :
    ∀ {ks : List Value}, (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
      ks.Pairwise (fun a b => eqKey a ≠ eqKey b) → Dist O P ks
  | [], _, _ => dist_nil
  | k :: ks, hv, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine (dist_cons hO).mpr ⟨fun _ y hy _ => ⟨0, ?_⟩,
      dist_of_eqKey hO hK hKc (fun y hy => hv y (.tail _ hy)) h2⟩
    rw [value_eq_canonD hO.toSoundRest hK hKc (hv y (.tail _ hy)) (hv k (.head _))]
    simp only [Result.Ok.injEq, decide_eq_false_iff_not]
    exact fun he => h1 y hy (eqKey_eq_iff.mpr he.symm)

/-- The keys of a map that has each class of keys at most once are of different classes. -/
theorem keys_of_cls : ∀ {xs : List MapEntry}, (∀ κ, (clsE κ xs).length ≤ 1) →
    (map_keys xs).Pairwise fun a b => eqKey a ≠ eqKey b
  | [], _ => by simp only [map_keys]; exact .nil
  | .MapEntry k _ :: xs, h => by
    simp only [map_keys]
    refine .cons (fun a ha he => ?_) (keys_of_cls fun κ => ?_)
    · obtain ⟨b, hb⟩ := mem_map_keys_iff.mp ha
      have h := h (eqKey k)
      rw [clsE_cons, ite_eq_left (by simp [entryKey])] at h
      have hb : MapEntry.MapEntry a b ∈ clsE (eqKey k) xs :=
        List.mem_filter.mpr ⟨hb, by simp [entryKey, he]⟩
      have := List.length_pos_of_mem hb
      simp only [List.length_cons] at h; omega
    · have h := h κ
      rw [clsE_cons] at h
      split at h
      · simp only [List.length_cons] at h; omega
      · exact h

/-- The keys of a map that has each class of first-order keys at most once are distinct. -/
theorem dist_of_cls (hO : O.Sound) (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeys P K)
    {xs : List MapEntry} (ux : ∀ κ, (clsE κ xs).length ≤ 1)
    (kx : ∀ e ∈ xs, TCV O P K (entryKey e)) : Dist O P (map_keys xs) :=
  dist_of_eqKey hO hK hKc (fun _ hk => let ⟨_, h⟩ := mem_map_keys_iff.mp hk; tcv_valTy (kx _ h))
    (keys_of_cls ux)

/-- The entries of a map that has each class of keys at most once are values of type-checked
closures, where its keys and what the map gives each class are. -/
theorem tcvm_of_lookup {xs : List MapEntry} {d : Value} (ux : ∀ κ, (clsE κ xs).length ≤ 1)
    (kx : ∀ e ∈ xs, TCV O P K (entryKey e))
    (h : ∀ κ, TCV O P V (lookupK κ xs d)) : TCVM O P K V xs :=
  tcvm_iff.2 fun k w hm => ⟨kx _ hm, by
    have hc : MapEntry.MapEntry k w ∈ clsE (eqKey k) xs :=
      List.mem_filter.2 ⟨hm, by simp [entryKey]⟩
    have hv := h (eqKey k)
    have hu := ux (eqKey k)
    unfold lookupK at hv
    generalize clsE (eqKey k) xs = l at hc hu hv
    match l, hu with
    | [], _ => cases hc
    | [e], _ => cases List.mem_singleton.mp hc; exact hv
    | _ :: _ :: _, hu => simp at hu⟩

theorem perL_length {S : FnSpec O P} : ∀ {Ts : List Ty} {xs ys : List Value}, PerL S Ts xs ys →
    xs.length = Ts.length ∧ ys.length = Ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    have := perL_length h.2
    simp only [List.length_cons, this, and_self]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [PerL] at h

/-- Maps of values of a class: of a type of `perTy` where the classes go by results, and related to
themselves at a type of maps that isn't first-order. -/
theorem selfT_map {v : Value} (h : TCV O P (.MapType K V) v)
    (hp : ByResults.on → perTy P (.MapType K V) = true)
    (hper : ByResults.on → ∀ W, World O P W →
      ¬ foI P (.MapType K V) → PerS W P (.MapType K V) v v) :
    SelfT O P (.MapType K V) v :=
  ⟨h, fun on W hW => by
    by_cases hf : foI P (.MapType K V)
    · obtain rfl := world_on on hW
      exact perT_of_foI _ _ _ hf.1 hf.2 (hp on) h h rfl
    · exact hper on W hW hf⟩

/-- A class of keys of a map that has each class at most once related with itself, where the
value the map gives it is. -/
theorem relC_self_of_lookup {R : Ty → Value → Value → Prop}
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeysB P K) {xs : List MapEntry} {d : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : ∀ κ, R V (lookupK κ xs d) (lookupK κ xs d)) (κ : Int) :
    RelC P R K V d d (clsE κ xs) (clsE κ xs) := by
  have h := h κ
  have u := ux κ
  have mx : ∀ e ∈ clsE κ xs, valTy (pCs P) (pSs P) K (entryKey e) = true :=
    fun e he => kx e (List.mem_filter.mp he).1
  unfold lookupK at h
  generalize clsE κ xs = l at h u mx ⊢
  match l, u with
  | [], _ => exact .inl trivial
  | [.MapEntry _ _], _ => exact .inl ⟨⟨perFo_iff.2 ⟨hK, hKc⟩, mx _ (.head _), mx _ (.head _), rfl⟩, h, trivial⟩
  | _ :: _ :: _, u => simp at u

theorem cstep_map_lookup [EvalAdmits (.admitted O P) P] (hO : O.Sound) (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeysB P (.MapType K .UnitType))
    (hV : CmpP P V) (hp : ByResults.on → perTy P (.MapType K V) = true)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, TCV O P K (entryKey e)) (ky : ∀ e ∈ ys, TCV O P K (entryKey e))
    (h : ∀ κ, SelfT O P V (lookupK κ xs d))
    (he : ∀ κ, lookupK κ ys d = lookupK κ xs d) (hd : SelfT O P V d)
    (hok : MapsOk K V k t k' t' xs ys) :
    CStep O P (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d) :=
  have hKk := FoKeysB.mapK hKc
  have vx := fun e hm => tcv_valTy (kx e hm)
  have vy := fun e hm => tcv_valTy (ky e hm)
  have hl := fun κ => tcv_tr (Ws := World O P) (l := some (selfLeaf (.admitted O P) P)) (h κ).1
  have hd' := tcv_tr (Ws := World O P) (l := some (selfLeaf (.admitted O P) P)) hd.1
  have tx : TCV O P (.MapType K V) (.MapV k t xs d) :=
    .map (hA := ⟨dist_of_cls hO hK hKk.keys ux kx⟩) (tcvm_of_lookup ux kx fun κ => (h κ).1) hd.1 ⟨hok.1.1, hok.2.1⟩
  have ty : TCV O P (.MapType K V) (.MapV k' t' ys d) :=
    .map (hA := ⟨dist_of_cls hO hK hKk.keys uy ky⟩) (tcvm_of_lookup uy ky fun κ => by rw [he]; exact (h κ).1) hd.1
      ⟨hok.1.2, hok.2.2⟩
  ⟨selfT_map tx hp fun on W hW hf => by
      obtain rfl := world_on on hW
      exact perT_map_intro hf ⟨tx, tx⟩ (hp on) (hd.2 on _ hW) ⟨⟨hok.1.1, hok.1.1⟩, hok.2.1, hok.2.1⟩
        (relC_self_of_lookup hK hKk ux vx fun κ => (h κ).2 on _ hW),
    selfT_map ty hp fun on W hW hf => by
      obtain rfl := world_on on hW
      exact perT_map_intro hf ⟨ty, ty⟩ (hp on) (hd.2 on _ hW) ⟨⟨hok.1.2, hok.1.2⟩, hok.2.2, hok.2.2⟩
        (relC_self_of_lookup hK hKk uy vy fun κ => by rw [he]; exact (h κ).2 on _ hW),
    .inl (.tr _ leafOks_self
      (tr_map_lookup hK hKc.keys hV ux uy vx vy (fun κ => by rw [he]; exact hl κ) hd' hok)
      (tr_map_lookup hK hKc.keys hV uy ux vy vx (fun κ => by rw [he]; exact hl κ) hd'
        ⟨⟨hok.1.2, hok.1.1⟩, hok.2.2, hok.2.1⟩))⟩

/-- Keys of `l`, one of each of its classes. -/
theorem exists_reps : ∀ l : List Value, ∃ ks : List Value, (∀ k ∈ ks, k ∈ l) ∧
    ks.Pairwise (fun a b => eqKey a ≠ eqKey b) ∧ ∀ k ∈ l, ∃ k' ∈ ks, eqKey k' = eqKey k
  | [] => ⟨[], by simp, .nil, by simp⟩
  | x :: l => by
    obtain ⟨ks, h1, h2, h3⟩ := exists_reps l
    by_cases h : ∃ k ∈ ks, eqKey k = eqKey x
    · exact ⟨ks, fun k hk => .tail _ (h1 k hk), h2, List.forall_mem_cons.mpr ⟨h, h3⟩⟩
    · refine ⟨x :: ks, List.forall_mem_cons.mpr ⟨.head _, fun k hk => .tail _ (h1 k hk)⟩,
        List.pairwise_cons.mpr ⟨fun k hk he => h ⟨k, hk, he.symm⟩, h2⟩,
        List.forall_mem_cons.mpr ⟨⟨x, .head _, rfl⟩, fun k hk => ?_⟩⟩
      obtain ⟨k', hk', he⟩ := h3 k hk
      exact ⟨k', .tail _ hk', he⟩

/-- The map of the keys `ks` to the values `vs`, after the default. -/
def mapOfKeys (K V : Ty) (ks : List Value) : List Value → Value
  | [] => .UnitV
  | d :: vs => .MapV K V (List.zipWith .MapEntry ks vs) d

theorem canonD_mapOfKeys (ks : List Value) {as bs : List Value} (h : canonDs as = canonDs bs) :
    canonD (mapOfKeys K V ks as) = canonD (mapOfKeys K V ks bs) := by
  have key : ∀ (ks : List Value) {as bs : List Value}, canonDs as = canonDs bs →
      canonDE (List.zipWith .MapEntry ks as) = canonDE (List.zipWith .MapEntry ks bs) := by
    intro ks
    induction ks with
    | nil => intros; rfl
    | cons k ks ih =>
      intro as bs h
      cases as <;> cases bs <;> simp only [canonDs, List.cons.injEq, reduceCtorEq] at h
      · rfl
      · simp only [List.zipWith_cons_cons, canonDE, h.1, ih h.2]
  cases as <;> cases bs <;> simp only [canonDs, List.cons.injEq, reduceCtorEq] at h
  · rfl
  · simp only [mapOfKeys, canonD, key ks h.2]
    rw [h.1]

theorem zipWith_map_entry (f : Value → Value) : ∀ ks : List Value,
    List.zipWith MapEntry.MapEntry ks (ks.map f) = ks.map fun k => .MapEntry k (f k)
  | [] => rfl
  | k :: ks => by simp [zipWith_map_entry f ks]

theorem map_keys_zipWith : ∀ {ks vs : List Value}, ks.length = vs.length →
    map_keys (List.zipWith .MapEntry ks vs) = ks
  | [], [], _ => by simp [map_keys]
  | k :: ks, v :: vs, h => by simp [map_keys, map_keys_zipWith (ks := ks) (vs := vs) (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem trm_zipWith {ks : List Value} (hk : ∀ k ∈ ks, TRq Ws P l K k k) : ∀ {as bs : List Value},
    TRLq Ws P l (ks.map fun _ => V) as bs →
      TRMq Ws P l K V (List.zipWith .MapEntry ks as) (List.zipWith .MapEntry ks bs) := by
  induction ks with
  | nil => intro as bs _; simp only [List.zipWith_nil_left]; exact .nil
  | cons k ks ih =>
    intro as bs h
    cases h with
    | cons h t => exact .cons (hk k (.head _)) h (ih (fun k hk' => hk k (.tail _ hk')) t)

theorem trl_lengths : ∀ {Ts : List Ty} {as bs : List Value}, TRLq Ws P l Ts as bs →
    as.length = Ts.length ∧ bs.length = Ts.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ t => by simpa using trl_lengths t

theorem tcvm_zipWith {ks : List Value} (hk : ∀ k ∈ ks, TCV O P K k) : ∀ {as : List Value},
    TCVL O P (ks.map fun _ => V) as → TCVM O P K V (List.zipWith .MapEntry ks as) := by
  induction ks with
  | nil => intro as _; simp only [List.zipWith_nil_left]; exact .nil
  | cons k ks ih =>
    intro as h
    cases h with
    | cons h t => exact .cons (hk k (.head _)) h (ih (fun k hk' => hk k (.tail _ hk')) t)

theorem ev_zipWith : ∀ (ks : List Value) {as bs : List Value}, EVs as bs →
    Inox.Equivalent.EM (List.zipWith .MapEntry ks as) (List.zipWith .MapEntry ks bs)
  | [], _, _, _ => by simp [Inox.Equivalent.EM]
  | _ :: _, [], [], _ => by simp [Inox.Equivalent.EM]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [EVs] at h
  | k :: ks, a :: as, b :: bs, h => by
    simp only [EVs, equiv_values, Bool.and_eq_true] at h
    have ih := ev_zipWith ks (as := as) (bs := bs) h.2
    simp only [Inox.Equivalent.EM, List.zipWith_cons_cons, equiv_map, Bool.and_eq_true] at ih ⊢
    exact ⟨⟨Inox.Equivalent.eqv_refl k, h.1⟩, ih⟩

theorem clsE_reps {ks : List Value} (f : Value → Value)
    (h : ks.Pairwise (fun a b => eqKey a ≠ eqKey b)) (κ : Int) :
    (clsE κ (ks.map fun k => .MapEntry k (f k))).length ≤ 1 ∧
      ∀ d, lookupK κ (ks.map fun k => .MapEntry k (f k)) d = d ∧ (∀ k ∈ ks, eqKey k ≠ κ) ∨
        ∃ k ∈ ks, eqKey k = κ ∧ lookupK κ (ks.map fun k => .MapEntry k (f k)) d = f k := by
  induction ks with
  | nil => simp [clsE, lookupK]
  | cons k ks ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨i1, i2⟩ := ih h2
    simp only [List.map_cons, clsE_cons, lookupK_cons, entryKey, entryVal]
    by_cases hk : eqKey k = κ
    · have hn : clsE κ (ks.map fun k => MapEntry.MapEntry k (f k)) = [] := by
        simp only [clsE, List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq]
        rintro _ ⟨k', hk', rfl⟩ he
        exact h1 k' hk' (hk.trans he.symm)
      simp only [hk, hn, ite_true]
      exact ⟨by simp, fun d => .inr ⟨k, .head _, hk, rfl⟩⟩
    · simp only [hk, ite_false]
      refine ⟨i1, fun d => (i2 d).imp (fun h => ⟨h.1, List.forall_mem_cons.mpr ⟨hk, h.2⟩⟩) ?_⟩
      rintro ⟨k', hk', h⟩
      exact ⟨k', .tail _ hk', h⟩

/-- Maps of first-order keys that have each class of keys at most once, and map each class to
values of one class, are of one class, whatever functions the values contain, in whatever order the
maps list their entries, and whichever entries of the value of the default they leave out. -/
theorem csame_map [EvalAdmits (.admitted O P) P] (hO : O.Sound) (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeysB P (.MapType K .UnitType))
    (hV : CmpP P V) (hp : ByResults.on → perTy P (.MapType K V) = true)
    {k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (ux : ∀ κ, (clsE κ xs).length ≤ 1) (uy : ∀ κ, (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, TCV O P K (entryKey e)) (ky : ∀ e ∈ ys, TCV O P K (entryKey e))
    (h : ∀ κ, CSame O P V (lookupK κ xs d) (lookupK κ ys d')) (hd : CSame O P V d d')
    (hok : MapsOk K V k t k' t' xs ys) :
    CSame O P (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') := by
  obtain ⟨ks, h1, h2, h3⟩ := exists_reps ((xs ++ ys).map entryKey)
  have hkv : ∀ k ∈ ks, TCV O P K k := fun k hk => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (h1 k hk)
    exact (List.mem_append.mp he).elim (kx e) (ky e)
  have hks : storedOk K K ks = true := by
    have : prims_distinct ks = true :=
      (prims_distinct_iff ks).mpr (h2.imp fun hne _ he => hne (by rw [he]))
    simp [storedOk, this]
  have hKk := FoKeysB.mapK hKc
  have hdk : Dist O P ks := dist_of_eqKey hO hK hKk.keys (fun k hk => tcv_valTy (hkv k hk)) h2
  -- the map of the keys `ks` that maps them as another does
  have hn : ∀ {k t : Ty} {zs : List MapEntry} {δ : Value}, (∀ κ, (clsE κ zs).length ≤ 1) →
      (∀ e ∈ zs, TCV O P K (entryKey e)) →
      (∀ e ∈ zs, e ∈ xs ++ ys) → (∀ κ, SelfT O P V (lookupK κ zs δ)) →
      SelfT O P V δ → storedOk K k (map_keys zs) = true → erase t = erase V →
      CStep O P (.MapType K V) (.MapV k t zs δ)
        (mapOfKeys K V ks (δ :: ks.map fun k => lookupK (eqKey k) zs δ)) := by
    intro k t zs δ uz kz hz hl hδ hs ht
    have hcl := clsE_reps (fun k => lookupK (eqKey k) zs δ) h2
    simp only [mapOfKeys, zipWith_map_entry]
    refine cstep_map_lookup hO hK hKc hV hp uz (fun κ => (hcl κ).1) kz (fun e he => ?_) hl (fun κ => ?_) hδ
      ⟨⟨hs, ?_⟩, ht, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact hkv k hk
    · rcases (hcl κ).2 δ with ⟨h, hne⟩ | ⟨k, hk, rfl, h⟩
      · rw [h, lookupK_nil]
        refine List.filter_eq_nil_iff.mpr fun e he hκ => ?_
        obtain ⟨k', hk', he'⟩ := h3 (entryKey e) (List.mem_map_of_mem (hz e he))
        exact hne k' hk' (he'.trans (by simpa using hκ))
      · exact h
    · rw [← zipWith_map_entry, map_keys_zipWith (by simp)]; exact hks
  refine .trans (.step (hn ux kx (fun e he => List.mem_append_left _ he)
    (fun κ => (csame_self (h κ)).1) (csame_self hd).1 hok.1.1 hok.2.1)) (.trans ?_
      (.symm (.step (hn uy ky (fun e he => List.mem_append_right _ he)
        (fun κ => (csame_self (h κ)).2) (csame_self hd).2 hok.1.2 hok.2.2))))
  have hr : RelTs (CSame O P) (V :: ks.map fun _ => V)
      (d :: ks.map fun k => lookupK (eqKey k) xs d) (d' :: ks.map fun k => lookupK (eqKey k) ys d') :=
    ⟨hd, by
      clear h1 h2 h3 hkv hks hdk hn
      induction ks with
      | nil => trivial
      | cons k ks ih => exact ⟨h _, ih⟩⟩
  refine gen_map (mapOfKeys K V ks) ?_ (gen_of_relTs hr)
  rintro as bs ⟨h1, h2, h3⟩
  have hs : ∀ {as}, TCVL O P (V :: ks.map fun _ => V) as →
      TCV O P (.MapType K V) (mapOfKeys K V ks as) := fun h => by
    have l1 := (trl_lengths (tcvl_tr (Ws := World O P) (l := none) h)).1
    cases h with
    | cons h t =>
      have hm := map_keys_zipWith (ks := ks) (by simpa using l1.symm)
      exact .map (hA := ⟨by rw [← hm] at hdk; exact hdk⟩) (tcvm_zipWith hkv t) h
        ⟨by rw [hm]; exact hks, rfl⟩
  have ht : ∀ {l as bs}, TRLq (World O P) P l (V :: ks.map fun _ => V) as bs →
      TRq (World O P) P l (.MapType K V) (mapOfKeys K V ks as) (mapOfKeys K V ks bs) := fun h => by
    obtain ⟨l1, l2⟩ := trl_lengths h
    cases h with
    | cons h t =>
      refine .map (trm_zipWith (fun k hk => .perm hK hKk.keys (tcv_valTy (hkv k hk)) (tcv_valTy (hkv k hk)) rfl) t) h
        ⟨?_, ?_, rfl⟩
      · rw [map_keys_zipWith (by simpa using l1.symm)]; exact hks
      · rw [map_keys_zipWith (by simpa using l2.symm)]; exact hks
  have hpm : ∀ {W : Oracle} {cs es : List Value}, ByResults.on → World O P W →
      ¬ foI P (.MapType K V) →
      PerL (fnSpec W P) (V :: ks.map fun _ => V) cs es →
      PerS W P (.MapType K V) (mapOfKeys K V ks cs) (mapOfKeys K V ks es) := by
    intro W cs es on hW hf hw
    obtain rfl := world_on on hW
    have hC := And.intro (hs (perL_tcvl hw)) (hs (perL_tcvl_right hw))
    obtain ⟨l1, l2⟩ := perL_length hw
    cases cs <;> cases es <;> simp only [PerL] at hw
    simp only [List.length_cons, List.length_map, Nat.add_right_cancel_iff] at l1 l2
    exact perT_map_intro hf hC (hp on) hw.1
      ⟨⟨by rw [map_keys_zipWith l1.symm]; exact hks, by rw [map_keys_zipWith l2.symm]; exact hks⟩,
        rfl, rfl⟩
      fun κ => .inl (relM_cls κ (relM_zipWith (fun k hk => ⟨perFo_iff.2 ⟨hK, hKk⟩, tcv_valTy (hkv k hk), tcv_valTy (hkv k hk), rfl⟩) hw.2))
  have s1 := selfT_map (hs h1.1) hp fun on W hW hf => hpm on hW hf (h1.2 on W hW)
  have s2 := selfT_map (hs h2.1) hp fun on W hW hf => hpm on hW hf (h2.2 on W hW)
  have hE : FoTy P V → FoKeys P V → ∀ {W : Oracle}, PerL (fnSpec W P) (V :: ks.map fun _ => V) as bs →
      canonD (mapOfKeys K V ks as) = canonD (mapOfKeys K V ks bs) := fun hV hVk W h => by
    have hF : ∀ T ∈ V :: ks.map fun _ => V, FoTy P T := by
      simp only [List.mem_cons, List.mem_map]
      rintro T (rfl | ⟨_, _, rfl⟩) <;> exact hV
    have hFk : ∀ T ∈ V :: ks.map fun _ => V, FoKeys P T := by
      simp only [List.mem_cons, List.mem_map]
      rintro T (rfl | ⟨_, _, rfl⟩) <;> exact hVk
    exact canonD_mapOfKeys ks (perL_foI hF hFk h)
  refine ⟨s1, s2, h3.imp (fun h => match h with
    | .tr l hl a b => .tr l hl (ht a) (ht b)
    | .per on h => .per on fun W hW => by
        by_cases hf : foI P (.MapType K V)
        · have hV : FoTy P V := by
            have h := hf.1; simp only [foTy, Bool.and_eq_true] at h; exact h.2
          obtain rfl := world_on on hW
          exact perT_of_foI _ _ _ hf.1 hf.2 (hp on) s1.1 s2.1 (hE hV hf.2.mapV (h _ hW))
        · exact hpm on hW hf (h W hW))
    fun h => ?_⟩
  cases h1.1 with
  | cons =>
    cases h2.1 with
    | cons =>
      simp only [EVs, equiv_values, Bool.and_eq_true] at h
      exact Inox.Equivalent.ev_map (ev_zipWith ks h.2) h.1

/-- Distinct keys that equality compares as values are of distinct classes. -/
theorem cls_of_prims {xs : List MapEntry} (hp : ∀ e ∈ xs, eq_prim (entryKey e) = true)
    (h : prims_distinct (map_keys xs) = true) (κ : Int) : (clsE κ xs).length ≤ 1 := by
  induction xs with
  | nil => simp [clsE]
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    have hk := hp _ (.head _)
    simp only [entryKey] at hk
    simp only [map_keys, prims_distinct_iff, List.pairwise_cons] at h
    have ih := ih (fun e he => hp e (.tail _ he)) ((prims_distinct_iff _).mpr h.2)
    rw [clsE_cons]
    split
    · next hκ =>
      suffices hn : clsE κ es = [] by simp [hn]
      refine List.filter_eq_nil_iff.mpr fun e he hκ' => ?_
      have hc : canonD k = canonD (entryKey e) :=
        eqKey_eq_iff.mp (hκ.trans (by simpa using hκ' : eqKey (entryKey e) = κ).symm)
      have hk' := hp e (.tail _ he)
      refine h.1 (entryKey e) (by obtain ⟨k', w⟩ := e; exact mem_keys.mpr ⟨w, he⟩) hk ?_
      revert hc hk hk'
      generalize entryKey e = k'
      cases k <;> cases k' <;> simp [eq_prim, canonD]
    · exact ih

end Inox.Joined
