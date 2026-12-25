/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Decode
public import Inox.ResolvedTyping
public import Inox.BagStages
public import Inox.Compare
public import Inox.FnTyping
import all Inox.Semantics

@[expose] public section


/-!
# The typing of values that relate

A value of the encoded program is of the type that the encoder makes of a type of the input, where
the value of the input that it relates to is of that type (`param_pair`). `TypedAlike` only says
that some value of the type relates. The results of functions ask for more, as a function has one
value at an argument.

The tree of a bag may hold elements that aren't in the bag, such as those that a difference
removes. So it is typed only if all elements that relate are (`Owned`), and the type of the elements
of a bag may not be refined.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps

open Inox.Equivalent in
theorem each_ev {R : Value → Value → Prop} {xs xs' : List Value}
    (h : ∀ x ∈ xs, ∀ x', R x x' → equiv_value x' x = true) (hr : Each R xs xs') : equiv_values xs' xs = true := by
  induction hr with
  | nil => exact values_nil
  | cons h1 _ ih =>
    rw [values_cons, h _ List.mem_cons_self _ h1, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

open Inox.Equivalent in
theorem each_ev_map {R R' : Value → Value → Prop} {xs xs' : List MapEntry}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → ∀ k' w', R k k' → R' w w' →
      equiv_value k' k = true ∧ equiv_value w' w = true)
    (hr : Each (EntryRel R R') xs xs') : equiv_map xs' xs = true := by
  induction hr with
  | nil => exact map_nil
  | @cons e e' _ _ h1 _ ih =>
    obtain ⟨k, w⟩ := e
    obtain ⟨k', w'⟩ := e'
    obtain ⟨g1, g2⟩ := h k w List.mem_cons_self k' w' h1.1 h1.2
    rw [map_cons, g1, g2, ih fun k w hx => h k w (List.mem_cons_of_mem _ hx)]; rfl

/-- Equivalent values have the same types. -/
theorem sq_ev {v w : Value} (h : equiv_value v w = true) (Q : Program) (env : Env) (t : Ty) :
    QEquiv.SQ (.has_type Q env v t) (.has_type Q env w t) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil t
  exact .inr (.step (.has_type h ⟨tys, tys, vars, vars, [], rfl, rfl, ps, hps,
    Inox.Equivalent.Rel.same hd fun x =>
      Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v⟩))

theorem has_type_ev {O : Oracle} (hT : O.Answered) {v w : Value} (h : equiv_value v w = true) (Q : Program)
    (env : Env) (t : Ty) : O.has_type Q env v t = O.has_type Q env w t :=
  hT.respecting _ _ (sq_ev h Q env t)

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- What values relate to by `V`, at the kinds of types of `PureTy`: to values that are the same but for
their parts, where `A` holds of the types in the value. `Rel`, and `Rel` the other way around, are such
relations. -/
structure PureRel (S : Sig) (A : Ty → Prop) (V : Kind → Value → Value → Prop) : Prop where
  int : ∀ {v w}, V .int v w → w = v
  bool : ∀ {v w}, V .bool v w → w = v
  prim : ∀ {c v w}, V (.prim c) v w → w = v
  tuple : ∀ {ks vs w}, V (.tuple ks) (.TupleV vs) w → ∃ ws, w = .TupleV ws
  nil : ∀ {ws}, V (.tuple []) (.TupleV []) (.TupleV ws) → ws = []
  cons : ∀ {k ks v vs ws}, V (.tuple (k :: ks)) (.TupleV (v :: vs)) (.TupleV ws) →
    ∃ w ws', ws = w :: ws' ∧ V k v w ∧ V (.tuple ks) (.TupleV vs) (.TupleV ws')
  adt : ∀ {s c fs tps vs w}, V (.adt s) (.ADTV c tps vs) w → S.ctors c = some (s, fs) →
    A (.TupleType tps) →
      ∃ ws, w = .ADTV c tps ws ∧ V (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV ws)
  set : ∀ {k t xs w}, V (.set k) (.SetV t xs) w → A (erase t) →
    ∃ t' ys, w = .SetV t' ys ∧ erase t' = erase t ∧ Each (V k) xs ys
  map : ∀ {kk kv t u xs d w}, V (.map kk kv) (.MapV t u xs d) w → A (erase t) → A (erase u) →
    ∃ t' u' ys e, w = .MapV t' u' ys e ∧ erase t' = erase t ∧ erase u' = erase u ∧ Each (EntryRel (V kk) (V kv)) xs ys ∧ V kv d e

open Inox.Equivalent in
/-- Values of types of `PureTy` relate only to themselves, up to refinements in the types of sets and maps, by the
relations of `PureRel`. -/
theorem pureRel_eq (hO : O.Sound) (hSo : S.Ok) {A : Ty → Prop} {V : Kind → Value → Value → Prop}
    (hV : PureRel S A V) (hA : ∀ {n B T tenv}, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B T →
      Cond S.sorts S.ok (Inox.CallPred.Pred S.calls) n B tenv tenv → A (erase (O.resolve tenv T)))
    {Q : Program} (hQ : SortsIn S.sorts S.invs Q)
    (hR : PredWF O S.sorts (Inox.CallPred.Pred S.calls) Q) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv : List TypeBinding} (vars : List Binding),
        PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B T →
        Cond S.sorts S.ok (Inox.CallPred.Pred S.calls) n B tenv tenv → O.has_type Q (.Env tenv vars) v T = true →
          ∀ v', V (pureKind S.paramKind T) v v' → equiv_value v' v = true := by
  have hW := hSo.1
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv vars hT
  induction hT generalizing tenv vars with
  | int =>
    intro _ h
    (rw [hO.has_type] at h <;> try (first | ewf))
    cases v <;> simp at h
    intro v' hr
    simp only [pureKind] at hr
    rw [hV.int hr]; exact eqv_refl _
  | bool =>
    intro _ h
    (rw [hO.has_type] at h <;> try (first | ewf))
    cases v <;> simp at h
    intro v' hr
    simp only [pureKind] at hr
    rw [hV.bool hr]; exact eqv_refl _
  | prim hp =>
    intro _ h
    cases hp <;> (rw [hO.has_type] at h <;> try (first | ewf)) <;>
      (cases v <;> simp at h) <;>
      (intro v' hr; simp only [pureKind] at hr; rw [hV.prim hr]; exact eqv_refl _)
  | @tparam a h =>
    intro hC hty
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, hok, hC'⟩ := hC a h
      rw [h1] at h2
      cases h2
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [env_types] at hty
      rw [h1] at hty
      intro v' hr
      refine ihn m (Nat.lt_succ_self m) [] hu hC' hty v' ?_
      simp only [Sig.ok] at hok
      rw [hok]
      simpa only [pureKind] using hr
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC hty
    cases v
    case ADTV c vtps vs =>
      obtain ⟨fs, hlc, hvt, hps, -⟩ := (has_type_adt hO hQ hs tenv vars c vtps vs args (by pwf)).1 hty
      have hvt : A (.TupleType vtps) := by
        have := hA (.tuple ha) hC
        rw [hO.resolve] at this
        simpa only [erase, hvt] using this
      have hc := hSo.2.1 s tps ctors hs c fs (mem_of_lookup' hlc)
      have hC2 := cond_bind (tenv := tenv) (tenv' := tenv) ha hok hl hC
      have hfs := hSo.1 s tps ctors hs c fs (mem_of_lookup' hlc)
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      intro v' hr
      simp only [pureKind] at hr
      obtain ⟨vs', rfl, hr2⟩ := hV.adt hr hc hvt
      refine ev_adt ?_
      clear hr
      rename V _ _ _ => hr
      simp only [List.map_map] at hr
      clear hlc hv ihn iha hty hc hvt
      revert vs'
      generalize ([] : List Binding) = vars0 at hps
      revert hsz hfs hps
      induction vs generalizing fs vars0 with
      | nil =>
        intro _ _ hps
        cases fs with
        | nil => exact fun vs' hr => by rw [hV.nil hr]; exact values_refl' _
        | cons _ _ => (rw [hO.params_have_types] at hps <;> try (first | ewf)); simp at hps
      | cons w rest ih =>
        intro hfs hsz hps
        cases fs with
        | nil => (rw [hO.params_have_types] at hps <;> try (first | ewf)); simp at hps
        | cons p fs =>
          cases p with
          | Param x t =>
          (rw [hO.params_have_types] at hps <;> try (first | pwf))
          simp only [Bool.and_eq_true, env_bind] at hps
          intro vs' hr
          simp only [List.map_cons, Function.comp, paramTy] at hr
          obtain ⟨w', ws', rfl, h1, h2⟩ := hV.cons hr
          rw [EVs, values_cons, Bool.and_eq_true]
          exact ⟨ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0
              (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC2 hps.1 _ h1,
            ih fs _ (fun p hp => hfs p (by simp [hp])) (fun w hw => hsz w (by simp [hw]))
              hps.2 _ h2⟩
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | @map kt0 t hk0 hkf ht hf _ ihk ih =>
    intro hC hty
    cases v
    case MapV kt vt xs d =>
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [Bool.and_eq_true] at hty
      obtain ⟨⟨hkt, hvt⟩, hdt, hmt, _⟩ := hty
      have hkt := by classical exact of_decide_eq_true hkt
      have hvt := by classical exact of_decide_eq_true hvt
      simp only [env_types] at hkt hvt
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have hent := map_has_type_mem hO (by pwf) hmt
      intro v' hr
      simp only [pureKind] at hr
      obtain ⟨kt', vt', xs', d', rfl, ek, ev, he, hd⟩ := hV.map hr (by rw [hkt]; exact hA hk0 hC) (by rw [hvt]; exact hA ht hC)
      exact ev_map' ek ev (each_ev_map (fun k w he' k' w' h1 h2 =>
          ⟨ihs (sizeOf _) (hsz.2 _ _ he').1 _ (Nat.le_refl _) n vars hk0 hC (hent _ _ he').1 _ h1,
            ihs (sizeOf _) (hsz.2 _ _ he').2 _ (Nat.le_refl _) n vars ht hC (hent _ _ he').2 _ h2⟩) he)
        (ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars ht hC hdt _ hd)
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | refine ht hp _ ih =>
    intro hC hty
    (rw [hO.has_type] at hty <;> try (first | pwf))
    simp only [Bool.and_eq_true] at hty
    exact ih vars hC hty.1
  | @sigma ps u hps hu hs ihps ihu =>
    intro hC hty
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      have comp : ∀ (pre : List Binding) (w : Value) (t : Ty), sizeOf w < sz →
          PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy t) →
          SigPred (Inox.CallPred.Pred S.calls) (bindIds pre) t → NPL (DCtor S.sorts) pre →
            O.has_type Q (.Env tenv (pre ++ vars)) w t = true →
              (∀ w', V (pureKind S.paramKind t) w w' → equiv_value w' w = true) ∧
                Inox.Typing.Good (DCtor S.sorts) w := by
        intro pre w t hw hb hsp hN h
        have hwf := comp_wf hQ hW hR n hC pre vars hN w hb hsp (pure_wf hO hQ hW hR _ hb hC w)
        have hbt : O.has_type Q (.Env tenv (pre ++ vars)) w (baseTy t) = true := by
          cases t with
          | RefinementType y t0 q =>
            rw [hO.has_type _ _ _ _ hwf] at h
            simp only [Bool.and_eq_true] at h
            exact h.1
          | _ => exact h
        refine ⟨?_, ?_⟩
        · have := ihs (sizeOf w) hw w (Nat.le_refl _) n (pre ++ vars) hb hC hbt
          cases t <;> simpa [baseTy, pureKind] using this
        · exact has_type_bad hO hQ hW n (pre ++ vars) hb hC hbt
      have wS : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy (paramTy p))) →
            SigOk (Inox.CallPred.Pred S.calls) (bindIds pre) qs u → NPL (DCtor S.sorts) pre →
            O.WF (.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u) :=
        fun qs ws pre hq hsg hN => sigma_wf_of hQ hW hR n hC (fun _ => True)
          (fun w _ t hb vars => pure_wf hO hQ hW hR vars hb hC w) vars u hu qs ws pre hq
          (fun _ _ => trivial) hsg hN
      have sig : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy (paramTy p))) →
          (∀ w ∈ ws, sizeOf w < sz) →
            SigOk (Inox.CallPred.Pred S.calls) (bindIds pre) qs u → NPL (DCtor S.sorts) pre →
              O.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u = true →
                ∀ ws', V (.tuple (pureKindsP S.paramKind qs ++
                  [pureKind S.paramKind u])) (.TupleV ws) (.TupleV ws') → equiv_values ws' ws = true := by
        intro qs
        induction qs with
        | nil =>
          intro ws pre hq hw hsg hN h
          rw [hO.sigma_has_type _ _ _ _ _ (wS [] ws pre hq hsg hN)] at h
          match ws, hw, h with
          | [w], hw, h =>
            simp only [SigOk] at hsg
            intro ws' hr
            simp only [pureKindsP, List.nil_append] at hr
            obtain ⟨w', ws', rfl, h1, h2⟩ := hV.cons hr
            rw [hV.nil h2, values_cons, (comp pre w u (hw w (by simp)) hu hsg hN h).1 _ h1, values_nil]; rfl
          | [], _, h => simp at h
          | _ :: _ :: _, _, h => simp at h
        | cons q qs ih =>
          intro ws pre hq hw hsg hN h
          rw [hO.sigma_has_type _ _ _ _ _ (wS (q :: qs) ws pre hq hsg hN)] at h
          cases q with
          | Param x t =>
          cases ws with
          | nil => simp at h
          | cons w ws =>
            simp only [SigOk] at hsg
            have hb : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B (baseTy t) := by
              simpa [paramTy] using hq (.Param x t) (by simp)
            simp only [Bool.and_eq_true, env_bind] at h
            obtain ⟨h1, hnp⟩ := comp pre w t (hw w (by simp)) hb hsg.1 hN h.1
            have hN' : NPL (DCtor S.sorts) (.Binding x w :: pre) := by
              intro y v hm
              rcases List.mem_cons.1 hm with he | hm
              · cases he; exact hnp
              · exact hN y v hm
            have h2 := ih ws (.Binding x w :: pre) (fun p hp => hq p (by simp [hp]))
              (fun w h => hw w (by simp [h])) hsg.2 hN' (by simpa using h.2)
            intro ws' hr
            simp only [pureKindsP, List.cons_append] at hr
            obtain ⟨w', ws', rfl, g1, g2⟩ := hV.cons hr
            rw [values_cons, h1 _ g1, h2 _ g2]; rfl
      (rw [hO.has_type] at hty <;> try (first | pwf))
      intro v' hr
      simp only [pureKind] at hr
      obtain ⟨vs', rfl⟩ := hV.tuple hr
      exact ev_tuple (sig ps vs [] hps hsz hs (fun _ _ h => by cases h) (by simpa using hty) vs' hr)
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | @set t ht hf ih =>
    intro hC hty
    cases v
    case SetV base xs =>
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [Bool.and_eq_true] at hty
      obtain ⟨_h1, hall, _h3⟩ := hty
      have hbt := by classical exact of_decide_eq_true _h1
      simp only [env_types] at hbt
      have hsz : ∀ w ∈ xs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega
      intro v' hr
      simp only [pureKind] at hr
      obtain ⟨t', xs', rfl, et, he⟩ := hV.set hr (by rw [hbt]; exact hA ht hC)
      clear hr
      refine ev_set' et (each_ev (fun x hx x' hr => ?_) he)
      have hx' : O.has_type Q (.Env tenv vars) x t = true := by
        clear ihn ih hv _h1 _h3 hr he hbt
        induction xs with
        | nil => simp at hx
        | cons y ys ihy =>
          rw [hO.all_have_type _ _ _ _ (all_pure_wf hO hQ hW hR vars ht hC _)] at hall
          simp only [Bool.and_eq_true] at hall
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hall.1
          · exact ihy hall.2 (fun w hw => hsz w (by simp [hw])) hx
      exact ihs (sizeOf x) (hsz x hx) x (Nat.le_refl _) n vars ht hC hx' x' hr
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty
  | @tuple ts ht iht =>
    intro hC hty
    cases v
    case TupleV vs =>
      (rw [hO.has_type] at hty <;> try (first | pwf))
      simp only [] at hty
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      intro v' hr
      simp only [pureKind] at hr
      obtain ⟨vs', rfl⟩ := hV.tuple hr
      refine ev_tuple ?_
      revert vs'
      clear iht
      have hp : ∀ t ∈ ts, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B t := ht
      clear ht hv ihn
      revert hty hsz hp
      induction vs generalizing ts with
      | nil =>
        intro hty _ _
        cases ts with
        | nil => exact fun vs' hr => by rw [hV.nil hr]; exact values_refl' _
        | cons _ _ =>
          (rw [hO.have_types] at hty <;> try (first | ewf)); simp at hty
      | cons w ws ih =>
        intro hty hsz hp
        cases ts with
        | nil => (rw [hO.have_types] at hty <;> try (first | ewf)); simp at hty
        | cons u us =>
          rw [hO.have_types _ _ _ _ (have_types_pure_wf hO hQ hW hR vars hC _ _ hp)] at hty
          simp only [Bool.and_eq_true] at hty
          intro vs' hr
          simp only [pureKinds] at hr
          obtain ⟨w', ws', rfl, h1, h2⟩ := hV.cons hr
          rw [EVs, values_cons, Bool.and_eq_true]
          exact ⟨ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) n vars (hp u (by simp)) hC hty.1
              _ h1,
            ih hty.2 (fun w h => hsz w (by simp [h])) (fun t h => hp t (by simp [h])) _ h2⟩
    all_goals (rw [hO.has_type] at hty <;> try (first | ewf)); simp at hty

theorem rel_pureRel : PureRel S (fun t => encTy N t = t) (fun k v w => Rel O P N R E T0 S k v w) where
  int h := by cases h; rfl
  bool h := by cases h; rfl
  prim h := by cases h; rfl
  tuple h := by cases h <;> exact ⟨_, rfl⟩
  nil h := by cases h; rfl
  cons h := by cases h with | tupleCons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  adt h hc ht := by
    simp only [encTy, Ty.TupleType.injEq] at ht
    cases h with
    | adt h' hr htps =>
      rw [hc] at h'
      cases h'
      obtain rfl := htps.elim (fun h => h.1) (fun h => h.1.trans ht)
      exact ⟨_, rfl, hr⟩
  set h ht := by
    obtain ⟨_, t', _, xs', e, rfl, he, ht'⟩ := rel_set_inv h
    cases e
    exact ⟨_, _, rfl, ht'.1.trans ht, he⟩
  map h ht hu := by
    obtain ⟨_, kt', _, vt', _, xs', _, d', e, rfl, he, hd, hk', hv'⟩ := rel_map_inv h
    cases e
    exact ⟨_, _, _, _, rfl, hk'.1.trans ht, hv'.1.trans hu, he, hd⟩

/-- Values of types of `PureTy` relate only to themselves, up to refinements in the types of sets and maps. -/
theorem rel_pure_eq (hO : O.Sound) (hSo : S.Ok) {Q : Program} (hQ : SortsIn S.sorts S.invs Q)
    (hR : PredWF O S.sorts (Inox.CallPred.Pred S.calls) Q)
    (sz : Nat) (v : Value) (hs : sizeOf v ≤ sz) (n : Nat) {B : List Id} {T : Ty}
    {tenv : List TypeBinding} (vars : List Binding)
    (hT : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B T)
    (hC : Cond S.sorts S.ok (Inox.CallPred.Pred S.calls) n B tenv tenv)
    (hv : O.has_type Q (.Env tenv vars) v T = true) (v' : Value)
    (hr : Rel O P N R E T0 S (pureKind S.paramKind T) v v') : equiv_value v' v = true :=
  pureRel_eq hO hSo rel_pureRel (fun h hC => encTy_resolve_pure hO N h hC) hQ hR sz v hs n vars hT hC hv v' hr

/-- The relations `V` that relate values of sorts at kinds `.app` as `Rel` does: by the fields of the
constructors of `S.pctors`, at the same type arguments where these are of `A`. -/
def AppRel (S : Sig) (A : Ty → Prop) (V : Kind → Value → Value → Prop) : Prop :=
  ∀ {s : Id} {ks : List Kind} {c : Id} {tps : List Ty} {vs : List Value} {w : Value},
    V (.app s ks) (.ADTV c tps vs) w → A (.TupleType tps) →
      ∃ fs ws, S.pctors c = some (s, fs) ∧ w = .ADTV c tps ws ∧
        V (.tuple ((substFields ks fs).map Prod.snd)) (.TupleV vs) (.TupleV ws)

theorem rel_appRel : AppRel S (fun t => encTy N t = t) (fun k v w => Rel O P N R E T0 S k v w) := by
  intro s ks c tps vs w h ht
  simp only [encTy, Ty.TupleType.injEq] at ht
  cases h with
  | app h hr htps _ => exact ⟨_, _, h, by rw [htps, ht], hr⟩

theorem relBack_appRel : AppRel S (fun t => encTy N t = t ∧ noBag N t = true)
    (fun k v w => Rel O P N R E T0 S k w v) := by
  intro s ks c tps vs w h ht
  simp only [encTy, Ty.TupleType.injEq, noBag] at ht
  cases h with
  | app h hr htps hnb =>
    obtain rfl := encTys_inj hnb ht.2 (htps.symm.trans ht.1.symm)
    exact ⟨_, _, h, rfl, hr⟩

open Inox.Equivalent in
/-- Values of types of `InstKind` relate only to themselves, up to refinements in the types of sets
and maps, by the relations of `PureRel` and `AppRel`. -/
theorem instRel_eq (hO : O.Sound) (hSo : S.Ok) (hPc : S.PCtorsOk) {A : Ty → Prop}
    {V : Kind → Value → Value → Prop} (hV : PureRel S A V) (hV' : AppRel S A V)
    (hA : ∀ {n B T tenv}, PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) B T →
      Cond S.sorts S.ok (Inox.CallPred.Pred S.calls) n B tenv tenv → A (erase (O.resolve tenv T)))
    (hA' : ∀ {n B T tenv}, PureTy S.sorts (fun _ => True) (Inox.CallPred.Pred S.calls) B T →
      Cond S.sorts (fun _ => True) (Inox.CallPred.Pred S.calls) n B tenv tenv → A (erase (O.resolve tenv T)))
    {Q : Program}
    (hQ : SortsIn S.sorts S.invs Q) (hR : PredWF O S.sorts (Inox.CallPred.Pred S.calls) Q) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {G : List (Id × Kind)} {T : Ty} {k : Kind}
      {tenv : List TypeBinding} (vars : List Binding), S.inst G T k → CondI S n G tenv →
        O.has_type Q (.Env tenv vars) v T = true → ∀ v', V k v v' → equiv_value v' v = true := by
  have hW := sortsWF_true hSo.1
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro G T k tenv vars hT hC hty v' hr
  have wf : ∀ {T : Ty} {k : Kind} (vars : List Binding) (v : Value), S.inst G T k →
      O.WF (.has_type Q (.Env tenv vars) v T) :=
    fun vars v h => pure_wf hO hQ hW hR vars (inst_pure h) (hC.cond n) v
  cases hT with
  | pure h => exact pureRel_eq hO hSo hV hA hQ hR (sizeOf v) v (Nat.le_refl _) 0 vars h (by simp [Cond]) hty v' hr
  | tparam h =>
    rw [hO.has_type _ _ _ _ (wf vars v (.tparam h))] at hty
    cases n with
    | zero => simp only [CondI] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨u, uenv, G', h1, h2, hC'⟩ := hC _ _ h
      simp only [env_types] at hty
      rw [h1] at hty
      exact ihn m (Nat.lt_succ_self m) [] h2 hC' hty v' hr
  | tupleNil =>
    rw [hO.has_type _ _ _ _ (wf vars v .tupleNil)] at hty
    cases v
    case TupleV vs =>
      cases vs with
      | nil =>
        obtain ⟨ws, rfl⟩ := hV.tuple hr
        rw [hV.nil hr]; exact eqv_refl _
      | cons _ _ =>
        simp at hty
        (rw [hO.have_types] at hty <;> try (first | ewf)); simp at hty
    all_goals simp at hty
  | @tupleCons t ts k ks h hr' =>
    cases v
    case TupleV vs =>
      cases vs with
      | nil =>
        rw [hO.has_type _ _ _ _ (wf vars _ (.tupleCons h hr'))] at hty
        simp at hty
        (rw [hO.have_types] at hty <;> try (first | ewf)); simp at hty
      | cons w ws =>
        obtain ⟨ws0, rfl⟩ := hV.tuple hr
        obtain ⟨w', ws', rfl, h1, h2⟩ := hV.cons hr
        rw [(tuple_typed hO (wf vars w h) (wf vars _ hr')).2] at hty
        simp only [Bool.and_eq_true] at hty
        have s1 : sizeOf w < sz := by simp at hv; omega
        have s2 : sizeOf (Value.TupleV ws) < sz := by simp at hv ⊢; omega
        have e1 := ihs _ s1 w (Nat.le_refl _) n vars h hC hty.1 w' h1
        have e2 := ihs _ s2 _ (Nat.le_refl _) n vars hr' hC hty.2 _ h2
        exact ev_tuple (by
          rw [EVs, values_cons, Bool.and_eq_true]
          refine ⟨e1, ?_⟩
          rw [Inox.Equivalent.eqv_iff] at e2
          obtain ⟨_, he, e2⟩ := e2
          cases he
          exact e2)
    all_goals (rw [hO.has_type _ _ _ _ (wf vars _ (.tupleCons h hr'))] at hty; simp at hty)
  | @app s args ks tps ctors hs hl ha hp =>
    cases v
    case ADTV c vtps vs =>
      obtain ⟨fs, hlc, hvt, hps, -⟩ :=
        (has_type_adt hO hQ hs tenv vars c vtps vs args (wf vars _ (.app hs hl ha hp))).1 hty
      have hCc := hC.cond n
      have hpa := (inst_pure ha).tuple_inv
      have hvA : A (.TupleType vtps) := by
        have := hA' (.tuple hpa) hCc
        rw [hO.resolve] at this
        simpa only [erase, hvt] using this
      obtain ⟨fs', vs', hc', rfl, hr'⟩ := hV' hr hvA
      obtain ⟨pfs, hpc, hpf⟩ := hPc s tps ctors hs hp c fs (mem_of_lookup' hlc)
      have e : fs' = pfs := by
        rw [hpc] at hc'
        simp only [Option.some.injEq, Prod.mk.injEq] at hc'
        exact hc'.2.symm
      subst e
      refine ev_adt ?_
      rw [substFields_snd] at hr'
      have hC2 : CondI S (n + 1) ((paramKindsAt 0 tps).map fun p => (p.1, substKind ks p.2))
          (bind_types tps args tenv) := fun a k hk => by
        obtain ⟨u, h1, h2⟩ := inst_bind (tenv := tenv) tps args 0 hl
          (fun i t ht => by simpa using inst_tuple ha i t ht) a k hk
        exact ⟨u, tenv, G, h1, h2, hC⟩
      have hCb := cond_bind (tenv := tenv) (tenv' := tenv) hpa (fun _ _ => trivial) hl hCc
      have hfs := fun p hp => (hSo.1 s tps ctors hs c fs (mem_of_lookup' hlc) p hp).mono
        (ok' := fun _ => True) (fun _ _ => trivial) (fun _ h => h)
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      clear hlc hv ihn hty hpc hp hr hvA
      generalize ([] : List Binding) = vars0 at hps
      generalize fs'.map Prod.snd = fks at hpf hr'
      revert hsz hpf hps hfs hr'
      induction vs generalizing fs fks vars0 vs' with
      | nil =>
        intro _ _ hps hpf hr'
        cases fs with
        | nil =>
          cases fks with
          | nil => rw [hV.nil hr']; exact values_refl' _
          | cons _ _ => simp [PFields] at hpf
        | cons _ _ => (rw [hO.params_have_types] at hps <;> try wf_leaf); simp at hps
      | cons w rest ih =>
        intro hfs hsz hps hpf hr'
        cases fs with
        | nil => (rw [hO.params_have_types] at hps <;> try wf_leaf); simp at hps
        | cons p fs =>
          cases fks with
          | nil => simp [PFields] at hpf
          | cons fk fks =>
          cases p with
          | Param x t =>
          simp only [PFields] at hpf
          rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hR hCb _ _ _ hfs)] at hps
          simp only [Bool.and_eq_true, env_bind] at hps
          simp only [substKinds] at hr'
          obtain ⟨w', ws', rfl, h1, h2⟩ := hV.cons hr'
          rw [EVs, values_cons, Bool.and_eq_true]
          exact ⟨ihs _ (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0 (hpf.1.subst ks) hC2 hps.1 w' h1,
            ih fs _ _ fks (fun p hp => hfs p (by simp [hp])) (fun w hw => hsz w (by simp [hw])) hps.2
              hpf.2 h2⟩
    all_goals (rw [hO.has_type _ _ _ _ (wf vars _ (.app hs hl ha hp))] at hty; simp at hty)

/-- Values of types of `InstKind` relate only to themselves, up to refinements in the types of sets
and maps. -/
theorem rel_inst_eq (hO : O.Sound) (hSo : S.Ok) (hPc : S.PCtorsOk) {Q : Program}
    (hQ : SortsIn S.sorts S.invs Q) (hR : PredWF O S.sorts (Inox.CallPred.Pred S.calls) Q) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {G : List (Id × Kind)} {T : Ty} {k : Kind}
      {tenv : List TypeBinding} (vars : List Binding), S.inst G T k → CondI S n G tenv →
        O.has_type Q (.Env tenv vars) v T = true → ∀ v', Rel O P N R E T0 S k v v' → equiv_value v' v = true :=
  instRel_eq hO hSo hPc rel_pureRel rel_appRel (fun h hC => encTy_resolve_pure hO N h hC)
    (fun h hC => encTy_resolve_pure hO N h hC) hQ hR

/-- The values of `P` that relate to a value of the type `t` of `Ps`, at the kind `k`, are of the
type `t'` of `P`. -/
def PairTyped (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (tys tys' : List TypeBinding) (t t' : Ty) (k : Kind) : Prop :=
  ∀ vars vars' v v', Rel O P N R E T0 S k v v' → O.has_type Ps (.Env tys vars) v t = true →
    O.has_type P (.Env tys' vars') v' t' = true

/-- The values of `P` that relate to an element `i` are of the type of these elements. -/
def Owned (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (T0 : Nat → Ty) (i : Nat) : Prop :=
  ElemTy O P (encTy N (T0 i)) ∧
    ∀ v v', R i v v' → O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true

theorem elem_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {tys tys' : List TypeBinding}
    {i : Nat} {A A' : Ty} {k : Kind} (hq : S.quant i = true) (hk : BagKind S i k)
    (eS : O.resolve tys A = T0 i) (eP : O.resolve tys' A' = encTy N (T0 i))
    (he : ∀ v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true) :
    PairTyped O Ps P N R E T0 S tys tys' A A' k := by
  intro vars vars' v v' hr hv
  have hA := hB.typed i hq
  rw [hA.tyS.same tys vars _ v eS] at hv
  rw [hA.tyP.same tys' vars' _ v' eP]
  exact he v v' (rel_bagKind hB.toBaseCore hk hr) hv

theorem pure_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {tys tys' : List TypeBinding} {t : Ty}
    (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t) :
    PairTyped O Ps P N R E T0 S tys tys' t t (pureKind S.paramKind t) := by
  have hO := hB.sound
  intro vars vars' v v' hr hv
  have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  rw [has_type_ev hB.typing (rel_pure_eq hO hSo hB.sortsS pS (sizeOf v) v (Nat.le_refl _) 0 vars h (by simp [Cond]) hv
    v' hr)]
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  rw [← has_type_same hO hB.sortsS hB.sortsP hSo.1 pS pP
    (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v) v
    (Nat.le_refl _) 0 vars vars' h (by simp [Cond])]
  exact hv

theorem inst_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hPc : S.PCtorsOk)
    (hC : Inox.CallPred.Same S.calls Ps P) {tys tys' : List TypeBinding} {t : Ty} {k : Kind}
    (h : S.inst [] t k) : PairTyped O Ps P N R E T0 S tys tys' t t k := by
  have hO := hB.sound
  intro vars vars' v v' hr hv
  have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  rw [has_type_ev hB.typing (rel_inst_eq hO hSo hPc hB.sortsS pS (sizeOf v) v (Nat.le_refl _) 0 vars h rfl hv v' hr)]
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  rw [← has_type_same hO hB.sortsS hB.sortsP (sortsWF_true hSo.1) pS pP
    (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v) v
    (Nat.le_refl _) 0 vars vars' (inst_pure h) (by simp [Cond])]
  exact hv

theorem bag_pair (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {i : Nat} {A A' : Ty}
    {tys tys' : List TypeBinding} (ho : Owned O P N R T0 i)
    (eP : O.resolve tys' A' = encTy N (T0 i)) :
    PairTyped O Ps P N R E T0 S tys tys' (.BagType A) (.ADTType N.wbag [A']) (.bag i) := by
  intro vars vars' v v' hr _
  have hO := hB.sound
  cases hr with
  | bag _ t xs c args hxs henc hc ht hto =>
  obtain ⟨⟨d, ks, sh⟩, _⟩ := henc
  refine hO.det (has_type_wrap hO hB.names hB.bags hB.sort hB.wrap ?_ hto
    (shape_of sh fun k' hk => ?_) vars')
  · rw [hO.resolve_all]
    simp only [hO.resolve_all tys' [], Semantics.erase_all, eP, ho.1.erased]
  · obtain ⟨k, hk⟩ := shape_keys sh k' hk
    exact hO.det_true (ho.1.wf tys' [] _ k' eP) (by
      simp only [Oracle.answer]
      rw [ho.1.same tys' [] _ k' eP]; exact ho.2 k k' hk)

theorem set_pair (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' : Ty} {k : Kind}
    {tys tys' : List TypeBinding} (hA : TypedAlike O Ps P N R E T0 S tys tys' A A' k)
    (hp : PairTyped O Ps P N R E T0 S tys tys' A A' k) (hk : Fo S k)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A))) :
    PairTyped O Ps P N R E T0 S tys tys' (.SetType A) (.SetType A') (.set k) := by
  intro vars vars' v v' hr hv
  have hO := hB.sound
  obtain ⟨t, t', xs, xs', rfl, rfl, he, ht⟩ := rel_set_inv hr
  obtain ⟨_, _, e, hb, hx, hd⟩ := (set_iff hO fun x _ => hA.wfS vars x).1 hv
  cases e
  simp only [env_types] at hb
  refine (set_iff hO fun x _ => hA.wfP vars' x).2 ⟨_, _, rfl, ?_, fun x' hx' => ?_,
    (distinct_alike hB hk he).1 hd⟩
  · rw [ht.1, hb]; exact hT.symm
  · obtain ⟨x, hx1, hr⟩ := he.symm.left' x' hx'
    exact hp vars vars' x x' hr (hx x hx1)

theorem map_pair (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' B B' : Ty}
    {kk kv : Kind} {tys tys' : List TypeBinding}
    (hA : TypedAlike O Ps P N R E T0 S tys tys' A A' kk)
    (hV : TypedAlike O Ps P N R E T0 S tys tys' B B' kv)
    (pA : PairTyped O Ps P N R E T0 S tys tys' A A' kk)
    (pV : PairTyped O Ps P N R E T0 S tys tys' B B' kv) (hk : Fo S kk)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A)))
    (hU : erase (O.resolve tys' B') = encTy N (erase (O.resolve tys B))) :
    PairTyped O Ps P N R E T0 S tys tys' (.MapType A B) (.MapType A' B') (.map kk kv) := by
  intro vars vars' v v' hr hv
  have hO := hB.sound
  obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, he, hd, ht, ht'⟩ := rel_map_inv hr
  obtain ⟨_, _, _, _, e, hb, hc, hdt, hx, hn⟩ :=
    (map_iff hO (fun x _ => hA.wfS vars x) fun x _ => hV.wfS vars x).1 hv
  cases e
  simp only [env_types] at hb hc
  refine (map_iff hO (fun x _ => hA.wfP vars' x) fun x _ => hV.wfP vars' x).2 ⟨_, _, _, _, rfl,
    ?_, ?_, pV vars vars' _ _ hd hdt, fun k' w' hm => ?_, (distinct_alike hB hk he.keys).1 hn⟩
  · rw [ht.1, hb]; exact hT.symm
  · rw [ht'.1, hc]; exact hU.symm
  · obtain ⟨⟨k, w⟩, hm1, hr⟩ := he.symm.left' _ hm
    have h := hx k w hm1
    exact ⟨pA vars vars' k k' hr.1 h.1, pV vars vars' w w' hr.2 h.2⟩

theorem nil_pair (hO : O.Sound) {tys tys' : List TypeBinding} :
    PairTyped O Ps P N R E T0 S tys tys' (.TupleType []) (.TupleType []) (.tuple []) := by
  intro vars vars' v v' hr _
  cases hr
  exact (nil_typed hO P _ _).2.2 rfl

theorem cons_pair (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {ts ts' : List Ty}
    {k : Kind} {ks : List Kind} (hA : TypedAlike O Ps P N R E T0 S tys tys' t t' k)
    (hr : TypedAlike O Ps P N R E T0 S tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks))
    (pA : PairTyped O Ps P N R E T0 S tys tys' t t' k)
    (pr : PairTyped O Ps P N R E T0 S tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks)) :
    PairTyped O Ps P N R E T0 S tys tys' (.TupleType (t :: ts)) (.TupleType (t' :: ts'))
      (.tuple (k :: ks)) := by
  intro vars vars' v v' h hv
  obtain ⟨u, us, rfl, h1, h2⟩ :=
    (tuple_iff hO (fun x _ => hA.wfS vars x) fun x _ => hr.wfS vars x).1 hv
  cases h with
  | tupleCons r1 r2 =>
  exact (tuple_iff hO (fun x _ => hA.wfP vars' x) fun x _ => hr.wfP vars' x).2
    ⟨_, _, rfl, pA vars vars' _ _ r1 h1, pr vars vars' _ _ r2 h2⟩

theorem refine_pair (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind} {x : Id}
    {p p' : Expr} (h : TypedAlike O Ps P N R E T0 S tys tys' t t' k)
    (pA : PairTyped O Ps P N R E T0 S tys tys' t t' k)
    (hp : ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
      O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
      O.holds Ps (.Env tys (.Binding x v :: vars)) p =
        O.holds P (.Env tys' (.Binding x v' :: vars')) p') :
    PairTyped O Ps P N R E T0 S tys tys' (.RefinementType x t p) (.RefinementType x t' p') k := by
  intro vars vars' v v' hr hv
  have h' := refine_alike hO h hp
  have iff : ∀ (Q : Program) (tenv : List TypeBinding) (vars : List Binding) (v : Value) (t : Ty)
      (p : Expr), O.WF (.has_type Q (.Env tenv vars) v (.RefinementType x t p)) →
      (O.has_type Q (.Env tenv vars) v (.RefinementType x t p) = true ↔
        O.has_type Q (.Env tenv vars) v t = true ∧
          O.holds Q (.Env tenv (.Binding x v :: vars)) p = true) := fun Q tenv vars v t p hw => by
    rw [hO.has_type _ _ _ _ hw]
    cases v <;> simp only [env_bind, Bool.and_eq_true]
  obtain ⟨h1, h2⟩ := (iff _ _ _ _ _ _ (h'.wfS vars v)).1 hv
  exact (iff _ _ _ _ _ _ (h'.wfP vars' v')).2
    ⟨pA vars vars' v v' hr h1, (hp vars vars' v v' hr).2.2 ▸ h2⟩

/-- The elements of the bags in the type are of types without refinements. -/
def BagsPlain : Ty → Prop
  | .BagType t => erase t = t
  | .SetType t | .RefinementType _ t _ => BagsPlain t
  | .MapType k v => BagsPlain k ∧ BagsPlain v
  | .TupleType [] => True
  | .TupleType (t :: ts) => BagsPlain t ∧ BagsPlain (.TupleType ts)
  | _ => True

/-- The elements of the bags in the type are of types that satisfy `ok`. -/
def BagsOf (ok : Ty → Prop) : Ty → Prop
  | .BagType t => ok t
  | .SetType t | .RefinementType _ t _ => BagsOf ok t
  | .MapType k v => BagsOf ok k ∧ BagsOf ok v
  | .TupleType [] => True
  | .TupleType (t :: ts) => BagsOf ok t ∧ BagsOf ok (.TupleType ts)
  | _ => True

/-- The type, and those of the parts of its values but for the elements of bags, satisfy `ok`. -/
def PartsOf (ok : Ty → Prop) : Ty → Prop
  | .BagType t => ok (.BagType t)
  | .SetType t => ok (.SetType t) ∧ PartsOf ok t
  | .RefinementType x t p => ok (.RefinementType x t p) ∧ PartsOf ok t
  | .MapType k v => ok (.MapType k v) ∧ PartsOf ok k ∧ PartsOf ok v
  | .TupleType [] => ok (.TupleType [])
  | .TupleType (t :: ts) => ok (.TupleType (t :: ts)) ∧ PartsOf ok t ∧ PartsOf ok (.TupleType ts)
  | t => ok t

theorem PartsOf.self {ok : Ty → Prop} {t : Ty} (h : PartsOf ok t) : ok t := by
  unfold PartsOf at h
  split at h <;> first | exact h | exact h.1

theorem PartsOf.mono {ok ok' : Ty → Prop} (h : ∀ A, ok A → ok' A) : ∀ {t : Ty}, PartsOf ok t → PartsOf ok' t
  | .BagType _, hb => by
    simp only [PartsOf] at hb ⊢; exact h _ hb
  | .SetType _, hb | .RefinementType _ _ _, hb => by
    simp only [PartsOf] at hb ⊢; exact ⟨h _ hb.1, PartsOf.mono h hb.2⟩
  | .MapType _ _, hb => by
    simp only [PartsOf] at hb ⊢; exact ⟨h _ hb.1, PartsOf.mono h hb.2.1, PartsOf.mono h hb.2.2⟩
  | .TupleType [], hb => by
    simp only [PartsOf] at hb ⊢; exact h _ hb
  | .TupleType (_ :: _), hb => by
    simp only [PartsOf] at hb ⊢; exact ⟨h _ hb.1, PartsOf.mono h hb.2.1, PartsOf.mono h hb.2.2⟩
  | .UnitType, hb | .CharType, hb | .StringType, hb | .IntegerType, hb | .BooleanType, hb | .RealType, hb
  | .BVType _ _, hb | .FPType _ _, hb | .RoundingModeType, hb | .TypeParameter _, hb | .FunctionType _ _, hb | .ADTType _ _, hb | .PropType, hb
  | .PiType _ _, hb | .SigmaType _ _, hb => by
    simp only [PartsOf] at hb ⊢; exact h _ hb

/-- What `PartsOf` asks of a type, in environments that make the types of elements `Te`: that the elements of
this type satisfy `pair`, and, of a type of bags, that the elements of these satisfy `own`. -/
def PartOk (Te : Nat → Ty → Prop) (own pair : Nat → Prop) (T : Ty) : Prop :=
  (∀ i, Te i T → pair i) ∧ ∀ A, T = .BagType A → ∀ i, Te i A → own i

theorem PartOk.imp {Te : Nat → Ty → Prop} {own own' pair pair' : Nat → Prop} (h1 : ∀ i, own i → own' i)
    (h2 : ∀ i, pair i → pair' i) {T : Ty} (h : PartOk Te own pair T) : PartOk Te own' pair' T :=
  ⟨fun i hi => h2 i (h.1 i hi), fun A e i hi => h1 i (h.2 A e i hi)⟩

/-- A type that refines another one and has no refinements is that one. -/
theorem refines_plain : ∀ {T A : Ty}, Refines T A → erase A = A → A = T
  | _, _, .refl, _ => rfl
  | _, _, .refine _, h => absurd h (erase_ne _ _ _ _)
  | _, _, .tupleCons h hr, e => by
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at e
    have h1 := refines_plain h e.1
    have h2 := refines_plain hr (by simp only [erase, e.2])
    cases h2
    rw [h1]
  | _, _, .bag h, e => by
    simp only [erase, Ty.BagType.injEq] at e; rw [refines_plain h e]
  | _, _, .set h, e => by
    simp only [erase, Ty.SetType.injEq] at e; rw [refines_plain h e]
  | _, _, .map hk h, e => by
    simp only [erase, Ty.MapType.injEq] at e; rw [refines_plain hk e.1, refines_plain h e.2]
  | _, _, .adt h, e => by
    simp only [erase, Ty.ADTType.injEq, true_and] at e
    have h2 := refines_plain h (by simp only [erase, e])
    cases h2; rfl
  | _, _, .fn h hr, e => by
    simp only [erase, Ty.FunctionType.injEq] at e
    have h2 := refines_plain h (by simp only [erase, e.1])
    cases h2; rw [refines_plain hr e.2]
  | _, _, .pi _ _, e => by simp [erase] at e
  | _, _, .sigma _, e => by simp [erase] at e

/-- The encoder makes the type of `P` of a type without refinements. -/
theorem paramKind_plain {Te : Nat → Ty → Prop} {t t' : Ty} {k : Kind}
    (h : ParamKind S N Te t t' k) : erase t = t → t' = encTy N t := by
  induction h with
  | elem _ _ _ hT _ => exact fun _ => hT
  | pure h => exact fun _ => (encTy_pure N h).symm
  | inst h => exact fun _ => (encTy_pure N (inst_pure h)).symm
  | bag _ _ _ _ _ _ ih =>
    intro e
    simp only [erase, Ty.BagType.injEq] at e
    simp only [encTy, ih e]
  | set _ _ _ _ _ ih =>
    intro e
    simp only [erase, Ty.SetType.injEq] at e
    simp only [encTy, ih e]
  | map _ _ _ _ _ _ _ _ _ _ ih ih' =>
    intro e
    simp only [erase, Ty.MapType.injEq] at e
    simp only [encTy, ih e.1, ih' e.2]
  | tupleNil => exact fun _ => by simp only [encTy, encTys]
  | tupleCons _ _ ih ihr =>
    intro e
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at e
    have h := ihr (by simp only [erase, e.2])
    simp only [encTy, Ty.TupleType.injEq] at h
    simp only [encTy, encTys, ih e.1, h]
  | refine _ _ _ => exact fun e => absurd e (erase_ne _ _ _ _)

/-- The type of `P` is what the encoder makes of the type, up to refinements. -/
theorem paramKind_erase (hO : O.Sound) {Te : Nat → Ty → Prop} (tys : List TypeBinding) {t t' : Ty}
    {k : Kind} (h : ParamKind S N Te t t' k) :
    erase (O.resolve tys t') = erase (O.resolve tys (encTy N t)) := by
  induction h with
  | elem _ _ _ hT _ => rw [hT]
  | pure h => rw [encTy_pure N h]
  | inst h => rw [encTy_pure N (inst_pure h)]
  | bag _ _ _ _ _ _ ih =>
    rw [encTy, hO.resolve, hO.resolve tys (.ADTType _ _)]
    simp only [hO.resolve_all, erase, erase_all, ih]
  | set _ _ _ _ _ ih =>
    rw [encTy, hO.resolve, hO.resolve tys (.SetType (encTy N _))]
    simp only [erase, ih]
  | map _ _ _ _ _ _ _ _ _ _ ih ih' =>
    rw [encTy, hO.resolve, hO.resolve tys (.MapType (encTy N _) (encTy N _))]
    simp only [erase, ih, ih']
  | tupleNil => rw [encTy, encTys]
  | tupleCons _ _ ih ihr =>
    rw [encTy, hO.resolve, hO.resolve tys (.TupleType (encTys N _))] at ihr
    simp only [erase, Ty.TupleType.injEq] at ihr
    rw [encTy, encTys, hO.resolve, hO.resolve tys (.TupleType (_ :: encTys N _))]
    simp only []
    rw [hO.resolve_all, hO.resolve_all tys (encTy N _ :: _)]
    simp only [erase, erase_all, ih, ihr]
  | refine _ _ ih =>
    rw [encTy, hO.resolve, hO.resolve tys (.RefinementType _ (encTy N _) _)]
    simp only [erase, ih]

/-- The values of `P` that relate to a value of a type of the input are of the type that the
encoder makes of it. -/
theorem param_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
    (he : ∀ i, S.quant i = true → ∀ v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true)
    {t t' : Ty} {k : Kind} (h : ParamKind S N Te t t' k)
    (hp : BagsPlain t) (ho : BagsOf (fun A => ∀ i, Te i A → Owned O P N R T0 i) t) :
    PairTyped O Ps P N R E T0 S tys tys' t t' k := by
  have hO := hB.sound
  induction h with
  | @elem i T T' k h hq hk hT' hn =>
    exact elem_pair hB hq hk (hT.2.2.2 i _ h hq) (hT' ▸ hT.exactP hB.sound h hq) (he i hq)
  | pure h => exact pure_pair hB hSo hC h
  | inst h hPc hw => exact inst_pair hB hSo hPc hC h
  | @bag i T A A' k h hk hi hA hA' hq ih =>
    simp only [BagsPlain] at hp
    simp only [BagsOf] at ho
    obtain rfl := refines_plain hA hp
    obtain rfl := paramKind_plain h hp
    exact bag_pair hB.toBaseCore (ho i hi) (hT.exactP hB.sound hi hq)
  | set h hk hA hA' hn ih =>
    simp only [BagsPlain] at hp
    simp only [BagsOf] at ho
    exact set_pair hB.toBaseCore (param_alike hB hSo hC hT h) (ih hp ho) hk
      (refines_enc hO hT.2.2.1 hA hA' hn).1
  | map h h' hf hA hA' hn hV hV' hm _ ihk ihv =>
    simp only [BagsPlain] at hp
    simp only [BagsOf] at ho
    exact map_pair hB.toBaseCore (param_alike hB hSo hC hT h) (param_alike hB hSo hC hT h')
      (ihk hp.1 ho.1) (ihv hp.2 ho.2) hf (refines_enc hO hT.2.2.1 hA hA' hn).1
      (refines_enc hO hT.2.2.1 hV hV' hm).1
  | tupleNil => exact nil_pair hO
  | tupleCons h h' iht ihr =>
    simp only [BagsPlain] at hp
    simp only [BagsOf] at ho
    exact cons_pair hO (param_alike hB hSo hC hT h) (param_alike hB hSo hC hT h') (iht hp.1 ho.1)
      (ihr hp.2 ho.2)
  | refine h hq ih =>
    simp only [BagsPlain] at hp
    simp only [BagsOf] at ho
    exact refine_pair hO (param_alike hB hSo hC hT h) (ih hp ho) (hB.refined0 hq hT)

/-- `param_pair` for the values of a type without its refinements, in environments without
bindings. -/
theorem arg_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys')
    (he : ∀ i, S.quant i = true → ∀ v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true)
    {t : Ty} {k : Kind} (h : ArgTy S N Te t k)
    (ho : BagsOf (fun A => ∀ i, Te i A → Owned O P N R T0 i) t) :
    PairTyped O Ps P N R E T0 S [] [] (erase (O.resolve tys t))
      (erase (O.resolve tys' (encTy N t))) k := by
  have hO := hB.sound
  have enc0 : ∀ i, O.resolve [] (encTy N (T0 i)) = encTy N (T0 i) := fun i => by
    have h := resolve_enc hO N [] (T0 i)
    rwa [hB.closed] at h
  have enc : ∀ {t : Ty}, noBag N t = true →
      erase (O.resolve [] (erase (O.resolve tys' (encTy N t)))) =
        encTy N (erase (O.resolve [] (erase (O.resolve tys t)))) := fun hn => by
    rw [hT.2.2.1.1, resolve_enc hO, erase_enc]
    exact (refines_enc hO (TysRel.nil N) .refl .refl
      (noBag_erase N _ (noBag_resolve hO N tys _ (hT.2.2.1.2 _ hO) hn))).1
  induction h with
  | @elem i t k h hq hk =>
    have e := hB.erased i
    exact elem_pair hB hq hk (by rw [hT.1 i _ h, hB.closed])
      (by rw [hT.2.1 i _ h, enc0]) (he i hq)
  | refine _ ih =>
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [BagsOf] at ho
    simpa only [erase] using ih ho
  | pure h hc he =>
    rw [he, resolve_closed hO _ _ hc, resolve_closed hO _ _ hc]
    exact pure_pair hB hSo hC h
  | inst h hc he hPc _ =>
    rw [he, resolve_closed hO _ _ hc, resolve_closed hO _ _ hc]
    exact inst_pair hB hSo hPc hC h
  | @bag i t k _ hk hi ih =>
    have e := hB.erased i
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [BagsOf] at ho
    simp only [erase, hO.resolve_all, erase_all]
    exact bag_pair hB.toBaseCore (ho i hi) (by rw [hT.2.1 i _ hi, enc0])
  | set h hk hn ih =>
    have hA := arg_alike hB hSo hC hT h
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [BagsOf] at ho
    simp only [erase]
    exact set_pair hB.toBaseCore hA (ih ho) hk (enc hn)
  | map h h' hk hn hm _ ihk ihv =>
    have hA := arg_alike hB hSo hC hT h
    have hV := arg_alike hB hSo hC hT h'
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [BagsOf] at ho
    simp only [erase]
    exact map_pair hB.toBaseCore hA hV (ihk ho.1) (ihv ho.2) hk (enc hn) (enc hm)
  | tupleNil =>
    rw [encTy, encTys, hO.resolve, hO.resolve tys']
    simp only [hO.resolve_all, erase, erase_all]
    exact nil_pair hO
  | tupleCons h h' iht ihr =>
    have hA := arg_alike hB hSo hC hT h
    have hV := arg_alike hB hSo hC hT h'
    simp only [BagsOf] at ho
    have ihr := ihr ho.2
    rw [encTy, encTys, hO.resolve, hO.resolve tys']
    simp only []
    rw [hO.resolve_all tys (_ :: _), hO.resolve_all tys' (_ :: _)]
    simp only [erase, erase_all]
    rw [encTy, hO.resolve, hO.resolve tys'] at ihr hV
    simp only [erase] at ihr hV
    exact cons_pair hO hA hV (iht ho.1) ihr

/-! ## Typing from what the encoded program checks

The values of `P` that relate to a value of the input and check (`value_checks`) at what the encoder
makes of its type are of that type, where the elements of the bags in it that relate and check are
(`OwnedC`). Unlike `Owned`, this holds for elements of types whose kinds don't give their typing:
`value_checks` gives the type arguments of values of sorts and the widths of bit vectors. -/

/-- The value `v` checks at the type `t` up to the names of the variables of closures, for some lambdas of
the program: what `admissible` asks, for given instances of the functions that it calls. -/
def ValChecks (O : Oracle) (P : Program) (gt : List Inst) (t : Ty) (v : Value) : Prop :=
  ∃ L w, equiv_value v w = true ∧ value_checks O P gt L t w = true

theorem ValChecks.tuple {gt : List Inst} {t : Ty} {ts : List Ty} {v : Value} {vs : List Value}
    (h : ValChecks O P gt (.TupleType (t :: ts)) (.TupleV (v :: vs))) :
    ValChecks O P gt t v ∧ ValChecks O P gt (.TupleType ts) (.TupleV vs) := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  cases ws with
  | nil => simp at hE
  | cons w ws =>
    simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at hE
    simp only [value_checks, values_check, Bool.and_eq_true] at h
    exact ⟨⟨L, w, hE.1, h.1⟩, L, .TupleV ws, (Inox.Equivalent.eqv_iff _ _).2 ⟨ws, rfl, hE.2⟩,
      by simpa only [value_checks] using h.2⟩

/-- The fields of a value of a sort that checks do, as a tuple. -/
theorem ValChecks.adt {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {gt : List Inst}
    {s c : Id} {tps vt : List Ty} {vs : List Value}
    (h : ValChecks O (.Program fs cs ss is eqs ft) gt (.ADTType s tps) (.ADTV c vt vs)) :
    ∃ Fs, field_types cs ss s tps c = some Fs ∧
      ValChecks O (.Program fs cs ss is eqs ft) gt (.TupleType (erase_all Fs)) (.TupleV vs) := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  rw [value_checks] at h
  split at h
  · next Fs hF =>
    simp only [Bool.and_eq_true] at h
    exact ⟨Fs, hF, L, .TupleV ws, (Inox.Equivalent.eqv_iff _ _).2 ⟨ws, rfl, hE⟩,
      by simpa only [value_checks] using h.2⟩
  · cases h

theorem all_check_mem {gt : List Inst} {L : List LambdaEntry} {t : Ty} {x : Value} :
    ∀ {xs ys : List Value}, equiv_values xs ys = true → all_check O P gt L t ys = true → x ∈ xs →
      ValChecks O P gt t x
  | [], _, _, _, hx => by cases hx
  | y :: ys, [], hE, _, _ => by simp at hE
  | y :: ys, z :: zs, hE, h, hx => by
    simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at hE
    rw [all_check, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨L, z, hE.1, h.1⟩
    · exact all_check_mem hE.2 h.2 hx

theorem ValChecks.set {gt : List Inst} {A t : Ty} {xs : List Value}
    (h : ValChecks O P gt (.SetType A) (.SetV t xs)) : ∀ x ∈ xs, ValChecks O P gt A x := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨u, ys, rfl, -, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [value_checks, Bool.and_eq_true] at h
  exact fun x hx => all_check_mem hE h.2 hx

theorem map_check_mem {gt : List Inst} {L : List LambdaEntry} {A B : Ty} {a b : Value} :
    ∀ {xs ys : List MapEntry}, equiv_map xs ys = true → map_check O P gt L A B ys = true →
      MapEntry.MapEntry a b ∈ xs → ValChecks O P gt A a ∧ ValChecks O P gt B b
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], hE, _, _ => by simp at hE
  | .MapEntry c d :: ys, .MapEntry c' d' :: zs, hE, h, hx => by
    simp only [equiv_map, Bool.and_eq_true] at hE
    rw [map_check, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with e | hx
    · cases e; exact ⟨⟨L, c', hE.1.1, h.1.1⟩, L, d', hE.1.2, h.1.2⟩
    · exact map_check_mem hE.2 h.2 hx

theorem ValChecks.map {gt : List Inst} {A B k t : Ty} {xs : List MapEntry} {d : Value}
    (h : ValChecks O P gt (.MapType A B) (.MapV k t xs d)) : ValChecks O P gt B d ∧
      ∀ a b, MapEntry.MapEntry a b ∈ xs → ValChecks O P gt A a ∧ ValChecks O P gt B b := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨k2, t2, ys, e, rfl, -, -, hE, hd⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [value_checks, Bool.and_eq_true] at h
  exact ⟨⟨L, e, hd, h.2.2⟩, fun a b hm => map_check_mem hE h.2.1 hm⟩

/-- The values of `P` that relate to an element `i` and check at the type of these elements are of
that type. -/
def OwnedC (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (T0 : Nat → Ty) (i : Nat) : Prop :=
  ElemTy O P (encTy N (T0 i)) ∧ ∀ gt v v', R i v v' →
    ValChecks O P gt (encTy N (T0 i)) v' → O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true

theorem Owned.ownedC {i : Nat} (h : Owned O P N R T0 i) : OwnedC O P N R T0 i :=
  ⟨h.1, fun _ v v' hr _ => h.2 v v' hr⟩

/-- The values of `P` that relate to a value of the input of an element `i` that quantifiers range over and check
at the type of these elements are of that type. -/
def PairE (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop) (T0 : Nat → Ty) (S : Sig)
    (i : Nat) : Prop :=
  S.quant i = true → ∀ gt v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
    ValChecks O P gt (encTy N (T0 i)) v' → O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true

/-- What a type whose values are typed where they relate to typed values and check asks of its parts: the elements
of bags are of `OwnedC`, and the others of `PairE`. -/
abbrev PartsC (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop) (T0 : Nat → Ty) (S : Sig)
    (Te : Nat → Ty → Prop) : Ty → Prop :=
  PartOk Te (OwnedC O P N R T0) (PairE O Ps P N R T0 S)

/-- `PairTyped` for the values of `P` that check at the type of `P`. -/
def PairTypedC (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (tys tys' : List TypeBinding) (t t' : Ty) (k : Kind) : Prop :=
  ∀ gt vars vars' v v', Rel O P N R E T0 S k v v' → O.has_type Ps (.Env tys vars) v t = true →
    ValChecks O P gt (erase (O.resolve tys' t')) v' →
    O.has_type P (.Env tys' vars') v' t' = true

theorem PairTyped.checked {tys tys' : List TypeBinding} {t t' : Ty} {k : Kind}
    (h : PairTyped O Ps P N R E T0 S tys tys' t t' k) :
    PairTypedC O Ps P N R E T0 S tys tys' t t' k :=
  fun _ vars vars' v v' hr hv _ => h vars vars' v v' hr hv

/-- The keys of a tree of the encoder's bags that checks at the elements `A` check at `A`. -/
theorem tree_keys_check (hP : HasBags N P) (hS : HasSort N inv bi P) {gt : List Inst} {A : Ty}
    (hA : erase A = A) {K : Value → Prop} {t : Value} {d : Nat} {ks : List Value}
    (h : Shape N K t d ks) (hc : ValChecks O P gt (.ADTType N.bag [A]) t) :
    ∀ k ∈ ks, ValChecks O P gt A k := by
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨_, hnode, helem⟩ := hP
  obtain ⟨_, hbag, _⟩ := hS
  induction h with
  | leaf => intro k hk; cases hk
  | elem tps k n _ =>
    intro k' hk'
    rw [List.mem_singleton.1 hk']
    obtain ⟨Fs, hF, hc⟩ := hc.adt
    simp only [field_types, helem, hbag, dite_true, same_arity, and_self, subst_types, param_types,
      subst_type, zip_params, ctx_type, Option.some.injEq] at hF
    subst hF
    simp only [erase_all, hA] at hc
    exact hc.tuple.1
  | node tps op l r d1 d2 ks1 ks2 _ _ ih1 ih2 =>
    obtain ⟨Fs, hF, hc⟩ := hc.adt
    simp only [field_types, hnode, hbag, dite_true, same_arity, and_self, subst_types, param_types,
      subst_type, zip_params, ctx_type, Option.some.injEq] at hF
    subst hF
    simp only [erase_all, erase, hA] at hc
    intro k hk
    rcases List.mem_append.1 hk with h | h
    · exact ih1 hc.tuple.2.tuple.1 k h
    · exact ih2 hc.tuple.2.tuple.2.tuple.1 k h

/-- The tree of an encoded bag that checks at the encoder's datatype checks at its datatype of trees. -/
theorem wrap_check (hW : HasWrap N eq P) {gt : List Inst} {A : Ty} (hA : erase A = A)
    {c : Id} {tps : List Ty} {args : List Value}
    (hc : ValChecks O P gt (.ADTType N.wbag [A]) (.ADTV N.wrap tps [.ADTV c tps args])) :
    ValChecks O P gt (.ADTType N.bag [A]) (.ADTV c tps args) := by
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨hwrap, hwbag⟩ := hW
  obtain ⟨Fs, hF, hc⟩ := hc.adt
  simp only [field_types, hwrap, hwbag, dite_true, same_arity, and_self, subst_types, param_types, subst_type, zip_params,
    ctx_type, Option.some.injEq] at hF
  subst hF
  simp only [erase_all, erase, hA] at hc
  exact hc.tuple.1

theorem bag_pairC (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {i : Nat} {A A' : Ty}
    {tys tys' : List TypeBinding} (ho : OwnedC O P N R T0 i)
    (eP : O.resolve tys' A' = encTy N (T0 i)) :
    PairTypedC O Ps P N R E T0 S tys tys' (.BagType A) (.ADTType N.wbag [A']) (.bag i) := by
  intro gt vars vars' v v' hr _ hc
  have hO := hB.sound
  cases hr with
  | bag _ t xs c args hxs henc hc' ht hto =>
  obtain ⟨⟨d, ks, sh⟩, _⟩ := henc
  have er : erase (O.resolve tys' (.ADTType N.wbag [A'])) = .ADTType N.wbag [encTy N (T0 i)] := by
    rw [hO.resolve]
    simp only [hO.resolve_all tys' [A'], hO.resolve_all tys' [], erase, erase_all, eP, ho.1.erased]
  rw [er] at hc
  have keys := tree_keys_check hB.bags hB.sort ho.1.erased sh (wrap_check hB.wrap ho.1.erased hc)
  refine hO.det (has_type_wrap hO hB.names hB.bags hB.sort hB.wrap ?_ hto
    (shape_of sh fun k' hk => ?_) vars')
  · rw [hO.resolve_all]
    simp only [hO.resolve_all tys' [], Semantics.erase_all, eP, ho.1.erased]
  · obtain ⟨k, hk'⟩ := shape_keys sh k' hk
    exact hO.det_true (ho.1.wf tys' [] _ k' eP) (by
      simp only [Oracle.answer]
      rw [ho.1.same tys' [] _ k' eP]; exact ho.2 gt k k' hk' (keys k' hk))

theorem set_pairC (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' : Ty} {k : Kind}
    {tys tys' : List TypeBinding} (hA : TypedAlike O Ps P N R E T0 S tys tys' A A' k)
    (hp : PairTypedC O Ps P N R E T0 S tys tys' A A' k) (hk : Fo S k)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A))) :
    PairTypedC O Ps P N R E T0 S tys tys' (.SetType A) (.SetType A') (.set k) := by
  intro gt vars vars' v v' hr hv hc
  have hO := hB.sound
  obtain ⟨t, t', xs, xs', rfl, rfl, he, ht⟩ := rel_set_inv hr
  obtain ⟨_, _, e, hb, hx, hd⟩ := (set_iff hO fun x _ => hA.wfS vars x).1 hv
  cases e
  simp only [env_types] at hb
  rw [hO.resolve] at hc
  simp only [erase] at hc
  refine (set_iff hO fun x _ => hA.wfP vars' x).2 ⟨_, _, rfl, ?_, fun x' hx' => ?_,
    (distinct_alike hB hk he).1 hd⟩
  · rw [ht.1, hb]; exact hT.symm
  · obtain ⟨x, hx1, hr⟩ := he.symm.left' x' hx'
    exact hp gt vars vars' x x' hr (hx x hx1) (hc.set x' hx')

theorem map_pairC (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A A' B B' : Ty}
    {kk kv : Kind} {tys tys' : List TypeBinding}
    (hA : TypedAlike O Ps P N R E T0 S tys tys' A A' kk)
    (hV : TypedAlike O Ps P N R E T0 S tys tys' B B' kv)
    (pA : PairTypedC O Ps P N R E T0 S tys tys' A A' kk)
    (pV : PairTypedC O Ps P N R E T0 S tys tys' B B' kv) (hk : Fo S kk)
    (hT : erase (O.resolve tys' A') = encTy N (erase (O.resolve tys A)))
    (hU : erase (O.resolve tys' B') = encTy N (erase (O.resolve tys B))) :
    PairTypedC O Ps P N R E T0 S tys tys' (.MapType A B) (.MapType A' B') (.map kk kv) := by
  intro gt vars vars' v v' hr hv hc
  have hO := hB.sound
  obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, he, hd, ht, ht'⟩ := rel_map_inv hr
  obtain ⟨_, _, _, _, e, hb, hc', hdt, hx, hn⟩ :=
    (map_iff hO (fun x _ => hA.wfS vars x) fun x _ => hV.wfS vars x).1 hv
  cases e
  simp only [env_types] at hb hc'
  rw [hO.resolve] at hc
  simp only [erase] at hc
  refine (map_iff hO (fun x _ => hA.wfP vars' x) fun x _ => hV.wfP vars' x).2 ⟨_, _, _, _, rfl,
    ?_, ?_, pV gt vars vars' _ _ hd hdt hc.map.1, fun k' w' hm => ?_, (distinct_alike hB hk he.keys).1 hn⟩
  · rw [ht.1, hb]; exact hT.symm
  · rw [ht'.1, hc']; exact hU.symm
  · obtain ⟨⟨k, w⟩, hm1, hr⟩ := he.symm.left' _ hm
    have h := hx k w hm1
    have c := hc.map.2 _ _ hm
    exact ⟨pA gt vars vars' k k' hr.1 h.1 c.1, pV gt vars vars' w w' hr.2 h.2 c.2⟩

theorem cons_pairC (hO : O.Sound) {tys tys' : List TypeBinding} {t t' : Ty} {ts ts' : List Ty}
    {k : Kind} {ks : List Kind} (hA : TypedAlike O Ps P N R E T0 S tys tys' t t' k)
    (hr : TypedAlike O Ps P N R E T0 S tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks))
    (pA : PairTypedC O Ps P N R E T0 S tys tys' t t' k)
    (pr : PairTypedC O Ps P N R E T0 S tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks)) :
    PairTypedC O Ps P N R E T0 S tys tys' (.TupleType (t :: ts)) (.TupleType (t' :: ts'))
      (.tuple (k :: ks)) := by
  intro gt vars vars' v v' h hv hc
  obtain ⟨u, us, rfl, h1, h2⟩ :=
    (tuple_iff hO (fun x _ => hA.wfS vars x) fun x _ => hr.wfS vars x).1 hv
  have e : erase (O.resolve tys' (.TupleType (t' :: ts'))) =
      .TupleType (erase (O.resolve tys' t') :: erase_all (O.resolve_all tys' ts')) := by
    rw [hO.resolve]; simp only []; rw [hO.resolve_all tys' (_ :: _)]; rfl
  rw [e] at hc
  cases h with
  | tupleCons r1 r2 =>
  exact (tuple_iff hO (fun x _ => hA.wfP vars' x) fun x _ => hr.wfP vars' x).2
    ⟨_, _, rfl, pA gt vars vars' _ _ r1 h1 hc.tuple.1, pr gt vars vars' _ _ r2 h2 (by
      rw [hO.resolve]; simpa only [erase] using hc.tuple.2)⟩

/-- `elem_pair` for the values of `P` that check, where those that relate to elements `i`, to typed
values, and check are typed. -/
theorem elem_pairC (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {tys tys' : List TypeBinding}
    {i : Nat} {A A' : Ty} {k : Kind} (hq : S.quant i = true) (hk : BagKind S i k)
    (eS : O.resolve tys A = T0 i) (eP : O.resolve tys' A' = encTy N (T0 i))
    (he : ∀ gt v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
      ValChecks O P gt (encTy N (T0 i)) v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true) :
    PairTypedC O Ps P N R E T0 S tys tys' A A' k := by
  intro gt vars vars' v v' hr hv hc
  have hA := hB.typed i hq
  rw [hA.tyS.same tys vars _ v eS] at hv
  rw [hA.tyP.same tys' vars' _ v' eP]
  rw [eP, hA.tyP.erased] at hc
  exact he gt v v' (rel_bagKind hB.toBaseCore hk hr) hv hc

/-- `arg_pair` for the values of `P` that check, where the elements of the bags in the type that
relate and check are typed (`OwnedC`). -/
theorem arg_pairC (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys')
    {t : Ty} {k : Kind} (h : ArgTy S N Te t k)
    (ho : PartsOf (PartsC O Ps P N R T0 S Te) t) :
    PairTypedC O Ps P N R E T0 S [] [] (erase (O.resolve tys t))
      (erase (O.resolve tys' (encTy N t))) k := by
  have hO := hB.sound
  have enc0 : ∀ i, O.resolve [] (encTy N (T0 i)) = encTy N (T0 i) := fun i => by
    have h := resolve_enc hO N [] (T0 i)
    rwa [hB.closed] at h
  have enc : ∀ {t : Ty}, noBag N t = true →
      erase (O.resolve [] (erase (O.resolve tys' (encTy N t)))) =
        encTy N (erase (O.resolve [] (erase (O.resolve tys t)))) := fun hn => by
    rw [hT.2.2.1.1, resolve_enc hO, erase_enc]
    exact (refines_enc hO (TysRel.nil N) .refl .refl
      (noBag_erase N _ (noBag_resolve hO N tys _ (hT.2.2.1.2 _ hO) hn))).1
  induction h with
  | @elem i t k h hq hk =>
    have e := hB.erased i
    exact elem_pairC hB hq hk (by rw [hT.1 i _ h, hB.closed])
      (by rw [hT.2.1 i _ h, enc0]) (ho.self.1 i h hq)
  | refine _ ih =>
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [PartsOf] at ho
    simpa only [erase] using ih ho.2
  | pure h hc he =>
    rw [he, resolve_closed hO _ _ hc, resolve_closed hO _ _ hc]
    exact (pure_pair hB hSo hC h).checked
  | inst h hc he hPc _ =>
    rw [he, resolve_closed hO _ _ hc, resolve_closed hO _ _ hc]
    exact (inst_pair hB hSo hPc hC h).checked
  | @bag i t k _ hk hi ih =>
    have e := hB.erased i
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [PartsOf] at ho
    simp only [erase, hO.resolve_all, erase_all]
    exact bag_pairC hB.toBaseCore (ho.2 _ rfl i hi) (by rw [hT.2.1 i _ hi, enc0])
  | set h hk hn ih =>
    have hA := arg_alike hB hSo hC hT h
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [PartsOf] at ho
    simp only [erase]
    exact set_pairC hB.toBaseCore hA (ih ho.2) hk (enc hn)
  | map h h' hk hn hm _ ihk ihv =>
    have hA := arg_alike hB hSo hC hT h
    have hV := arg_alike hB hSo hC hT h'
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [PartsOf] at ho
    simp only [erase]
    exact map_pairC hB.toBaseCore hA hV (ihk ho.2.1) (ihv ho.2.2) hk (enc hn) (enc hm)
  | tupleNil =>
    rw [encTy, encTys, hO.resolve, hO.resolve tys']
    simp only [hO.resolve_all, erase, erase_all]
    exact (nil_pair hO).checked
  | tupleCons h h' iht ihr =>
    have hA := arg_alike hB hSo hC hT h
    have hV := arg_alike hB hSo hC hT h'
    simp only [PartsOf] at ho
    have ihr := ihr ho.2.2
    rw [encTy, encTys, hO.resolve, hO.resolve tys']
    simp only []
    rw [hO.resolve_all tys (_ :: _), hO.resolve_all tys' (_ :: _)]
    simp only [erase, erase_all]
    rw [encTy, hO.resolve, hO.resolve tys'] at ihr hV
    simp only [erase] at ihr hV
    exact cons_pairC hO hA hV (iht ho.2.1) ihr

end

end Inox.Encoded
