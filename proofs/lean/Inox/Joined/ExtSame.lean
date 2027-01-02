/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Extensional
public import Inox.Joined.EqStep
public import Inox.Joined.ExtCanon
public import Inox.Joined.ExtEval
import all Inox.FEval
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
# Values with the same results

Two values are the same up to the results of functions (`SameUpTo`) if they are the same, or tuples or datatypes of
such values, or closures with such results at the same arguments. The extensional equality of one with any value of
its type is determined where that of the other is, with the same answer (`ext_same`), whatever the types of the
arguments and of the results of the functions are.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Bridge Inox.Closures Follow

section
variable {O : Oracle} {P : Program}

/-- `f` has the result `r` at the arguments `xs`, with the answers `qa`. -/
def HasQ (O : Oracle) (P : Program) (qa : Question → Bool) (f : Value) (xs : List Value) (r : Value) : Prop :=
  ∃ n, apply (O.withAnswers qa) P true n f xs = .Ok r

/-! ## The values -/

/-- The values `v` and `w` are the same, up to the results of the functions in them, `n` deep, with any consistent
answers to the questions about assumptions. Functions have such results at all arguments of type-checked closures. -/
def SameUpTo (O : Oracle) (P : Program) : Nat → Value → Value → Prop
  | 0, v, w => v = w
  | n + 1, v, w => v = w ∨
    (∃ xs ys, v = .TupleV xs ∧ w = .TupleV ys ∧ List.Forall₂ (SameUpTo O P n) xs ys) ∨
    (∃ c tps xs ys, v = .ADTV c tps xs ∧ w = .ADTV c tps ys ∧ sort_equality P c = none ∧
      List.Forall₂ (SameUpTo O P n) xs ys) ∨
    ∃ ps b e ps' b' e', v = .ClosureV ps b e ∧ w = .ClosureV ps' b' e' ∧
      erase_all (O.resolve_all (env_types e') (param_types ps')) =
        erase_all (O.resolve_all (env_types e) (param_types ps)) ∧
      ∀ (qa : Question → Bool), O.ConsistentC qa → ∀ xs : List Value,
        TCWL O P (erase_all (O.resolve_all (env_types e) (param_types ps))) xs →
        (∀ m r, apply (O.withAnswers qa) P true m v xs = .Ok r →
          ∃ k r', apply (O.withAnswers qa) P true k w xs = .Ok r' ∧ SameUpTo O P n r r') ∧
        ∀ m r', apply (O.withAnswers qa) P true m w xs = .Ok r' →
          ∃ k r, apply (O.withAnswers qa) P true k v xs = .Ok r ∧ SameUpTo O P n r r'

theorem sameN_refl : ∀ (n : Nat) (v : Value), SameUpTo O P n v v
  | 0, _ => rfl
  | _ + 1, _ => .inl rfl

theorem sameN_succ : ∀ {n : Nat} {v w : Value}, SameUpTo O P n v w → SameUpTo O P (n + 1) v w
  | 0, _, _, h => .inl h
  | n + 1, _, _, h => by
    rcases h with h | ⟨xs, ys, h1, h2, h⟩ | ⟨c, tps, xs, ys, h1, h2, h3, h⟩ | ⟨ps, b, e, ps', b', e', h1, h2, h3, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨xs, ys, h1, h2, h.imp fun _ _ => sameN_succ⟩)
    · exact .inr (.inr (.inl ⟨c, tps, xs, ys, h1, h2, h3, h.imp fun _ _ => sameN_succ⟩))
    · refine .inr (.inr (.inr ⟨ps, b, e, ps', b', e', h1, h2, h3, fun qa hqa xs hx => ⟨fun m r hr => ?_, fun m r hr => ?_⟩⟩))
      · obtain ⟨k, r', hk, hs⟩ := (h qa hqa xs hx).1 m r hr; exact ⟨k, r', hk, sameN_succ hs⟩
      · obtain ⟨k, r', hk, hs⟩ := (h qa hqa xs hx).2 m r hr; exact ⟨k, r', hk, sameN_succ hs⟩

theorem sameN_mono {n m : Nat} (h : n ≤ m) {v w : Value} (hs : SameUpTo O P n v w) : SameUpTo O P m v w := by
  induction h with
  | refl => exact hs
  | step _ ih => exact sameN_succ ih

theorem forall2_symm {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S b a) :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys → List.Forall₂ S ys xs
  | _, _, .nil => .nil
  | _, _, .cons a t => .cons (h _ _ a) (forall2_symm h t)

theorem sameN_symm : ∀ {n : Nat} {v w : Value}, SameUpTo O P n v w → SameUpTo O P n w v
  | 0, _, _, h => Eq.symm h
  | n + 1, _, _, h => by
    rcases h with h | ⟨xs, ys, h1, h2, h⟩ | ⟨c, tps, xs, ys, h1, h2, h3, h⟩ | ⟨ps, b, e, ps', b', e', h1, h2, h3, h⟩
    · exact .inl h.symm
    · exact .inr (.inl ⟨ys, xs, h2, h1, forall2_symm (fun _ _ => sameN_symm) h⟩)
    · exact .inr (.inr (.inl ⟨c, tps, ys, xs, h2, h1, h3, forall2_symm (fun _ _ => sameN_symm) h⟩))
    · refine .inr (.inr (.inr ⟨ps', b', e', ps, b, e, h2, h1, h3.symm, fun qa hqa xs hx => ?_⟩))
      have h := h qa hqa xs (h3 ▸ hx)
      refine ⟨fun m r hr => ?_, fun m r hr => ?_⟩
      · obtain ⟨k, r', hk, hs⟩ := h.2 m r hr; exact ⟨k, r', hk, sameN_symm hs⟩
      · obtain ⟨k, r', hk, hs⟩ := h.1 m r hr; exact ⟨k, r', hk, sameN_symm hs⟩

/-- What `SameUpTo` says of closures. -/
def SameClo (O : Oracle) (P : Program) (n : Nat) (f g : Value) (Ts : List Ty) : Prop :=
  ∀ (qa : Question → Bool), O.ConsistentC qa → ∀ xs : List Value, TCWL O P Ts xs →
    (∀ r, HasQ O P qa f xs r → ∃ r', HasQ O P qa g xs r' ∧ SameUpTo O P n r r') ∧
    ∀ r', HasQ O P qa g xs r' → ∃ r, HasQ O P qa f xs r ∧ SameUpTo O P n r r'

theorem sameN_closure {n : Nat} {ps : List Param} {b : Expr} {e : Env} {w : Value}
    (h : SameUpTo O P (n + 1) (.ClosureV ps b e) w) : ∃ ps' b' e', w = .ClosureV ps' b' e' ∧
      erase_all (O.resolve_all (env_types e') (param_types ps')) =
        erase_all (O.resolve_all (env_types e) (param_types ps)) ∧
      SameClo O P n (.ClosureV ps b e) w (erase_all (O.resolve_all (env_types e) (param_types ps))) := by
  rcases h with rfl | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨qs, c, d, ps', b', e', h1, rfl, h3, h⟩
  · exact ⟨ps, b, e, rfl, rfl, fun _ _ _ _ => ⟨fun r hr => ⟨r, hr, sameN_refl _ _⟩, fun r hr => ⟨r, hr, sameN_refl _ _⟩⟩⟩
  · cases h
  · cases h
  · cases h1
    refine ⟨ps', b', e', rfl, h3, fun qa hqa xs hx => ⟨fun r ⟨m, hr⟩ => ?_, fun r ⟨m, hr⟩ => ?_⟩⟩
    · obtain ⟨k, r', hk, hs⟩ := (h qa hqa xs hx).1 m r hr; exact ⟨r', ⟨k, hk⟩, hs⟩
    · obtain ⟨k, r', hk, hs⟩ := (h qa hqa xs hx).2 m r hr; exact ⟨r', ⟨k, hk⟩, hs⟩

theorem forall2_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ xs : List α, List.Forall₂ R xs xs
  | [] => .nil
  | x :: xs => .cons (h x) (forall2_refl h xs)

theorem sameN_tuple {n : Nat} {xs : List Value} {w : Value} (h : SameUpTo O P (n + 1) (.TupleV xs) w) :
    ∃ ys, w = .TupleV ys ∧ List.Forall₂ (SameUpTo O P n) xs ys := by
  rcases h with rfl | ⟨_, ys, h1, h2, h⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩
  · exact ⟨xs, rfl, forall2_refl (sameN_refl n) xs⟩
  · cases h1; exact ⟨ys, h2, h⟩
  · cases h
  · cases h

theorem sameN_adt {n : Nat} {c : Id} {tps : List Ty} {xs : List Value} {w : Value}
    (h : SameUpTo O P (n + 1) (.ADTV c tps xs) w) : w = .ADTV c tps xs ∨ sort_equality P c = none ∧
    ∃ ys, w = .ADTV c tps ys ∧ List.Forall₂ (SameUpTo O P n) xs ys := by
  rcases h with rfl | ⟨_, _, h, _⟩ | ⟨_, _, _, ys, h1, h2, h3, h⟩ | ⟨_, _, _, _, _, _, h, _⟩
  · exact .inl rfl
  · cases h
  · cases h1; exact .inr ⟨h3, ys, h2, h⟩
  · cases h

/-! ## Their types -/

/-- The types of the values in the values of the type `T`, of tuples and datatypes, and of the results of the
functions of `T`. -/
def partsOfTy (cs : List Constructor) (ss : List ADTSort) : Ty → List Ty
  | .FunctionType _ U => [U]
  | .TupleType Ts => Ts
  | .ADTType s tps => cs.flatMap fun | .Constructor c _ _ => ((ctorTys cs ss s tps c).map erase_all).getD []
  | _ => []

/-- `S` with the types of `partsOfTy` of its types, `n` times. -/
def reachTys (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty
  | 0, S => S
  | n + 1, S =>
    match (S.flatMap (partsOfTy cs ss)).filter fun T => !S.any (ebeq T) with
    | [] => S
    | Ts => reachTys cs ss n (S ++ Ts.foldl (fun Us T => if Us.any (ebeq T) then Us else Us ++ [T]) [])

/-- Whether `S` has the types of the parts of its types (`partsOfTy`), and the semantics types only values of
type-checked closures at the types of the arguments of its functions. -/
def partTysOk (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (S : List Ty) : Bool :=
  S.all fun T => (partsOfTy cs ss T).all (fun U => S.any (ebeq U)) &&
    match T with
    | .FunctionType Ts _ => Ts.all (ctxTy fns cs ss) && Inox.Lowered.tysEqB (erase_all Ts) Ts
    | .RefinementType _ _ _ => false
    | _ => true

/-- `T` has only functions whose arguments the semantics types as `partTysOk` says. -/
def argsOk (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  partTysOk fns cs ss (reachTys cs ss 20 [T]) && (reachTys cs ss 20 [T]).any (ebeq T)

theorem partTysOk_part {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {S : List Ty}
    (h : partTysOk fns cs ss S = true) {T U : Ty} (hT : T ∈ S) (hU : U ∈ partsOfTy cs ss T) : U ∈ S := by
  simp only [partTysOk, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨V, hV, he⟩ := List.any_eq_true.1 ((h T hT).1 U hU)
  rwa [ebeq_sound he]

theorem open_tcwl (hO : O.Sound) (hTW : O.Answered) : ∀ {Ts : List Ty} {xs : List Value},
    Ts.all (ctxTy (progFuns P) (pCs P) (pSs P)) = true →
    openAns O (.have_types P (.Env [] []) xs Ts) = true → TCWL O P (erase_all Ts) xs
  | [], xs, _, h => by
    have h := open_types hTW h
    cases xs <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    exact .nil
  | T :: Ts, xs, hT, h => by
    have h := open_types hTW h
    cases xs with
    | nil => simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    | cons x xs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      simp only [List.all_cons, Bool.and_eq_true] at hT
      exact .cons (tcv_of_ctxTy hO hTW hT.1 h.1) (open_tcwl hO hTW hT.2 h.2)

/-! ## Their extensional equalities -/

theorem rhs_ext_closures (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr} {e e' : Env}
    (qa : Question → Bool) :
    O.rhsWith qa (.ext_equal P (.ClosureV ps b e) (.ClosureV ps' b' e')) = true ↔
      ∀ xs, qa (.have_types P (.Env [] []) xs (erase_all (O.resolve_all (env_types e) (param_types ps)))) = true →
        ((∀ r, ¬HasQ O P qa (.ClosureV ps b e) xs r) ∧ ∀ r, ¬HasQ O P qa (.ClosureV ps' b' e') xs r) ∨
        ∃ r y, HasQ O P qa (.ClosureV ps b e) xs r ∧ HasQ O P qa (.ClosureV ps' b' e') xs y ∧
          qa (.ext_equal P r y) = true := by
  have hQ := evalOk_withAnswers (P := P) hO qa
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [IsExt] at hE
  subst hE
  simp only [Oracle.rhsWith]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_false_iff_not, Inox.QEquiv.apply_with_eq]
  refine forall_congr' fun vs => ?_
  constructor
  · rintro (h | h | ⟨n, a, c, ⟨ha, hc⟩, he⟩) hvs
    · rw [hvs] at h; cases h
    · exact .inl ⟨fun a ⟨n, hn⟩ => (h n a).1 hn, fun a ⟨n, hn⟩ => (h n a).2 hn⟩
    · exact .inr ⟨a, c, ⟨n, ha⟩, ⟨n, hc⟩, he⟩
  · intro h
    cases hvs : qa (.have_types (.Program fs cs ss is .ExtensionalEquality ft) (.Env [] []) vs
        (erase_all (O.resolve_all (env_types e) (param_types ps)))) with
    | false => exact .inl rfl
    | true =>
      rcases h hvs with ⟨h1, h2⟩ | ⟨a, c, ⟨n, ha⟩, ⟨m, hc⟩, he⟩
      · exact .inr (.inl fun n a => ⟨fun h => h1 a ⟨n, h⟩, fun h => h2 a ⟨n, h⟩⟩)
      · exact .inr (.inr ⟨max n m, a, c, ⟨(hQ.apply (Int.le_max_left n m) _ _).ok ha,
          (hQ.apply (Int.le_max_right n m) _ _).ok hc⟩, he⟩)

theorem gen_isExt {q q' : Question} (h : Inox.Classes.Gen Inox.QEquiv.QE q q') : q.IsExt ↔ q'.IsExt := by
  induction h with
  | step h => cases h <;> simp [Question.IsExt]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sq_isExt {q q' : Question} (h : Inox.QEquiv.SQ q q') : q.IsExt ↔ q'.IsExt := by
  rcases h with rfl | h
  · rfl
  · exact gen_isExt h

open Classical in
/-- The answers `qa`, but to the extensional equalities those that determination gives, and `b` to the others. -/
noncomputable def extAns (O : Oracle) (b : Bool) (qa : Question → Bool) (q : Question) : Bool :=
  if q.IsExt then (if O.DetC Inox.QEquiv.SQ q (!b) then !b else b) else qa q

open Classical in
theorem extAns_consistent (hTW : O.Answered) {b : Bool} {qa : Question → Bool} (h : O.ConsistentC qa) :
    O.ConsistentC (extAns O b qa) := by
  refine ⟨fun q q' hq => ?_, fun q γ hd => ?_⟩
  · have e : O.DetC Inox.QEquiv.SQ q (!b) ↔ O.DetC Inox.QEquiv.SQ q' (!b) :=
      ⟨fun d => d.inv hTW.rhs_sq hq, fun d => d.inv hTW.rhs_sq (Inox.QEquiv.sq_equivalence.symm hq)⟩
    simp only [extAns, h.1 q q' hq]
    exact if_congr (sq_isExt hq) (if_congr e rfl rfl) rfl
  · unfold extAns
    split
    · split
      · next hn => exact hTW.detC_functional hn hd
      · next hn => cases b <;> cases γ <;> first | rfl | exact absurd hd hn
    · exact h.2 q γ hd

theorem extAns_apply {b : Bool} {qa : Question → Bool} {f : Value} {xs : List Value} {r : Value} :
    HasQ O P (extAns O b qa) f xs r ↔ HasQ O P qa f xs r := by
  unfold HasQ
  simp only [← Inox.QEquiv.apply_with_eq]
  rw [show (fun n => apply_with O (extAns O b qa) P true n f xs = .Ok r) =
    fun n => apply_with O qa P true n f xs = .Ok r from funext fun n => by
      rw [apply_with_congr' (qa' := qa) (fun _ => ⟨fun _ _ _ => by simp [extAns, Question.IsExt],
        fun _ _ _ => by simp [extAns, Question.IsExt]⟩)]]

/-- What `O.DetC` of the extensional equalities of `f` with `g` and of `f'` with `g'` says of these. -/
def DetAlike (O : Oracle) (P : Program) (f g f' g' : Value) : Prop :=
  ∀ β, O.DetC Inox.QEquiv.SQ (.ext_equal P f g) β → O.DetC Inox.QEquiv.SQ (.ext_equal P f' g') β

/-- Values that are equal pairwise with the answers that determination gives are so with all consistent ones. -/
theorem all_ext_alike (hTW : O.Answered) {qa : Question → Bool} (hqa : O.ConsistentC qa) : ∀ {xs ys xs' ys' : List Value},
    List.Forall₂ (fun (p q : Value × Value) => DetAlike O P p.1 p.2 q.1 q.2) (xs.zip ys) (xs'.zip ys') →
    xs.length = xs'.length → ys.length = ys'.length →
    (all_ext_equal_with O (extAns O false qa) P xs ys = true → all_ext_equal_with O qa P xs' ys' = true) ∧
    (all_ext_equal_with O qa P xs' ys' = true → all_ext_equal_with O (extAns O true qa) P xs ys = true)
  | [], [], [], [], _, _, _ => by simp [all_ext_equal_with]
  | [], _ :: _, [], _ :: _, _, _, _ => by simp [all_ext_equal_with]
  | _ :: _, [], _ :: _, [], _, _, _ => by simp [all_ext_equal_with]
  | x :: xs, y :: ys, x' :: xs', y' :: ys', h, h1, h2 => by
    simp only [List.zip_cons_cons] at h
    cases h with
    | cons h t =>
    have ih := all_ext_alike hTW hqa t (by simpa using h1) (by simpa using h2)
    simp only [all_ext_equal_with, Bool.and_eq_true]
    refine ⟨fun ⟨a, b⟩ => ⟨?_, ih.1 b⟩, fun ⟨a, b⟩ => ⟨?_, ih.2 b⟩⟩
    · exact hqa.2 _ _ (h true (by simpa [extAns, Question.IsExt] using a))
    · have : ¬O.DetC Inox.QEquiv.SQ (.ext_equal P x y) false := fun hf => by
        have := hqa.2 _ _ (h false hf)
        rw [a] at this; cases this
      simp [extAns, Question.IsExt, this]
  | [], _, _ :: _, _, _, h, _ | _ :: _, _, [], _, _, h, _ => by simp at h
  | _, [], _, _ :: _, _, _, h | _, _ :: _, _, [], _, _, h => by simp at h

/-- Extensional equalities that hold with the same answers where they hold with those of `extAns` are determined
alike. -/
theorem alike_of_rhs (hTW : O.Answered) {f g f' g' : Value} (h : ∀ qa, O.ConsistentC qa →
    (O.rhsWith (extAns O false qa) (.ext_equal P f g) = true → O.rhsWith qa (.ext_equal P f' g') = true) ∧
    (O.rhsWith qa (.ext_equal P f' g') = true → O.rhsWith (extAns O true qa) (.ext_equal P f g) = true)) :
    DetAlike O P f g f' g' := by
  intro β hd
  refine .closed ⟨O.DetC Inox.QEquiv.SQ, fun _ _ h => h, fun _ _ _ _ hq h h' =>
    h.classFun Inox.QEquiv.sq_equivalence hTW.rhs_sq hq h', fun qa hr he => ?_⟩
  have hqa : O.ConsistentC qa := ⟨hr, he⟩
  cases β with
  | true => exact (h qa hqa).1 (hd.rhs (extAns_consistent (b := false) hTW hqa))
  | false =>
    have h' := hd.rhs (extAns_consistent (b := true) hTW hqa)
    rw [← Bool.not_eq_true] at h' ⊢
    exact fun hc => h' ((h qa hqa).2 hc)

/-- **The extensional equality of values with the same results is determined alike**, with the same answer. -/
theorem ext_same (hO : O.Sound) (hTW : O.Answered) {S : List Ty}
    (hS : partTysOk (progFuns P) (pCs P) (pSs P) S = true) : ∀ (n : Nat) {T : Ty}, T ∈ S →
    ∀ {f f' g g' : Value}, TCW O P T f → TCW O P T g → SameUpTo O P n f f' → SameUpTo O P n g g' → DetAlike O P f g f' g'
  | 0, _, _, _, _, _, _, _, _, hf, hg => by cases hf; cases hg; exact fun _ h => h
  | n + 1, T, hT, f, f', g, g', tf, tg, hf, hg => by
    have lists : ∀ {Ts : List Ty}, (∀ U ∈ Ts, U ∈ S) → ∀ {xs xs' ys ys' : List Value}, TCWL O P Ts xs → TCWL O P Ts ys →
        List.Forall₂ (SameUpTo O P n) xs xs' → List.Forall₂ (SameUpTo O P n) ys ys' →
        List.Forall₂ (fun (p q : Value × Value) => DetAlike O P p.1 p.2 q.1 q.2) (xs.zip ys) (xs'.zip ys') := by
      intro Ts
      induction Ts with
      | nil => intro _ _ _ _ _ h1 h2 h3 h4; cases h1; cases h2; cases h3; cases h4; exact .nil
      | cons U Us ih =>
        intro hU _ _ _ _ h1 h2 h3 h4
        cases h1 with | cons a1 b1 =>
        cases h2 with | cons a2 b2 =>
        cases h3 with | cons a3 b3 =>
        cases h4 with | cons a4 b4 =>
        exact .cons (ext_same hO hTW hS n (hU U (.head _)) a1 a2 a3 a4) (ih (fun U h => hU U (.tail _ h)) b1 b2 b3 b4)
    -- values of the other types are the same
    have same : f' = f → g' = g → DetAlike O P f g f' g' := fun h h' => by subst h; subst h'; exact fun _ h => h
    have shape : ∀ {v v' : Value}, SameUpTo O P (n + 1) v v' → (∀ xs, v ≠ .TupleV xs) → (∀ c t xs, v ≠ .ADTV c t xs) →
        (∀ p b e, v ≠ .ClosureV p b e) → v' = v := fun h h1 h2 h3 => by
      rcases h with h | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩
      · exact h.symm
      · exact absurd h (h1 _)
      · exact absurd h (h2 _ _ _)
      · exact absurd h (h3 _ _ _)
    cases tf with
    | tuple tx =>
      obtain ⟨ys, rfl, ty⟩ := tcv_tuple tg
      obtain ⟨xs', rfl, hx⟩ := sameN_tuple hf
      obtain ⟨ys', rfl, hy⟩ := sameN_tuple hg
      refine alike_of_rhs hTW fun qa hqa => ?_
      simp only [Oracle.rhsWith]
      exact all_ext_alike hTW hqa (lists (fun U hU => partTysOk_part hS hT (by simpa [partsOfTy] using hU)) tx ty hx hy)
        hx.length_eq hy.length_eq
    | adt hF tx heq hta =>
      rename_i s tps c t xs Fs _
      obtain ⟨d, ys, Gs, rfl, hG, ty⟩ := tcv_adt tg
      cases hse : sort_equality P c with
      | some e =>
        have hse' : sort_equality P d = some e := by rw [← sort_equality_same hF hG]; exact hse
        refine same ?_ ?_
        · rcases sameN_adt hf with h | ⟨h, _⟩
          · exact h
          · rw [hse] at h; cases h
        · rcases sameN_adt hg with h | ⟨h, _⟩
          · exact h
          · rw [hse'] at h; cases h
      | none =>
      obtain ⟨xs', rfl, hx⟩ : ∃ ys, f' = .ADTV c t ys ∧ List.Forall₂ (SameUpTo O P n) xs ys := by
        rcases sameN_adt hf with h | ⟨_, h⟩
        · exact ⟨xs, h, forall2_refl (sameN_refl n) xs⟩
        · exact h
      obtain ⟨ys', rfl, hy⟩ : ∃ zs, g' = .ADTV d tps zs ∧ List.Forall₂ (SameUpTo O P n) ys zs := by
        rcases sameN_adt hg with h | ⟨_, h⟩
        · exact ⟨ys, h, forall2_refl (sameN_refl n) ys⟩
        · exact h
      refine alike_of_rhs hTW fun qa hqa => ?_
      simp only [Oracle.rhsWith, hse, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hcd : c = d
      swap
      · exact ⟨fun h => absurd h.1 hcd, fun h => absurd h.1 hcd⟩
      subst hcd
      obtain rfl : Fs = Gs := by rw [hF] at hG; exact Option.some.inj hG
      have hm : ∀ U ∈ erase_all Fs, U ∈ S := fun U hU => partTysOk_part hS hT (by
        have hc : ∃ s' fs, Constructor.Constructor c s' fs ∈ pCs P := by
          unfold ctorTys at hF
          split at hF
          · next h _ => obtain ⟨h, _, _, he⟩ := lookup_ctor_mem h; exact ⟨_, _, he ▸ h⟩
          · cases hF
        obtain ⟨s', fs, hc⟩ := hc
        simp only [partsOfTy, List.mem_flatMap]
        exact ⟨_, hc, by simpa [hF] using hU⟩)
      have := all_ext_alike hTW hqa (lists hm tx ty hx hy) hx.length_eq hy.length_eq
      exact ⟨fun h => ⟨h.1, this.1 h.2⟩, fun h => ⟨h.1, this.2 h.2⟩⟩
    | clo GT hGT σ Γ hb hbd hval hag =>
      have tf : TCW O P (.FunctionType (erase_all ((param_types _).map (esubst fun x => σ.lookup x))) (erase _))
        (.ClosureV _ _ (.Env _ _)) := .clo GT hGT σ Γ hb hbd hval hag
      generalize erase_all ((param_types _).map (esubst fun x => σ.lookup x)) = Ts at tf tg hT
      generalize erase _ = U at tf tg hT
      obtain ⟨qs, c, d, rfl⟩ := tcv_closure tg
      obtain ⟨ps', b', e', rfl, ht1, hf⟩ := sameN_closure hf
      obtain ⟨qs', c', d', rfl, ht2, hg⟩ := sameN_closure hg
      have pf := tcv_params hO.toSoundRest tf
      have pg := tcv_params hO.toSoundRest tg
      rw [pf] at ht1 hf
      rw [pg] at ht2 hg
      have hU : U ∈ S := partTysOk_part hS hT (by simp [partsOfTy])
      have hA : Ts.all (ctxTy (progFuns P) (pCs P) (pSs P)) = true ∧ erase_all Ts = Ts := by
        have := List.all_eq_true.1 hS _ hT
        simp only [Bool.and_eq_true] at this
        exact ⟨this.2.1, Inox.Lowered.tysEqB_eq this.2.2⟩
      by_cases hE : IsExt P
      swap
      · intro β hd
        refine hd.of_rhs fun qa => ?_
        obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
        cases eq
        · rfl
        · exact absurd rfl hE
      -- the results are of the type of the results
      have typed : ∀ {qa : Question → Bool} {h : Value} {xs : List Value} {r : Value}, TCW O P (.FunctionType Ts U) h →
          TCWL O P Ts xs → HasQ O P qa h xs r → TCW O P U r := fun {qa h xs r} hh hx ⟨n, hn⟩ =>
        have hQ := evalOk_withAnswers (P := P) hO qa
        tcva_apply (fun _ => tcva_eval_at hQ.rest hQ.call _) hh hx hn
      refine alike_of_rhs hTW fun qa hqa => ?_
      rw [rhs_ext_closures hO hE, rhs_ext_closures hO hE, rhs_ext_closures hO hE, pf, ht1]
      have hx' : ∀ {b : Bool} {xs : List Value}, extAns O b qa (.have_types P (.Env [] []) xs Ts) =
          qa (.have_types P (.Env [] []) xs Ts) := fun {b xs} => by simp [extAns, Question.IsExt]
      simp only [hx', extAns_apply]
      refine ⟨fun h xs hx => ?_, fun h xs hx => ?_⟩
      all_goals
        have ho := openAns_of hqa hx
        have tx : TCWL O P Ts xs := by have := open_tcwl hO hTW hA.1 ho; rwa [hA.2] at this
        obtain ⟨f1, f2⟩ := hf qa hqa xs tx
        obtain ⟨g1, g2⟩ := hg qa hqa xs tx
      · rcases h xs hx with ⟨h1, h2⟩ | ⟨r, y, h1, h2, h3⟩
        · refine .inl ⟨fun r hr => ?_, fun r hr => ?_⟩
          · obtain ⟨r', hr', -⟩ := f2 r hr; exact h1 r' hr'
          · obtain ⟨r', hr', -⟩ := g2 r hr; exact h2 r' hr'
        · obtain ⟨r', hr', sr⟩ := f1 r h1
          obtain ⟨y', hy', sy⟩ := g1 y h2
          exact .inr ⟨r', y', hr', hy', hqa.2 _ _ (ext_same hO hTW hS n hU (typed tf tx h1) (typed tg tx h2) sr sy true
            (by simpa [extAns, Question.IsExt] using h3))⟩
      · rcases h xs hx with ⟨h1, h2⟩ | ⟨r', y', h1, h2, h3⟩
        · refine .inl ⟨fun r hr => ?_, fun r hr => ?_⟩
          · obtain ⟨r', hr', -⟩ := f1 r hr; exact h1 r' hr'
          · obtain ⟨r', hr', -⟩ := g1 r hr; exact h2 r' hr'
        · obtain ⟨r, hr, sr⟩ := f2 r' h1
          obtain ⟨y, hy, sy⟩ := g2 y' h2
          refine .inr ⟨r, y, hr, hy, ?_⟩
          have : ¬O.DetC Inox.QEquiv.SQ (.ext_equal P r y) false := fun hn => by
            have := hqa.2 _ _ (ext_same hO hTW hS n hU (typed tf tx hr) (typed tg tx hy) sr sy false hn)
            rw [h3] at this; cases this
          simp [extAns, Question.IsExt, this]
    | refine _ => exact absurd (List.all_eq_true.1 hS _ hT) (by simp)
    | base h =>
      have h2 : ∀ v, TCW O P T v → baseV T v = true := fun v hv => by
        cases hv with
        | base h => exact h
        | _ => simp [baseV] at h
      have h' := h2 _ tg
      refine same (shape hf ?_ ?_ ?_) (shape hg ?_ ?_ ?_) <;> (intros; rintro rfl; cases T <;> simp [baseV] at h h')
    | prop _ _ _ _ =>
      cases tg with
      | base h => simp [baseV] at h
      | prop _ _ _ _ => exact same (shape hf (by simp) (by simp) (by simp)) (shape hg (by simp) (by simp) (by simp))
    | set _ _ =>
      cases tg with
      | base h => simp [baseV] at h
      | set _ _ => exact same (shape hf (by simp) (by simp) (by simp)) (shape hg (by simp) (by simp) (by simp))
    | bag _ _ =>
      cases tg with
      | base h => simp [baseV] at h
      | bag _ _ => exact same (shape hf (by simp) (by simp) (by simp)) (shape hg (by simp) (by simp) (by simp))
    | map _ _ _ =>
      cases tg with
      | base h => simp [baseV] at h
      | map _ _ _ => exact same (shape hf (by simp) (by simp) (by simp)) (shape hg (by simp) (by simp) (by simp))

end

end Inox.Joined
