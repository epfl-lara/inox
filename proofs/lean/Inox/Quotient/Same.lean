/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Ground
public import Inox.Quotient.Stable
import all Inox.Semantics

@[expose] public section


/-!
# The discipline doesn't hang on the closures that the oracle admits

The rules of a program and the relation of values that the discipline is defined by consult an
oracle for how types resolve, for the comparison of values, for the results of the equivalences, for
which values are representations, and for which values satisfy the invariants of their sorts. Two
oracles that agree on these relate the same values (`r_mono`). They agree where the quotients are of
data (`typedRep_same`) and the invariants have the same results whatever is assumed of propositions
(`valid_mono`). So some oracle admits exactly the closures that obey its own discipline
(`exists_exact`), with the laws of the equivalences and the condition on invariants asked of one
oracle only. The condition holds where no sort has an invariant (`invDet_of_none`,
`invAlike_of_none`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono

/-- Two oracles that resolve types, compare values and call functions alike, where no assumption is
consulted. They may answer questions differently. -/
structure SameData (O O' : Oracle) : Prop extends SameRest O O' where
  value_eq : O.value_eq = O'.value_eq

theorem SameData.symm {O O' : Oracle} (h : SameData O O') : SameData O' O :=
  { resolve := h.resolve.symm, resolve_all := h.resolve_all.symm, distinct := h.distinct.symm,
    calls := h.calls.symm, evals := h.evals.symm, value_eq := h.value_eq.symm }

theorem SameData.call {O O' : Oracle} (h : SameData O O') (P : Program) :
    call O P false = call O' P false := by
  rw [← call_with_answer_eq, ← call_with_answer_eq (O := O'), h.calls]
  funext n f tps tenv vs
  exact call_with_congr' (fun h => Bool.noConfusion h) n f tps tenv vs

set_option smartUnfolding false in
theorem call_with_admitting (a : Program → Ty → Value → Bool) :
    call_with (admitting a) = call_with Oracle.base := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem eval_with_admitting (a : Program → Ty → Value → Bool) :
    eval_with (admitting a) = eval_with Oracle.base := by
  with_unfolding_all rfl

theorem distinct_same {O O' : Oracle} (h : O.set_contains = O'.set_contains)
    (P : Program) (n : Int) :
    ∀ xs, distinct_values O P n xs = distinct_values O' P n xs
  | [] => by simp only [distinct_values]
  | x :: xs => by simp only [distinct_values, h, distinct_same h P n xs]

theorem admitting_same (a a' : Program → Ty → Value → Bool) :
    SameData (admitting a) (admitting a') :=
  { resolve := rfl, resolve_all := rfl, value_eq := rfl
    distinct := by
      funext P n xs
      exact distinct_same (O := admitting a) (O' := admitting a') rfl P n xs
    calls := by rw [call_with_admitting, call_with_admitting]
    evals := by rw [eval_with_admitting, eval_with_admitting] }

section
variable {D : Rules} {O O' : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

theorem veq_same (h : SameData O O') : Veq O = Veq O' := by
  funext P a b r; simp only [Veq, h.value_eq]

theorem eqB_same (h : SameData O O') : eqB O = eqB O' := by
  funext P a b; unfold eqB; rw [veq_same h]

theorem hasS_mono (h : SameData O O') {S : Shape} {v : Value} (hs : HasS O P F Rep S v) :
    HasS O' P F Rep S v := by
  induction hs with
  | base h1 hr_ => exact .base h1 hr_
  | tuple h1 _ ih => exact .tuple h1 ih
  | set _ ih => exact .set ih
  | bag _ h2 ih => exact .bag ih (by rw [← h.value_eq]; exact h2)
  | map _ _ _ ik hC tx i1 i2 i3 =>
    exact .map i1 i2 i3 ik (by unfold KeysCount at hC ⊢; rwa [← h.value_eq]) tx
  | adt h1 h2 h3 h4 _ ih => exact .adt h1 h2 h3 h4 ih
  | quot h1 h2 h3 => exact .quot h1 h2 h3

theorem hasS_same (h : SameData O O') : HasS O P F Rep = HasS O' P F Rep := by
  funext S v; exact propext ⟨hasS_mono h, hasS_mono h.symm⟩

theorem repR_same (h : SameData O O') : RepR O P Rep = RepR O' P Rep := by
  funext f θ x y; simp only [RepR, h.call]

theorem laws_same (h : SameData O O') (hL : Laws O P Rep) : Laws O' P Rep := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  simp only [h.call] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem sameTys_same (h : SameRest O O') : SameTys O = SameTys O' := by
  funext t t'; simp only [SameTys, h.resolve]

theorem rules_same (h : SameRest O O') (dc : Decls) : dc.rules P O = dc.rules P O' := by
  have e : dc.Has P O = dc.Has P O' := by
    funext l f t Ts U; simp only [Decls.Has, sameTys_same h]
  simp only [Decls.rules, e, h.resolve_all]

/-- The check reads no more of an oracle and a type environment than how they resolve types, and
the rules at the type environment. -/
theorem j_tys {tys tys' : List TypeBinding} (ht : tag O tys = tag O' tys')
    (hs : ∀ {f tps Ts U}, SigAt D P tys f tps Ts U → SigAt D P tys' f tps Ts U)
    (hb : ∀ {Γ ps Ts}, D.Bnd tys Γ ps Ts → D.Bnd tys' Γ ps Ts)
    {Γ : List (Id × ST)} {e : Expr} {T : ST} (hj : J D O P tys Γ e T) : J D O' P tys' Γ e T := by
  have hi : ∀ {c tps T}, InvOk D P tys c tps T → InvOk D P tys' c tps T :=
    fun h k s fs n xs inv eq h1 h2 => let ⟨U, h3, h4⟩ := h k s fs n xs inv eq h1 h2; ⟨U, hs h3, h4⟩
  induction hj with
  | var h1 h2 => exact .var h1 h2
  | lit h1 => exact .lit h1
  | err => exact .err
  | let_ _ _ i1 i2 => exact .let_ i1 i2
  | ite _ _ _ i1 i2 i3 => exact .ite i1 i2 i3
  | assume _ _ i1 i2 => exact .assume i1 i2
  | and _ i1 => exact .and i1
  | or _ i1 => exact .or i1
  | implies _ _ i1 i2 => exact .implies i1 i2
  | op1 h1 _ i1 => exact .op1 h1 i1
  | op2 h1 _ _ i1 i2 => exact .op2 h1 i1 i2
  | op3 h1 _ _ _ i1 i2 i3 => exact .op3 h1 i1 i2 i3
  | fma _ _ _ _ i1 i2 i3 i4 => exact .fma i1 i2 i3 i4
  | eq _ _ i1 i2 => exact .eq i1 i2
  | tuple h1 _ i1 => exact .tuple h1 i1
  | proj _ h2 h3 i1 => exact .proj i1 h2 h3
  | tupS _ i1 => exact .tupS i1
  | tupU _ i1 => exact .tupU i1
  | ctor h1 h2 h3 h4 _ h7 i1 =>
    rw [ht] at *; exact .ctor h1 h2 h3 h4 i1 (hi h7)
  | adtW _ i1 => exact .adtW i1
  | isCtor _ i1 => exact .isCtor i1
  | field _ h2 i1 => exact .field i1 h2
  | adtS _ h2 i1 => exact .adtS i1 h2
  | adtU _ h2 i1 => exact .adtU i1 h2
  | abs h1 h2 _ h4 i1 =>
    rw [ht] at *; exact .abs h1 h2 i1 (hi h4)
  | ctorR h1 h2 _ h4 i1 =>
    rw [ht] at *; exact .ctorR h1 h2 i1 (hi h4)
  | same _ h2 i1 => exact .same i1 h2
  | sel _ h2 i1 => exact .sel i1 h2
  | read h1 _ h3 i1 => exact .read h1 i1 h3
  | lam h1 h2 _ i1 => exact .lam h1 h2 i1
  | app hn _ h2 _ i1 i2 => exact .app hn i1 h2 i2
  | call h1 h2 _ i1 => exact .call (hs h1) h2 i1
  | uninterp h1 h2 _ i1 =>
    rw [ht] at *; exact .uninterp h1 h2 i1
  | exp h1 h2 h3 h4 _ i1 => exact .exp h1 h2 (h3.tag ht) h4 i1
  | setLit _ ik i1 => exact .setLit i1 (by rw [← ht]; exact ik)
  | setAdd _ _ i1 i2 => exact .setAdd i1 i2
  | setMem _ _ i1 i2 => exact .setMem i1 i2
  | setSub _ _ i1 i2 => exact .setSub i1 i2
  | setInter _ _ i1 i2 => exact .setInter i1 i2
  | setUnion _ _ i1 i2 => exact .setUnion i1 i2
  | setDiff _ _ i1 i2 => exact .setDiff i1 i2
  | bagLit _ _ i1 i2 => exact .bagLit i1 i2
  | bagAdd _ _ i1 i2 => exact .bagAdd i1 i2
  | bagMul _ _ i1 i2 => exact .bagMul i1 i2
  | bagInter _ _ i1 i2 => exact .bagInter i1 i2
  | bagUnion _ _ i1 i2 => exact .bagUnion i1 i2
  | bagDiff _ _ i1 i2 => exact .bagDiff i1 i2
  | mapLit _ _ _ ik i1 i2 i3 => exact .mapLit i1 i2 i3 (by rw [← ht]; exact ik)
  | mapGet _ _ i1 i2 => exact .mapGet i1 i2
  | mapPut _ _ _ i1 i2 i3 => exact .mapPut i1 i2 i3
  | mapMerge _ _ _ i1 i2 i3 => exact .mapMerge i1 i2 i3
  | mapS _ i1 => exact .mapS i1
  | mapU _ i1 => exact .mapU i1
  | all T h1 h2 _ i1 => exact .all T h1 h2 i1
  | any T h1 h2 _ i1 => exact .any T h1 h2 i1
  | pimp h1 h2 h3 _ _ i1 i2 => exact .pimp h1 h2 h3 i1 i2
  | pnot h1 h2 _ i1 => exact .pnot h1 h2 i1
  | peq h1 h2 h3 _ _ i1 i2 => exact .peq h1 h2 h3 i1 i2
  | pif h1 h2 h3 h4 _ _ _ i1 i2 i3 => exact .pif h1 h2 h3 h4 i1 i2 i3
  | ext h1 h2 _ _ i1 i2 => exact .ext h1 h2 i1 i2
  | forall_ h1 h2 h3 h4 _ i1 => exact .forall_ h1 (hb h2) h3 h4 i1
  | passume h1 _ _ i1 i2 => exact .passume h1 i1 i2

theorem j_mono (h : O.resolve_all = O'.resolve_all) {tys : List TypeBinding}
    {Γ : List (Id × ST)} {e : Expr} {T : ST} (hj : J D O P tys Γ e T) : J D O' P tys Γ e T :=
  j_tys (by funext a; simp only [tag, h]) id id hj

/-- The check of a program gives the same types in type environments that give types the same
meaning. -/
theorem j_sameTys {dc : Decls} (hO : O.Sound) {tys tys' : List TypeBinding}
    (h : SameTys O tys tys') {Γ : List (Id × ST)} {e : Expr} {T : ST}
    (hj : J (dc.rules P O) O P tys Γ e T) : J (dc.rules P O) O P tys' Γ e T := by
  refine j_tys (funext (h.tag hO)) (fun {f tps Ts U} hs => ?_) (fun {Γ ps Ts} hb => ?_) hj
  · obtain ⟨g, xs, ps, pt, r, b, h1, h2⟩ := hs
    have key : ∀ {l}, dc.Has P O l f (bind_types xs tps tys) Ts U →
        dc.Has P O l f (bind_types xs tps tys') Ts U :=
      fun ⟨s, m, e1, e2, e3, e4, e5⟩ => ⟨s, m, e1, e2, e3, e4, (h.bind hO xs tps).eucl e5⟩
    exact ⟨g, xs, ps, pt, r, b, h1, h2.imp key key⟩
  · simpa only [Decls.rules, h.all hO] using hb

theorem j_same (h : O.resolve_all = O'.resolve_all) : J D O P = J D O' P := by
  funext tys Γ e T; exact propext ⟨j_mono h, j_mono h.symm⟩

variable {Te : List TypeBinding → List TypeBinding → Prop}

theorem r_symm (hO : O.Sound) (hL : Laws O P Rep) (hs : RespRep P Rep) (ht : ∀ {t t'}, Te t t' → Te t' t)
    (hj : ∀ {t t' Γ e T}, Te t t' → J D O P t Γ e T → J D O P t' Γ e T) {T : ST} {a b : Value} (hr : R D O P Rep Te T a b) : R D O P Rep Te T b a := by
  have inv : ∀ {f : Id} {θ : List Ty} {x y : Value}, RepR O P Rep f θ x y → RepR O P Rep f θ y x :=
    fun ⟨h1, h2, n, h3⟩ => let ⟨c, hc⟩ := hs.sort h1; ⟨h2, h1, hL.symm c _ _ _ _ n hc h1 h2 h3⟩
  induction hr with
  | sh h1 => exact .sh ⟨h1.2.1, h1.1, veq_symm hO hL h1.1.1 h1.2.1.1 h1.2.2⟩
  | tup h1 h2 _ ih => exact .tup h2 h1 fun i T a b e1 e2 e3 => ih i T b a e1 e3 e2
  | adt h1 h2 h3 h4 h5 _ h6 h7 ih =>
    exact .adt h1 h2 h3 h5 h4 (fun i T a b e1 e2 e3 => ih i T b a e1 e3 e2) h7 h6
  | raw h1 h2 h3 h4 h5 _ ih =>
    exact .raw h1 h2 h3 h5 h4 fun i T a b e1 e2 e3 => ih i T b a e1 e3 e2
  | @map K _ _ _ _ _ xs ys _ _ l r h1 h2 _ _ _ _ _ _ k1 k2 i1 i2 i3 i3l i3r i4 =>
    have hK := (cmp_shape hO hL (F := D.F) (Rep := Rep) K).equiv
    exact .map r l h2 h1 i2 i1
      (fun hc => i3 fun hc' => hc (cov_symm (CV := fun _ => True) hK
        (fun x a m => ⟨(h1 x a m).1.1, trivial⟩) (fun x a m => ⟨(h2 x a m).1.1, trivial⟩) hc'))
      i3r i3l i4 k2 k1
  | clo Γ τ h1 h2 h3 h4 h5 _ _ i1 i2 =>
    exact .clo Γ τ h1 (hj h3 h2) (ht h3) h4.symm (fun i x y v w e1 e2 e3 => h5 i y x w v e2 e1 (Ne.symm e3))
      (fun i x y v w e1 e2 e3 => i1 i y x w v e2 e1 (Ne.symm e3))
      fun x T v w e1 e2 e3 => i2 x T w v e1 e3 e2
  | opq h => exact .opq h
  | prop Γ τ h2 h3 h4 h5 _ _ i1 i2 =>
    exact .prop Γ τ (hj h3 h2) (ht h3) h4.symm (fun i x y v w e1 e2 e3 => h5 i y x w v e2 e1 (Ne.symm e3))
      (fun i x y v w e1 e2 e3 => i1 i y x w v e2 e1 (Ne.symm e3))
      fun x T v w e1 e2 e3 => i2 x T w v e1 e3 e2
  | rep h1 => exact .rep (inv h1)
  | both _ _ i1 i2 => exact .both i1 i2

/-- The value of `c` at `θ` that holds `xs` is one that programs compute or compare: it has a shape
or is related to itself. -/
def Kept (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Te : List TypeBinding → List TypeBinding → Prop) (c : Id) (θ : List Ty) (xs : List Value) :
    Prop := ∃ s, HasS O P D.F Rep (.adt s θ) (.ADTV c θ xs) ∨
      R D O P Rep Te (.raw s θ) (.ADTV c θ xs) (.ADTV c θ xs)

/-- The value is one that the construction of a value takes from the invariant of its sort: `true`,
or a proposition, which the program takes to hold. -/
def Taken (r : Value) : Prop := r = .BoolV true ∨ ∃ e env, r = .PropV e env

/-- The function `f` accepts `v`, at type arguments that resolve to `θ`, whatever is assumed of
propositions or not at all. Its results may be propositions, as those of quantifiers. -/
def CallsTaken (O : Oracle) (P : Program) (f : Id) (θ : List Ty) (v : Value) : Prop :=
  ∀ {qa qa' : Question → Bool} {n : Int} {tps tps' : List Ty} {tys tys' : List TypeBinding}
    {r : Value}, erase_all (O.resolve_all tys tps) = θ → erase_all (O.resolve_all tys' tps') = θ →
      call_with O qa P true n f tps tys [v] = .Ok r → Taken r →
        ∃ r' m, call_with O qa' P true m f tps' tys' [v] = .Ok r' ∧ Taken r'

theorem CallsAlike.taken {O : Oracle} {P : Program} {f : Id} {θ : List Ty} {v : Value}
    (h : CallsAlike O P f θ v) : CallsTaken O P f θ v := by
  intro qa qa' n tps tps' tys tys' r e e' h1 h2
  obtain ⟨b, m, rfl, h3⟩ := h (qa' := qa') e e' h1
  exact ⟨_, m, h3, h2⟩

theorem callsTaken_same {O O' : Oracle} {P : Program} (h : SameRest O O') {f : Id} {θ : List Ty}
    {v : Value} (hc : CallsTaken O P f θ v) : CallsTaken O' P f θ v := by
  unfold CallsTaken at hc ⊢
  rwa [← h.calls, ← h.resolve_all]

/-- The invariants of the sorts accept the same values whatever is assumed of propositions, among
those that programs compute or compare. -/
def InvAlike (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Te : List TypeBinding → List TypeBinding → Prop) : Prop :=
  ∀ {c k s fs n ys f eq θ xs}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    lookup_sort (sorts P) s = .Ok (.Sort n ys (some f) eq) → Kept D O P Rep Te c θ xs →
      CallsTaken O P f θ (.ADTV c θ xs)

/-- `InvAlike`, of the values of the classes of those that programs compute or compare. -/
def InvClasses (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Te : List TypeBinding → List TypeBinding → Prop) : Prop :=
  ∀ {c k s fs n ys f eq θ xs}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    lookup_sort (sorts P) s = .Ok (.Sort n ys (some f) eq) →
      (∃ zs, Classes.Sames xs zs ∧ Kept D O P Rep Te c θ zs) → CallsTaken O P f θ (.ADTV c θ xs)

theorem InvClasses.alike {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
    {Te : List TypeBinding → List TypeBinding → Prop} (h : InvClasses D O P Rep Te) :
    InvAlike D O P Rep Te := fun hc hl hk => h hc hl ⟨_, .refl _, hk⟩

theorem fcall_noGraph (n : Int) (f : Id) (tps : List Ty) (tys : List TypeBinding)
    (vs : List Value) : fcall noGraph O P n f tps tys vs =
      call_with O (qaOf (asmC noGraph O P)) P true n f tps tys vs :=
  feq_call (fun _ env e => feval_eq_asmC O P _ env e) f tps tys vs

/-- The invariant that is known of a value with an oracle is known with another. -/
theorem valid_mono (h : SameData O O') (hT : O.Answered) (hO : O.Sound)
    (X : Id → List Ty → List Value → Prop)
    (hX : ∀ {c θ xs ys}, X c θ xs → equiv_values xs ys = true → X c θ ys)
    (hC : ∀ {c k s fs n ys f eq θ xs}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      lookup_sort (sorts P) s = .Ok (.Sort n ys (some f) eq) → X c θ xs →
        CallsTaken O P f θ (.ADTV c θ xs)) {c : Id} {θ : List Ty} {xs : List Value}
    (hv : Valid O P c θ xs) (hx : X c θ xs) : Valid O' P c θ xs := by
  induction hv with
  | inv h1 =>
    refine .inv fun k s fs n ys f eq hc hs => ?_
    obtain ⟨tps, tys, m, r, ht, h2, h3⟩ := h1 k s fs n ys f eq hc hs
    rw [fcall_noGraph] at h2
    obtain ⟨r', m', h4, h5⟩ := hC hc hs hx (qa' := qaOf (asmC noGraph O' P)) ht ht h2 h3
    refine ⟨tps, tys, m', r', by simpa only [tag, h.resolve_all] using ht, ?_, h5⟩
    rw [fcall_noGraph, ← h.calls]; exact h4
  | @typed xs env s args h1 =>
    refine .inv fun k s' fs n ys f eq hc hs => ?_
    rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h1)] at h1
    have hC := @hC c k s' fs n ys f eq θ xs hc hs hx
    cases P with
    | Program fns cs ss is eqm ft =>
    simp only [ctors, sorts] at hc hs
    simp only [hc] at h1
    split at h1
    · next s3 zs inv eqv hs3 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, hθ⟩, -, hinv⟩ := h1
      rw [hs] at hs3; cases hs3
      have hq : O.answer (.invariant_holds (.Program fns cs ss is eqm ft) f args
        (env_types env) (.ADTV c θ xs)) = true := hinv
      have h2 := hT.answer (hT.wf hq)
      rw [hq] at h2
      have h2 := h2.symm
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨m, r, h2, h3⟩ := h2
      obtain ⟨r', m', h4, h5⟩ := hC
        (qa' := qaOf (asmC noGraph O' (.Program fns cs ss is eqm ft))) hθ.symm hθ.symm h2 (by
          cases r <;> simp only [value_holds_with, Bool.false_eq_true] at h3
          · exact .inl (congrArg _ h3)
          · exact .inr ⟨_, _, rfl⟩)
      refine ⟨args, env_types env, m', r', by simpa only [tag, h.resolve_all] using hθ.symm, ?_, h5⟩
      rw [fcall_noGraph, ← h.calls]; exact h4
    · cases h1
  | equiv h1 _ ih => exact .equiv h1 (ih (hX hx (Equivalent.values_symm' h1)))

/-- A good value stays one with an oracle that knows the invariants of its parts. -/
theorem good_mono (h : SameData O O')
    (hV : ∀ {s c θ xs}, HasS O P F Rep (.adt s θ) (.ADTV c θ xs) → Valid O P c θ xs →
      Valid O' P c θ xs) {S : Shape} {v : Value} (hg : Good O P F Rep S v) :
    Good O' P F Rep S v := by
  refine ⟨hasS_mono h hg.1, ?_⟩
  obtain ⟨hs, hp⟩ := hg
  induction hs with
  | base h1 _ => exact .base h1
  | @tuple ss xs h1 _ ih =>
    cases hp with
    | base hk => cases hk
    | tuple hp =>
      exact .tuple fun p hx => ih p hx (hp p hx)
  | set _ ih =>
    cases hp with
    | base hk => cases hk
    | set ht hd hp => exact .set ht (by simpa only [h.value_eq] using hd) fun x hx => ih x hx (hp x hx)
  | bag _ _ ih =>
    cases hp with
    | base hk => cases hk
    | bag hp h2 => exact .bag (fun x n hx => ih x n hx (hp x n hx)) h2
  | map _ _ _ _ _ _ i1 i2 i3 =>
    cases hp with
    | base hk => cases hk
    | map p1 p2 p3 =>
      exact .map (fun x w m => i1 x w m (p1 x w m)) (fun x w m => i2 x w m (p2 x w m)) (i3 p3)
  | @adt s c tps ss vs h1 h2 h3 h4 h5 ih =>
    cases hp with
    | base hk => cases hk
    | quot hk => exact .quot hk
    | adt hv hp =>
      refine .adt (hV (.adt h1 h2 h3 h4 h5) hv) fun ss' hs p hx => ?_
      rw [h3] at hs; cases hs
      exact ih p hx (hp _ h3 p hx)
  | quot h1 h2 h3 => exact .quot h2

theorem r_mono (h : SameData O O')
    (hG : ∀ S v, Good O P D.F Rep S v ↔ Good O' P D.F Rep S v)
    (hV : ∀ {s c θ xs ys}, R D O P Rep Te (.raw s θ) (.ADTV c θ xs) (.ADTV c θ ys) →
      R D O' P Rep Te (.raw s θ) (.ADTV c θ xs) (.ADTV c θ ys) →
        (Valid O P c θ xs → Valid O' P c θ xs) ∧ (Valid O P c θ ys → Valid O' P c θ ys))
    {T : ST} {a b : Value} (hr : R D O P Rep Te T a b) : R D O' P Rep Te T a b := by
  have hg : Good O P D.F Rep = Good O' P D.F Rep := by
    funext S v; exact propext (hG S v)
  have ha : Alike O P D.F Rep = Alike O' P D.F Rep := by
    funext S v w; simp only [Alike, hg, veq_same h]
  induction hr with
  | sh h1 => exact .sh (ha ▸ h1)
  | tup h1 h2 _ ih => exact .tup h1 h2 ih
  | adt h1 h2 h3 h4 h5 h0 h6 h7 ih =>
    have := hV (.raw h1 h2 h3 h4 h5 h0) (.raw h1 h2 h3 h4 h5 ih)
    exact .adt h1 h2 h3 h4 h5 ih (this.1 h6) (this.2 h7)
  | raw h1 h2 h3 h4 h5 _ ih => exact .raw h1 h2 h3 h4 h5 ih
  | map l r h1 h2 _ _ _ _ _ _ k1 k2 i1 i2 i3 i3l i3r i4 =>
    exact .map l r (hg ▸ h1) (hg ▸ h2) i1 i2 (by rw [← eqB_same h]; exact i3) i3l i3r
      (by simp only [KeyH]; rw [← hasS_same h, ← eqB_same h]; exact i4) k1 k2
  | clo Γ τ h1 h2 h3 h4 h5 _ _ i1 i2 =>
    exact .clo Γ τ h1 (j_mono h.resolve_all h2) h3 h4 h5 i1 i2
  | opq h => exact .opq h
  | prop Γ τ h2 h3 h4 h5 _ _ i1 i2 =>
    exact .prop Γ τ (j_mono h.resolve_all h2) h3 h4 h5 i1 i2
  | rep h1 => exact .rep (repR_same h ▸ h1)
  | both _ _ i1 i2 => exact .both i1 i2

/-- Two oracles that agree on the values relate the same ones, where the invariants of the sorts have
the same results whatever is assumed, on the values of a property `X` that those that programs compute
or compare satisfy, as do the values that are equivalent to one that does. -/
theorem related_same_of {dc : Decls} {PW PW' : Program} (hT : O.TypingWF PW) (hO : O.Sound)
    (hT' : O'.TypingWF PW') (hO' : O'.Sound) (h : SameData O O')
    (hL : Laws O P Rep) (hs : RespRep P Rep) (X : Id → List Ty → List Value → Prop)
    (hX : ∀ {c θ xs ys}, X c θ xs → equiv_values xs ys = true → X c θ ys)
    (hK : ∀ {c θ xs}, Kept (dc.rules P O) O P Rep (SameTys O) c θ xs → X c θ xs)
    (hI : ∀ {c k s fs n ys f eq θ xs}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      lookup_sort (sorts P) s = .Ok (.Sort n ys (some f) eq) → X c θ xs →
        CallsTaken O P f θ (.ADTV c θ xs)) :
    R (dc.rules P O) O P Rep (SameTys O) = R (dc.rules P O) O' P Rep (SameTys O) := by
  have refl : ∀ {T a b}, R (dc.rules P O) O P Rep (SameTys O) T a b →
      R (dc.rules P O) O P Rep (SameTys O) T a a := r_left hO hL hs.sort fun _ _ => rfl
  have symm : ∀ {T a b}, R (dc.rules P O) O P Rep (SameTys O) T a b →
      R (dc.rules P O) O P Rep (SameTys O) T b a :=
    r_symm hO hL hs (fun h t => (h t).symm) (fun h hj => j_sameTys hO h hj)
  have v1 : ∀ {c θ xs}, X c θ xs → Valid O P c θ xs → Valid O' P c θ xs :=
    fun hx hv => valid_mono h hT hO X hX hI hv hx
  have v2 : ∀ {c θ xs}, X c θ xs → Valid O' P c θ xs → Valid O P c θ xs :=
    fun hx hv => valid_mono h.symm hT' hO' X hX
      (fun h1 h2 h3 => callsTaken_same h.toSameRest (hI h1 h2 h3)) hv hx
  have hG : ∀ S v, Good O P (dc.rules P O).F Rep S v ↔ Good O' P (dc.rules P O).F Rep S v :=
    fun S v => ⟨good_mono h fun hs => v1 (hK ⟨_, .inl hs⟩),
      good_mono h.symm fun hs => v2 (hK ⟨_, .inl (hasS_mono h.symm hs)⟩)⟩
  have kept : ∀ {s c θ xs ys},
      R (dc.rules P O) O P Rep (SameTys O) (.raw s θ) (.ADTV c θ xs) (.ADTV c θ ys) →
        X c θ xs ∧ X c θ ys := fun hr =>
    ⟨hK ⟨_, .inr (refl hr)⟩, hK ⟨_, .inr (refl (symm hr))⟩⟩
  funext T a b
  exact propext ⟨r_mono h hG fun hr _ => ⟨v1 (kept hr).1, v1 (kept hr).2⟩,
    r_mono h.symm (fun S v => (hG S v).symm) fun _ hr => ⟨v2 (kept hr).1, v2 (kept hr).2⟩⟩

/-- `related_same_of` for the values that programs compute or compare themselves, where the rules
give equivalent code the same types. -/
theorem related_same {dc : Decls} {PW PW' : Program} (hT : O.TypingWF PW) (hO : O.Sound)
    (hR : O.Respects) (hT' : O'.TypingWF PW') (hO' : O'.Sound) (h : SameData O O')
    (hL : Laws O P Rep) (hs : RespRep P Rep) (hS : (dc.rules P O).Stable P)
    (hI : InvAlike (dc.rules P O) O P Rep (SameTys O)) :
    R (dc.rules P O) O P Rep (SameTys O) = R (dc.rules P O) O' P Rep (SameTys O) := by
  refine related_same_of hT hO hT' hO' h hL hs (Kept (dc.rules P O) O P Rep (SameTys O)) ?_ id hI
  rintro c θ xs ys ⟨s, h⟩ he
  have e : equiv_value (.ADTV c θ xs) (.ADTV c θ ys) = true := by
    exact Equivalent.ev_adt (c := c) (tps := θ) he
  exact ⟨s, h.imp (fun h => hasS_ev hR hs h e)
    (fun h => r_ev hR hO hL hs (fun _ _ => rfl) hS h e)⟩

/-- `related_same_of` for the values of the classes of those that programs compute or compare. -/
theorem related_same_classes {dc : Decls} {PW PW' : Program} (hT : O.TypingWF PW) (hO : O.Sound)
    (hT' : O'.TypingWF PW') (hO' : O'.Sound) (h : SameData O O')
    (hL : Laws O P Rep) (hs : RespRep P Rep)
    (hI : InvClasses (dc.rules P O) O P Rep (SameTys O)) :
    R (dc.rules P O) O P Rep (SameTys O) = R (dc.rules P O) O' P Rep (SameTys O) :=
  related_same_of hT hO hT' hO' h hL hs
    (fun c θ xs => ∃ zs, Classes.Sames xs zs ∧ Kept (dc.rules P O) O P Rep (SameTys O) c θ zs)
    (fun ⟨zs, h1, h2⟩ he => ⟨zs, .trans (.step (Equivalent.values_symm' he)) h1, h2⟩)
    (fun hk => ⟨_, .refl _, hk⟩) hI

end

section
variable {E : Bool → Id → Bool} {P : Program}

/-- That no sort of the program has an invariant. -/
def NoInvariants (P : Program) : Prop :=
  ∀ s n xs inv eq, lookup_sort (sorts P) s = .Ok (.Sort n xs inv eq) → inv = none

theorem invDet_of_none (h : NoInvariants P) {O : Oracle} {W : Id → List Ty → Bool} :
    InvDet O P W := fun _ _ _ hl _ _ _ _ => nomatch h _ _ _ _ _ hl

theorem invAlike_of_none (h : NoInvariants P) {D : Rules} {O : Oracle}
    {Rep : Id → List Ty → Value → Prop} {Te : List TypeBinding → List TypeBinding → Prop} :
    InvAlike D O P Rep Te := fun _ hl _ => nomatch h _ _ _ _ _ hl

/-- Where the representations don't hang on the closures that the oracle admits, some oracle admits
exactly the closures that obey its discipline, if for one oracle the laws of the equivalences hold,
and the invariants of the sorts have the same results whatever is assumed of propositions, on the
values that programs compute or compare (`InvAlike`). -/
theorem exists_exact_rep {dc : Decls} (hf : dc.flat = true)
    (hn : ∀ {Ts U v w}, dc.fn Ts U v → equiv_value v w = true → dc.fn Ts U w) {Rep : Id → List Ty → Value → Prop}
    (hs : RespRep P Rep) {a₀ : Program → Ty → Value → Bool} (h₀ : Admission P a₀)
    (hL : Laws (admitting a₀) P Rep)
    (hI : InvAlike (dc.rules P (admitting a₀)) (admitting a₀) P Rep (SameTys (admitting a₀))) :
    ∃ a, Admission P a ∧ Laws (admitting a) P Rep ∧ ∀ T v, (admitting a).admits P T v = true ↔
      Disciplined E (dc.rules P (admitting a)) (admitting a) P Rep (SameTys (admitting a)) T v := by
  have same : ∀ {a}, Admission P a →
      R (dc.rules P (admitting a₀)) (admitting a₀) P Rep (SameTys (admitting a₀)) =
        R (dc.rules P (admitting a)) (admitting a) P Rep (SameTys (admitting a)) := fun {a} h => by
    have hs' := admitting_same a₀ a
    rw [← rules_same hs'.toSameRest, ← sameTys_same hs'.toSameRest]
    exact related_same h₀.typingWF h₀.sound h₀.respects h.typingWF h.sound hs' hL hs
      (Decls.stable h₀.sound.toSoundRest hf hn) hI
  obtain ⟨a, ha, h⟩ := exists_admits_iff (E := E) hf hn (Rep := fun _ => Rep)
    (fun a _ => laws_same (admitting_same a₀ a) hL) (fun _ _ => hs)
    (fun a a' ha ha' T v hd => by
      unfold DisciplinedWith Disciplined at hd ⊢
      dsimp only at hd ⊢
      rwa [← same ha, same ha'] at hd)
  exact ⟨a, ha, laws_same (admitting_same a₀ a) hL, h⟩

/-- Where the quotients are of data, some oracle admits exactly the closures that obey its
discipline, if for one oracle the laws of the equivalences hold, and the invariants of the sorts hold
alike for all oracles of typed data (`InvDet`), and accept the same values whatever is assumed of
propositions, among those that programs compute or compare (`InvAlike`). -/
theorem exists_exact {dc : Decls} (hf : dc.flat = true)
    (hn : ∀ {Ts U v w}, dc.fn Ts U v → equiv_value v w = true → dc.fn Ts U w) (hC : SortsCmp E P)
    {a₀ : Program → Ty → Value → Bool} (h₀ : Admission P a₀) (hP : DataProgram E (admitting a₀) P)
    (hL : Laws (admitting a₀) P (TypedRep (CmpArgs E) (admitting a₀) P))
    (hD : InvDet (admitting a₀) P (dataSort E))
    (hI : InvAlike (dc.rules P (admitting a₀)) (admitting a₀) P
      (TypedRep (CmpArgs E) (admitting a₀) P) (SameTys (admitting a₀))) :
    ∃ O : Oracle, O.Sound ∧ (∃ P', O.TypingWF P') ∧ O.Respects ∧
      Laws O P (TypedRep (CmpArgs E) O P) ∧ ∀ T v, O.admits P T v = true ↔
        Disciplined E (dc.rules P O) O P (TypedRep (CmpArgs E) O P) (SameTys O) T v := by
  have hW := hP.sorts hC
  have rep : ∀ {a}, Admission P a →
      TypedRep (CmpArgs E) (admitting a₀) P = TypedRep (CmpArgs E) (admitting a) P :=
    fun {a} h => by
      have hs := (admitting_same a₀ a).toSameRest
      have hP' : DataProgram E (admitting a) P :=
        ⟨fun c k s fs h1 h2 t m => (hP.field c k s fs h1 h2 t m).same hs, hP.quot⟩
      have hD' : InvDet (admitting a) P (dataSort E) := InvDet.same h₀.typingWF h.typingWF hs h₀.sound.toSoundRest hW hD
      funext f θ x
      exact propext ⟨typedRep_same h₀.typingWF h₀.sound h.typingWF hs hP hC hD,
        typedRep_same h.typingWF h.sound h₀.typingWF (admitting_same a a₀).toSameRest hP'
          hC hD'⟩
  obtain ⟨a, ha, hL, h⟩ := exists_exact_rep (E := E) hf hn (respRep_typed h₀.typingWF) h₀ hL hI
  rw [rep ha] at hL
  simp only [rep ha] at h
  exact ⟨_, ha.sound, ⟨_, ha.typingWF⟩, ha.respects, hL, h⟩

end

end Inox.Quotient
