/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The converse of `encodes_both`

`encodes_both` shows that where a term of the input evaluates, so does its encoded term, to a
value that relates. This module shows the converse for the encodings without operations of
bags (`u = true`): where the encoded term evaluates at some fuel, the term of the input
evaluates at the same fuel, so that by `encodes_both` both values relate (`back_rel`). The
encodings of bags don't have it: a bag of one element whose multiplicity isn't positive drops
the element, which the input still evaluates.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section Back
variable {w : Bool} {A A' A2 : Asm} {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- Where an encoding has a converse: it has no operations of bags (`u`), or it is of an
expression that evaluates where its encoding does (`cl`). With `w`, nothing is known of the
propositions that the evaluations assume, which such an expression doesn't have. -/
abbrev Conv (S : Sig) (w u cl : Bool) : Prop :=
  (u = true ∨ cl = true) ∧ (w = true ∨ S.asms = true → cl = true)

theorem conv_flat {S : Sig} {u cl : Bool} (hs : S.asms = false) (h : u = true) : Conv S false u cl :=
  ⟨.inl h, fun h => by simp [hs] at h⟩

/-- The hypothesis of `encodes_both` on quantifiers: where `A` gives one of the input a truth,
the encoded quantifier has it. -/
abbrev AsmFwd (w : Bool) (A A2 : Asm) (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) : Prop :=
  (∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr} {u : Bool},
    Encodes N S Te cl Γ (.Forall ps body) (.Forall ps' body') .prop u → (S.asms = true → cl = true) →
    ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ r, A env ps body = some r → A2 env' ps' body' = some r) ∧
  (w = false ∨ S.asms = true → ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
    Encodes N S Te cl Γ p p' kp u → (S.asms = true → cl = true) → TruthKind kp p u cl →
    ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ r, A.as env p = some r → A2.as env' p' = some r) ∧
  (w = false → ExtAlike O Ps P N R E T0 S) ∧
  (w = false → Inox.FLocal.ALocal A ∧ Inox.FLocal.ALocal A2)

/-- Its converse: where an encoded quantifier has a truth, `A` gives the quantifier of the input
one. -/
abbrev AsmBack (w : Bool) (A A' : Asm) (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) : Prop :=
  (∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr} {u : Bool},
    Encodes N S Te cl Γ (.Forall ps body) (.Forall ps' body') .prop u → u = true →
    ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ r, A' env' ps' body' = some r → ∃ r', A env ps body = some r') ∧
  (w = false ∨ S.asms = true → ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
    Encodes N S Te cl Γ p p' kp u → u = true ∨ S.asms = true → (S.asms = true → cl = true) →
    TruthKind kp p u cl →
    ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ r, A'.as env' p' = some r → ∃ r', A.as env p = some r')

/-- Where both a term and its encoded term evaluate at the same
fuel, their values relate. -/
theorem fwd_rel (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S)
    (hle : A'.Le A2) {Te : Nat → Ty → Prop} {cl : Bool}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ e e' k u) (hu : Conv S w u cl) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {fuel fuel' : Int} {v v' : Value} (hv : fevalA A noGraph O Ps fuel env e = .Ok v)
    (hv' : fevalA A' noGraph O P fuel' env' e' = .Ok v') :
    Rel O P N R E T0 S k v v' := by
  obtain ⟨w', m, _, hR, ew⟩ := (encodes_both hB hSo hF hA.1 hA.2.2.2 hA.2.2.1 hA.2.1 fuel.toNat h hu.2).1 env env' hT hΓ fuel
    (Int.self_le_toNat fuel) v hv
  have h1 := ew (max fuel' m) (Int.le_max_right fuel' m)
  have h2 := (Inox.FMono.feval_mono_allA hB.sound hle (Int.le_max_left fuel' m) e'
    env').ok hv'
  rw [h1] at h2
  cases h2
  exact hR

/-- Where both a proposition and its encoded one have a truth at the
same fuel, it is the same. -/
theorem fwd_truth (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S)
    (hle : A'.Le A2) {Te : Nat → Ty → Prop} {cl : Bool}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ e e' k u) (hw : w = false) (hu : Conv S w u cl)
    (hk : k = .bool ∨ Inox.FMono.propForm e = true) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {fuel fuel' : Int} {r r' : Bool} (hr : ftruthA A noGraph O Ps fuel env e = .Ok r)
    (hr' : ftruthA A' noGraph O P fuel' env' e' = .Ok r') : r = r' := by
  have both := encodes_both hB hSo hF hA.1 hA.2.2.2 hA.2.2.1 hA.2.1 fuel.toNat h hu.2
  obtain ⟨m, _, em⟩ := operand_truth hk (both.1 env env' hT hΓ)
    (fun hp => both.2 hw hp env env' hT hΓ) fuel (Int.self_le_toNat fuel) r hr
  have h1 := em (max fuel' m) (Int.le_max_right fuel' m)
  have h2 := (Inox.FMono.ftruth_mono_allA hB.sound hle (Int.le_max_left fuel' m) e'
    env').ok hr'
  rw [h1] at h2
  cases h2
  rfl

theorem rel_tuple_len : ∀ {ks : List Kind} {vs vs' : List Value},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') → vs.length = vs'.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by
    cases h with
    | tupleCons _ hr => simp [rel_tuple_len hr]

theorem bind_all_len : ∀ {ps : List Id} {vs : List Value} {bs : List Binding},
    bind_all ps vs = .Ok bs → ps.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | _ :: ps, _ :: vs, _, h => by
    rw [bind_all] at h
    split at h
    · next bs hbs => simp [bind_all_len hbs]
    · cases h
    · cases h

theorem bind_all_of_len : ∀ {ps : List Id} {vs : List Value},
    ps.length = vs.length → ∃ bs, bind_all ps vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := ps) (vs := vs) (by simpa using h)
    exact ⟨.Binding p v :: bs, by simp [bind_all, hbs]⟩

/-- Where the encoded arguments bind, so do those of the input, and they relate. -/
theorem rel_bind_back {params : List Id} {ks : List Kind} {vs vs' : List Value}
    (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {bs' : List Binding}
    (hb : bind_all params vs' = .Ok bs') :
    ∃ bs, bind_all params vs = .Ok bs ∧
      ∀ x k, (params.zip ks).lookup x = some k → ∃ v v', lookup_var bs x = .Ok v ∧
        lookup_var bs' x = .Ok v' ∧ Rel O P N R E T0 S k v v' := by
  obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := params) (vs := vs)
    (by rw [bind_all_len hb, rel_tuple_len hR])
  obtain ⟨bs'', hb'', hl⟩ := rel_bind hR hbs
  rw [hb] at hb''
  cases hb''
  exact ⟨bs, hbs, hl⟩

theorem bool_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : fevalA A noGraph O Q fuel env e = .Ok (.BoolV b)) :
    feval_boolA A noGraph O Q fuel env e = .Ok b := by
  simp only [feval_boolA, h]

theorem tuple_of_list {A : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : feval_listA A noGraph O Q fuel env es = .Ok vs) :
    fevalA A noGraph O Q fuel env (.Tuple es) = .Ok (.TupleV vs) := by
  simp only [fevalA, h]

theorem nth_back : ∀ {vs vs' : List Value}, vs.length = vs'.length → ∀ {i : Int} {v' : Value},
    nth vs' i = .Ok v' → ∃ v, nth vs i = .Ok v
  | [], [], _, _, _, h => by simp [nth] at h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | w :: ws, w' :: ws', hl, i, v', h => by
    rw [nth] at h
    by_cases hi : i = 1
    · exact ⟨w, by simp [nth, hi]⟩
    · simp only [hi, dite_false] at h
      obtain ⟨v, hv⟩ := nth_back (vs := ws) (by simpa using hl) h
      exact ⟨v, by simp [nth, hi, hv]⟩

theorem list_of_tuple {A : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {t : Value} (h : fevalA A noGraph O Q fuel env (.Tuple es) = .Ok t) :
    ∃ ts, feval_listA A noGraph O Q fuel env es = .Ok ts ∧ t = .TupleV ts := by
  simp only [fevalA] at h
  split at h
  · next ws hws => cases h; exact ⟨ws, hws, rfl⟩
  · cases h
  · cases h

theorem select_back : ∀ {ps ps' : List Param} {vs vs' : List Value},
    paramNames ps = paramNames ps' → vs.length = vs'.length → ∀ {sel : Id} {v' : Value},
    select_field ps' vs' sel = .Ok v' → ∃ v, select_field ps vs sel = .Ok v
  | [], [], _, _, _, _, _, _, h => by simp [select_field] at h
  | [], .Param _ _ :: _, _, _, hp, _, _, _, _ => by simp [paramNames] at hp
  | .Param _ _ :: _, [], _, _, hp, _, _, _, _ => by simp [paramNames] at hp
  | .Param _ _ :: _, .Param _ _ :: _, [], [], _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, .Param _ _ :: _, [], _ :: _, _, hl, _, _, _ => by simp at hl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, hl, _, _, _ => by simp at hl
  | .Param x _ :: ps, .Param x' _ :: ps', w :: ws, w' :: ws', hp, hl, sel, v', h => by
    simp only [paramNames, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    rw [select_field] at h
    by_cases hx : x = sel
    · exact ⟨w, by simp [select_field, hx]⟩
    · simp only [hx, dite_false] at h
      obtain ⟨v, hv⟩ := select_back (ps := ps) (vs := ws) hp (by simpa using hl) h
      exact ⟨v, by simp [select_field, hx, hv]⟩

/-- Where the encoded values relate to those of the input, their equality in the encoded program
is theirs in the input. -/
theorem rel_value_eq_back_size (hB : EqBase O Ps P N R E T0 S eq b1 b2)
    (h0 : ∀ s, S.eqs s = none) {fuel : Int} : ∀ (n : Nat) {k : Kind},
      EqUp O P Ps True fuel fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n := by
  have same : ∀ {a b : Value} {r : Bool}, O.value_eq Ps fuel a b = .Ok r →
      Up True fuel fun f => O.value_eq Ps f a b = .Ok r := fun h =>
    ⟨fuel, fun _ => Int.le_refl _, fun f hf =>
      (Inox.Bridge.value_eq_mono_all hB.sound hf _ _).ok h⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k a' a b' b r ⟨h, ha⟩ ⟨hb, hbn⟩ he
  cases h with
  | closure | const =>
    rw [hB.sound.value_eq] at he
    cases he
  | prop =>
    rw [hB.sound.value_eq] at he
    cases he
  | prim c v hv =>
    cases hb with
    | prim _ _ hw =>
      refine same ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := P)]
      cases a' <;> cases c <;> simp_all [Inox.Prim.PrimC.has]
  | @set k t t' xs xs' hl hx _ =>
    obtain ⟨u, u', ys, ys', rfl, rfl, hy, _⟩ := rel_set_inv hb
    simp only [Value.SetV.sizeOf_spec] at ha hbn
    have small : ∀ {zs zs' : List Value}, sizeOf zs < n →
        Each (Rel O P N R E T0 S k) zs zs' →
        Each (fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.symm (R := fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n)
        (each_iff.2 ⟨h1, fun x x' hm => ⟨h2 x x' hm, by
          have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1; omega⟩⟩)
    exact set_eq_up hB.sound ih
      (small (by omega) (each_iff.2 ⟨hl, hx⟩)) (small (by omega) hy) _ _ _ _ he
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hks hws hd hkt _ =>
    obtain ⟨u, u', w, w', ys, ys', e, e', rfl, rfl, hy, he', _⟩ := rel_map_inv hb
    simp only [Value.MapV.sizeOf_spec] at ha hbn
    have hx : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs' :=
      each_iff.2 ⟨hl, fun
        | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩
    have small : ∀ {zs zs' : List MapEntry}, sizeOf zs < n →
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' →
        Each (EntryRel (fun v' v => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
          (fun v' v => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.imp (fun _ _ h => h.symm) (Each.symm (R := EntryRel
        (fun v v' => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
        (fun v v' => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) (each_iff.2 ⟨h1, fun
          | .MapEntry k w, .MapEntry k' w', hm => by
            have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨⟨(h2 _ _ hm).1, by omega⟩, (h2 _ _ hm).2, by omega⟩⟩))
    exact map_eq_count hB.sound ih ih ⟨hd, by omega⟩ ⟨he', by omega⟩
      (small (by omega) hx) (small (by omega) hy) _ _ _ _ _ _ _ _ (hB.counts kt kt' hkt.1).symm he
  | elem i v v' hv =>
    cases hb with
    | elem _ _ _ hw =>
      cases hfo : S.foElem i
      · rcases passed_cases (hB.passed i hfo _ _ hv) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · rw [hB.sound.value_eq] at he; cases he
        · rcases passed_cases (hB.passed i hfo _ _ hw) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
          · rw [hB.sound.value_eq] at he; simp at he
          · refine same ?_
            rw [← he]
            simp only [hB.sound.value_eq]
      obtain ⟨m, hm⟩ := (hB.key i hfo).eq _ _ _ _ hv hw
      have e := (Inox.Bridge.value_eq_mono_all hB.sound (Int.le_max_left fuel m) _ _).ok he
      rw [hm _ (Int.le_max_right fuel m)] at e
      exact same (by rw [hB.keyT h0 i hfo _ _ _ ⟨_, hv⟩ ⟨_, hw⟩, e])
  | other a n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | int n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bool n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bag i t xs c args hxs henc hc _ _ hfo =>
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 =>
      obtain ⟨_, m, hm⟩ := enc_equal (A := asmC noGraph O P) hB.sound hB.names hB.bags hB.equals
        hB.h12 (hB.keyS i hfo) (hB.key i hfo) (tps := [encTy N (T0 i)]) hxs hys henc henc2
      have e := (Inox.Bridge.value_eq_mono_all hB.sound (Int.le_max_left fuel m) _ _).ok he
      rw [hB.sound.value_eq] at e
      simp only [sort_equality_bag hB.wrap,
        Inox.FMono.fcall_sound (hm _ (Int.le_max_right fuel m))] at e
      exact same (by rw [bag_value_eq hB.sound (hB.keyS i hfo) (hB.keyT h0 i hfo) hxs hys, ← e])
  | tupleNil =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq, hB.sound.values_eq]
  | @tupleCons k ks v v' vs vs' h hr =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at ha
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hbn
      rw [hB.sound.value_eq] at he
      simp only [] at he
      rw [hB.sound.values_eq] at he
      simp only [] at he
      refine same ?_
      rw [hB.sound.value_eq]
      simp only []
      rw [hB.sound.values_eq]
      split at he
      · next sm h1 =>
        have e1 := (ih _ _ _ _ _ ⟨h, by omega⟩ ⟨h2, by omega⟩ h1).at
        simp only [e1]
        split at he
        · next hs =>
          have e2 := (ih (k := .tuple ks) _ _ _ _ r
            ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            (by rw [hB.sound.value_eq]; exact he)).at
          rw [hB.sound.value_eq] at e2
          rw [dite_eq_left_of_eq_true (eq_true hs)]
          exact e2
        · next hs =>
          rw [dite_eq_right_of_eq_false (eq_false hs)]
          exact he
      · cases he
      · cases he
  | @adt c s fs tps tps' vs vs' h hr htps =>
    by_cases hq : S.eqs s ≠ none
    · exact absurd (h0 s) hq
    simp only [ne_eq, Decidable.not_not] at hq
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @adt d _ fs2 tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [(sort_equality_ctorQ (hB.ctor _ _ _ h)).trans hq] at he
      refine same ?_
      rw [hB.sound.value_eq]
      simp only [(sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans hq]
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he ⊢
        have e := (ih (k := .tuple (fs.map Prod.snd)) _ _ _ _ r
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).at
        rw [hB.sound.value_eq] at e
        exact e
      · simp only [hcd, dite_false] at he ⊢
        exact he
  | @app c s fs ks tps tps' vs vs' h hr _ _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @app d _ fs2 _ tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.pctor _ _ _ h)] at he
      refine same ?_
      rw [hB.sound.value_eq]
      simp only [sort_equality_ctor (hB.pctorS _ _ _ h)]
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he ⊢
        have e := (ih (k := .tuple ((substFields ks fs).map Prod.snd)) _ _ _ _ r
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).at
        rw [hB.sound.value_eq] at e
        exact e
      · simp only [hcd, dite_false] at he ⊢
        exact he

/-- `rel_value_eq_back_size`, for values of any size. -/
theorem rel_value_eq_back (hB : EqBase O Ps P N R E T0 S eq b1 b2) (h0 : ∀ s, S.eqs s = none)
    {k : Kind} {fuel : Int} : EqUp O P Ps True fuel fun v' v => Rel O P N R E T0 S k v v' :=
  fun a' a b' b _ ha hb he => rel_value_eq_back_size hB h0 (max (sizeOf a) (sizeOf b) + 1)
    a' a b' b _ ⟨ha, by omega⟩ ⟨hb, by omega⟩ he

/-- Where the input compares two values that relate with a result from some fuel on, the encoded
program has their equality only where the input has the same from some fuel on. -/
theorem back_of_total (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind} {fuel : Int}
    {a a' b b' : Value} {r : Bool} (ha : Rel O P N R E T0 S k a a') (hb : Rel O P N R E T0 S k b b')
    (ht : ∃ r0, Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) r0)
    (he : O.value_eq P fuel a' b' = .Ok r) :
    Up False fuel fun f => O.value_eq Ps f a b = .Ok r := by
  obtain ⟨r0, N0, hN0⟩ := ht
  obtain ⟨m, _, e⟩ := hB.value_eq (fuel := N0) a a' b b' _ ha hb (hN0 N0 (Int.le_refl _))
  have e1 := (Inox.Bridge.value_eq_mono_all hB.sound (Int.le_max_left fuel m) a' b').ok he
  rw [e (max fuel m) (Int.le_max_right fuel m)] at e1
  cases e1
  exact ⟨N0, fun h => h.elim, hN0⟩

/-- Where the encoded values relate to those of the input, their equality in the encoded program
is theirs in the input from some fuel on. -/
theorem rel_value_eq_ev_size (hB : EqBase O Ps P N R E T0 S eq b1 b2) {fuel : Int} :
    ∀ (n : Nat) {k : Kind},
      EqUp O P Ps False fuel fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n := by
  have same : ∀ {a b : Value} {r : Bool}, O.value_eq Ps fuel a b = .Ok r →
      Up False fuel fun f => O.value_eq Ps f a b = .Ok r := fun h =>
    ⟨fuel, fun h => h.elim, fun f hf => (Inox.Bridge.value_eq_mono_all hB.sound hf _ _).ok h⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k a' a b' b r ⟨h, ha⟩ ⟨hb, hbn⟩ he
  have h0 := h
  cases h with
  | closure | const =>
    rw [hB.sound.value_eq] at he
    cases he
  | prop =>
    rw [hB.sound.value_eq] at he
    cases he
  | prim c v hv =>
    cases hb with
    | prim _ _ hw =>
      refine same ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := P)]
      cases a' <;> cases c <;> simp_all [Inox.Prim.PrimC.has]
  | @set k t t' xs xs' hl hx _ =>
    obtain ⟨u, u', ys, ys', rfl, rfl, hy, _⟩ := rel_set_inv hb
    simp only [Value.SetV.sizeOf_spec] at ha hbn
    have small : ∀ {zs zs' : List Value}, sizeOf zs < n →
        Each (Rel O P N R E T0 S k) zs zs' →
        Each (fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.symm (R := fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n)
        (each_iff.2 ⟨h1, fun x x' hm => ⟨h2 x x' hm, by
          have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1; omega⟩⟩)
    exact set_eq_up hB.sound ih
      (small (by omega) (each_iff.2 ⟨hl, hx⟩)) (small (by omega) hy) _ _ _ _ he
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hks hws hd hkt _ =>
    obtain ⟨u, u', w, w', ys, ys', e, e', rfl, rfl, hy, he', _⟩ := rel_map_inv hb
    simp only [Value.MapV.sizeOf_spec] at ha hbn
    have hx : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs' :=
      each_iff.2 ⟨hl, fun
        | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩
    have small : ∀ {zs zs' : List MapEntry}, sizeOf zs < n →
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' →
        Each (EntryRel (fun v' v => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
          (fun v' v => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.imp (fun _ _ h => h.symm) (Each.symm (R := EntryRel
        (fun v v' => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
        (fun v v' => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) (each_iff.2 ⟨h1, fun
          | .MapEntry k w, .MapEntry k' w', hm => by
            have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨⟨(h2 _ _ hm).1, by omega⟩, (h2 _ _ hm).2, by omega⟩⟩))
    exact map_eq_count hB.sound ih ih ⟨hd, by omega⟩ ⟨he', by omega⟩
      (small (by omega) hx) (small (by omega) hy) _ _ _ _ _ _ _ _ (hB.counts kt kt' hkt.1).symm he
  | elem i v v' hv =>
    cases hb with
    | elem _ _ _ hw =>
      cases hfo : S.foElem i
      · rcases passed_cases (hB.passed i hfo _ _ hv) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · rw [hB.sound.value_eq] at he; cases he
        · rcases passed_cases (hB.passed i hfo _ _ hw) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
          · rw [hB.sound.value_eq] at he; simp at he
          · refine same ?_
            rw [← he]
            simp only [hB.sound.value_eq]
      exact back_of_total hB h0 (.elem i _ _ hw)
        ⟨_, ((hB.keyS i hfo).eq _ _ ⟨_, hv⟩ ⟨_, hw⟩).ev⟩ he
  | other a n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | int n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bool n =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq]
  | bag i t xs c args hxs henc hc ht hto hfo =>
    have hb0 := hb
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 =>
      exact back_of_total hB h0 hb0
        ⟨_, (bag_value_ends hB.sound (hB.keyS i hfo) hxs hys t u).ev⟩ he
  | tupleNil =>
    cases hb
    refine same ?_
    rw [← he]
    simp only [hB.sound.value_eq, hB.sound.values_eq]
  | @tupleCons k ks v v' vs vs' h hr =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at ha
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hbn
      rw [hB.sound.value_eq] at he
      simp only [] at he
      rw [hB.sound.values_eq] at he
      simp only [] at he
      split at he
      · next sm h1 =>
        have u1 := ih _ _ _ _ _ ⟨h, by omega⟩ ⟨h2, by omega⟩ h1
        split at he
        · next hs =>
          have u2 := ih (k := .tuple ks) _ _ _ _ r
            ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            (by rw [hB.sound.value_eq]; exact he)
          refine (u1.and u2).mono fun f ⟨e1, e2⟩ => ?_
          rw [hB.sound.value_eq]
          simp only []
          rw [hB.sound.values_eq]
          simp only [e1]
          rw [hB.sound.value_eq] at e2
          rw [dite_eq_left_of_eq_true (eq_true hs)]
          exact e2
        · next hs =>
          refine u1.mono fun f e1 => ?_
          rw [hB.sound.value_eq]
          simp only []
          rw [hB.sound.values_eq]
          simp only [e1]
          rw [dite_eq_right_of_eq_false (eq_false hs)]
          exact he
      · cases he
      · cases he
  | @adt c s fs tps tps' vs vs' h hr htps =>
    by_cases hq : S.eqs s ≠ none
    · exact back_of_total hB h0 hb (hB.quot.total s hq _ _ _ _ h0 hb) he
    simp only [ne_eq, Decidable.not_not] at hq
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @adt d _ fs2 tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [(sort_equality_ctorQ (hB.ctor _ _ _ h)).trans hq] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        refine (ih (k := .tuple (fs.map Prod.snd)) _ _ _ _ r
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).mono fun f e => ?_
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq]
        simp only [(sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans hq, dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        refine same ?_
        rw [hB.sound.value_eq]
        simp only [(sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans hq, hcd, dite_false]
        exact he
  | @app c s fs ks tps tps' vs vs' h hr _ _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @app d _ fs2 _ tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.pctor _ _ _ h)] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        refine (ih (k := .tuple ((substFields ks fs).map Prod.snd)) _ _ _ _ r
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).mono fun f e => ?_
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq]
        simp only [sort_equality_ctor (hB.pctorS _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        refine same ?_
        rw [hB.sound.value_eq]
        simp only [sort_equality_ctor (hB.pctorS _ _ _ h), hcd, dite_false]
        exact he

/-- `rel_value_eq_ev_size`, for values of any size. -/
theorem rel_value_eq_ev (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind} {fuel : Int} :
    EqUp O P Ps False fuel fun v' v => Rel O P N R E T0 S k v v' :=
  fun a' a b' b _ ha hb he => rel_value_eq_ev_size hB (max (sizeOf a) (sizeOf b) + 1)
    a' a b' b _ ⟨ha, by omega⟩ ⟨hb, by omega⟩ he


theorem rel_closure_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (k : Kind) :
    SameClosure fun v' v => Rel O P N R E T0 S k v v' :=
  fun v' v h => (rel_closure hB.toBaseCore k v v' h).symm

/-- The converse of `operand_truth`. -/
theorem operand_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S)
    (hle : A'.Le A2) {Te : Nat → Ty → Prop} {cl : Bool}
    {Γ : Id → Option Kind} {a a' : Expr} {ka : Kind} {u : Bool}
    (hE : Encodes N S Te cl Γ a a' ka u) (hw : w = false) (hu : Conv S w u cl)
    (hka : TruthKind ka a u cl) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {fuel : Int}
    (h1 : ∀ v', fevalA A' noGraph O P fuel env' a' = .Ok v' →
      ∃ v, fevalA A noGraph O Ps fuel env a = .Ok v)
    (h2 : Inox.FMono.propForm a = true → ∀ r, ftruthA A' noGraph O P fuel env' a' = .Ok r →
      ∃ r', ftruthA A noGraph O Ps fuel env a = .Ok r')
    {r : Bool} (hr : ftruthA A' noGraph O P fuel env' a' = .Ok r) :
    ftruthA A noGraph O Ps fuel env a = .Ok r := by
  have hka := hka.strict hu.1
  by_cases hf : Inox.FMono.propForm a = true
  · obtain ⟨r', h⟩ := h2 hf r hr
    cases fwd_truth hB hSo hF hA hle hE hw hu hka hT hΓ h hr
    exact h
  · have hf' : Inox.FMono.propForm a = false := by simpa using hf
    rcases hka with rfl | hka
    · have hr0 := hr
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rw [encodes_propForm hE]; exact hf')] at hr
      cases hv' : fevalA A' noGraph O P fuel env' a' with
      | Ok v' =>
        obtain ⟨v, ev⟩ := h1 v' hv'
        cases fwd_rel hB hSo hF hA hle hE hu hT hΓ ev hv'
        rw [Inox.FMono.ftruth_of_bool hv'] at hr0
        cases hr0
        exact Inox.FMono.ftruth_of_bool ev
      | Stuck => rw [hv'] at hr; cases hr
      | OutOfFuel => rw [hv'] at hr; cases hr
    · exact absurd hka hf

theorem primOp_symm {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK}
    {k : Inox.Prim.PrimK} (hp : Inox.Prim.PrimOp e e' es es' ks k) :
    Inox.Prim.PrimOp e' e es' es ks k := by
  cases hp <;> constructor <;> assumption

theorem str_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {cs : List Int}
    (h : fevalA A noGraph O Q fuel env e = .Ok (.StringV cs)) :
    feval_stringA A noGraph O Q fuel env e = .Ok cs := by
  simp only [feval_stringA, h]

theorem int_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {i : Int}
    (h : fevalA A noGraph O Q fuel env e = .Ok (.IntV i)) :
    feval_intA A noGraph O Q fuel env e = .Ok i := by
  simp only [feval_intA, h]

theorem set_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {t : Ty}
    {xs : List Value} (h : fevalA A noGraph O Q fuel env e = .Ok (.SetV t xs)) :
    feval_setA A noGraph O Q fuel env e = .Ok (.SetV t xs) := by
  simp only [feval_setA, h]

/-- Where a list of terms evaluates, so does each of them. -/
theorem adt_arg.list_arg {A : Asm} {Q : Program} {fuel : Int} {env : Env}
    {es : List Expr} {vs : List Value}
    (h : feval_listA A noGraph O Q fuel env es = .Ok vs) :
    ∀ e ∈ es, ∃ w, fevalA A noGraph O Q fuel env e = .Ok w := by
  induction es generalizing vs with
  | nil => simp
  | cons e es ih =>
    rw [feval_listA] at h
    split at h
    · next w hw =>
      split at h
      · next ws hws =>
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨w, hw⟩
        · exact ih hws a ha
      · cases h
      · cases h
    · cases h
    · cases h

/-- Where a term of a constructor evaluates, so do its arguments. -/
theorem adt_arg {A : Asm} {Q : Program} {fuel : Int} {env : Env} {c : Id} {tps : List Ty}
    {es : List Expr} {v : Value} (h : fevalA A noGraph O Q fuel env (.ADT c tps es) = .Ok v) :
    ∀ e ∈ es, ∃ w, fevalA A noGraph O Q fuel env e = .Ok w := by
  simp only [fevalA] at h
  split at h
  · next vs hvs => exact adt_arg.list_arg hvs
  · cases h
  · cases h

/-- Where the operand that the encoder makes of a bag evaluates, so does the bag. -/
theorem operand_inv {A : Asm} {Q : Program} {N : Names} {eq : Id} (hW : HasWrap N eq Q)
    {fuel : Int} {env : Env} {e t : Expr} (h : IsOperand N e t) :
    ∀ {tv : Value}, fevalA A noGraph O Q fuel env t = .Ok tv →
      ∃ v, fevalA A noGraph O Q fuel env e = .Ok v := by
  induction h with
  | wrapped tps t =>
    intro tv h
    exact ⟨_, by simp only [fevalA, feval_listA, h, construct_wrap hW]; rfl⟩
  | sel e => exact fun h => sel_inv h
  | ite _ _ ihx ihy =>
    intro tv h
    simp only [fevalA] at h ⊢
    split at h
    · split at h
      · obtain ⟨v, hv⟩ := ihx h
        exact ⟨v, by simp_all⟩
      · obtain ⟨v, hv⟩ := ihy h
        exact ⟨v, by simp_all⟩
    · cases h
    · cases h

theorem bag_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {t : Ty}
    {xs : List BagEntry} (h : fevalA A noGraph O Q fuel env e = .Ok (.BagV t xs)) :
    feval_bagA A noGraph O Q fuel env e = .Ok (.BagV t xs) := by
  simp only [feval_bagA, h]

/-- The branch that a conditional on `false` takes. -/
theorem ite_false_inv {A : Asm} {Q : Program} {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    (h : fevalA A noGraph O Q fuel env (.IfExpr (.BooleanLiteral false) a b) = .Ok v) :
    fevalA A noGraph O Q fuel env b = .Ok v := by
  simpa [fevalA, feval_boolA] using h

/-- The values of the terms of `Total`, which are of their kinds where these are of integers, of
booleans or of tuples. -/
def OfKind : Kind → Value → Prop
  | .int, v => ∃ n, v = .IntV n
  | .bool, v => ∃ b, v = .BoolV b
  | .tuple _, v => ∃ vs, v = .TupleV vs
  | _, _ => True

theorem rel_ofKind {k : Kind} {v v' : Value} (h : Rel O P N R E T0 S k v v') : OfKind k v := by
  cases h <;> simp [OfKind]

/-- A term of `Total` has a value, whatever the fuel. -/
theorem total_eval {Q : Program} (hC : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Q S.eqs)
    {A : Asm} {fuel : Int} {Γ : Id → Option Kind} {e : Expr} {k : Kind} (h : Total S Γ e k) :
    ∀ {env : Env}, (∀ x k, Γ x = some k → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ OfKind k v) →
      ∃ v, fevalA A noGraph O Q fuel env e = .Ok v ∧ OfKind k v := by
  induction h with
  | var x k h => intro env hΓ; simpa only [fevalA] using hΓ x k h
  | int n => intro env hΓ; exact ⟨_, by rw [fevalA], n, rfl⟩
  | bool n => intro env hΓ; exact ⟨_, by rw [fevalA], n, rfl⟩
  | bvLit | strLit => intro env hΓ; exact ⟨_, by rw [fevalA], trivial⟩
  | plus _ _ iha ihb | minus _ _ iha ihb | times _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, a, rfl⟩ := iha hΓ
    obtain ⟨_, hb, b, rfl⟩ := ihb hΓ
    exact ⟨_, by simp only [fevalA, ha, hb]; rfl, _, rfl⟩
  | lt _ _ iha ihb | gt _ _ iha ihb | le _ _ iha ihb | ge _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, a, rfl⟩ := iha hΓ
    obtain ⟨_, hb, b, rfl⟩ := ihb hΓ
    exact ⟨_, by simp only [fevalA, ha, hb]; rfl, _, rfl⟩
  | uminus _ iha =>
    intro env hΓ
    obtain ⟨_, ha, a, rfl⟩ := iha hΓ
    exact ⟨_, by simp only [fevalA, ha]; rfl, _, rfl⟩
  | not _ iha =>
    intro env hΓ
    obtain ⟨_, ha, a, rfl⟩ := iha hΓ
    exact ⟨_, by simp only [fevalA, feval_boolA, ha]; rfl, _, rfl⟩
  | ite _ _ _ ihc iha ihb =>
    intro env hΓ
    obtain ⟨_, hc, c, rfl⟩ := ihc hΓ
    obtain ⟨a, ha, ka⟩ := iha hΓ
    obtain ⟨b, hb, kb⟩ := ihb hΓ
    cases c
    · exact ⟨b, by simp [fevalA, feval_boolA, hc, hb], kb⟩
    · exact ⟨a, by simp [fevalA, feval_boolA, hc, ha], ka⟩
  | let_ x _ _ iha ihb =>
    intro env hΓ
    obtain ⟨a, ha, ka⟩ := iha hΓ
    obtain ⟨b, hb, kb⟩ := ihb (env := env_bind env x a) (fun y k hy => by
      cases env with
      | Env tys vars =>
      simp only [env_bind, env_vars, lookup_var]
      by_cases hxy : y = x
      · subst hxy
        simp only [ite_true, Option.some.injEq] at hy
        subst hy
        exact ⟨a, by simp, ka⟩
      · simp only [hxy, ite_false] at hy
        obtain ⟨v, hv, kv⟩ := hΓ y k hy
        exact ⟨v, by simpa [hxy, env_vars] using hv, kv⟩)
    exact ⟨b, by simp only [fevalA, ha, hb], kb⟩
  | tupleNil => intro env hΓ; exact ⟨_, by simp only [fevalA, feval_listA]; rfl, _, rfl⟩
  | tupleCons _ _ ihe ihr =>
    intro env hΓ
    obtain ⟨a, ha, ka⟩ := ihe hΓ
    obtain ⟨b, hb, _⟩ := ihr hΓ
    obtain ⟨ws, hws, rfl⟩ := list_of_tuple hb
    exact ⟨_, by simp only [fevalA, feval_listA, ha, hws]; rfl, _, rfl⟩
  | adt tps hc hi _ iha =>
    intro env hΓ
    obtain ⟨b, hb, _⟩ := iha hΓ
    obtain ⟨ws, hws, rfl⟩ := list_of_tuple hb
    exact ⟨_, by simp only [fevalA, hws, construct_ctor (hC _ _ _ hc) hi]; rfl, trivial⟩

/-- Where the encoded program constructs a value, the program of the input constructs one, given that this
holds of the evaluation of terms at less fuel (`hlt`). -/
theorem construct_back {w : Bool} (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S) (hle : A'.Le A2) {n : Nat}
    (hlt : ∀ m < n, ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
      {u : Bool}, Encodes N S Te cl Γ e e' k u → Conv S w u cl → ∀ (env env' : Env),
        TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ fuel : Int, fuel ≤ m → ∀ v', fevalA A' noGraph O P fuel env' e' = .Ok v' →
          ∃ v, fevalA A noGraph O Ps fuel env e = .Ok v)
    {Te : Nat → Ty → Prop} {cl u : Bool} (hu : Conv S w u cl) {c s : Id} {fs : List (Id × Kind)}
    {F F' : Id → Option Id} (hc : CtorIn S.invs c s fs Ps F) (hc' : CtorIn S.invs c s fs P F')
    {tps : List Ty} {k : Kind}
    (hi : ∀ g, S.invs s = some g → InvCall S Te cl u g tps k) (hnb : noBags N tps = true) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env')) {vs vs' : List Value}
    (hR : Rel O P N R E T0 S k (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
      (.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs')) {fuel : Int} (hfn : fuel ≤ n)
    {v' : Value} (hv : fconstructA A' noGraph O P fuel env' c (encTys N tps) vs' = .Ok v') :
    ∃ v, fconstructA A noGraph O Ps fuel env c tps vs = .Ok v := by
  refine ⟨_, (construct_iff hc).2 ⟨rfl, fun g hI => ?_⟩⟩
  obtain ⟨r', hr, hrt⟩ := ((construct_iff hc').1 hv).2 g hI
  obtain ⟨tps0, hat, Tf, tparams, params, body, body', kb, clb, ub, hkb, hFS, hFP, hEnc, hub, hcl, hTb⟩ :=
    inv_body hB hF (hi g hI) hnb hT
  obtain ⟨r0', hr0, hev0⟩ := (hat.callsEnc hB A' fuel _ _).1.ok hr
  replace hrt := inv_shape_ev hev0 (hrt.imp_right fun ⟨t, e, h, _⟩ => ⟨t, e, h⟩)
  obtain ⟨hpos, bs', hbs', hbody⟩ := call_inv hFP hr0
  obtain ⟨bs, hbs, hl⟩ := rel_bind_back (.tupleCons hR .tupleNil) hbs'
  have hu' : Conv S w ub clb := ⟨hu.1.imp hub hcl, fun h => hcl (hu.2 h)⟩
  obtain ⟨r, er⟩ := hlt (fuel - 1).toNat (by omega) hEnc hu' (Env.Env _ bs) (Env.Env _ bs') hTb hl (fuel - 1)
    (Int.self_le_toNat _) r0' hbody
  have hRr := fwd_rel hB hSo hF hA hle hEnc hu' (env := Env.Env _ bs) (env' := Env.Env _ bs') hTb hl er hbody
  obtain ⟨r1, e1, hev⟩ := (hat.calls hB A (.inl rfl) fuel _ _).2.ok
    (by rw [call_fun hFS hpos _ _ hbs]; exact er)
  refine ⟨r1, e1, ?_⟩
  subst hkb
  rcases hrt with rfl | ⟨_, _, rfl⟩ <;> cases hRr
  exact .inl (ev_scalar hev rfl)

/-- The converse of `encodes_both`, for the encodings without operations of bags: where the
encoded term evaluates, or has a truth, at some fuel, the term of the input does at that fuel,
given that where an encoded quantifier has a truth, the quantifier of the input has one
(`hA'`). -/
theorem encodes_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S)
    (hle : A'.Le A2)
    (hA' : AsmBack w A A' O P N R E T0 S) :
    ∀ (n : Nat) {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te cl Γ e e' k u → Conv S w u cl →
      (∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v' : Value),
          fevalA A' noGraph O P fuel env' e' = .Ok v' →
          ∃ v, fevalA A noGraph O Ps fuel env e = .Ok v) ∧
      (w = false ∧ u = true → Inox.FMono.propForm e = true → ∀ (env env' : Env),
        TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A' noGraph O P fuel env' e' = .Ok r →
          ∃ r', ftruthA A noGraph O Ps fuel env e = .Ok r') := by
  have hO := hB.sound
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Te cl Γ e e' k u h
  induction h with
  | var x k hx =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w, w', h1, h2, hR⟩ := hΓ x k hx
    exact ⟨w, by simp only [fevalA, h1]⟩
  | int n =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.IntV n, by simp only [fevalA]⟩
  | bool b =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.BoolV b, by simp only [fevalA]⟩
  | plus ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | minus ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | lt ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | gt ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | le ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | ge ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | times ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | idiv ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | irem ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | imod ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | uminus ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | not ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      exact ⟨_, by simp only [fevalA, bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | andNil =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA]; rw [feval_andA]⟩
  | andCons ha hr iha ihr =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    rw [feval_andA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      cases b with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (ihr hu).1 env env' hT hΓ fuel hfn v' (by simp only [fevalA]; exact hv')
        refine ⟨w, ?_⟩
        simp only [fevalA] at ew ⊢
        rw [feval_andA]
        simp only [bool_of_eval ea, dite_true, ew]
      | false =>
        exact ⟨_, by simp only [fevalA]; rw [feval_andA]; simp [bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | orNil =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA]; rw [feval_orA]⟩
  | orCons ha hr iha ihr =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    rw [feval_orA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      cases b with
      | false =>
        simp at hv'
        obtain ⟨w, ew⟩ := (ihr hu).1 env env' hT hΓ fuel hfn v' (by simp only [fevalA]; exact hv')
        refine ⟨w, ?_⟩
        simp only [fevalA] at ew ⊢
        rw [feval_orA]
        simp [bool_of_eval ea, ew]
      | true =>
        exact ⟨_, by simp only [fevalA]; rw [feval_orA]; simp [bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | implies ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next a ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok ha')
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok ha')
      cases a with
      | true =>
        simp only [dite_true] at hv'
        split at hv'
        · next b hb' =>
          obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb')
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (eval_bool_ok hb')
          exact ⟨_, by simp [fevalA, bool_of_eval ea, bool_of_eval eb]; rfl⟩
        · cases hv'
        · cases hv'
      | false =>
        exact ⟨_, by simp [fevalA, bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | ite hc ha hb ihc iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨vc, ec⟩ := (ihc hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hc')
      cases fwd_rel hB hSo hF hA hle hc hu hT hΓ ec (eval_bool_ok hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (iha hu).1 env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [fevalA, bool_of_eval ec, ew]⟩
      | false =>
        simp at hv'
        obtain ⟨w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [fevalA, bool_of_eval ec, ew]⟩
    · cases hv'
    · cases hv'
  | let_ x ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (iha hu).1 env env' hT hΓ fuel hfn w' hw'
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ ew hw'
      obtain ⟨v, ev⟩ := (ihb hu).1 (env_bind env x w) (env_bind env' x w')
        (by cases env; cases env'; exact hT)
        (fun y k hy => by
          by_cases hyx : y = x
          · subst hyx
            simp only [ite_true, Option.some.injEq] at hy
            subst hy
            cases env; cases env'
            exact ⟨w, w', by simp [env_bind, env_vars, lookup_var],
              by simp [env_bind, env_vars, lookup_var], hR⟩
          · simp only [hyx, ite_false] at hy
            obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k hy
            cases env; cases env'
            exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
              by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩)
        fuel hfn v' hv'
      exact ⟨v, by simp only [fevalA, ew]; exact ev⟩
    · cases hv'
    · cases hv'
  | assume hp hb ihp ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨vc, ec⟩ := (ihp hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hc')
      cases fwd_rel hB hSo hF hA hle hp hu hT hΓ ec (eval_bool_ok hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [fevalA, bool_of_eval ec, ew]⟩
      | false => simp at hv'
    · cases hv'
    · cases hv'
  | empty i hi hbase hA =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA, feval_bag_entriesA]; rfl⟩
  | single i hi hbase hA0 n hn hek he ihe =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    have hk : Dom (R i) ve := ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
    exact ⟨_, by
      simp only [fevalA, feval_bag_entriesA, feval_intA, ee,
        bag_set_nil (E := E i)]
      rfl⟩
  | singleZero i hi hbase hA0 n hn hek he ihe =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    exact ⟨_, by
      simp only [fevalA, feval_bag_entriesA, feval_intA, ee, bag_set, bag_remove,
        dite_eq_right (show ¬ 0 < n by omega)]
      rfl⟩
  | @singleIf cl Γ i T hi e e' m m' m'' k base A0 hbase hA0 hek he hm hm2 ihe ihm ihm2 =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    have hk : Dom (R i) ve :=
      ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
    obtain ⟨_, h3⟩ := adt_arg h2 _ (.tail _ (.head _))
    simp only [fevalA, feval_boolA] at h3
    split at h3
    · next b hb =>
      split at hb
      · next bv hbv =>
        split at hbv
        · next vm' hm' =>
          obtain ⟨vm, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn _ hm'
          cases fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm' with
          | int mv =>
          exact ⟨_, by
            simp only [fevalA, feval_bag_entriesA, feval_intA, ee, em,
              bag_set_nil (E := E i)]
            rfl⟩
        · cases hbv
        · cases hbv
      · cases hb
      · cases hb
    · cases h3
    · cases h3
  | @singleLet cl Γ i T hi e e' m m' m'' k base A0 hbase hA0 hek he x hm hm2 ihe ihm ihm2 =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    rw [fevalA] at hv'
    split at hv'
    · next ve' he' =>
      obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
      have hk : Dom (R i) ve :=
        ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
      -- the multiplicity is evaluated where the element is bound, which it doesn't read
      have hTx : TysAt O N S.quant Te T0 (env_types env) (env_types (env_bind env' x ve')) := by
        cases env'; exact hT
      have hΓx : ∀ y k, (if y = x then none else Γ y) = some k → ∃ v v',
          lookup_var (env_vars env) y = .Ok v ∧
          lookup_var (env_vars (env_bind env' x ve')) y = .Ok v' ∧
            Rel O P N R E T0 S k v v' := fun y k hy => by
        have hyx : y ≠ x := fun h => by subst h; simp at hy
        obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k (by simpa [hyx] using hy)
        cases env'
        exact ⟨u, u', h1, by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩
      obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
      obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
      simp only [fevalA, feval_boolA] at h2
      split at h2
      · next b hb =>
        split at hb
        · next bv hbv =>
          split at hbv
          · next vm' hm' =>
            obtain ⟨vm, em⟩ := (ihm hu).1 env _ hTx hΓx fuel hfn _ hm'
            cases fwd_rel hB hSo hF hA hle hm hu hTx hΓx em hm' with
            | int mv =>
            by_cases hpos : 0 < mv
            · exact ⟨_, by
                simp only [fevalA, feval_bag_entriesA, feval_intA, ee, em,
                  bag_set_nil (E := E i)]
                rfl⟩
            · exact ⟨_, by
                simp only [fevalA, feval_bag_entriesA, feval_intA, ee, em, bag_set, bag_remove,
                  dite_eq_right hpos]
                rfl⟩
          · cases hbv
          · cases hbv
        · cases hb
        · cases hb
      · cases h2
      · cases h2
    · cases hv'
    · cases hv'
  | @snoc cl Γ i T hi ps e e' m m' b' k base A0 hA0 hek b x y hxb hyb hyx hb he hm ihb ihe ihm =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    rw [fevalA] at hv'
    split at hv'
    · next vb' hb' =>
      obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
      have hT1 : TysAt O N S.quant Te T0 (env_types env) (env_types (env_bind env' b vb')) := by
        rw [bind_tys]; exact hT
      rw [fevalA] at hv'
      split at hv'
      · next ve' he' =>
        obtain ⟨ve, ee⟩ := (ihe hu).1 env _ hT1 (bind_none hΓ) fuel hfn _ he'
        have hk : Dom (R i) ve := ⟨_, rel_bagKind hB.toBaseCore hek
          (fwd_rel hB hSo hF hA hle he hu hT1 (bind_none hΓ) ee he')⟩
        have hT2 : TysAt O N S.quant Te T0 (env_types env) (env_types (env_bind (env_bind env' b vb') x ve')) := by
          rw [bind_tys, bind_tys]; exact hT
        rw [fevalA] at hv'
        split at hv'
        · next vm' hm' =>
          obtain ⟨vm, em⟩ := (ihm hu).1 env _ hT2 (bind_none (bind_none hΓ)) fuel hfn _ hm'
          cases fwd_rel hB hSo hF hA hle hm hu hT2 (bind_none (bind_none hΓ)) em hm' with
          | int mv =>
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
          | bag _ t xs c args hxs henc hc =>
          rw [fevalA] at eb
          split at eb
          · next acc hacc =>
            cases eb
            exact ⟨_, by
              simp only [fevalA, bag_entries_append, hacc, feval_bag_entriesA, ee, feval_intA, em,
                bag_set_eq (hB.keyS i hfo) (hB.keyT h0 i hfo) hxs hk]
              rfl⟩
          · cases eb
          · cases eb
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | add i hi hek hb ob he ihb ihe =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, h2⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    have hk : Dom (R i) ve := ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ t xs c args hxs henc hc =>
    exact ⟨_, by
      simp only [fevalA, bag_of_eval eb, ee, bag_entries, bag_get_eq hO (hB.keyS i hfo) (hB.keyT h0 i hfo) hxs hk,
        bag_set_eq (hB.keyS i hfo) (hB.keyT h0 i hfo) hxs hk, bag_with]
      rfl⟩
  | union i hi ha oa hb ob iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, ha'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨va', ha'⟩ := operand_inv hB.wrap oa ha'
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha'
    obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha' with
    | bag _ t xs c args hxs hea hc _ _ hfo =>
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ u ys c2 args2 hys heb hc2 =>
    exact ⟨_, by
      simp only [fevalA, bag_of_eval ea, bag_of_eval eb, bag_entries, bag_add_all_eq hO (hB.keyS i hfo) (hB.keyT h0 i hfo) hxs hys, bag_with]
      rfl⟩
  | difference i hi ha oa hb ob iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, ha'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨va', ha'⟩ := operand_inv hB.wrap oa ha'
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha'
    obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha' with
    | bag _ t xs c args hxs hea hc _ _ hfo =>
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ u ys c2 args2 hys heb hc2 =>
    exact ⟨_, by
      simp only [fevalA, bag_of_eval ea, bag_of_eval eb, bag_entries, bag_merge_eq hO (hB.keyS i hfo) (hB.keyT h0 i hfo) .DifferenceOp hys (acc := []) trivial hxs, bag_with]
      rfl⟩
  | intersection i hi ha oa hb ob iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, ha'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨va', ha'⟩ := operand_inv hB.wrap oa ha'
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha'
    obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha' with
    | bag _ t xs c args hxs hea hc _ _ hfo =>
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ u ys c2 args2 hys heb hc2 =>
    exact ⟨_, by
      simp only [fevalA, bag_of_eval ea, bag_of_eval eb, bag_entries, bag_merge_eq hO (hB.keyS i hfo) (hB.keyT h0 i hfo) .IntersectionOp hys (acc := []) trivial hxs, bag_with]
      rfl⟩
  | mult i hi hek he hb ob ihe ihb =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨ve', he'⟩ := adt_arg.list_arg hvs' _ (.head _)
      obtain ⟨_, hb'⟩ := adt_arg.list_arg hvs' _ (.tail _ (.head _))
      obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
      obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
      obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
      have hk : Dom (R i) ve :=
        ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
      cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
      | bag _ t xs c args hxs henc hc =>
      exact ⟨_, by
        simp only [fevalA, bag_of_eval eb, ee, bag_entries, bag_get_eq hO (hB.keyS i hfo) (hB.keyT h0 i hfo) hxs hk]
        rfl⟩
    · cases hv'
    · cases hv'
  | @callAt cl Γ f tps ks k es es' hf ha hnb hcl iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.2.2.1 _ _ _ _ hf
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨hpos, bs', hbs', hbody'⟩ := call_inv hFP hv'
      obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc
        ⟨.inr (hcl (hu.1.resolve_left (by decide))), fun h => hcl (hu.2 h)⟩).1
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types tparams (encTys N tps) (env_types env')) bs')
        (.ofAnd hO (hTf _) (hT.2.2.1.bind tparams hnb))
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
      refine ⟨v, ?_⟩
      simp only [fevalA, eval_tuple_inv et]
      rw [call_fun hFS hpos _ _ hbs]
      exact ev
    · cases hv'
    · cases hv'
  | @mapMerge cl Γ f g kk kv tps m m' a a' b b' hS hl ht hm ha hb ihm iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨A0, B0, x, y, z, q0, q1, q2, hAB, hxy, hxz, hyz, h01, h02, h12, hFP, hI⟩ :=
      hB.toBaseCore.merge f g hS
    have hI := hI _ (ht O hO T0 _ _ hT.weak)
    have hr : ∀ bs, erase_all (O.resolve_all (env_types (Env.Env (bind_types [A0, B0] tps
        (env_types env')) bs)) [.TypeParameter A0, .TypeParameter B0]) =
        erase_all (O.resolve_all (env_types env') tps) := fun _ => by
      simp only [env_types, resolve_merge_tys hO hAB hl]
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      simp only [feval_listA] at hvs'
      split at hvs'
      · next sv' hm' =>
        split at hvs'
        · next ws' hws' =>
          split at hws'
          · next mv1' ha' =>
            split at hws'
            · next mv2s hmv2s =>
              split at hmv2s
              · next mv2' hb' =>
                cases hmv2s
                cases hws'
                cases hvs'
                obtain ⟨sv, esv⟩ := (ihm hu).1 env env' hT hΓ fuel hfn sv' hm'
                obtain ⟨mv1, ema⟩ := (iha hu).1 env env' hT hΓ fuel hfn mv1' ha'
                obtain ⟨mv2, emb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn mv2' hb'
                obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ :=
                  rel_set_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ esv hm')
                obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ :=
                  rel_map_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ema ha')
                obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ :=
                  rel_map_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ emb hb')
                have hpos := (call_inv hFP hv').1
                rw [call_fun hFP hpos _ _ rfl] at hv'
                have hargs : feval_listA A' noGraph O P (fuel - 1)
                    (Env.Env (bind_types [A0, B0] tps (env_types env'))
                      [.Binding x (.SetV t1' ks'), .Binding y (.MapV kt1' vt1' xs' d1'),
                        .Binding z (.MapV kt' vt' ys' d2')])
                    [.Variable x, .Variable y, .Variable z] =
                    .Ok [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2'] := by
                  simp only [feval_listA, fevalA, env_vars, lookup_var, hxy, hxz, hyz,
                    dite_true, dite_false, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
                obtain ⟨_, _, hpos2, _⟩ := uninterp_inv hI (hr _) hv'
                rw [uninterp_fun hI (hr _) hargs hpos2 rfl] at hv'
                simp only [fevalA, feval_setA, env_vars, lookup_var, h01, h02, h12, dite_true,
                  dite_false, Ne.symm h01, Ne.symm h02, Ne.symm h12, set_elems] at hv'
                split at hv'
                · next rest' hrest' =>
                  split at hv'
                  · next zs' hzs' =>
                    have he := rel_value_eq_back (T0 := T0) (fuel := fuel - 1 - 1) (k := kk) hB.eqs h0
                    obtain ⟨rest, hr, m4, hm4, e4⟩ := map_without_up
                      (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hks.symm
                      (hys.symm.imp fun _ _ h => h.symm) hrest'
                    obtain ⟨zs, _, m5, hm5, e5⟩ := map_take_up
                      (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hd1
                      (hxs.symm.imp fun _ _ h => h.symm) hks.symm hr hzs'
                    have := hm4 trivial
                    have := hm5 trivial
                    exact ⟨_, by
                      simp only [fevalA, feval_setA, esv, ema, emb, set_elems,
                        e4 fuel (by omega), e5 fuel (by omega)]; rfl⟩
                  · cases hv'
                  · cases hv'
                · cases hv'
                · cases hv'
              · cases hmv2s
              · cases hmv2s
            · cases hws'
            · cases hws'
          · cases hws'
          · cases hws'
        · cases hvs'
        · cases hvs'
      · cases hvs'
      · cases hvs'
    · cases hv'
    · cases hv'
  | @mapMergeOp cl Γ kk kv m m' a a' b b' hm ha hb ihm iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next sv0' hsv' =>
      simp only [feval_setA] at hsv'
      split at hsv'
      · next sv' hm' =>
        split at hsv'
        · next t0 ks0 =>
          cases hsv'
          split at hv'
          · next mv1' ha' =>
            split at hv'
            · next mv2' hb' =>
              obtain ⟨sv, esv⟩ := (ihm hu).1 env env' hT hΓ fuel hfn _ hm'
              obtain ⟨mv1, ema⟩ := (iha hu).1 env env' hT hΓ fuel hfn mv1' ha'
              obtain ⟨mv2, emb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn mv2' hb'
              obtain ⟨t1, t1', ks, ks', rfl, hs1, hks, _⟩ :=
                rel_set_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ esv hm')
              cases hs1
              obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ :=
                rel_map_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ema ha')
              obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ :=
                rel_map_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ emb hb')
              simp only [set_elems] at hv'
              split at hv'
              · next rest' hrest' =>
                split at hv'
                · next zs' hzs' =>
                  have he := rel_value_eq_back (T0 := T0) (fuel := fuel) (k := kk) hB.eqs h0
                  obtain ⟨rest, hr, m4, hm4, e4⟩ := map_without_up
                    (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hks.symm
                    (hys.symm.imp fun _ _ h => h.symm) hrest'
                  obtain ⟨zs, _, m5, hm5, e5⟩ := map_take_up
                    (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hd1
                    (hxs.symm.imp fun _ _ h => h.symm) hks.symm hr hzs'
                  have := hm4 trivial
                  have := hm5 trivial
                  exact ⟨_, by
                    simp only [fevalA, feval_setA, esv, ema, emb, set_elems,
                      e4 fuel (by omega), e5 fuel (by omega)]; rfl⟩
                · cases hv'
                · cases hv'
              · cases hv'
              · cases hv'
            · cases hv'
            · cases hv'
          · cases hv'
          · cases hv'
        · cases hsv'
      · cases hsv'
      · cases hsv'
    · cases hv'
    · cases hv'
  | @drop cl Γ d i T e e' hS _ ht hpf _ ih =>
    intro hu
    refine ⟨?_, fun _ hp => by rw [hpf] at hp; cases hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    cases h1 : fevalA A' noGraph O P fuel env' e' with
    | Ok w' => exact (ih hu).1 env env' hT hΓ fuel hfn w' h1
    | _ => simp [fevalA, feval_listA, h1] at hv'
  | @rebuild cl Γ d ks Ts e e' es' hS _ hne hpf _ _ hes ih =>
    intro hu
    have hes' : rebuildComps d e' 1 Ts = es' := Expr.Tuple.inj hes
    subst hes'
    refine ⟨?_, fun _ hp => by rw [hpf] at hp; cases hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨T, Ts', rfl⟩ := List.exists_cons_of_ne_nil hne
    cases h1 : fevalA A' noGraph O P fuel env' e' with
    | Ok w' => exact (ih hu).1 env env' hT hΓ fuel hfn w' h1
    | _ => cases T <;> simp [rebuildComps, fevalA, feval_listA, h1] at hv'
  | tupleNil =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA, feval_listA]; rfl⟩
  | tupleCons he hr ihe ihr =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨vs', hvs', rfl⟩ := list_of_tuple hv'
    rw [feval_listA] at hvs'
    split at hvs'
    · next w' hw' =>
      split at hvs'
      · next ws' hws' =>
        cases hvs'
        obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
        obtain ⟨t, et⟩ := (ihr hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hws')
        obtain ⟨ts, hts, rfl⟩ := list_of_tuple et
        exact ⟨.TupleV (w :: ts), by simp only [fevalA]; rw [feval_listA]; simp only [ew, hts]⟩
      · cases hvs'
      · cases hvs'
    · cases hvs'
    · cases hvs'
  | tupleSelect i ht hk iht =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next tv' htv' =>
      obtain ⟨tv, etv⟩ := (iht hu).1 env env' hT hΓ fuel hfn tv' htv'
      have hR := fwd_rel hB hSo hF hA hle ht hu hT hΓ etv htv'
      obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
      obtain ⟨v, hv⟩ := nth_back (rel_tuple_len hR) hv'
      exact ⟨v, by simp only [fevalA, etv]; exact hv⟩
    · cases hv'
    · cases hv'
  | eq hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        have hRa := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        have hRb := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        split at hv'
        · next same hsame =>
          have e := (rel_value_eq_back hB.eqs h0 _ _ _ _ _ hRa hRb hsame).at
          exact ⟨_, by simp only [fevalA, ea, eb, e]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | adt tps tps' hc htps hnb hi ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      obtain ⟨ts, hts, rfl⟩ := list_of_tuple et
      subst htps
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨v, ev⟩ := construct_back hB hSo hF hA hle (fun m hm _ _ _ _ _ _ _ h hu => (ihn m hm h hu).1) hu
        (hB.ctorS _ _ _ hc) (hB.ctor _ _ _ hc) hi hnb hT (Rel.adt hc hR (.inr (tps_enc hB.sound N hT.2.2.1 hnb))) hfn hv'
      exact ⟨v, by simp only [fevalA, hts]; exact ev⟩
    · cases hv'
    · cases hv'
  | adtApp tps tps' hc ha htps hnb hi iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      obtain ⟨ts, hts, rfl⟩ := list_of_tuple et
      subst htps
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨v, ev⟩ := construct_back hB hSo hF hA hle (fun m hm _ _ _ _ _ _ _ h hu => (ihn m hm h hu).1) hu
        (hB.pctorS _ _ _ hc) (hB.pctor _ _ _ hc) hi hnb hT (Rel.app hc hR (tps_enc hB.sound N hT.2.2.1 hnb).1 (tps_enc hB.sound N hT.2.2.1 hnb).2) hfn hv'
      exact ⟨v, by simp only [fevalA, hts]; exact ev⟩
    · cases hv'
    · cases hv'
  | sel sel he hk ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_inv hv'
    obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
    cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
    | @adt c _ fs tps _ vs vs' hc hr _ =>
    obtain ⟨hps', hsel'⟩ := sel_eval (hB.ctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_eval (hB.ctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨v, by rw [hsel]; exact hv⟩
  | selApp sel he hk ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_inv hv'
    obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
    cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
    | @app c _ fs _ tps tps' vs vs' hc hr =>
    obtain ⟨hps', hsel'⟩ := sel_eval (hB.pctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_eval (hB.pctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨v, by rw [hsel]; exact hv⟩
  | isCtor c he ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
      cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
      | adt hc hr => exact ⟨_, by simp only [fevalA, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | isCtorApp c he ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
      cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
      | app hc hr => exact ⟨_, by simp only [fevalA, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | @callPoly cl Γ u f is tps ks k es es' hf hts hnb hu0 hcl ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ hf
    have key : ∀ tps : List Ty, ElemTys Te is tps → noBags N tps = true →
        ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v' : Value),
          fevalA A' noGraph O P fuel env' (.FunctionInvocation f (encTys N tps) es') = .Ok v' →
          ∃ v, fevalA A noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok v := by
      intro tps hts hnb env env' hT hΓ fuel hfn v' hv'
      have hr1 := (poly_tys hB.toBaseCore hT hts).1
      simp only [fevalA] at hv'
      split at hv'
      · next vs' hvs' =>
        obtain ⟨hpos, bs', hbs', hbody'⟩ := call_inv hFP hv'
        obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
        have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
        obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
        cases h1
        obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
        cases n with
        | zero => omega
        | succ m =>
        obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc ⟨hu.1.imp hu0 hcl, fun h => hcl (hu.2 h)⟩).1
          (Env.Env (bind_types tparams tps (env_types env)) bs)
          (Env.Env (bind_types tparams (encTys N tps) (env_types env'))
            bs')
          (.ofAnd hO (hTf _ _ hr1) (hT.2.2.1.bind tparams hnb))
          (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
        refine ⟨v, ?_⟩
        simp only [fevalA, eval_tuple_inv et]
        rw [call_fun hFS hpos _ _ hbs]
        exact ev
      · cases hv'
      · cases hv'
    rcases hts with hts | ⟨he, hts, -⟩
    · exact key tps hts hnb
    -- At type arguments whose erasures are of elements, the calls give equivalent values.
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨-, -, -, hC⟩ := hB.erasedFns f he
    obtain ⟨w', hw', -⟩ := ((hC A').2.eval fuel env' (encTys N tps) es').1.ok hv'
    rw [erase_all_enc] at hw'
    obtain ⟨v, hv⟩ := key (erase_all tps) hts (noBags_erase N tps hnb) env env' hT hΓ fuel hfn w' hw'
    obtain ⟨v1, hv1, -⟩ := ((hC A).1.eval fuel env tps es).2.ok hv
    exact ⟨v1, hv1⟩
  | lambda =>
    intro _
    exact ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩,
      fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
  | app hff hcl hf ha ihf iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next fv' hfv' =>
      split at hv'
      · next vs' hvs' =>
        obtain ⟨fv, efv⟩ := (ihf hu).1 env env' hT hΓ fuel hfn fv' hfv'
        obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
        have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
        obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
        cases h1
        cases fwd_rel hB hSo hF hA hle hf hu hT hΓ efv hfv' with
        | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
            hv1 hv2 =>
          rw [fapplyA_closure] at hv'
          by_cases hf0 : fuel ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv'
            cases hv'
          · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv'
            split at hv'
            · next bs' hbs' =>
              obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids ps) (vs := vs)
                (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
              obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hR hbs
              rw [hp, hbs'] at hbs''
              cases hbs''
              cases n with
              | zero => omega
              | succ m =>
              obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hb ⟨hu.1.imp (fun h => hub (hff h)) (fun h => hcb (hcl h)), fun h => hcb (hcl (hu.2 h))⟩).1
                (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
                (by simpa [env_types] using hTc)
                (fun x kx hx => by
                  simp only [List.lookup_append] at hx
                  simp only [env_vars]
                  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
                  · exact hl x _ hz
                  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
                    obtain ⟨g1, g2⟩ := hn x hz
                    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩)
                (fuel - 1) (by omega) v' hv'
              refine ⟨v, ?_⟩
              simp only [fevalA, efv, eval_tuple_inv et]
              rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false hf0)]
              simp only [hbs]
              exact ev
            · cases hv'
            · cases hv'
        | const hb _ hp _ _ =>
          obtain ⟨hf0, bs', hbs', hw⟩ := const_apply hb hv'
          obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids _) (vs := vs)
            (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
          refine ⟨v', ?_⟩
          simp only [fevalA, efv, eval_tuple_inv et]
          exact hw ▸ const_eval hb hf0 hbs
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | @uninterp cl Γ u is f tps ks k es es' hf hts _ hu0 hcl ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, hrS, hrP⟩ := poly_tys hB.toBaseCore hT hts
    rw [erase_resolve_erase_all hB.sound] at hrS
    rw [← erase_all_enc, erase_resolve_erase_all hB.sound] at hrP
    obtain ⟨Tu, params, body, body', hIS, hIP, hEnc, hTu⟩ | ⟨-, hNP⟩ := hF.2.1 _ _ _ _ hf
    case inr => exact (uninterp_none_ok hNP hrP hv').elim
    obtain ⟨vs', hvs', hpos, bs', hbs', hbody'⟩ := uninterp_inv hIP hrP hv'
    obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
    have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
    obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
    cases n with
    | zero => omega
    | succ m =>
    obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc ⟨hu.1.imp hu0 hcl, fun h => hcl (hu.2 h)⟩).1
      (Env.Env [] bs) (Env.Env [] bs') (.of hO hTu.1 hTu.2 (TysRel.nil N))
      (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
    refine ⟨v, ?_⟩
    rw [uninterp_fun hIS hrS (eval_tuple_inv et) hpos hbs]
    exact ev
  | error k =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    cases hv'
  | frac n d =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨v', by simp only [fevalA] at hv' ⊢; exact hv'⟩
  | bvLit sg w x =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.BVV sg w x, by simp only [fevalA]⟩
  | strLit cs =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.StringV cs, by simp only [fevalA]⟩
  | div ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | toSigned ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | toUnsigned ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | strConcat ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next y hy =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (estr_of hy)
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (estr_of hy)
        exact ⟨v', by simp only [fevalA, str_of_eval ea, str_of_eval eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | strLen ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
      exact ⟨v', by simp only [fevalA, str_of_eval ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | substr ha hb hc iha ihb ihc =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next i hi =>
        split at hv'
        · next j hj =>
          obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
          obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (eint_of hi)
          obtain ⟨vc, ec⟩ := (ihc hu).1 env env' hT hΓ fuel hfn _ (eint_of hj)
          cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (eint_of hi)
          cases fwd_rel hB hSo hF hA hle hc hu hT hΓ ec (eint_of hj)
          exact ⟨v', by
            simp only [fevalA, str_of_eval ea, int_of_eval eb, int_of_eval ec]; exact hv'⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | primOp hp ha hk iha =>
    intro hu
    subst hk
    refine ⟨?_, fun _ h => by simp [primOp_propForm hp] at h⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨ws', hws'⟩ := Inox.Prim.primOp_args (primOp_symm hp) hv'
    obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hws')
    have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hws')
    obtain ⟨ws, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    cases (rel_primKinds hR).1
    exact ⟨v', Inox.Prim.primOp_cong (primOp_symm hp) hws' (eval_tuple_inv et) hv'⟩
  | mapEmpty hkt hvt hd _ ihd =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA, feval_map_entriesA] at hv'
    split at hv'
    · next dv' hd' =>
      obtain ⟨dv, ed⟩ := (ihd hu).1 env env' hT hΓ fuel hfn dv' hd'
      exact ⟨_, by simp only [fevalA, feval_map_entriesA, ed]; rfl⟩
    · cases hv'
    · cases hv'
  | @mapLit cl Γ u kk kv ks ks' vs vs' d d' kt vt hn hkt hvt hks hvs hd _ ihks ihvs ihd =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next xs' hxs' =>
      split at hv'
      · next dv' hd' =>
        have hl : ks'.length = vs'.length := by
          rw [(tuple_len hks).2, (tuple_len hvs).2]; simp
        obtain ⟨kvs', ws', h1, h2, h3⟩ := map_entries_split hl hxs'
        obtain ⟨tk, ek⟩ := (ihks hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list h1)
        obtain ⟨kvs, hk1, rfl⟩ := list_of_tuple ek
        have hR1 := fwd_rel hB hSo hF hA hle hks hu hT hΓ ek (tuple_of_list h1)
        obtain ⟨tw, ew⟩ := (ihvs hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list h2)
        obtain ⟨ws, hw1, rfl⟩ := list_of_tuple ew
        have hR2 := fwd_rel hB hSo hF hA hle hvs hu hT hΓ ew (tuple_of_list h2)
        obtain ⟨dv, ed⟩ := (ihd hu).1 env env' hT hΓ fuel hfn _ hd'
        obtain ⟨ys, hy, e4⟩ := Inox.SetOps.putAll_up (rel_value_eq_back (fuel := fuel) hB.eqs h0)
          (R' := fun v' v => Rel O P N R E T0 S _ v v') (rel_rep hR1).symm (rel_rep hR2).symm
          .nil h3
        exact ⟨_, by simp only [fevalA, map_entries_join hk1 hw1 (Up.at e4), ed]; rfl⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | mapApply hn hm hk ihm ihk =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        obtain ⟨mv, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn mv' hm'
        obtain ⟨kv, ek⟩ := (ihk hu).1 env env' hT hΓ fuel hfn kv' hk'
        have hR2 := fwd_rel hB hSo hF hA hle hk hu hT hΓ ek hk'
        obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, hs1, hxs, hd, hkt, hvt⟩ := rel_map_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm')
        cases hs1
        simp only [] at hv'
        obtain ⟨w, hw, e3⟩ := map_get_up hO (rel_value_eq_back hB.eqs h0)
          (R' := fun v' v => Rel O P N R E T0 S _ v v') hR2 hd
          (hxs.symm.imp fun _ _ h => h.symm) hv'
        exact ⟨w, by simp only [fevalA, em, ek]; exact e3.at⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | mapUpdated hn hm hk hw ihm ihk ihw =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        split at hv'
        · next wv' hw' =>
          obtain ⟨mv, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn mv' hm'
          obtain ⟨kv, ek⟩ := (ihk hu).1 env env' hT hΓ fuel hfn kv' hk'
          obtain ⟨wv, ew⟩ := (ihw hu).1 env env' hT hΓ fuel hfn wv' hw'
          have hR2 := fwd_rel hB hSo hF hA hle hk hu hT hΓ ek hk'
          have hR3 := fwd_rel hB hSo hF hA hle hw hu hT hΓ ew hw'
          obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, hs1, hxs, hd, hkt, hvt⟩ := rel_map_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm')
          cases hs1
          simp only [fevalA, em, ek, ew]
          simp only [] at hv' ⊢
          split at hv'
          · next ys hys =>
            obtain ⟨ys', hy, e4⟩ := map_put_up (rel_value_eq_back (fuel := fuel) hB.eqs h0)
              (R' := fun v' v => Rel O P N R E T0 S _ v v') hR2 hR3
              (hxs.symm.imp fun _ _ h => h.symm) hys
            exact ⟨_, by simp only [Up.at e4]; rfl⟩
          · cases hv'
          · cases hv'
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setEmpty ht =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA, feval_listA, set_insert_all]; rfl⟩
  | @setLit cl Γ u k es es' t hn ht ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      split at hv'
      · next xs' hxs' =>
        obtain ⟨tv, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
        obtain ⟨vs, hvs, rfl⟩ := list_of_tuple et
        have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
        obtain ⟨zs, hz, e3⟩ := insert_all_up hO (rel_value_eq_back hB.eqs h0) (rel_closure_back hB _)
          (rel_rep hR).symm .nil hxs'
        exact ⟨_, by simp only [fevalA, hvs, Up.at e3]; rfl⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setAdd hn ha he iha ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next sa' ha' =>
      split at hv'
      · next ve' he' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_rel hB hSo hF hA hle he hu hT hΓ ee he'
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        simp only [fevalA, set_of_eval ex, ee]
        simp only [set_elems, set_with] at hv' ⊢
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', hz, e3⟩ := insert_up hO (rel_value_eq_back hB.eqs h0) (rel_closure_back hB _) hR2 hxs.symm hzs
          exact ⟨_, by simp only [Up.at e3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | member hn he ha ihe iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next ve' he' =>
      split at hv'
      · next sa' ha' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_rel hB hSo hF hA hle he hu hT hΓ ee he'
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        simp only [fevalA, set_of_eval ex, ee]
        simp only [set_elems] at hv' ⊢
        split at hv'
        · next zs hzs =>
          have e3 := contains_up hO (rel_value_eq_back hB.eqs h0) hR2 hxs.symm hzs
          exact ⟨_, by simp only [Up.at e3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | subset hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems] at hv' ⊢
        split at hv'
        · next zs hzs =>
          have e3 := subset_up hO (rel_value_eq_back hB.eqs h0) hys.symm hxs.symm hzs
          exact ⟨_, by simp only [Up.at e3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setUnion hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems, set_with] at hv' ⊢
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', hz, e3⟩ := insert_all_up hO (rel_value_eq_back hB.eqs h0) (rel_closure_back hB _) hys.symm hxs.symm hzs
          exact ⟨_, by simp only [Up.at e3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setInter hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems, set_with] at hv' ⊢
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', hz, e3⟩ := filter_up hO (rel_value_eq_back hB.eqs h0) hys.symm true hxs.symm hzs
          exact ⟨_, by simp only [Up.at e3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setDiff hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems, set_with] at hv' ⊢
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', hz, e3⟩ := filter_up hO (rel_value_eq_back hB.eqs h0) hys.symm false hxs.symm hzs
          exact ⟨_, by simp only [Up.at e3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | forall_ hub hcb h2 hk hkb hb ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    cases hq : A' env' _ _ with
    | none => rw [hq] at hr; cases hr
    | some c =>
      obtain ⟨r', hr'⟩ := hA'.1 (.forall_ (u := true) (fun _ => hub hut.2) hcb (fun _ => h2 (.inl hut.2)) hk hkb hb) rfl env env' hT hΓ c hq
      exact ⟨r', by rw [ftruthA, hr']⟩
  | forallUnused hub hcb hps hkb hb ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    cases hq : A' env' _ _ with
    | none => rw [hq] at hr; cases hr
    | some c =>
      obtain ⟨r', hr'⟩ := hA'.1 (.forallUnused (u := true) (fun _ => hub hut.2) hcb hps hkb hb) rfl env env' hT hΓ c hq
      exact ⟨r', by rw [ftruthA, hr']⟩
  | propNot hka ha iha =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      exact ⟨_, by rw [ftruthA, ea]⟩
    · cases hr
    · cases hr
  | propImplies hka ha hkb hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      split at hr
      · next hct =>
        subst hct
        have eb := operand_back hB hSo hF hA hle hb hut.1 hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hut hp env env' hT hΓ fuel hfn) hr
        exact ⟨r, by rw [ftruthA, ea]; exact eb⟩
      · next hct =>
        exact ⟨true, by rw [ftruthA, ea]; simp [hct]⟩
    · cases hr
    · cases hr
  | propEquals hka ha hkb hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      split at hr
      · next d hd =>
        have ea := operand_back hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
        have eb := operand_back hB hSo hF hA hle hb hut.1 hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hut hp env env' hT hΓ fuel hfn) hd
        exact ⟨_, by rw [ftruthA, ea, eb]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | propIf hkc hc hka ha hkb hb ihc iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next t ht =>
      have ec := operand_back hB hSo hF hA hle hc hut.1 hu hkc hT hΓ ((ihc hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihc hu).2 hut hp env env' hT hΓ fuel hfn) ht
      split at hr
      · next htt =>
        subst htt
        have ea := operand_back hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hr
        exact ⟨r, by rw [ftruthA, ec]; exact ea⟩
      · next htt =>
        have eb := operand_back hB hSo hF hA hle hb hut.1 hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hut hp env env' hT hΓ fuel hfn) hr
        exact ⟨r, by rw [ftruthA, ec]; simp only [htt]; exact eb⟩
    · cases hr
    · cases hr
  | propAndNil =>
    intro _
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    exact ⟨true, by rw [ftruthA, ftruth_allA]⟩
  | propAndCons hka ha hr iha ihr =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr'
    rw [ftruthA, ftruth_allA] at hr'
    split at hr'
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      split at hr'
      · next hct =>
        subst hct
        obtain ⟨r2, er⟩ := (ihr hu).2 hut rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr')
        rw [ftruthA] at er
        exact ⟨r2, by rw [ftruthA, ftruth_allA, ea]; exact er⟩
      · next hct =>
        exact ⟨false, by rw [ftruthA, ftruth_allA, ea]; simp [hct]⟩
    · cases hr'
    · cases hr'
  | propOrNil =>
    intro _
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    exact ⟨false, by rw [ftruthA, ftruth_anyA]⟩
  | propOrCons hka ha hr iha ihr =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr'
    rw [ftruthA, ftruth_anyA] at hr'
    split at hr'
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      split at hr'
      · next hct =>
        exact ⟨true, by rw [ftruthA, ftruth_anyA, ea]; simp [hct]⟩
      · next hct =>
        obtain ⟨r2, er⟩ := (ihr hu).2 hut rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr')
        rw [ftruthA] at er
        exact ⟨r2, by rw [ftruthA, ftruth_anyA, ea]; simp only [hct]; exact er⟩
    · cases hr'
    · cases hr'
  | extEquals hc ha hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    have hX : ExtAlike O Ps P N R E T0 S := hA.2.2.1 hut.1
    rw [ftruthA] at hr
    split at hr
    · next va' hva =>
      split at hr
      · next vb' hvb =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ hva
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hvb
        have hR1 := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea hva
        have hR2 := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hvb
        exact ⟨_, by
          rw [ftruthA, ea, eb]
          simp only []
          rw [dite_eq_left_of_eq_true (eq_true (.inl (hO.det_answer (hX hc hR1 hR2).wfS)))]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | extMember hc ha hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    have hX : ExtAlike O Ps P N R E T0 S := hA.2.2.1 hut.1
    rw [ftruthA] at hr
    split at hr
    · next va' hva =>
      split at hr
      · next t2 ys' hvb =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ hva
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hvb
        have hR1 := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea hva
        have hR2 := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hvb
        obtain ⟨_, _, xs, _, rfl, hs, hE, _⟩ := rel_set_inv hR2
        cases hs
        have h := SameExt.member hO (SameExt.each_symm hE) fun x x' hx => (hX hc hR1 hx).symm
        exact ⟨_, by
          rw [ftruthA, ea, eb]
          simp only []
          rw [dite_eq_left_of_eq_true (eq_true h.1)]⟩
      · cases hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | extSubset hc ha hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    have hX : ExtAlike O Ps P N R E T0 S := hA.2.2.1 hut.1
    rw [ftruthA] at hr
    split at hr
    · next t1 xs' hva =>
      split at hr
      · next t2 ys' hvb =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ hva
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hvb
        have hR1 := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea hva
        have hR2 := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hvb
        obtain ⟨_, _, xs, _, rfl, hs, hE1, _⟩ := rel_set_inv hR1
        cases hs
        obtain ⟨_, _, ys, _, rfl, hs, hE2, _⟩ := rel_set_inv hR2
        cases hs
        have h := SameExt.subset hO (SameExt.each_symm hE2)
          (fun x x' y y' hx hy => (hX hc hx hy).symm) (SameExt.each_symm hE1)
        exact ⟨_, by
          rw [ftruthA, ea, eb]
          simp only []
          rw [dite_eq_left_of_eq_true (eq_true h.1)]⟩
      · cases hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr
    · cases hr
  | propAssume hcl hkp hp hb _ ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next hc =>
      have hw : w = false ∨ S.asms = true := by
        cases w
        · exact .inl rfl
        · exact .inr (hcl (hu.2 (.inl rfl)))
      have hut := hu.1.imp_right hcl
      obtain ⟨r', hr'⟩ := hA'.2 hw hp hut (fun h => hu.2 (.inr h)) hkp env env' hT hΓ true hc
      have h1 := hA.2.1 hw hp (fun h => hu.2 (.inr h)) hkp env env' hT hΓ r' hr'
      have h2 := hle.2 env' _ true hc
      rw [h2] at h1; cases h1
      obtain ⟨w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
      exact ⟨w, by simp only [fevalA, hr', ew]⟩
    · cases hv'
    · cases hv'

end Back

end Inox.Encoded
