/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosedTyping
public import Inox.EncodedBack
public import Inox.WithAsm
public import Inox.MonoWith
public import Inox.EncodedBackEv
public import Inox.ValueEq
public import Inox.Quotient.ValueEq
import all Inox.Semantics

@[expose] public section


/-!
# Extensional equality of values and of what the encoder makes of them

Values that relate (`Rel`), of the kinds that the input may compare extensionally (`CmpExt`), are
equal in the input where their encodings are equal in the encoded program, and both questions are
determined (`ext_alike`): this is the hypothesis `ExtAlike` of the theorem of the encoding. Two
functions are equal where they have equal values at the arguments of the erased types of their
parameters. These arguments relate in both programs (`arg_alike`), and the values of the functions at
related arguments relate (`apply_fwd`, `apply_back`), whatever the answers `qa` that the evaluation
reads: the bodies of these functions have values in the input where their encodings do.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-! ## The types of arguments -/

/-- The types of the elements of bags in environments without type bindings. -/
theorem tysAt_nil (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) :
    TysAt O N S.quant (fun i T => T = T0 i) T0 [] [] :=
  .exact hB.sound hB.erased (fun i _ h => h ▸ hB.closed i) (.nil N)

/-- The values that a comparison of functions ranges over relate: those of the erased type of an
argument, in environments without bindings. -/
theorem arg_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    TypedAlike O Ps P N R E T0 S [] [] (erase (O.resolve tys t))
      (erase (O.resolve tys' (encTy N t))) k := by
  have hO := hB.sound
  have enc0 : ∀ i, O.resolve [] (encTy N (T0 i)) = encTy N (T0 i) := fun i => by
    have h := resolve_enc hO N [] (T0 i)
    rwa [hB.closed] at h
  -- the types of the elements of sets and of the entries of maps
  have enc : ∀ {t : Ty}, noBag N t = true →
      erase (O.resolve [] (erase (O.resolve tys' (encTy N t)))) =
        encTy N (erase (O.resolve [] (erase (O.resolve tys t)))) ∧
      noBag N (erase (O.resolve [] (erase (O.resolve tys t)))) = true := fun hn => by
    rw [hT.2.2.1.1, resolve_enc hO, erase_enc]
    exact refines_enc hO (TysRel.nil N) .refl .refl
      (noBag_erase N _ (noBag_resolve hO N tys _ (hT.2.2.1.2 _ hO) hn))
  induction h with
  | @elem i t k h hq hk =>
    have e := hB.erased i
    exact elem_alike hB hq hk (by rw [hT.1 i _ h, hB.closed])
      (by rw [hT.2.1 i _ h, enc0])
  | refine _ ih =>
    rw [hO.resolve, encTy, hO.resolve tys']
    simpa only [erase] using ih
  | pure h hc he =>
    rw [he, resolve_closed hO _ _ hc, resolve_closed hO _ _ hc]
    exact pure_alike hB hSo hC h
  | inst h hc he hPc hw =>
    rw [he, resolve_closed hO _ _ hc, resolve_closed hO _ _ hc]
    exact inst_alike hB hSo hPc hw hC h
  | @bag i t k _ hk hi ih =>
    have e := hB.erased i
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [erase, hO.resolve_all, erase_all]
    refine bag_alike hB.toBaseCore ih hk ?_ ?_
    · rw [hT.1 i _ hi, hB.closed, e]
    · rw [hT.2.1 i _ hi]
      simp only [hO.resolve_all, erase_all, enc0, erase_enc, e]
  | set _ hk hn ih =>
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [erase]
    exact set_alike hB.toBaseCore ih hk (enc hn)
  | map _ _ hk hn hm hkk ihk ihv =>
    rw [hO.resolve, encTy, hO.resolve tys']
    simp only [erase]
    exact map_alike hB.toBaseCore ihk ihv hk (enc hn) (enc hm)
      (by rw [Inox.Bridge.resolve_empty hO, erase_erase]; exact hB.keyAt _ _ _ _ hkk _ _ hT)
  | tupleNil =>
    rw [encTy, encTys, hO.resolve, hO.resolve tys']
    simp only [hO.resolve_all, erase, erase_all]
    exact nil_alike hO
  | tupleCons _ _ iht ihr =>
    rw [encTy, encTys, hO.resolve, hO.resolve tys']
    simp only []
    rw [hO.resolve_all tys (_ :: _), hO.resolve_all tys' (_ :: _)]
    simp only [erase, erase_all]
    rw [encTy, hO.resolve, hO.resolve tys'] at ihr
    simp only [erase] at ihr
    exact cons_alike hO iht ihr

/-! ## The values of functions at related arguments -/

/-- A kind without functions, whose elements are first-order (`Fo`, at the sorts `A`). -/
def FK (S : Sig) (A : Id → Bool) (k : Kind) : Prop := foKind A k = true ∧ elemsFo S.foElem k = true

theorem FK.set {S : Sig} {A : Id → Bool} {k : Kind} (h : FK S A (.set k)) : FK S A k := by
  simpa only [FK, foKind, elemsFo] using h

theorem FK.map {S : Sig} {A : Id → Bool} {k v : Kind} (h : FK S A (.map k v)) : FK S A k ∧ FK S A v := by
  simp only [FK, foKind, elemsFo, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

theorem FK.cons {S : Sig} {A : Id → Bool} {k : Kind} {ks : List Kind} (h : FK S A (.tuple (k :: ks))) :
    FK S A k ∧ FK S A (.tuple ks) := by
  simp only [FK, foKind, elemsFo, foKinds, elemsFos, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

theorem FK.mem {S : Sig} {A : Id → Bool} : ∀ {ks : List Kind}, FK S A (.tuple ks) → ∀ k ∈ ks, FK S A k
  | [], _, _, h => by cases h
  | _ :: _, h, k, hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.cons.1
    · exact FK.mem h.cons.2 k hk

theorem FK.adt {S : Sig} {A : Id → Bool} (hA : S.fo A) {c s : Id} {fs : List (Id × Kind)}
    (hc : S.ctors c = some (s, fs)) (h : FK S A (.adt s)) : FK S A (.tuple (fs.map Prod.snd)) := by
  have := hA.1 _ _ _ hc (by simpa only [FK, foKind] using h.1)
  exact ⟨by simpa only [foKind] using this.1, by simpa only [elemsFo] using this.2⟩

theorem FK.app {S : Sig} {A : Id → Bool} (hA : S.fo A) {c s : Id} {fs : List (Id × Kind)} {ks : List Kind}
    (hc : S.pctors c = some (s, fs)) (h : FK S A (.app s ks)) :
    FK S A (.tuple ((substFields ks fs).map Prod.snd)) := by
  simp only [FK, foKind, elemsFo, Bool.and_eq_true] at h
  have := hA.2 _ _ _ hc h.1.1
  refine ⟨?_, ?_⟩
  · simp only [foKind, substFields_snd]; exact foKinds_subst h.1.2 _ this.1
  · simp only [elemsFo, substFields_snd]; exact elemsFos_subst h.2 _ this.2

theorem FK.elem {S : Sig} {A : Id → Bool} {i : Nat} (h : FK S A (.elem i)) : S.foElem i = true := by
  simpa only [FK, elemsFo] using h.2

theorem FK.bag {S : Sig} {A : Id → Bool} {i : Nat} (h : FK S A (.bag i)) : S.foElem i = true := by
  simpa only [FK, elemsFo] using h.2

theorem Fo.fk {S : Sig} {k : Kind} (h : Fo S k) : ∃ A, S.fo A ∧ FK S A k :=
  let ⟨A, hA, h1, h2⟩ := h; ⟨A, hA, h1, h2⟩

section
variable {A A' A2 : Asm}

/-- The values that the variables of a closure and its parameters have relate. -/
theorem rel_body_vars {Γ0 : List (Id × Kind)} {ids : List Id} {ks : List Kind}
    {vars vars' bs bs' : List Binding} {cvs cvs' : List Value}
    (hr : Rel O P N R E T0 S (.tuple (Γ0.map Prod.snd)) (.TupleV cvs) (.TupleV cvs'))
    (hv : (Γ0.map Prod.fst).map (lookup_var vars) = cvs.map Result.Ok)
    (hv' : (Γ0.map Prod.fst).map (lookup_var vars') = cvs'.map Result.Ok)
    (hl : ∀ x k, (ids.zip ks).lookup x = some k → ∃ u u',
      lookup_var (append_env bs vars) x = .Ok u ∧ lookup_var (append_env bs' vars') x = .Ok u' ∧
        Rel O P N R E T0 S k u u')
    (hn : ∀ x, (ids.zip ks).lookup x = none →
      lookup_var (append_env bs vars) x = lookup_var vars x ∧
        lookup_var (append_env bs' vars') x = lookup_var vars' x) :
    ∀ x k, (ids.zip ks ++ Γ0).lookup x = some k → ∃ u u',
      lookup_var (append_env bs vars) x = .Ok u ∧ lookup_var (append_env bs' vars') x = .Ok u' ∧
        Rel O P N R E T0 S k u u' := by
  intro x kx hx
  simp only [List.lookup_append] at hx
  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
  · exact hl x _ hz
  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv hv' x kx hx
    obtain ⟨g1, g2⟩ := hn x hz
    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩

theorem param_types_enc (N : Names) : ∀ ps : List Param,
    param_types (encParams N ps) = encTys N (param_types ps)
  | [] => rfl
  | .Param _ t :: ps => by simp only [encParams, param_types, encTys, param_types_enc N ps]

/-- Functions that relate are closures with parameters of types that relate. -/
theorem rel_fn_inv (hO : O.Sound) {ks : List Kind} {k : Kind} {f f' : Value}
    (h : Rel O P N R E T0 S (.fn ks k) f f') : ∃ ps b tys vars ps' b' tys' vars',
      f = .ClosureV ps b (.Env tys vars) ∧ f' = .ClosureV ps' b' (.Env tys' vars') ∧
        erase_all (O.resolve_all tys' (param_types ps')) =
          encTys N (erase_all (O.resolve_all tys (param_types ps))) ∧
        (S.cmpArgs ks = true → ArgTy S N (fun i T => T = T0 i)
          (erase (O.resolve tys (.TupleType (param_types ps)))) (.tuple ks)) := by
  cases h with
  | closure hub hcb Γ0 hids hT hb hr hv hv' hps hnb hty =>
    refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, ?_, hty⟩
    subst hps
    rw [param_types_enc, hT.2.2.1.1, resolve_all_enc hO, erase_all_enc]
  | const hb _ hp ht hty => exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, ht, hty⟩

/-- A function has a value where one that it relates to has, and both values relate. -/
theorem rel_apply (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd true A A2 O Ps P N R E T0 S)
    (ht : S.totalFns = true) {ks : List Kind} {k : Kind} {f f' : Value} {vs vs' : List Value}
    (hf : Rel O P N R E T0 S (.fn ks k) f f')
    (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {n : Int} {v : Value}
    (hv : fapplyA A noGraph O Ps n f vs = .Ok v) :
    ∃ (v' : Value) (m : Int), Rel O P N R E T0 S k v v' ∧
      ∀ m' : Int, m ≤ m' → fapplyA A2 noGraph O P m' f' vs' = .Ok v' := by
  cases hf with
  | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
      hv1 hv2 =>
  rw [fapplyA_closure] at hv
  by_cases hf0 : n ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv
    cases hv
  · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv
    split at hv
    · next bs hbs =>
      obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hR hbs
      obtain ⟨v', m, -, hRv, e⟩ :=
        (encodes_both hB hSo hF hA.1 hA.2.2.2 hA.2.2.1 hA.2.1 (n - 1).toNat hb fun _ => hcb ht).1
          (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
          (by simpa [env_types] using hTc) (rel_body_vars hr hv1 hv2 hl hn) (n - 1)
          (Int.self_le_toNat _) v hv
      refine ⟨v', max (m + 1) 1, hRv, fun m' hm => ?_⟩
      rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [← hp, hbs']
      exact e (m' - 1) (by omega)
    · cases hv
    · cases hv
  | const hb hw hp _ _ =>
    obtain ⟨hf0, bs, hbs, rfl⟩ := const_apply hb hv
    obtain ⟨bs', hbs', -⟩ := rel_bind hR hbs
    exact ⟨_, 1, hw, fun m' hm => const_eval hb (by omega) (hp ▸ hbs')⟩

/-- A function has a value, at some fuel, where one that relates to it has, and both values
relate. -/
theorem rel_apply_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd true A A2 O Ps P N R E T0 S) (hle : A'.Le A2)
    (hA' : AsmBack true A A' O P N R E T0 S) (ht : S.totalFns = true) {ks : List Kind}
    {k : Kind} {f f' : Value} {vs vs' : List Value} (hf : Rel O P N R E T0 S (.fn ks k) f f')
    (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {n : Int} {v' : Value}
    (hv' : fapplyA A' noGraph O P n f' vs' = .Ok v') :
    ∃ v m, fapplyA A noGraph O Ps m f vs = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  have hf0' := hf
  cases hf with
  | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
      hv1 hv2 =>
  have hv0 := hv'
  rw [fapplyA_closure] at hv'
  by_cases hf0 : n ≤ 0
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
      obtain ⟨m0, v, ev⟩ := (encodes_back_ev hB hSo hF hA hle hA' (n - 1).toNat hb
          ⟨.inr (hcb ht), fun _ => hcb ht⟩).1
        (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
        (by simpa [env_types] using hTc) (rel_body_vars hr hv1 hv2 hl hn) (n - 1)
        (Int.self_le_toNat _) v' hv'
      have e : fapplyA A noGraph O Ps (max m0 0 + 1) (.ClosureV ps body (.Env tys vars)) vs =
          .Ok v := by
        rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false (by omega))]
        simp only [hbs]
        exact evm hB.sound ev (by omega)
      obtain ⟨v2, m, hRv, e2⟩ := rel_apply hB hSo hF hA ht hf0' hR e
      have h1 := e2 (max m n) (by omega)
      have h2 := Inox.FMono.fapply_mono_allA (G := noGraph) (P := P) hB.sound hle
        (show n ≤ max m n by omega) (.ClosureV ps' body' (.Env tys' vars')) vs'
      rw [h1, hv0] at h2
      have h2 := h2.resolve_left nofun
      cases h2
      exact ⟨v, _, e, hRv⟩
    · cases hv'
    · cases hv'
  | const hb hw hp _ _ =>
    obtain ⟨hf0, bs', hbs', rfl⟩ := const_apply hb hv'
    obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids _) (vs := vs)
      (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
    exact ⟨_, n, const_eval hb hf0 hbs, hw⟩

/-- Guarded application with the answers `qa` is `fapplyA` with the assignment of `qa`. -/
theorem fapply_with (qa : Question → Bool) (Q : Program) (n : Int) (f : Value) (vs : List Value) :
    fapplyA (Inox.FMono.asmW qa Q) noGraph O Q n f vs = apply_with O qa Q true n f vs := by
  rw [fapplyA.eq_def, apply_with.eq_def]
  cases f <;> try rfl
  rename_i ps b e
  cases e
  simp only [Inox.FMono.feval_with]
  rfl

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (ht : S.totalFns = true ∧ S.asms = false) {ks : List Kind} {k : Kind} {f f' : Value} {vs vs' : List Value}
  (hf : Rel O P N R E T0 S (.fn ks k) f f')
  (hv : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) (qa qa' : Question → Bool)
include hB hSo hF ht hf hv

/-- The value of a function of the input at some arguments relates to that of its encoding at
related arguments, whatever answers the evaluations read. -/
theorem apply_fwd {n : Int} {v : Value} (h : apply_with O qa Ps true n f vs = .Ok v) :
    ∃ v' m, Rel O P N R E T0 S k v v' ∧
      ∀ l, m ≤ l → apply_with O qa' P true l f' vs' = .Ok v' := by
  rw [← fapply_with] at h
  obtain ⟨v', m, hR, e⟩ := rel_apply (A := Inox.FMono.asmW qa Ps) (A2 := Inox.FMono.asmW qa' P)
    hB hSo hF ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [ht.2], nofun, nofun⟩ ht.1 hf hv h
  exact ⟨v', m, hR, fun l hl => by rw [← fapply_with]; exact e l hl⟩

/-- A function of the input has a value, at some fuel, where its encoding does, and both values
relate, whatever answers the evaluations read. -/
theorem apply_back {n : Int} {v' : Value} (h : apply_with O qa' P true n f' vs' = .Ok v') :
    ∃ v m, apply_with O qa Ps true m f vs = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  rw [← fapply_with] at h
  obtain ⟨v, m, e, hR⟩ := rel_apply_back (A := Inox.FMono.asmW qa Ps) (A' := Inox.FMono.asmW qa' P)
    (A2 := Inox.FMono.asmW qa' P) hB hSo hF
    ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [ht.2], nofun, nofun⟩ (.refl _)
    ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [ht.2]⟩ ht.1 hf hv h
  exact ⟨v, m, by rw [← fapply_with]; exact e, hR⟩

end

/-! ## Functions -/

/-- The values of a tuple type are the tuples of values of its types. -/
theorem have_types_tuple (hO : O.Sound) {Q : Program} {env : Env} {vs : List Value} {ts : List Ty}
    (w : O.WF (.has_type Q env (.TupleV vs) (.TupleType ts))) :
    O.has_type Q env (.TupleV vs) (.TupleType ts) = O.have_types Q env vs ts := by
  rw [hO.has_type _ _ _ _ w]

/-- Two functions have equal values at some arguments, or neither has a value, with the answers
`qa`. -/
def SameAt (O : Oracle) (qa : Question → Bool) (Q : Program) (f g : Value) (vs : List Value) : Prop :=
  (∀ (n : Int) (x : Value), ¬apply_with O qa Q true n f vs = .Ok x ∧
    ¬apply_with O qa Q true n g vs = .Ok x) ∨
  ∃ (n : Int) (x y : Value), (apply_with O qa Q true n f vs = .Ok x ∧
    apply_with O qa Q true n g vs = .Ok y) ∧ qa (.ext_equal Q x y) = true

open Classical in
/-- Two functions are equal in the input where their encodings are, where their values are. -/
theorem fn_sameExt (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) {ks : List Kind} {k : Kind}
    (ha : S.cmpArgs ks = true)
    (hk : ∀ {a a' b b'}, Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
      SameExt O Ps P a a' b b')
    {f f' g g' : Value} (hf : Rel O P N R E T0 S (.fn ks k) f f')
    (hg : Rel O P N R E T0 S (.fn ks k) g g') : SameExt O Ps P f f' g g' := by
  intro qa qa' hqa hqa'
  have hO := hB.sound
  -- the values of both functions at related arguments
  have same : ∀ {vs vs'}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      (SameAt O qa Ps f g vs ↔ SameAt O qa' P f' g' vs') := by
    intro vs vs' hv
    constructor
    · rintro (h | ⟨n, x, y, ⟨h1, h2⟩, h⟩)
      · refine .inl fun n x => ⟨fun h' => ?_, fun h' => ?_⟩
        · obtain ⟨v, m, e, _⟩ := apply_back hB hSo hF ht hf hv qa qa' h'
          exact (h m v).1 e
        · obtain ⟨v, m, e, _⟩ := apply_back hB hSo hF ht hg hv qa qa' h'
          exact (h m v).2 e
      · obtain ⟨x', m1, r1, e1⟩ := apply_fwd hB hSo hF ht hf hv qa qa' h1
        obtain ⟨y', m2, r2, e2⟩ := apply_fwd hB hSo hF ht hg hv qa qa' h2
        exact .inr ⟨max m1 m2, x', y', ⟨e1 _ (Int.le_max_left ..), e2 _ (Int.le_max_right ..)⟩,
          ((hk r1 r2).agree hO hqa hqa').symm.trans h⟩
    · rintro (h | ⟨n, x', y', ⟨h1, h2⟩, h⟩)
      · refine .inl fun n x => ⟨fun h' => ?_, fun h' => ?_⟩
        · obtain ⟨x', m, _, e⟩ := apply_fwd hB hSo hF ht hf hv qa qa' h'
          exact (h m x').1 (e m (Int.le_refl m))
        · obtain ⟨x', m, _, e⟩ := apply_fwd hB hSo hF ht hg hv qa qa' h'
          exact (h m x').2 (e m (Int.le_refl m))
      · obtain ⟨x, m1, e1, r1⟩ := apply_back hB hSo hF ht hf hv qa qa' h1
        obtain ⟨y, m2, e2, r2⟩ := apply_back hB hSo hF ht hg hv qa qa' h2
        exact .inr ⟨max m1 m2, x, y,
          ⟨(Inox.BridgeWith.apply_mono_all hO (Int.le_max_left m1 m2) _ vs).ok e1,
            (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right m1 m2) _ vs).ok e2⟩,
          ((hk r1 r2).agree hO hqa hqa').trans h⟩
  have fe := hB.funEq ⟨ks, ha⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : List Value → Prop, ∀ vs, SameAt O qa Ps f g vs ↔ Q vs :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q : List Value → Prop, ∀ vs, SameAt O qa' P f' g' vs ↔ Q vs :=
    ⟨_, fun _ => Iff.rfl⟩
  simp only [hQ, hQ'] at same
  obtain ⟨ps, body, tys, vars, ps', body', tys', vars', rfl, rfl, het, hty⟩ := rel_fn_inv hO hf
  -- the arguments, which relate
  have al := arg_alike hB hSo hF.2.2.2 (tysAt_nil hB.toBaseCore) (hty ha)
  have eP : erase (O.resolve [] (encTy N (erase (O.resolve tys (.TupleType (param_types ps)))))) =
      erase (O.resolve tys' (.TupleType (param_types ps'))) := by
    rw [Inox.Bridge.resolve_empty hO, erase_enc, erase_erase, hO.resolve tys, hO.resolve tys']
    simp only [erase, encTy, het]
  rw [eP, Inox.Bridge.resolve_empty hO, erase_erase, hO.resolve tys, hO.resolve tys'] at al
  simp only [erase] at al
  generalize eT : erase_all (O.resolve_all tys (param_types ps)) = Ts at al
  generalize eT' : erase_all (O.resolve_all tys' (param_types ps')) = Ts' at al
  have wS := fun vs => have_types_wf hO (al.wfS [] (.TupleV vs))
  have wP := fun vs => have_types_wf hO (al.wfP [] (.TupleV vs))
  have key : (∀ vs, qa (.have_types Ps (.Env [] []) vs Ts) = true → Q vs) ↔
      (∀ vs, qa' (.have_types P (.Env [] []) vs Ts') = true → Q' vs) := by
    constructor
    · intro h vs' hvs'
      rw [(wP vs').agree hqa' hO.consistent, Oracle.answer,
        ← have_types_tuple hO (al.wfP [] _)] at hvs'
      obtain ⟨v, h1, hr⟩ := al.back [] [] _ hvs'
      obtain ⟨vs, _, rfl, h2⟩ := rel_tuple_inv hr rfl
      cases h2
      exact (same hr).1 (h vs (by
        rw [(wS vs).agree hqa hO.consistent, Oracle.answer,
          ← have_types_tuple hO (al.wfS [] _)]
        exact h1))
    · intro h vs hvs
      rw [(wS vs).agree hqa hO.consistent, Oracle.answer,
        ← have_types_tuple hO (al.wfS [] _)] at hvs
      obtain ⟨v, h1, hr⟩ := al.fwd [] [] _ hvs
      obtain ⟨_, vs', h2, rfl⟩ := rel_tuple_inv hr rfl
      cases h2
      exact (same hr).2 (h vs' (by
        rw [(wP vs').agree hqa' hO.consistent, Oracle.answer,
          ← have_types_tuple hO (al.wfP [] _)]
        exact h1))
  obtain ⟨qs, c, uys, wars, qs', c', uys', wars', rfl, rfl, -, -⟩ := rel_fn_inv hO hg
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := Ps
  obtain ⟨fs', cs', ss', is', eq', ft'⟩ := P
  simp only [Oracle.rhsWith]
  have imp : ∀ {b : Bool} {p : Prop}, (b = false ∨ p) ↔ (b = true → p) := by
    intro b p
    cases b <;> simp
  cases eq with
  | NoFunctionEquality =>
    cases eq' with
    | NoFunctionEquality => rfl
    | ExtensionalEquality => cases fe.2 rfl
  | ExtensionalEquality =>
    cases eq' with
    | NoFunctionEquality => cases fe.1 rfl
    | ExtensionalEquality =>
      simp only [← hQ, ← hQ', SameAt] at key
      simp only [env_types, eT, eT', decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, Bool.and_eq_true, decide_eq_false_iff_not, imp]
      exact key

/-! ## Values of other kinds -/

open Classical in
/-- The program compares `a` extensionally as `Equals` does. -/
def ExtLeaf (O : Oracle) (Q : Program) (a : Value) : Prop :=
  ∀ qa b, O.rhsWith qa (.ext_equal Q a b) =
    decide (∃ fuel : Int, decide (O.value_eq Q fuel a b = .Ok true) = true)

/-- Values that both programs compare as `Equals` does are equal in the input where their encodings
are. -/
theorem leaf_sameExt (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind}
    {a a' b b' : Value} (la : ExtLeaf O Ps a) (la' : ExtLeaf O P a')
    (ha : Rel O P N R E T0 S k a a') (hb : Rel O P N R E T0 S k b b') :
    SameExt O Ps P a a' b b' := by
  intro qa qa' _ _
  rw [la, la', decide_eq_decide]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨m, _, e⟩ := hB.value_eq a a' b b' _ ha hb h
    exact ⟨m, e m (Int.le_refl m)⟩
  · rintro ⟨n, h⟩
    obtain ⟨m, _, e⟩ := rel_value_eq_ev hB a' a b' b _ ha hb h
    exact ⟨m, e m (Int.le_refl m)⟩

open Classical in
/-- A program compares a value of a sort with an equality to `b` as `Equals` does, where that is a Boolean
from some fuel on: then the equality of the sort doesn't give a proposition. -/
theorem ext_eq_adt {O : Oracle} (hO : O.Sound) {Q : Program} {c f : Id} (hc : sort_equality Q c = some f)
    {tps : List Ty} {vs : List Value} {b : Value} {r : Bool}
    (he : Inox.Quotient.Ev (fun n => O.value_eq Q n (.ADTV c tps vs) b) r) (qa : Question → Bool) :
    O.rhsWith qa (.ext_equal Q (.ADTV c tps vs) b) =
      decide (∃ fuel : Int, decide (O.value_eq Q fuel (.ADTV c tps vs) b = .Ok true) = true) := by
  simp only [Oracle.rhsWith, hc]
  split
  · split
    · next x d ups y =>
      rw [Bool.or_eq_left_iff_imp]
      intro h
      obtain ⟨n, t, cenv, h⟩ := of_decide_eq_true h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨N, hN⟩ := he
      have h1 := Inox.Quotient.ve_adt_quot' hO.toSoundRest hc (hN (max n N) (Int.le_max_right _ _))
      have h2 := (Inox.Bridge.call_mono_all hO (Int.le_max_left n N) _ _ _ _).ok h.1
      rw [h1] at h2
      cases h2
    · rw [Bool.or_false]
  · rw [Bool.or_false]

/-- Values of a sort with an equality are equal in the input where their encodings are. -/
theorem quot_sameExt (hB : EqBase O Ps P N R E T0 S eq b1 b2) {s c f f' : Id} (hs : S.eqs s ≠ none)
    (hcS : sort_equality Ps c = some f) (hcP : sort_equality P c = some f') {tps tps' : List Ty}
    {vs vs' : List Value} {b b' : Value}
    (ha : Rel O P N R E T0 S (.adt s) (.ADTV c tps vs) (.ADTV c tps' vs'))
    (hb : Rel O P N R E T0 S (.adt s) b b') :
    SameExt O Ps P (.ADTV c tps vs) (.ADTV c tps' vs') b b' := by
  intro qa qa' _ _
  obtain ⟨r, hr⟩ := hB.quot.total s hs _ _ _ _ ha hb
  have hr' := (hB.quot.same s hs _ _ _ _ ha hb r).1 hr
  rw [ext_eq_adt hB.sound hcS hr, ext_eq_adt hB.sound hcP hr', decide_eq_decide]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨m, _, e⟩ := hB.value_eq _ _ b b' _ ha hb h
    exact ⟨m, e m (Int.le_refl m)⟩
  · rintro ⟨n, h⟩
    obtain ⟨m, _, e⟩ := rel_value_eq_ev hB _ _ b' b _ ha hb h
    exact ⟨m, e m (Int.le_refl m)⟩

theorem all_sameExt (hO : O.Sound) {qa qa' : Question → Bool} (hqa : O.Consistent qa)
    (hqa' : O.Consistent qa') : ∀ {ks : List Kind} {vs vs' ws ws' : List Value},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws') →
    (∀ k ∈ ks, ∀ a a' b b', a ∈ vs → b ∈ ws → Rel O P N R E T0 S k a a' →
      Rel O P N R E T0 S k b b' → SameExt O Ps P a a' b b') →
    all_ext_equal_with O qa Ps vs ws = all_ext_equal_with O qa' P vs' ws'
  | [], _, _, _, _, h1, h2, _ => by cases h1; cases h2; rfl
  | k :: ks, _, _, _, _, h1, h2, h => by
    cases h1 with
    | tupleCons a1 r1 =>
    cases h2 with
    | tupleCons a2 r2 =>
    rw [all_ext_equal_with, all_ext_equal_with,
      (h k (by simp) _ _ _ _ (by simp) (by simp) a1 a2).agree hO hqa hqa',
      all_sameExt hO hqa hqa' r1 r2 fun k hk a a' b b' ha hb =>
        h k (by simp [hk]) a a' b b' (by simp [ha]) (by simp [hb])]

theorem member_sameExt (hO : O.Sound) {qa qa' : Question → Bool} (hqa : O.Consistent qa)
    (hqa' : O.Consistent qa') {Rk : Value → Value → Prop} {a a' : Value} {xs xs' : List Value}
    (hx : Each Rk xs xs') (h : ∀ x x', x ∈ xs → Rk x x' → SameExt O Ps P a a' x x') :
    ext_member_with O qa Ps xs a = ext_member_with O qa' P xs' a' := by
  induction hx with
  | nil => rfl
  | cons h1 _ ih =>
    rw [ext_member_with, ext_member_with, (h _ _ (by simp) h1).agree hO hqa hqa',
      ih fun x x' hx => h x x' (by simp [hx])]

theorem subset_sameExt (hO : O.Sound) {qa qa' : Question → Bool} (hqa : O.Consistent qa)
    (hqa' : O.Consistent qa') {Rk : Value → Value → Prop} {xs xs' ys ys' : List Value}
    (hx : Each Rk xs xs') (hy : Each Rk ys ys')
    (h : ∀ x x' y y', x ∈ xs → y ∈ ys → Rk x x' → Rk y y' → SameExt O Ps P x x' y y') :
    ext_subset_with O qa Ps xs ys = ext_subset_with O qa' P xs' ys' := by
  induction hx with
  | nil => rfl
  | cons h1 _ ih =>
    rw [ext_subset_with, ext_subset_with,
      member_sameExt hO hqa hqa' hy fun y y' hm hr => h _ _ y y' (by simp) hm h1 hr,
      ih fun x x' y y' hx => h x x' y y' (by simp [hx])]

/-- Values of kinds with their parts in a set of kinds `K` are equal in the input where their
encodings are, where the elements, the values of the other type parameters and the functions in them
are. -/
theorem parts_sameExt (hB : EqBase O Ps P N R E T0 S eq b1 b2)
    (ext : ∀ i, S.foElem i = true → ∀ a a' b b', R i a a' → R i b b' → SameExt O Ps P a a' b b')
    {K : Kind → Prop} {F : List Kind → Kind → Prop} (hK : ∀ k, K k → ExtParts S K F k)
    (hF : ∀ ks k, F ks k → ∀ f f' g g', Rel O P N R E T0 S (.fn ks k) f f' →
      Rel O P N R E T0 S (.fn ks k) g g' → SameExt O Ps P f f' g g') :
    ∀ (n : Nat) {k : Kind}, K k → ∀ {a a' b b' : Value}, sizeOf a + sizeOf b < n →
      Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' → SameExt O Ps P a a' b b' := by
  have hO := hB.sound
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ n ih =>
  intro k hk a a' b b' hn ha hb
  have hp := hK k hk
  -- values of constructors
  have adt : ∀ {C : Id → Option (List Kind)} {c d : Id} {ks ks' : List Kind}
      {tps tps' ups ups' : List Ty} {vs vs' ws ws' : List Value},
      sizeOf (Value.ADTV c tps vs) + sizeOf (Value.ADTV d ups ws) < n + 1 →
      C c = some ks → C d = some ks' → sort_equality Ps c = none → sort_equality P c = none →
      (∀ k ∈ ks, K k) → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks') (.TupleV ws) (.TupleV ws') →
      SameExt O Ps P (.ADTV c tps vs) (.ADTV c tps' vs') (.ADTV d ups ws) (.ADTV d ups' ws') := by
    intro C c d ks ks' tps tps' ups ups' vs vs' ws ws' hn hc hd e1 e2 hks h1 h2 qa qa' hqa hqa'
    simp only [Oracle.rhsWith, e1, e2]
    by_cases hcd : c = d
    · subst hcd
      rw [hc] at hd
      cases hd
      rw [all_sameExt hO hqa hqa' h1 h2 fun k hk a a' b b' ha hb => ih (hks k hk) (by
        have := List.sizeOf_lt_of_mem ha
        have := List.sizeOf_lt_of_mem hb
        simp at hn
        omega)]
    · simp [hcd]
  have ha0 := ha
  cases ha with
  | elem i _ _ h => cases hb with | elem _ _ _ h' => exact ext i hp _ _ _ _ h h'
  | closure | const => exact hF _ _ hp _ _ _ _ ha0 hb
  | prop => exact hp.elim
  | int n => exact leaf_sameExt hB (fun _ _ => rfl) (fun _ _ => rfl) (.int n) hb
  | bool c => exact leaf_sameExt hB (fun _ _ => rfl) (fun _ _ => rfl) (.bool c) hb
  | other c n => exact leaf_sameExt hB (fun _ _ => rfl) (fun _ _ => rfl) (.other c n) hb
  | prim c v h =>
    have l : ∀ Q, ExtLeaf O Q a := fun Q => by
      cases c <;> cases a <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at h <;>
        exact fun _ _ => rfl
    exact leaf_sameExt hB (l _) (l _) (.prim c a h) hb
  | bag i t xs c args hxs henc hc ht hto hfo =>
    have ha0' := ha0
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 ht2 hto2 _ =>
    obtain ⟨_, m, hm⟩ := enc_equal (A := asmC noGraph O P) hO hB.names hB.bags hB.equals hB.h12
      (hB.keyS i hfo) (hB.key i hfo) (tps := [encTy N (T0 i)]) hxs hys henc henc2
    have hb0 : Rel O P N R E T0 S (.bag i) _ _ := .bag i u ys c2 args2 hys henc2 hc2 ht2 hto2 hfo
    intro qa qa' _ _
    rw [ext_eq_adt hO (sort_equality_bag hB.wrap) ⟨m, fun f hf => by
      show O.value_eq P f _ _ = _
      rw [hO.value_eq]
      simp only [sort_equality_bag hB.wrap, Inox.FMono.fcall_sound (hm f hf)]
      rfl⟩]
    simp only [Oracle.rhsWith]
    rw [decide_eq_decide]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨n, h⟩
      obtain ⟨m, _, e⟩ := hB.value_eq _ _ _ _ _ ha0' hb0 h
      exact ⟨m, e m (Int.le_refl m)⟩
    · rintro ⟨n, h⟩
      obtain ⟨m, _, e⟩ := rel_value_eq_ev hB _ _ _ _ _ ha0' hb0 h
      exact ⟨m, e m (Int.le_refl m)⟩
  | map kt kt' vt vt' xs xs' d d' hl h1 h2 h3 h4 h5 h6 =>
    exact leaf_sameExt hB (fun _ _ => rfl) (fun _ _ => rfl)
      (.map kt kt' vt vt' xs xs' d d' hl h1 h2 h3 h4 h5 h6) hb
  | tupleNil => cases hb; exact fun _ _ _ _ => rfl
  | tupleCons h1 h2 =>
    cases hb with
    | tupleCons h3 h4 =>
    intro qa qa' hqa hqa'
    simp only [Oracle.rhsWith]
    refine all_sameExt hO hqa hqa' (.tupleCons h1 h2) (.tupleCons h3 h4) fun k hk a a' b b' ha hb =>
      ih (hp k hk) ?_
    have := List.sizeOf_lt_of_mem ha
    have := List.sizeOf_lt_of_mem hb
    simp at hn this
    simp at *
    omega
  | @set k t t' xs xs' hl h ht =>
    cases hb with
    | set u u' ys ys' hl' h' hu =>
    intro qa qa' hqa hqa'
    simp only [Oracle.rhsWith]
    have e1 := each_iff.2 ⟨hl, h⟩
    have e2 := each_iff.2 ⟨hl', h'⟩
    rw [subset_sameExt hO hqa hqa' e1 e2 fun x x' y y' hx hy => ih hp (by
        have := List.sizeOf_lt_of_mem hx
        have := List.sizeOf_lt_of_mem hy
        simp at hn
        omega),
      subset_sameExt hO hqa hqa' e2 e1 fun x x' y y' hx hy => ih hp (by
        have := List.sizeOf_lt_of_mem hx
        have := List.sizeOf_lt_of_mem hy
        simp at hn
        omega)]
  | @adt c s fs tps tps' vs vs' h hr htps =>
    have hcS := sort_equality_ctorQ (hB.ctorS _ _ _ h)
    have hcP := sort_equality_ctorQ (hB.ctor _ _ _ h)
    cases hq : S.eqs s with
    | some f =>
      rw [hq] at hcS hcP
      exact quot_sameExt hB (by rw [hq]; exact Option.some_ne_none f) hcS hcP ha0 hb
    | none =>
    rw [hq] at hcS hcP
    cases hb with
    | @adt d _ fs' ups ups' ws ws' h' hr' hups =>
    exact adt (C := fun c => (S.ctors c).map fun p => p.2.map Prod.snd) hn (by simp [h])
      (by simp [h']) hcS hcP (hp c fs h) hr hr'
  | @app c s fs ks tps tps' vs vs' h hr htps hnb =>
    cases hb with
    | @app d _ fs' _ ups ups' ws ws' h' hr' hups hnb' =>
    exact adt (C := fun c => (S.pctors c).map fun p => (substFields ks p.2).map Prod.snd) hn
      (by simp [h]) (by simp [h']) (sort_equality_ctor (hB.pctorS _ _ _ h))
      (sort_equality_ctor (hB.pctor _ _ _ h)) (hp c fs h) hr hr'

/-- The parts of values of a kind without functions have none. -/
theorem fo_parts {A : Id → Bool} (hA : S.fo A) (k : Kind)
    (h : foKind A k = true ∧ elemsFo S.foElem k = true) :
    ExtParts S (fun k => foKind A k = true ∧ elemsFo S.foElem k = true) (fun _ _ => False) k := by
  have all : ∀ {ks : List Kind}, foKinds A ks = true → elemsFos S.foElem ks = true →
      ∀ k ∈ ks, foKind A k = true ∧ elemsFo S.foElem k = true := by
    intro ks
    induction ks with
    | nil => intro _ _ _ h; cases h
    | cons k ks ih =>
      intro h h' k' hk
      simp only [foKinds, elemsFos, Bool.and_eq_true] at h h'
      rcases List.mem_cons.1 hk with rfl | hk
      · exact ⟨h.1, h'.1⟩
      · exact ih h.2 h'.2 k' hk
  obtain ⟨h, h'⟩ := h
  cases k with
  | tuple ks => exact all (by simpa only [foKind] using h) (by simpa only [elemsFo] using h')
  | adt s =>
    intro c fs hc
    have := hA.1 _ _ _ hc (by simpa only [foKind] using h)
    exact all this.1 this.2
  | app s ks =>
    simp only [foKind, Bool.and_eq_true] at h
    simp only [elemsFo] at h'
    exact fun c fs hc => all (by
      rw [substFields_snd]
      exact foKinds_subst h.2 _ (hA.2 _ _ _ hc h.1).1) (by
      rw [substFields_snd]
      exact elemsFos_subst h' _ (hA.2 _ _ _ hc h.1).2)
  | set => exact ⟨by simpa only [foKind] using h, by simpa only [elemsFo] using h'⟩
  | fn | prop => simp [foKind] at h
  | elem i => simpa only [ExtParts, elemsFo] using h'
  | _ => trivial

/-- Values of kinds without functions are equal in the input where their encodings are. -/
theorem fo_sameExt (hB : EqBase O Ps P N R E T0 S eq b1 b2)
    (ext : ∀ i, S.foElem i = true → ∀ a a' b b', R i a a' → R i b b' → SameExt O Ps P a a' b b')
    {A : Id → Bool} (hA : S.fo A) {k : Kind}
    (hk : foKind A k = true) (hF : elemsFo S.foElem k = true) {a a' b b' : Value} (ha : Rel O P N R E T0 S k a a')
    (hb : Rel O P N R E T0 S k b b') : SameExt O Ps P a a' b b' :=
  parts_sameExt hB ext (fo_parts hA) (fun _ _ h => h.elim) _ ⟨hk, hF⟩ (Nat.lt_succ_self _) ha hb

/-- Values that relate, of the kinds that the input may compare extensionally, are equal in the
input where their encodings are. -/
theorem ext_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) : ExtAlike O Ps P N R E T0 S := by
  intro k hk
  induction hk with
  | mk hK ht ha _ h ih =>
    intro a a' b b' h1 h2
    exact parts_sameExt hB.eqs hB.ext hK (fun ks k hF' _ _ _ _ =>
      fn_sameExt hB hSo hF (ht ks k hF') (ha ks k hF') (ih ks k hF')) _ h
      (Nat.lt_succ_self _) h1 h2
end

end Inox.Encoded
