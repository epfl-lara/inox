/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Input
public import Inox.Refined
import all Inox.Semantics

@[expose] public section


/-!
# The predicates of refined types of an input

`Base` assumes that a predicate that refines a type on values that hold bags has the truth of what the
encoder makes of it (`Base.refined`). `Coverage.base` proves it for a coverage of a certificate from
`predsCheck`: the predicates are encodings for the signature `CSig.low`, whose functions have values where
their encodings do. So the theorems on a coverage need `Base` only for its signature without predicates.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing

theorem entryAt_filter {β : Type} {l : List (Id × List Nat × β)} {p : Id → List Nat → Bool} {f : Id}
    {is : List Nat} {x : β} (h : entryAt (l.filter fun e => p e.1 e.2.1) f is = some x) :
    entryAt l f is = some x := by
  unfold entryAt at h ⊢
  rw [List.find?_filter] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨hq, rfl, rfl⟩ := hp
  refine Option.map_eq_some_iff.2 ⟨e, ?_, rfl⟩
  rw [← he]
  congr 1
  funext a
  by_cases h1 : a.1 = e.1 <;> by_cases h2 : a.2.1 = e.2.1 <;> simp [h1, h2, hq]

theorem entryOf_filter {β : Type} {l : List (Id × List Ty × β)} {p : Id → List Ty → Bool} {f : Id}
    {ts : List Ty} {x : β} (h : entryOf (l.filter fun e => p e.1 e.2.1) f ts = some x) :
    entryOf l f ts = some x := by
  unfold entryOf at h ⊢
  rw [List.find?_filter] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨hq, rfl, h2⟩ := hp
  cases tysEq_eq h2
  refine Option.map_eq_some_iff.2 ⟨e, ?_, rfl⟩
  rw [← he]
  congr 1
  funext a
  by_cases h1 : a.1 = e.1
  · by_cases h2 : tysEq a.2.1 e.2.1 = true
    · simp [h1, tysEq_eq h2, hq]
    · simp [h1, h2]
  · simp [h1]

/-- Quantifiers of `CSig.bare` range over no element. -/
theorem CSig.bare_quant (S : CSig) (fs : List (Id × List Nat)) (gs : List (Id × List Ty)) (i : Nat) :
    (S.bare fs gs).sig.quant i = false := by
  simp only [CSig.sig, CSig.bare, List.getElem?_map]
  cases S.elems[i]? <;> rfl

/-- The functions `fs` and `gs` of a coverage are what the theorems assume of them for a signature `S` with
only these, where their bodies are encoded for it. -/
theorem Coverage.funsFor {C : Coverage} (hC : C.Ok) {S : CSig} {fs : List (Id × List Nat)}
    {gs : List (Id × List Ty)} (hfs : S.funs = (C.sig.low fs gs).funs)
    (hgs : S.funsAt = (C.sig.low fs gs).funsAt) (hu : S.unint = []) (hc : S.calls = C.sig.calls)
    (hqt : ∀ i, S.sig.quant i = true → S.sig.quant = C.sig.sig.quant) (hb : bodiesCheck C.names S C.kinds C.defs C.scopes C.scopesAt = true)
    {O : Oracle} {Ps P : Program} {T0 : Nat → Ty} (h : C.FunsDefs O Ps P T0) :
    Funs O Ps P C.names T0 S.sig := by
  have hs : Inox.CallPred.Same S.sig.calls Ps P := by
    have := (C.funs_parts hC h).2.2
    simp only [CSig.sig] at this ⊢
    rw [hc]
    exact this
  obtain ⟨hdefs, hinsts⟩ := h
  simp only [bodiesCheck, Bool.and_eq_true] at hb
  refine ⟨fun f is ks k hf => ?_, fun f is ks k hf => ?_, fun f tps ks k hf => ?_, hs⟩
  · have hall := List.all_eq_true.1 hb.1 _ (entryAt_mem hf)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd he =>
      obtain ⟨h1, h2, h3⟩ := hdefs f is ks k tparams params body body' c
        (entryAt_filter (p := fun f is => fs.contains (f, is)) (by
          simp only [CSig.sig, hfs] at hf
          exact hf)) hd he
      exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, fun tys tps hr =>
        ⟨(h3 _ tys tps hr).1, fun i T hT hq => (h3 _ tys tps hr).2 i T hT (.inl ⟨hqt i hq, hqt i hq ▸ hq⟩)⟩⟩
    · cases hall
  · simp [CSig.sig, hu, entryAt] at hf
  · have hall := List.all_eq_true.1 hb.2 _ (entryOf_mem hf)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd he =>
      obtain ⟨h1, h2, h3⟩ := hinsts f tps ks k tparams params body body' c
        (entryOf_filter (p := fun f tps => gs.any fun g => g.1 == f && tysEq g.2 tps) (by
          simp only [CSig.sig, hgs] at hf
          exact hf)) hd he
      exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, fun tys =>
        ⟨(h3 tys).1, fun i T hT hq => (h3 tys).2 i T hT ((hqt i hq) ▸ hq)⟩⟩
    · cases hall

/-- The kinds of the elements of bags have no functions, where the check holds. -/
theorem elems_fo {S : CSig} (h : ∀ e ∈ S.elems, foCheck S e.1 = true) (i : Nat)
    (hi : S.noPreds.sig.foElem i = true) : Fo S.noPreds.sig (S.noPreds.sig.elemKind i) := by
  cases he : S.elems[i]? with
  | some e =>
    have h1 : S.noPreds.sig.elemKind i = e.1 := by simp [CSig.sig, CSig.noPreds, he]
    rw [h1]
    exact (foCheck_sound (h e (List.mem_of_getElem? he)) : Fo S.sig e.1)
  | none =>
    have h1 : S.noPreds.sig.elemKind i = .elem i := by simp [CSig.sig, CSig.noPreds, he]
    rw [h1]
    exact ⟨fun _ => false, ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩, rfl, hi⟩

/-- What the theorems assume of the programs for the signature of a coverage holds where it does for the
signature without the predicates of refined types. -/
theorem Coverage.base {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P C.names R E T0 C.sig.noPreds.sig inv bi eq b1 b2)
    (hF : C.FunsDefs O Ps P T0) : Base O Ps P C.names R E T0 C.sig.sig inv bi eq b1 b2 := by
  have hp := hC.2.2.2.1
  simp only [predsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hp
  rcases hp with hp1 | ⟨⟨⟨hel, hb⟩, hp⟩⟩
  · have e : C.sig.noPreds = C.sig := by
      unfold CSig.noPreds
      rw [← hp1]
    exact e ▸ hB
  have hE := elems_fo hel
  have hSo : C.sig.noPreds.sig.Ok := sigOk_sound (S := C.sig) hC.1
  have hlow : Base O Ps P C.names R E T0
      (C.sig.noPreds.sig.under (C.sig.low C.low C.lowAt).sig) inv bi eq b1 b2 :=
    hB.under (fun i hi => hE i hi) fun _ _ _ _ _ _ ⟨_, h, _⟩ => by cases h
  have hFl := C.funsFor hC rfl rfl rfl rfl (fun _ _ => rfl) hb hF
  refine hB.under (S' := C.sig.sig) (fun i hi => hE i hi) fun Te Γ k x p p' hr tys tys' hT vars vars' hΓ v v' hv => ?_
  obtain ⟨L, hm, rfl⟩ := hr
  have h := hp _ hm
  simp only [predOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨A, hA, hk, hk'⟩ := foCheck_sound h1
  have hΓk := fun y ky (hy : Γ.lookup y = some ky) => foCheck_sound (h2 _ (mem_of_lookup' hy))
  exact refinedIn_of (S := C.sig.noPreds.sig) (S' := (C.sig.low C.low C.lowAt).sig) hlow hSo
    hFl rfl ⟨⟨A, hA, hk, hk'⟩, hΓk, false, encodesCheck_sound h3⟩ hT vars vars'
    (relEnv_ctors (S := C.sig.noPreds.sig.under C.sig.sig) (S' := C.sig.noPreds.sig) rfl rfl rfl rfl hΓk hΓ)
    ((rel_under_iff (S := C.sig.noPreds.sig) (S' := C.sig.sig) hA hk).2 hv)

/-- The signature `CSig.bare` is `Sig.bare` with its functions. -/
theorem bare_sig (S : CSig) (fs : List (Id × List Nat)) (gs : List (Id × List Ty)) :
    (S.bare fs gs).sig = S.noPreds.sig.bare (S.bare fs gs).sig := by
  have e1 : (S.bare fs gs).sig.elemKind = S.noPreds.sig.elemKind := by
    funext i
    cases h : S.elems[i]? <;> simp [CSig.sig, CSig.bare, CSig.noPreds, h]
  have e2 : (S.bare fs gs).sig.flatElem = S.noPreds.sig.flatElem := by
    funext i
    cases h : S.elems[i]? <;> simp [CSig.sig, CSig.bare, CSig.noPreds, h]
  have e3 : (S.bare fs gs).sig.quant = fun _ => false := by
    funext i
    cases h : S.elems[i]? <;> simp [CSig.sig, CSig.bare, h]
  have e4 : (S.bare fs gs).sig.refine = fun _ _ _ _ _ _ => False := by
    funext Te Γ k x p p'
    simp [CSig.sig, CSig.bare, CSig.low]
  have e5 : (S.bare fs gs).sig.foElem = S.noPreds.sig.foElem := by
    funext i
    simp only [CSig.sig, CSig.bare, CSig.noPreds, CSig.low, List.length_map]
    rfl
  have e6 : (S.bare fs gs).sig.keyTy = S.noPreds.sig.keyTy := by
    funext Te k t
    show KTy (S.bare fs gs).arity (S.bare fs gs).paramKind (S.bare fs gs).sig.elemKind
        (fun i T => Te i T ∧ (S.bare fs gs).sig.foElem i = true) k t =
      KTy S.noPreds.arity S.noPreds.paramKind S.noPreds.sig.elemKind
        (fun i T => Te i T ∧ S.noPreds.sig.foElem i = true) k t
    rw [e1, e5]; rfl
  rw [Sig.bare, Sig.under, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
  rfl

/-- The invariants of the sorts of `ranges` have the same truth on values that relate, where the coverage is
checked. -/
theorem Coverage.invs {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    (hB : BaseCore O Ps P C.names R E T0 C.sig.noPreds.sig inv bi eq b1 b2)
    (hF : C.FunsDefs O Ps P T0) (hT : ∀ i T, (i, T) ∈ C.elems → O.resolve [] T = T0 i)
    {s : Id} {args : List Ty} {k : Kind} (hr : (s, args, k) ∈ C.ranges) :
    InvAlike O Ps P C.names R E T0 C.sig.noPreds.sig s args k := by
  intro g hg v v' hv
  have hi := hC.2.2.2.2.1
  have hg : C.sig.invs.lookup s = some g := hg
  simp only [invsCheck, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hi
  rcases hi with ⟨hi, -⟩ | ⟨⟨⟨hel, hb⟩, hi⟩, -⟩
  · have := hi _ hr
    simp [hg] at this
  have h := hi _ hr
  have hg' : (C.sig.bare C.bare C.bareAt).invs.lookup s = some g := hg
  simp only [invOk, hg', Bool.and_eq_true] at h
  have hSo : C.sig.noPreds.sig.Ok := sigOk_sound (S := C.sig) hC.1
  have hfuns := C.funsFor hC (S := C.sig.bare C.bare C.bareAt) rfl rfl rfl rfl
    (fun i h => absurd h (by rw [CSig.bare_quant]; exact Bool.false_ne_true)) hb hF
  have hk := foCheck_sound h.1
  have he := encodesCheck_sound h.2
  rw [bare_sig] at hfuns hk he
  have e : (fun y => List.lookup y [("x", k)]) = fun y => if y = "x" then some k else Option.none := by
    funext y
    rw [lookup_cons]
    rfl
  exact inv_alike hB (fun i hi => elems_fo hel i hi) hSo hfuns rfl hT ⟨hk, _, e ▸ he⟩ hv

/-- The predicates that refine the types of the fields of the sorts of `ranges` have the same truth on values
that relate, where the coverage is checked. -/
theorem Coverage.fields {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    (hB : BaseCore O Ps P C.names R E T0 C.sig.noPreds.sig inv bi eq b1 b2)
    (hF : C.FunsDefs O Ps P T0) (hT : ∀ i T, (i, T) ∈ C.elems → O.resolve [] T = T0 i) {s : Id}
    {args : List Ty} {tps : List Id} (hl : args.length = tps.length) :
    PredsAlike O Ps P C.names R E T0 C.sig.noPreds.sig
      (fun k x p p' => (k, x, p, p') ∈ refsFor C.refs s args tps)
      (bind_types tps args []) (bind_types tps (encTys C.names args) []) := by
  intro k x p p' hr vars vars' v v' hv
  obtain ⟨L, rs, hm, hr⟩ := refsFor_mem hr
  have hi := hC.2.2.2.2.1
  simp only [invsCheck, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hi
  rcases hi with ⟨-, hi⟩ | ⟨⟨⟨hel, hb⟩, -⟩, hi⟩
  · have := hi _ hm
    dsimp only at this
    simp [this] at hr
  have h := hi _ hm
  simp only [refOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hn, hL⟩, h⟩ := h
  have h := h _ hr
  have hSo : C.sig.noPreds.sig.Ok := sigOk_sound (S := C.sig) hC.1
  have hfuns := C.funsFor hC (S := C.sig.bare C.bare C.bareAt) rfl rfl rfl rfl
    (fun i h => absurd h (by rw [CSig.bare_quant]; exact Bool.false_ne_true)) hb hF
  have hk := foCheck_sound h.1
  have he := encodesCheck_sound h.2
  rw [bare_sig] at hfuns hk he
  have e : (fun y => List.lookup y [(x, k)]) = fun y => if y = x then some k else Option.none := by
    funext y
    rw [lookup_cons]
    rfl
  refine ref_alike hB (fun i hi => elems_fo hel i hi) hSo hfuns rfl (.exact hB.sound hB.erased (fun i V hV => ?_) ((TysRel.nil C.names).bind tps hn))
    ⟨hk, _, e ▸ he⟩ vars vars' hv
  have h := hL _ hV
  obtain ⟨h1, h2⟩ := h
  obtain ⟨⟨j, T⟩, hj, h2⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨rfl, h3⟩ := h2
  rw [resolve_field hB.sound hl (tyEq_eq h1), tyEq_eq h3, ← hT _ _ hj, Inox.Bridge.resolve_empty hB.sound]

end Inox.Input
