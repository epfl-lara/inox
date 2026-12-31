/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefArgs
public import Inox.CollPos
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The values of datatypes at type arguments with refinements, as results of functions

The result of a function may be of a datatype at type arguments with refinements, as in
`Int → List[{x : Int | 0 < x}]`. A value of the result without its refinements, `List[Int]`, that relates to one of the
encoding is of the type exactly where its encoding is of the encoded type (`refSame_iff`), for the types whose values
hold no bags of refined elements (`RefSame`): a tree may hold keys of multiplicity zero that don't satisfy the
refinement.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local Inox.TypeFree

/-- The type `t` and what the encoder makes of it are of `RefArg`, but bags only have elements of types without
refinements, and the sorts at type arguments with refinements are those of `D`. -/
inductive RefSame (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (D : Id → List Ty → List Ty → Kind → Prop) :
    List (Id × Kind) → Ty → Ty → Kind → Prop
  | base {Γ : List (Id × Kind)} {t : Ty} {k : Kind} (he : erase t = t) : RefSame S N Te D Γ t (encTy N t) k
  | refine {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr} (h : RefSame S N Te D [] t t' k)
      (hp : S.refine Te Γ k x p p') : RefSame S N Te D Γ (.RefinementType x t p) (.RefinementType x t' p') k
  | tupleCons {Γ : List (Id × Kind)} {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind}
      (h : RefSame S N Te D [] t t' k) (hr : RefSame S N Te D [] (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      RefSame S N Te D Γ (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))
  | set {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (h : RefSame S N Te D [] A A' k) (he : erase A' = encTy N (erase A)) :
      RefSame S N Te D Γ (.SetType A) (.SetType A') (.set k)
  | map {Γ : List (Id × Kind)} {A A' B B' : Ty} {kk kv : Kind} (h : RefSame S N Te D [] A A' kk)
      (h' : RefSame S N Te D [] B B' kv) (he : erase A' = encTy N (erase A)) (he' : erase B' = encTy N (erase B)) :
      RefSame S N Te D Γ (.MapType A B) (.MapType A' B') (.map kk kv)
  | sigmaLast {Γ : List (Id × Kind)} {U U' : Ty} {k : Kind} (h : RefSame S N Te D Γ U U' k) :
      RefSame S N Te D Γ (.SigmaType [] U) (.SigmaType [] U') (.tuple [k])
  | sigmaCons {Γ : List (Id × Kind)} {x : Id} {A A' U U' : Ty} {ps ps' : List Param} {k : Kind}
      {ks : List Kind} (h : RefSame S N Te D Γ A A' k)
      (hr : RefSame S N Te D ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)) :
      RefSame S N Te D Γ (.SigmaType (.Param x A :: ps) U) (.SigmaType (.Param x A' :: ps') U') (.tuple (k :: ks))
  | inst {Γ : List (Id × Kind)} {s : Id} {args args' : List Ty} {k : Kind} (h : D s args args' k) :
      RefSame S N Te D Γ (.ADTType s args) (.ADTType s args') k

/-- The types of `RefSame` are those of a signature with more elements and functions. -/
theorem RefSame.move {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {D : Id → List Ty → List Ty → Kind → Prop} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (_ : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}
    (h : RefSame S N Te D Γ t t' k) : RefSame (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te D Γ t t' k := by
  induction h with
  | base he => exact .base he
  | refine _ hp ih => exact .refine ih hp
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | set _ he ih => exact .set ih he
  | map _ _ he he' ih ih' => exact .map ih ih' he he'
  | sigmaLast _ ih => exact .sigmaLast ih
  | sigmaCons _ _ ih ihr => exact .sigmaCons ih ihr
  | inst h => exact .inst h

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values below the size `n` that relate and are of the types without the refinements, in variables `vars` and
`vars'`, are of the type `t` exactly where their encodings are of `t'`. -/
def SameTyped (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (n : Nat) (vars vars' : List Binding) (t t' : Ty)
    (k : Kind) : Prop :=
  ∀ v v', sizeOf v < n → Rel O P N R E T0 S k v v' → O.has_type Ps (.Env [] vars) v (erase t) = true →
    O.has_type P (.Env [] vars') v' (encTy N (erase t)) = true →
      (O.has_type Ps (.Env [] vars) v t = true ↔ O.has_type P (.Env [] vars') v' t' = true)

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hT : O.Answered) {Te : Nat → Ty → Prop}
  (hT0 : TysAt O N S.quant Te T0 [] []) {D : Id → List Ty → List Ty → Kind → Prop}
include hB hT hT0

/-- `SameTyped` for the types of `RefSame`, where it holds of the sorts of `D`. -/
theorem refSame_below {n : Nat}
    (hD : ∀ s args args' k, D s args args' k → ∀ vars vars', SameTyped O Ps P N R E T0 S n vars vars' (.ADTType s args) (.ADTType s args') k)
    {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (h : RefSame S N Te D Γ t t' k) :
    ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → SameTyped O Ps P N R E T0 S n vars vars' t t' k := by
  have hO := hB.sound
  have r0 := Inox.Bridge.resolve_empty hO
  induction h with
  | base he =>
    intro vars vars' _ v v' _ _ hv hv'
    rw [he] at hv hv'
    exact ⟨fun _ => hv', fun _ => hv⟩
  | @refine Γ t t' k x p p' _ hp ih =>
    intro vars vars' hΓ v v' hs hr hv hv'
    simp only [erase] at hv hv'
    rw [refine_iff hO hT, refine_iff hO hT, ih vars vars' (.nil _ _) v v' hs hr hv hv',
      (hB.refined _ _ _ _ _ _ hp _ _ hT0 vars vars' hΓ v v' hr).2.2]
  | tupleCons _ _ ih ihr =>
    intro vars vars' _ v v' hs hr hv hv'
    simp only [erase, erase_all, encTy, encTys] at hv hv'
    obtain ⟨w, ws, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨w', ws', rfl, h1', h2'⟩ := (tuple_cons_iff hO hT).1 hv'
    cases hr with
    | tupleCons r1 r2 =>
    have sz := tuple_size (v := w) (vs := ws)
    have a := ih vars vars' (.nil _ _) w w' (by omega) r1 h1 h1'
    have b := ihr vars vars' (.nil _ _) (.TupleV ws) (.TupleV ws') (by omega) r2 h2 h2'
    rw [tuple_cons_iff hO hT, tuple_cons_iff hO hT]
    constructor
    · rintro ⟨_, _, e, c, d⟩; cases e; exact ⟨_, _, rfl, a.1 c, b.1 d⟩
    · rintro ⟨_, _, e, c, d⟩; cases e; exact ⟨_, _, rfl, a.2 c, b.2 d⟩
  | @set Γ A A' k _ he ih =>
    intro vars vars' _ v v' hs hr hv hv'
    simp only [erase, encTy] at hv hv'
    obtain ⟨b, b', xs, xs', rfl, rfl, hx, -⟩ := rel_set_inv hr
    obtain ⟨_, _, e, h1, h2, h3⟩ := (set_typed_iff hO hT).1 hv
    cases e
    obtain ⟨_, _, e, h1', h2', h3'⟩ := (set_typed_iff hO hT).1 hv'
    cases e
    simp only [env_types, r0, erase_erase] at h1
    simp only [env_types, r0, erase_enc, erase_erase] at h1'
    have a := fun x x' (m : x ∈ xs) (m' : x' ∈ xs') r =>
      ih vars vars' (.nil _ _) x x' (Nat.lt_trans (set_size b m) hs) r (h2 x m) (h2' x' m')
    rw [set_typed_iff hO hT, set_typed_iff hO hT]
    constructor
    · rintro ⟨_, _, e, -, c, -⟩
      cases e
      refine ⟨_, _, rfl, by simp only [env_types, r0, he, h1'], fun x' m' => ?_, h3'⟩
      obtain ⟨x, m, r⟩ := hx.symm.left' x' m'
      exact (a x x' m m' r).1 (c x m)
    · rintro ⟨_, _, e, -, c, -⟩
      cases e
      refine ⟨_, _, rfl, by simp only [env_types, r0, h1], fun x m => ?_, h3⟩
      obtain ⟨x', m', r⟩ := hx.left' x m
      exact (a x x' m m' r).2 (c x' m')
  | @map Γ A A' B B' kk kv _ _ he he' ih ih' =>
    intro vars vars' _ v v' hs hr hv hv'
    simp only [erase, encTy] at hv hv'
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hx, hd, -, -⟩ := rel_map_inv hr
    obtain ⟨_, _, _, _, e, h1, i1, g, h2, h3⟩ := (map_typed_iff hO hT).1 hv
    cases e
    obtain ⟨_, _, _, _, e, h1', i1', g', h2', h3'⟩ := (map_typed_iff hO hT).1 hv'
    cases e
    simp only [env_types, r0, erase_erase] at h1 i1
    simp only [env_types, r0, erase_enc, erase_erase] at h1' i1'
    have a := fun k w k' w' (m : MapEntry.MapEntry k w ∈ xs) (m' : MapEntry.MapEntry k' w' ∈ xs') r r' =>
      And.intro (ih vars vars' (.nil _ _) k k' (Nat.lt_trans (map_size kt vt m).1 hs) r (h2 k w m).1 (h2' k' w' m').1)
        (ih' vars vars' (.nil _ _) w w' (Nat.lt_trans (map_size kt vt m).2 hs) r' (h2 k w m).2 (h2' k' w' m').2)
    have ad := ih' vars vars' (.nil _ _) d d' (Nat.lt_trans (default_size d xs kt vt) hs) hd g g'
    rw [map_typed_iff hO hT, map_typed_iff hO hT]
    constructor
    · rintro ⟨_, _, _, _, e, -, -, g, c, -⟩
      cases e
      refine ⟨_, _, _, _, rfl, by simp only [env_types, r0, he, h1'], by simp only [env_types, r0, he', i1'], ad.1 g,
        fun k' w' m' => ?_, h3'⟩
      obtain ⟨⟨k, w⟩, m, r, r'⟩ := hx.symm.left' _ m'
      have a := a k w k' w' m m' r r'
      exact ⟨a.1.1 (c k w m).1, a.2.1 (c k w m).2⟩
    · rintro ⟨_, _, _, _, e, -, -, g, c, -⟩
      cases e
      refine ⟨_, _, _, _, rfl, by simp only [env_types, r0, h1], by simp only [env_types, r0, i1], ad.2 g,
        fun k w m => ?_, h3⟩
      obtain ⟨⟨k', w'⟩, m', r, r'⟩ := hx.left' _ m
      have a := a k w k' w' m m' r r'
      exact ⟨a.1.2 (c k' w' m').1, a.2.2 (c k' w' m').2⟩
  | @sigmaLast Γ U U' k _ ih =>
    intro vars vars' hΓ v v' hs hr hv hv'
    simp only [erase, erase_params, append_types, encTy, encTys] at hv hv'
    obtain ⟨w, ws, rfl, h1, -⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨w', ws', rfl, h1', -⟩ := (tuple_cons_iff hO hT).1 hv'
    cases hr with
    | tupleCons r1 r2 =>
    cases r2
    have a := ih vars vars' hΓ w w' (Nat.lt_trans (tuple_size (vs := [])).1 hs) r1 h1 h1'
    rw [sigma_nil_typed_iff hO hT, sigma_nil_typed_iff hO hT]
    constructor
    · rintro ⟨_, e, c⟩; cases e; exact ⟨_, rfl, a.1 c⟩
    · rintro ⟨_, e, c⟩; cases e; exact ⟨_, rfl, a.2 c⟩
  | @sigmaCons Γ x A A' U U' ps ps' k ks _ _ ih ihr =>
    intro vars vars' hΓ v v' hs hr hv hv'
    simp only [erase, erase_params, append_types, encTy, encTys] at hv hv'
    obtain ⟨w, ws, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨w', ws', rfl, h1', h2'⟩ := (tuple_cons_iff hO hT).1 hv'
    cases hr with
    | tupleCons r1 r2 =>
    have sz := tuple_size (v := w) (vs := ws)
    have a := ih vars vars' hΓ w w' (by omega) r1 h1 h1'
    have e1 := erase_erase (.SigmaType ps U)
    have b := ihr _ _ (hΓ.cons (x := x) r1) (.TupleV ws) (.TupleV ws') (by omega) r2
      (by rw [has_type_vars hO hT e1 Ps _ vars]; simpa only [erase] using h2)
      (by rw [has_type_vars hO hT (by rw [erase_enc, e1]) P _ vars']; simpa only [erase, encTy] using h2')
    rw [sigma_cons_typed_iff hO hT, sigma_cons_typed_iff hO hT]
    constructor
    · rintro ⟨_, _, e, c, d⟩; cases e; exact ⟨_, _, rfl, a.1 c, b.1 d⟩
    · rintro ⟨_, _, e, c, d⟩; cases e; exact ⟨_, _, rfl, a.2 c, b.2 d⟩
  | inst h => exact fun vars vars' _ => hD _ _ _ _ h vars vars'

end

/-! ## Sorts -/

section
variable {Q : Program}

/-- The type `F` refines `B` by predicates of `H`. -/
inductive RefinesBy (H : Expr → Prop) : Ty → Ty → Prop
  | base {B : Ty} : RefinesBy H B B
  | refine {x : Id} {F B : Ty} {p : Expr} (h : RefinesBy H F B) (hp : H p) : RefinesBy H (.RefinementType x F p) B

theorem FieldEnc.refines {pred : Id → Expr → Expr → Prop} {H H' : Expr → Prop} {F F' B : Ty} (h : FieldEnc N pred F F' B)
    (hp : ∀ x p p', pred x p p' → H p ∧ H' p') : RefinesBy H F B ∧ RefinesBy H' F' (encTy N B) := by
  induction h with
  | base => exact ⟨.base, .base⟩
  | refine _ hx ih => exact ⟨.refine ih.1 (hp _ _ _ hx).1, .refine ih.2 (hp _ _ _ hx).2⟩

theorem RefinesBy.typed (hO : O.Sound) (hT : O.Answered) {H : Expr → Prop} {F B : Ty} (h : RefinesBy H F B)
    {tys : List TypeBinding} {vars : List Binding} {v : Value} (hv : O.has_type Q (.Env tys vars) v F = true) :
    O.has_type Q (.Env tys vars) v B = true := by
  induction h with
  | base => exact hv
  | refine _ _ ih => exact ih ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1

/-- A value of the type `F` of a field, at type arguments that are the same without their refinements, is of the type
at the type arguments `args` where it is of the type that `F` refines. -/
theorem field_args_iff (hO : O.Sound) (hT : O.Answered) {ok : Id → Bool} (hQ : PlainSorts O Q ok) {tps : List Id}
    {args : List Ty} {e0 : List TypeBinding} (he : ErasedAlike O (bind_types tps args []) e0) {F B : Ty}
    (h : RefinesBy (HoldsErased O Q) F B) (hB : plainTy ok (fun a => ((tps.zip args).lookup a).isSome) B = true)
    {vars : List Binding} {v : Value} (hv : O.has_type Q (.Env e0 vars) v F = true) :
    O.has_type Q (.Env (bind_types tps args []) vars) v F = true ↔
      O.has_type Q (.Env [] []) v (fieldAt tps args B) = true := by
  induction h with
  | base =>
    have t := ts_args (t2 := []) vars hB
    exact ⟨fun h => hT.detC _ _ (detC_arel hO hT hQ (hT.det hO (q := .has_type ..) h) _ (QEquiv.sq_equivalence.refl _) _
        (.inr (.has_type t))),
      fun h => hT.detC _ _ (detC_arel hO hT hQ (hT.det hO (q := .has_type ..) h) _ (QEquiv.sq_equivalence.refl _) _
        (.inr (.has_type (ts_symm t))))⟩
  | refine _ hp ih =>
    obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
    rw [refine_iff hO hT, ih hB h1]
    exact ⟨fun h => h.1, fun h => ⟨h, hT.detC _ _ ((hT.det hO (q := .holds ..) h2).of_rhs fun qa => hp _ _ he _ qa)⟩⟩

open Classical in
/-- A value of a sort at type arguments that are the same as `args` without their refinements is of the sort at `args`
where its fields are of their types. -/
theorem adt_args_iff (hO : O.Sound) (hT : O.Answered) {s : Id} {tps : List Id} {I : Option Id} (hs : SortDef Q s tps I)
    (hI : ∀ g, I = some g → InvErased O Q g) {args args0 : List Ty} (he : erase_all args0 = erase_all args)
    {vars : List Binding} {v : Value} (hv : O.has_type Q (.Env [] vars) v (.ADTType s args0) = true) :
    ∃ c tys vs ps, v = .ADTV c tys vs ∧ CtorDef Q c s ps ∧
      O.params_have_types Q (.Env (bind_types tps args0 []) []) vs ps = true ∧
      (O.has_type Q (.Env [] vars) v (.ADTType s args) = true ↔
        O.params_have_types Q (.Env (bind_types tps args []) []) vs ps = true) := by
  have r0 := Inox.Bridge.resolve_all_empty hO
  cases Q with
  | Program fs cs ss is eqs ft =>
  obtain ⟨s3, eqf, hs⟩ := hs
  have up := fun (h : O.has_type (.Program fs cs ss is eqs ft) (.Env [] vars) v (.ADTType s args) = true) => by
    have h' := h
    rwa [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h'
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
  cases v <;> simp only [Bool.false_eq_true] at hv
  next c tys vs =>
  simp only [hs, env_types, r0] at hv up
  split at hv
  swap
  · cases hv
  next c1 s2 ps hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨rfl, h0⟩, h1, h2⟩ := hv
  subst h0
  refine ⟨c, _, vs, ps, rfl, ⟨_, hc⟩, h1, fun h => ?_, fun h => hT.has_type_up hO ?_⟩
  · have := up h
    simp only [hc, Bool.and_eq_true] at this
    exact this.2.1
  · simp only [Oracle.rhsWith, hc, hs, env_types, r0, he, decide_true, Bool.true_and, Bool.and_eq_true, Oracle.answer]
    refine ⟨h, ?_⟩
    cases I with
    | none => rfl
    | some g =>
      rw [he] at h2
      exact hT.detC _ _ ((hT.det hO (q := .invariant_holds ..) h2).of_rhs
        fun qa => hI g rfl [] [] args args0 (by rw [r0, r0, he]) _ qa)

end

/-- The values of the fields of a constructor are of their types at type arguments exactly where those of the encoding
are, where this holds of each. -/
theorem fieldsRel_same (hO : O.Sound) (hT : O.Answered) {rel : Ty → Ty → Kind → Prop} {e e0 e' e0' : List TypeBinding}
    {ps ps' : List Param} {ks : List Kind} (h : FieldsRel rel ps ps' ks) {m : Nat}
    (hf : ∀ {F F' k}, rel F F' k → ∀ vars vars' v v', sizeOf v < m → Rel O P N R E T0 S k v v' →
      O.has_type Ps (.Env e0 vars) v F = true → O.has_type P (.Env e0' vars') v' F' = true →
        (O.has_type Ps (.Env e vars) v F = true ↔ O.has_type P (.Env e' vars') v' F' = true)) :
    ∀ {vs vs' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') → (∀ v ∈ vs, sizeOf v < m) →
      ∀ vars vars', O.params_have_types Ps (.Env e0 vars) vs ps = true →
        O.params_have_types P (.Env e0' vars') vs' ps' = true →
          (O.params_have_types Ps (.Env e vars) vs ps = true ↔ O.params_have_types P (.Env e' vars') vs' ps' = true) := by
  induction h with
  | nil =>
    intro _ _ hr _ _ _ _ _
    cases hr
    exact ⟨fun _ => hT.params_up hO (by simp only [Oracle.rhsWith]), fun _ => hT.params_up hO (by simp only [Oracle.rhsWith])⟩
  | @cons x x' F F' k ps ps' ks hF _ ih =>
    intro _ _ hr hs vars vars' hv hv'
    cases hr with
    | @tupleCons _ _ w w' ws ws' r1 r2 =>
    obtain ⟨_, _, q, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    cases q
    obtain ⟨_, _, q, h1', h2'⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv'
    cases q
    have a := hf hF vars vars' w w' (hs _ List.mem_cons_self) r1 h1 h1'
    have b := ih r2 (fun v hv => hs v (List.mem_cons_of_mem _ hv)) _ _ h2 h2'
    rw [params_parts hO hT, params_parts hO hT]
    constructor
    · rintro ⟨_, _, e, c, d⟩; cases e; exact ⟨_, _, rfl, a.1 c, b.1 d⟩
    · rintro ⟨_, _, e, c, d⟩; cases e; exact ⟨_, _, rfl, a.2 c, b.2 d⟩

/-- The fields of values that relate at the kind of a sort. -/
theorem rel_ctor_fields {c s : Id} {args tys tys' : List Ty} {vs vs' : List Value} {k : Kind} {ks : List Kind}
    (hk : CtorKind S c s args k ks) (hr : Rel O P N R E T0 S k (.ADTV c tys vs) (.ADTV c tys' vs')) :
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
  rcases hk with ⟨-, rfl, fs, h, rfl⟩ | ⟨fs, κs, rfl, h, rfl⟩
  · cases hr with
    | adt h' hr _ => rw [h'] at h; cases h; exact hr
  · cases hr with
    | app h' hr _ _ => rw [h'] at h; cases h; exact hr

/-- The type `F` of a field in the input and that in its encoding, `F'`, as `InstField` says, of the types of `RefSame`. -/
def SameField (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (D : Id → List Ty → List Ty → Kind → Prop)
    (pred : Kind → Id → Expr → Expr → Prop) (okS okP : Id → Bool) (tps : List Id) (args args' : List Ty)
    (F F' : Ty) (k : Kind) : Prop :=
  ∃ B, FieldEnc N (pred k) F F' B ∧ plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B = true ∧
    plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) = true ∧
      RefSame S N Te D [] (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k

/-- The sorts of `D'` at type arguments are ones of `D` whose fields are of the types of `RefSame`. -/
structure SameInsts (Ps P : Program) (S : Sig) (N : Names) (Te : Nat → Ty → Prop)
    (D D' : Id → List Ty → List Ty → Kind → Prop) (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop)
    (okS okP : Id → Bool) : Prop where
  sub : ∀ s args args' k, D' s args args' k → D s args args' k
  fields : ∀ s args args' k tps, D' s args args' k → SortDef Ps s tps (S.invs s) → ∀ c ps, CtorDef Ps c s ps →
    ∃ ps' ks, CtorDef P c s ps' ∧ CtorKind S c s args k ks ∧
      FieldsRel (SameField S N Te D' (pred s (erase_all args) tps) okS okP tps args args') ps ps' ks

/-- **The values of the sorts of `D'` that relate to typed values are of the sort exactly where their encodings are of
the encoded one.** -/
theorem sameInsts_below (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hT : O.Answered) {Te : Nat → Ty → Prop}
    (hT0 : TysAt O N S.quant Te T0 [] []) {D D' : Id → List Ty → List Ty → Kind → Prop}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {okS okP : Id → Bool}
    (hD : RefSorts O Ps P N R E T0 S Te D pred okS okP) (hD' : SameInsts Ps P S N Te D D' pred okS okP) :
    ∀ (n : Nat) s args args' k, D' s args args' k →
      ∀ vars vars', SameTyped O Ps P N R E T0 S n vars vars' (.ADTType s args) (.ADTType s args') k := by
  have hO := hB.sound
  have rs0 := Inox.Bridge.resolve_all_empty hO
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro s args args' k hs vars vars' v v' hz hr hv hv'
  have hs0 := hD'.sub _ _ _ _ hs
  obtain ⟨tps, h⟩ := hD.inst s args args' k hs0
  have a0 : erase_all (erase_all args) = erase_all args := erase_all_erase_all _
  have eS : ErasedAlike O (bind_types tps args []) (bind_types tps (erase_all args) []) :=
    erasedAlike_bind hO tps _ _ (by rw [rs0, rs0, a0])
  have eP : ErasedAlike O (bind_types tps args' []) (bind_types tps (encTys N (erase_all args)) []) :=
    erasedAlike_bind hO tps _ _ (by rw [rs0, rs0, h.erased, erase_all_enc, a0])
  have l0 : (erase_all args).length = tps.length := by rw [length_erase_all, h.len]
  simp only [erase, encTy] at hv hv'
  obtain ⟨_, _, i1, i2, -⟩ := hD.sortsS s h.fineS
  obtain ⟨_, _, j1, j2, -⟩ := hD.sortsP s h.fineP
  obtain ⟨c, tys, vs, ps, rfl, hc, p1, e1⟩ := adt_args_iff hO hT h.sortS
    (fun g hg => i2 g ((sortDef_eq i1 h.sortS).2.trans hg)) a0 hv
  obtain ⟨c', tys', vs', ps', rfl, hc', p2, e2⟩ := adt_args_iff hO hT h.sortP
    (fun g hg => j2 g ((sortDef_eq j1 h.sortP).2.trans hg))
    (by rw [h.erased, erase_all_enc, a0] : erase_all (encTys N (erase_all args)) = erase_all args') hv'
  obtain ⟨ps2, ks, hc2, hk, hF⟩ := hD'.fields s args args' k tps hs h.sortS c ps hc
  have ec : c = c' := by
    rcases hk with ⟨-, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hr <;> rfl
  subst ec
  cases hc'.eq hc2
  rw [e1, e2]
  refine fieldsRel_same hO hT hF (m := n) (fun {F F' k'} ⟨B, f1, f2, f3, f4⟩ vars vars' w w' hw hr hv hv' => ?_)
    (rel_ctor_fields hk hr) (fun w hw => ?_) _ _ p1 p2
  · obtain ⟨g1, g2⟩ := f1.refines (H := HoldsErased O Ps) (H' := HoldsErased O P)
      fun x p p' hx => hD.moves s args args' k tps hs0 h.sortS k' x p p' hx
    obtain ⟨eB, e⟩ := fieldEnc_erase (tps := tps) a0 f1
    have e0 : erase (fieldAt tps (erase_all args) B) = fieldAt tps (erase_all args) B := by rw [← e, erase_erase]
    have eA : erase (fieldAt tps args B) = fieldAt tps (erase_all args) B := by
      have := eS.resolve hO B
      rwa [resolve_field hO h.len eB, resolve_field hO l0 eB, e0] at this
    rw [field_args_iff hO hT hD.sortsS.plain eS g1 f2 hv, field_args_iff hO hT hD.sortsP.plain eP g2 f3 hv']
    refine refSame_below hB hT hT0 ih f4 [] [] (.nil _ _) w w' hw hr ?_ ?_
    · rw [eA, ← (field_typing hO hT l0 eB e0 Ps vars w).1]; exact g1.typed hO hT hv
    · rw [eA, ← (field_typing_enc hO hT l0 eB e0 P vars' w').1]; exact g2.typed hO hT hv'
  · have := List.sizeOf_lt_of_mem hw
    simp at hz
    omega

/-- `SameTyped` of the types of `RefSame`, at any size. -/
theorem refSame_iff (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hT : O.Answered) {Te : Nat → Ty → Prop}
    (hT0 : TysAt O N S.quant Te T0 [] []) {D D' : Id → List Ty → List Ty → Kind → Prop}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {okS okP : Id → Bool}
    (hD : RefSorts O Ps P N R E T0 S Te D pred okS okP) (hD' : SameInsts Ps P S N Te D D' pred okS okP)
    {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (h : RefSame S N Te D' Γ t t' k) {vars vars' : List Binding}
    (hΓ : RelEnv O P N R E T0 S Γ vars vars') {v v' : Value} (hr : Rel O P N R E T0 S k v v')
    (hv : O.has_type Ps (.Env [] vars) v (erase t) = true)
    (hv' : O.has_type P (.Env [] vars') v' (encTy N (erase t)) = true) :
    O.has_type Ps (.Env [] vars) v t = true ↔ O.has_type P (.Env [] vars') v' t' = true :=
  refSame_below hB hT hT0 (sameInsts_below hB hT hT0 hD hD' (sizeOf v + 1)) h vars vars' hΓ v v' (Nat.lt_succ_self _)
    hr hv hv'

end Inox.Encoded
