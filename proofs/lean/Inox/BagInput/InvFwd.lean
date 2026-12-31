/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Functions
public import Inox.CoverageMove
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
# Datatypes that hold functions, with invariants and refined fields

An invariant of a datatype whose fields hold functions, and the predicates that refine the types of these
fields, may apply the functions, so that they needn't have a truth, nor have one where their encodings do.
Where the variables of the input are functions, it is enough that they hold of the encodings of the
values of which they hold (`PredsFwd`, `InvFwd`), as the encoded propositions of the input do of its
solutions (`encodes_truth`).

`sortInvCheck` decides that a sort whose fields hold functions is encoded this way.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- What the encoder makes of a term holds where the term does. -/
theorem holds_fwd (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hW : OneWay O Ps P N R E T0 S)
    (hpe : partialFns P = partialFns Ps) (hsk : partialFns P = true → S.skips = true)
    (hR : O.Respects) (hTW : O.Answered) {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind}
    {p p' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te cl Γ p p' k u)
    (hcl : S.asms = true → cl = true) (hk : TruthKind k p u cl) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    (hp : O.holds Ps env p = true) : O.holds P env' p' = true := by
  obtain ⟨n, hn⟩ := Inox.Complete.ftruth_of_detC_holds hB.sound hR hTW
    (hTW.true_detC (.holds Ps env p) (by simp [Question.IsExt]) hp)
  obtain ⟨m, hm⟩ := encodes_truth hB hSo hF hW (ext_alike hB hSo hF) hpe hsk h hcl hk hT hΓ hn
  exact (Inox.Truth.ftruth_holds hB.sound hTW (hm m (Int.le_refl m))).2

/-- An invariant holds of a value exactly where its call on it does. -/
theorem inv_iff_holds (hTW : O.Answered) (Q : Program) (g : Id) (tps : List Ty)
    (tenv : List TypeBinding) (v : Value) (x : Id) :
    O.invariant_holds Q g tps tenv v = true ↔
      O.holds Q (.Env tenv [.Binding x v]) (invCall g tps x) = true :=
  ⟨fun h => hTW.detC _ _ ((hTW.true_detC (.invariant_holds Q g tps tenv v) (by simp [Question.IsExt]) h).of_rhs
      fun qa => (rhs_inv Q g tps tenv v x qa).symm),
    fun h => hTW.detC _ _ ((hTW.true_detC (.holds Q (.Env tenv [.Binding x v]) (invCall g tps x))
      (by simp [Question.IsExt]) h).of_rhs fun qa => rhs_inv Q g tps tenv v x qa)⟩

/-- `x` alone is of the kind `k` in environments that give it values that relate. -/
theorem rel_binding {x : Id} {k : Kind} {v v' : Value} (hv : Rel O P N R E T0 S k v v')
    (tys tys' : List TypeBinding) (vars vars' : List Binding) :
    ∀ y ky, [(x, k)].lookup y = some ky →
      ∃ w w', lookup_var (env_vars (.Env tys (.Binding x v :: vars))) y = .Ok w ∧
        lookup_var (env_vars (.Env tys' (.Binding x v' :: vars'))) y = .Ok w' ∧
          Rel O P N R E T0 S ky w w' := by
  intro y ky hy
  simp only [List.lookup_cons, List.lookup_nil] at hy
  split at hy
  · next e =>
    have e := eq_of_beq e
    cases hy
    exact ⟨v, v', by simp [env_vars, lookup_var, e], by simp [env_vars, lookup_var, e], hv⟩
  · cases hy

end

end Inox.Encoded

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## The check -/

/-- Whether the term `p`, on the variables `Γ` of their kinds, is encoded as `p'` for the signature of the
coverage, in the types of elements `Te`. -/
def termsCheck (C : Coverage) (Te : Types) (Γ : List (Id × Kind)) (p p' : Expr) : Bool :=
  let K := Input.kindOf C.kinds C.sig ⟨Te, []⟩
  encodesCheck C.names C.sig Te K C.sig.asms Γ p p' (truthKind (K Γ p) p false C.sig.asms) false

/-- Whether the term `p`, on the variable `x` of the kind `k`, is encoded as `p'` for the signature of the
coverage, in the types of elements `Te`. -/
def termCheck (C : Coverage) (Te : Types) (k : Kind) (x : Id) (p p' : Expr) : Bool :=
  termsCheck C Te [(x, k)] p p'

/-- Whether the invariants of the sorts `C.fnSorts` are encoded. -/
def invsFwdCheck (C : Coverage) : Bool :=
  C.fnSorts.all fun (s, args, k) => match C.sig.invs.lookup s with
    | some g => termCheck C C.elems k "x" (invCall g args "x") (invCall g (encTys C.names args) "x")
    | none => true

/-- Whether the predicates `refs` are encoded, where the types of the elements of bags in terms of the type
parameters are, at the type arguments, those of the coverage. -/
def refsFwdCheck (C : Coverage) (refs : List SortRefs) : Bool :=
  refs.all fun (_, args, tps, L, rs) => rs.isEmpty || args.length == tps.length && noBags C.names args &&
    L.all (fun (i, V) => tyEq (erase V) V && C.elems.any fun (j, T) => j == i && tyEq (fieldAt tps args V) T) &&
    rs.all fun (k, x, p, p') => termCheck C L k x p p'

/-- Whether the sort `e` at type arguments is as `DataSortsInv` takes it, with fields of types that `base`
accepts and of the sorts `F`, or that refine such types by predicates of `refs`. -/
def sortInvCheck (C : Coverage) (refs : List SortRefs) (base : Ty → Kind → Bool) (Ps P : Program)
    (F : List (Id × List Ty × Kind)) (e : Id × List Ty × Kind) : Bool :=
  Inox.Lowered.closedTys e.2.1 && match sortDefCheck Ps P (C.sig.invs.lookup e.1) e.1 with
    | some d => sortFieldsCheck C.names C.sig refs (dataCheck base F) [(e.1, d)] e
    | none => false

/-- The predicates of the types of the fields of the sorts `C.fnSorts`, which the coverage doesn't have, with
the types of the elements of bags in terms of the type parameters of the sorts. -/
def fnRefs (C : Coverage) (Ps P : Program) : List SortRefs :=
  C.fnSorts.filterMap fun (s, args, k) => match sortDefCheck Ps P (C.sig.invs.lookup s) s with
    | some (tps, ctors) =>
      let rs := ctors.flatMap fun (c, ps, ps') =>
        ((ps.zip ps').zip ((ctorKinds C.sig c s args k).getD [])).flatMap fun ((p, p'), k) =>
          fieldRefs k (Typing.paramTy p) (Typing.paramTy p')
      let own := tps.map Ty.TypeParameter ++ C.elems.map (·.2)
      if rs.isEmpty then none else
        some (s, args, tps, own.filterMap fun V =>
          (C.elems.find? fun p => tyEq (fieldAt tps args V) p.2).map (·.1, V), rs)
    | none => none

theorem sortInvCheck_sound {O : Oracle} (hO : O.Sound) {C : Coverage} {refs : List SortRefs}
    {base : Ty → Kind → Bool} {B : Ty → Kind → Prop} {Ps P : Program}
    (h0 : ∀ t k, base t k = true → B t k) {F : List (Id × List Ty × Kind)}
    (h : ∀ e ∈ F, sortInvCheck C refs base Ps P F e = true) :
    DataSortsInv O Ps P C.sig.sig C.names
      (fun s args tps k x p p' => (k, x, p, p') ∈ refsFor refs s args tps) B
      (fun s args k => (s, args, k) ∈ F) := by
  intro s args k hF
  have h := h _ hF
  simp only [sortInvCheck, Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  split at h
  · next d hd =>
    obtain ⟨he, tps, hE⟩ := sortFieldsCheck_sound
      (field' := DataTy B (fun s args k => (s, args, k) ∈ F))
      (fun _ _ h => dataCheck_sound h0 _ (Nat.lt_succ_self _) h) hd h
    refine ⟨he, fun tys => Inox.Lowered.resolve_closed hO tys (t := .ADTType s args)
      (by simp only [Inox.Lowered.closedTy]; exact hc), tps, ?_⟩
    refine ⟨hE.len, hE.noBag, hE.kind, hE.sortS, hE.sortP, fun c ps hc => ?_, hE.ctorP⟩
    obtain ⟨ps', ks, e1, e2, e3⟩ := hE.ctorS c ps hc
    exact ⟨ps', ks, e1, e2, e3.mono_field fun T k h => ⟨h.1, h.2.1⟩⟩
  · cases h

theorem _root_.Inox.Encoded.DataSortsInv.move {O : Oracle} {Ps P : Program} {S : Sig} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    {N : Names} {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {B : Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop} (h : DataSortsInv O Ps P S N pred B D) :
    DataSortsInv O Ps P (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N pred B D := by
  intro s args k hd
  obtain ⟨h1, h3, tps, hE⟩ := h s args k hd
  exact ⟨h1, h3, tps, hE.len, hE.noBag, hE.kind, hE.sortS, hE.sortP, hE.ctorS, hE.ctorP⟩

section
variable {O : Oracle} {C : Coverage} {Ps P : Program} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) (hok : C.Ok)
  (hfa : AtsOk C) (hF : Funs O Ps P C.names (elemsAt C) (sigOf C))
  (hW : OneWay O Ps P C.names R E (elemsAt C) (sigOf C))
  (hpe : partialFns P = partialFns Ps) (hsk : partialFns P = true → C.sig.skips = true)
  (hR : O.Respects) (hTW : O.Answered)
include hB hok hfa hF hW hpe hsk hR hTW

/-- A term that `termsCheck` accepts holds in an environment whose variables have values that relate to those
of an environment where it holds. -/
theorem termsCheck_fwd {Te : Types} {Γ : List (Id × Kind)} {p p' : Expr} (h : termsCheck C Te Γ p p' = true)
    {env env' : Env} (hT : TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) (env_types env) (env_types env'))
    (hΓ : ∀ y ky, Γ.lookup y = some ky → ∃ w w', lookup_var (env_vars env) y = .Ok w ∧
      lookup_var (env_vars env') y = .Ok w' ∧ Rel O P C.names R E (elemsAt C) (sigOf C) ky w w')
    (hp : O.holds Ps env p = true) : O.holds P env' p' = true :=
  holds_fwd hB (sigOk_sound hok.1) hF hW hpe hsk hR hTW
    ((encodesCheck_sound h).move (sigOf_extends hfa)) (fun h => h) (truthKind_ok _ _ _ _) hT hΓ hp

/-- A term that `termCheck` accepts holds of the encodings of the values of which it holds. -/
theorem termCheck_fwd {Te : Types} {k : Kind} {x : Id} {p p' : Expr} (h : termCheck C Te k x p p' = true)
    {tys tys' : List TypeBinding} (hT : TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
    (vars vars' : List Binding) {v v' : Value} (hv : Rel O P C.names R E (elemsAt C) (sigOf C) k v v')
    (hp : O.holds Ps (.Env tys (.Binding x v :: vars)) p = true) :
    O.holds P (.Env tys' (.Binding x v' :: vars')) p' = true :=
  holds_fwd (env := .Env tys (.Binding x v :: vars)) (env' := .Env tys' (.Binding x v' :: vars')) hB
    (sigOk_sound hok.1) hF hW hpe hsk hR hTW
    ((encodesCheck_sound h).move (sigOf_extends hfa)) (fun h => h) (truthKind_ok _ _ _ _) hT
    (rel_binding hv _ _ _ _) hp

theorem invsFwd_of_check (h : invsFwdCheck C = true)
    (hT : TysAt O C.names (sigOf C).quant (TeOf C.elems) (elemsAt C) [] []) {s : Id} {args : List Ty} {k : Kind}
    (hs : (s, args, k) ∈ C.fnSorts) : InvFwd O Ps P C.names R E (elemsAt C) (sigOf C) s args k := by
  intro g hg v v' hv hi
  have h := List.all_eq_true.1 h _ hs
  have hg : C.sig.invs.lookup s = some g := hg
  simp only [hg] at h
  exact (inv_iff_holds hTW _ _ _ _ _ "x").2 (termCheck_fwd hB hok hfa hF hW hpe hsk hR hTW h hT [] [] hv
    ((inv_iff_holds hTW _ _ _ _ _ "x").1 hi))

theorem predsFwd_of_check {refs : List SortRefs} (h : refsFwdCheck C refs = true)
    (hT : TysAt O C.names (fun _ => true) (TeOf C.elems) (elemsAt C) [] []) {s : Id} {args : List Ty} {tps : List Id} :
    PredsFwd O Ps P C.names R E (elemsAt C) (sigOf C)
      (fun k x p p' => (k, x, p, p') ∈ refsFor refs s args tps) (bind_types tps args [])
      (bind_types tps (encTys C.names args) []) := by
  intro k x p p' hr vars vars' v v' hv hp
  obtain ⟨L, rs, hm, hr⟩ := refsFor_mem hr
  have h := List.all_eq_true.1 h _ hm
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with h | ⟨⟨⟨hl, hn⟩, hL⟩, h⟩
  · rw [h] at hr; cases hr
  refine termCheck_fwd hB hok hfa hF hW hpe hsk hR hTW (h _ hr)
    (.exact hB.sound hB.erased (fun i V hV => ?_) ((TysRel.nil C.names).bind tps hn)) vars vars' hv hp
  obtain ⟨h1, h2⟩ := hL _ hV
  obtain ⟨⟨j, T⟩, hj, h2⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨rfl, h3⟩ := h2
  rw [resolve_field hB.sound hl (tyEq_eq h1), tyEq_eq h3, ← hT.2.2.2 _ _ hj rfl, Inox.Bridge.resolve_empty hB.sound]

end

end Inox.BagInput
