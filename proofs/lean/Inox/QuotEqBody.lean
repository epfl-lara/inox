/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QuotPremises
public import Inox.Quotient.EqBody
import all Inox.Semantics

@[expose] public section

/-!
# The premises of the sorts with an equality, from equalities that are formulas over scalar fields

A sort with an equality `f` has the shape of `QuotShape` where its only constructor has one field, of a
sort whose only constructor has fields of integers or Booleans, and `f` has two parameters and a body
that is a formula over these fields (`Inox.Quotient.FunOk`), the same in both programs, that is decided
to be reflexive, symmetric and transitive. The values that relate at such a sort are then of that
constructor of fields that are the same on both sides (`rel_quot`), and `quotPremises_of_shapes` gives
`QuotPremises` where every sort with an equality has that shape: the laws come from the decision, and
both programs compare by the same formula at the same fields.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags
open Inox.Quotient (EqForm KindsOf QuotOf EqLaws FunOk fieldVals funOk_form funOk_laws veq_quot_pos Ev)

/-- The kind of the values of a scalar field. -/
def scalarKind : Kind → Option Inox.Quotient.Kind
  | .int => some .int
  | .bool => some .bool
  | _ => none

/-- The sort `s` with the equality `f` is a quotient of a constructor of scalar fields: its only
constructor `cq` has one field, of the sort `p` whose only constructor `c` has the fields `fsP` of the
kinds `ks`, and `f` is the same formula `φ` over these fields in both programs, decided to be an
equivalence. -/
def QuotShape (S : Sig) (Ps P : Program) (s f : Id) : Prop :=
  ∃ (cq fq p c : Id) (fsP : List (Id × Kind)) (ks : List Inox.Quotient.Kind) (φ : EqForm),
    (∀ c' fs, S.ctors c' = some (s, fs) → c' = cq ∧ fs = [(fq, .adt p)]) ∧
    (∀ c' fs, S.ctors c' = some (p, fs) → c' = c ∧ fs = fsP) ∧ S.ctors c = some (p, fsP) ∧
    fsP.mapM (fun q => scalarKind q.2) = some ks ∧
    FunOk Ps f (fsP.map Prod.fst) ks φ ∧ FunOk P f (fsP.map Prod.fst) ks φ

theorem paramNames_eq : ∀ ps : List Param, paramNames ps = param_ids ps
  | [] => rfl
  | .Param _ _ :: ps => by simp only [paramNames, param_ids, paramNames_eq ps]

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- Values that relate at scalar fields are the same, of the kinds of the fields. -/
theorem rel_scalars : ∀ {fs : List (Id × Kind)} {ks : List Inox.Quotient.Kind} {xs xs' : List Value},
    fs.mapM (fun q => scalarKind q.2) = some ks →
    Rel O P N R E T0 S (.tuple (fs.map Prod.snd)) (.TupleV xs) (.TupleV xs') → xs' = xs ∧ KindsOf ks xs
  | [], ks, xs, xs', hm, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    cases h
    exact ⟨rfl, rfl, fun i h => absurd h (by simp)⟩
  | (n, k) :: fs, ks, xs, xs', hm, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at hm
    cases hk : scalarKind k with
    | none => simp [hk] at hm
    | some k' =>
      cases hr : fs.mapM (fun q => scalarKind q.2) with
      | none => simp [hk, hr] at hm
      | some ks' =>
        simp only [hk, hr, Option.bind_some, Option.some.injEq] at hm
        subst hm
        simp only [List.map_cons] at h
        cases h with
        | tupleCons h1 h2 =>
          obtain ⟨e, hl, hks⟩ := rel_scalars hr h2
          subst e
          refine ⟨?_, by simp [hl], fun i hi => ?_⟩
          · cases k <;> simp only [scalarKind, reduceCtorEq] at hk <;> cases h1 <;> rfl
          · cases i with
            | zero =>
              cases k <;> simp only [scalarKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
                cases h1 <;> rfl
            | succ i => simpa using hks i (by simpa using hi)

/-- The values that relate at a sort of the shape of `QuotShape` are of its constructor, with a
representation of the same fields on both sides. -/
theorem rel_quot {s cq fq p c : Id} {fsP : List (Id × Kind)} {ks : List Inox.Quotient.Kind}
    (h1 : ∀ c' fs, S.ctors c' = some (s, fs) → c' = cq ∧ fs = [(fq, .adt p)])
    (h2 : ∀ c' fs, S.ctors c' = some (p, fs) → c' = c ∧ fs = fsP)
    (hk : fsP.mapM (fun q => scalarKind q.2) = some ks) {a a' : Value}
    (h : Rel O P N R E T0 S (.adt s) a a') :
    ∃ tq tq' t t' xs, a = .ADTV cq tq [.ADTV c t xs] ∧ a' = .ADTV cq tq' [.ADTV c t' xs] ∧
      S.ctors cq = some (s, [(fq, .adt p)]) ∧ S.ctors c = some (p, fsP) ∧ KindsOf ks xs := by
  cases h with
  | adt hc hr _ =>
    rename_i c1 fs tps tps' vs vs'
    obtain ⟨rfl, rfl⟩ := h1 _ _ hc
    simp only [List.map_cons, List.map_nil] at hr
    cases hr with
    | tupleCons hv hn =>
      cases hn
      cases hv with
      | adt hc' hr' _ =>
        obtain ⟨rfl, rfl⟩ := h2 _ _ hc'
        obtain ⟨rfl, hks⟩ := rel_scalars hk hr'
        exact ⟨_, _, _, _, _, rfl, rfl, hc, hc', hks⟩

end

/-- The equality of the sort of a constructor of a program, from the sort that it has there. -/
theorem sortEq_of_ctorIn {I Q : Id → Option Id} {c s : Id} {fs : List (Id × Kind)} {P : Program}
    (h : CtorIn I c s fs P Q) : sort_equality P c = Q s := by
  cases P with
  | Program fns cs ss is eqm ft =>
    obtain ⟨params, tps, h1, -, h3⟩ := h
    simp only [sort_equality, h1, h3]

/-- The fields of a constructor of a program, from those that it has there. -/
theorem ctor_of_ctorIn {I Q : Id → Option Id} {c s : Id} {fs : List (Id × Kind)} {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    {ft : FunctionTypes} (h : CtorIn I c s fs (.Program fns cs ss is eqm ft) Q) :
    ∃ params, lookup_ctor cs c = .Ok (.Constructor c s params) ∧ param_ids params = fs.map Prod.fst := by
  obtain ⟨params, tps, h1, h2, -⟩ := h
  exact ⟨params, h1, (paramNames_eq params) ▸ h2⟩

/-- The values of the sorts with an equality: those that relate there, at any relations of
elements. -/
def QuotV (O : Oracle) (P : Program) (N : Names) (T0 : Nat → Ty) (S : Sig) (s : Id) (a : Value) : Prop :=
  ∃ (R : Nat → Value → Value → Prop) (E : Nat → Value → Value → Bool) (a' : Value),
    Rel O P N R E T0 S (.adt s) a a'

section
variable {O : Oracle} (hO : O.SoundRest) {Ps P : Program} {N : Names} {T0 : Nat → Ty} {S : Sig}
  (hsh : ∀ s f, S.eqs s = some f → QuotShape S Ps P s f)
  (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
  (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs)
include hO hsh cS cP

open Classical in
/-- Two values that relate at a sort with an equality compare as the formula of the equality at their
fields, in both programs, with any fuel. -/
theorem quot_form {s f : Id} (hs : S.eqs s = some f) :
    ∃ (c : Id) (ks : List Inox.Quotient.Kind) (φ : EqForm), EqLaws O Ps (QuotOf Ps f c ks) ∧
      ∀ {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {R' : Nat → Value → Value → Prop}
        {E' : Nat → Value → Value → Bool} {a a' b b' : Value},
        Rel O P N R E T0 S (.adt s) a a' → Rel O P N R' E' T0 S (.adt s) b b' →
        QuotOf Ps f c ks a ∧ QuotOf Ps f c ks b ∧
        ∃ xs ys, ∀ {n : Int}, 0 < n →
          O.value_eq Ps n a b = .Ok (φ.eval (fieldVals xs ys)) ∧
          O.value_eq P n a' b' = .Ok (φ.eval (fieldVals xs ys)) := by
  obtain ⟨cq, fq, p, c, fsP, ks, φ, h1, h2, hc, hk, hfs, hfp⟩ := hsh s f hs
  refine ⟨c, ks, φ, ?_, fun {R E R' E' a a' b b'} ha hb => ?_⟩
  · cases Ps with
    | Program fns cs ss is eqm ft =>
      obtain ⟨params, hl, hn⟩ := ctor_of_ctorIn (cS c p fsP hc)
      rw [← hn] at hfs
      exact funOk_laws hO hl hfs
  · obtain ⟨tq, tq', t, t', xs, rfl, rfl, hcq, -, hx⟩ := rel_quot h1 h2 hk ha
    obtain ⟨uq, uq', u, u', ys, rfl, rfl, -, -, hy⟩ := rel_quot h1 h2 hk hb
    have eS : sort_equality Ps cq = some f := (sortEq_of_ctorIn (cS _ _ _ hcq)).trans hs
    have eP : sort_equality P cq = some f := (sortEq_of_ctorIn (cP _ _ _ hcq)).trans hs
    refine ⟨⟨cq, tq, t, xs, rfl, eS, hx⟩, ⟨cq, uq, u, ys, rfl, eS, hy⟩, xs, ys, fun {n} hn => ⟨?_, ?_⟩⟩
    · cases Ps with
      | Program fns cs ss is eqm ft =>
        obtain ⟨params, hl, hn'⟩ := ctor_of_ctorIn (cS c p fsP hc)
        rw [← hn'] at hfs
        exact (funOk_form hO hl hfs).2.2.2.2 eS hx hy hn
    · cases P with
      | Program fns cs ss is eqm ft =>
        obtain ⟨params, hl, hn'⟩ := ctor_of_ctorIn (cP c p fsP hc)
        rw [← hn'] at hfp
        exact (funOk_form hO hl hfp).2.2.2.2 eP hx hy hn

open Classical in
/-- The premises of the sorts with an equality, where each is a quotient of a constructor of scalar
fields by a decided formula (`QuotShape`). -/
theorem quotPremises_of_shapes {κ : Nat → Kind} : QuotPremises O Ps P N T0 S κ (QuotV O P N T0 S) where
  dom _ _ _ _ a' h := ⟨_, _, a', h⟩
  total s hs a b ha hb := by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨c, ks, φ, hL, hF⟩ := quot_form hO hsh cS cP hf
    obtain ⟨R, E, a', ha⟩ := ha
    obtain ⟨R', E', b', hb⟩ := hb
    exact hL.total a b (hF ha hb).1 (hF ha hb).2.1
  refl s hs a ha := by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨c, ks, φ, hL, hF⟩ := quot_form hO hsh cS cP hf
    obtain ⟨R, E, a', ha⟩ := ha
    exact hL.refl a (hF ha ha).1
  symm s hs a b ha hb := by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨c, ks, φ, hL, hF⟩ := quot_form hO hsh cS cP hf
    obtain ⟨R, E, a', ha⟩ := ha
    obtain ⟨R', E', b', hb⟩ := hb
    exact hL.symm a b (hF ha hb).1 (hF ha hb).2.1
  trans s hs a b d ha hb hd := by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨c, ks, φ, hL, hF⟩ := quot_form hO hsh cS cP hf
    obtain ⟨R, E, a', ha⟩ := ha
    obtain ⟨R', E', b', hb⟩ := hb
    obtain ⟨R'', E'', d', hd⟩ := hd
    exact hL.trans a b d (hF ha hb).1 (hF ha hb).2.1 (hF hd hd).1
  same _ s hs a a' b b' ha hb r := by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨c, ks, φ, -, hF⟩ := quot_form hO hsh cS cP hf
    obtain ⟨-, -, xs, ys, hv⟩ := hF ha hb
    have e1 : Ev (fun m => O.value_eq Ps m a b) (φ.eval (fieldVals xs ys)) :=
      ⟨1, fun m hm => (hv (n := m) (by omega)).1⟩
    have e2 : Ev (fun m => O.value_eq P m a' b') (φ.eval (fieldVals xs ys)) :=
      ⟨1, fun m hm => (hv (n := m) (by omega)).2⟩
    constructor
    · intro h; rw [Inox.Quotient.Ev.unique h e1]; exact e2
    · intro h; rw [Inox.Quotient.Ev.unique h e2]; exact e1
  fuel _ s hs _ _ _ a a' b b' m r ha hb h := by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨c, ks, φ, -, hF⟩ := quot_form hO hsh cS cP hf
    obtain ⟨qa, qb, xs, ys, hv⟩ := hF ha hb
    obtain ⟨cq, tq, t, xs', rfl, eS, -⟩ := qa
    obtain ⟨dq, uq, u, ys', rfl, -, -⟩ := qb
    have hm := veq_quot_pos hO eS h
    rw [(hv hm).1] at h
    cases h
    exact (hv hm).2

end

end Inox.Encoded
