/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Input
public import Inox.BagInput.Typed
public import Inox.ExactEq
public import Inox.CountsEnc
public import Inox.QuotsCheck
public import Inox.BagInput.KeysCheck
public import Inox.ErasedEval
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
# The input with bags and its encoding: the definitions of both programs

`Coverage.encoded` assumes that the programs of the input with bags and of the encoded input define
the constructors, the sorts and the functions of the signature of the coverage as it reads them (`Inox.Encoded.Base`, `Coverage.FunsIn`). The checks of this file decide
these hypotheses of the programs of two inputs that are read (`InputRead.program`):

* `ctorsIn` and `sortsIn`: each constructor and each sort of the signature is one of the program,
  with the same fields (`ctors_of`, `pctors_of`, `sorts_of`);
* `funsCheck`: each function of the signature is defined in the input with its body in the
  coverage, and in the encoded input with its encoded body; the types of the elements of bags in
  its body resolve to those of the elements, where its type parameters are bound to types that
  resolve to the types it is called at (`resolvesTo`, `funsIn_of`). The coverage has no
  uninterpreted functions: the theorems on the input are about any of their interpretations,
  which the encoded input would need the encodings of.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-! ## Constructors and sorts -/

/-- The program of `R` has the constructor `c` of the sort `s`, with fields named as `fs`, of a sort
with the invariant that `I` gives and the equality that `F` gives (`Inox.Encoded.CtorIn`). -/
def ctorIn (I F : Id → Option Id) (R : InputRead) (c s : Id) (fs : List (Id × Kind)) : Bool :=
  match lookup_ctor R.ctors c, lookup_sort R.sorts s with
  | .Ok (.Constructor c' s' params), .Ok (.Sort s'' _ inv q) =>
    decide (inv = I s) && decide (q = F s) && decide (c' = c) && decide (s' = s) && decide (s'' = s) &&
      decide (paramNames params = fs.map Prod.fst)
  | _, _ => false

theorem ctorIn_sound {I F : Id → Option Id} {R : InputRead} {c s : Id} {fs : List (Id × Kind)}
    (h : ctorIn I F R c s fs = true) : CtorIn I c s fs R.program F := by
  unfold ctorIn at h
  split at h
  · next c' s' params s'' tps inv q hc hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hp⟩ := h
    exact ⟨params, tps, hc, hp, hs⟩
  · cases h

/-- Each constructor of the signature is one of the program of `R` (`ctorIn`): those without type
parameters of a sort with the equality of the signature (`CSig.eqs`), which the encoded program keeps
with the sort, and those with type parameters of a sort without an equality. -/
def ctorsIn (S : CSig) (R : InputRead) : Bool :=
  S.ctors.all (fun (c, s, fs) => ctorIn S.sig.invs S.sig.eqs R c s fs) &&
    S.pctors.all fun (c, s, fs) => ctorIn S.sig.invs (fun _ => none) R c s fs

theorem ctors_of {S : CSig} {R : InputRead} (h : ctorsIn S R = true) :
    ∀ c s fs, S.sig.ctors c = some (s, fs) → CtorIn S.sig.invs c s fs R.program S.sig.eqs := by
  intro c s fs hc
  simp only [ctorsIn, Bool.and_eq_true] at h
  exact ctorIn_sound (List.all_eq_true.1 h.1 _ (mem_of_lookup hc))

theorem pctors_of {S : CSig} {R : InputRead} (h : ctorsIn S R = true) :
    ∀ c s fs, S.sig.pctors c = some (s, fs) → CtorIn S.sig.invs c s fs R.program := by
  intro c s fs hc
  simp only [ctorsIn, Bool.and_eq_true] at h
  exact ctorIn_sound (List.all_eq_true.1 h.2 _ (mem_of_lookup hc))

/-- The constructors of the sorts of `foOf` have no functions in their fields (`Inox.Encoded.Sig.fo`),
and the sorts with an equality (`CSig.eqs`) are of `foOf` (`quotFo_of`). -/
def foCtors (S : CSig) : Bool :=
  (S.allCtors.all fun (_, s, fs) => !foOf S s ||
    foKinds (foOf S) (fs.map Prod.snd) && elemsFos S.sig.foElem (fs.map Prod.snd)) &&
  S.eqs.all fun (s, _) => foOf S s

theorem fo_of {S : CSig} (h : foCtors S = true) : S.sig.fo (foOf S) := by
  replace h := ((Bool.and_eq_true _ _).mp h).1
  have key : ∀ c s fs, (c, s, fs) ∈ S.allCtors → foOf S s = true →
      foKinds (foOf S) (fs.map Prod.snd) = true ∧ elemsFos S.sig.foElem (fs.map Prod.snd) = true := by
    intro c s fs hmem hs
    have h := List.all_eq_true.1 h _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
    rw [hs] at h
    simpa using h
  exact ⟨fun c s fs hc => key c s fs (List.mem_append_left _ (mem_of_lookup hc)),
    fun c s fs hc => key c s fs (List.mem_append_right _ (mem_of_lookup hc))⟩

/-- The kind of the type parameters of sorts and the sorts at type arguments have no functions
(`Inox.Encoded.Sig.ParamFo`). -/
def paramFo (S : CSig) : Bool :=
  foKind (foOf S) S.sig.paramKind && S.sorts.all fun e => foOf S e.1
/-- The sorts with an equality have no functions in them (`base_exists`). -/
theorem quotFo_of {S : CSig} (h : foCtors S = true) : ∀ s, S.sig.eqs s ≠ none → Fo S.sig (.adt s) := by
  intro s hs
  cases hf : S.eqs.lookup s with
  | none => exact absurd hf hs
  | some f =>
    have h2 := List.all_eq_true.1 ((Bool.and_eq_true _ _).mp h).2 _ (mem_of_lookup hf)
    exact ⟨foOf S, fo_of h, h2, by simp [elemsFo]⟩

/-- The sorts without bags in them: those of no constructor of the signature, and those that
`nbSorts` keeps. -/
def nbOf (S : CSig) (s : Id) : Bool :=
  !S.allCtors.any (fun e => e.2.1 == s) || (nbSorts S).contains s

/-- The constructors of the sorts of `nbOf` have no bags in their fields (`Inox.Encoded.Sig.nb`). -/
def nbCheck (S : CSig) : Bool :=
  S.allCtors.all fun (_, s, fs) => !nbOf S s || nbKinds S.sig.flatElem (nbOf S) (fs.map Prod.snd)

theorem nb_of {S : CSig} (h : nbCheck S = true) : S.sig.nb (nbOf S) := by
  have key : ∀ c s fs, (c, s, fs) ∈ S.allCtors → nbOf S s = true →
      nbKinds S.sig.flatElem (nbOf S) (fs.map Prod.snd) = true := by
    intro c s fs hmem hs
    have h := List.all_eq_true.1 h _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hs] at h
    simpa using h
  exact ⟨fun c s fs hc => key c s fs (List.mem_append_left _ (mem_of_lookup hc)),
    fun c s fs hc => key c s fs (List.mem_append_right _ (mem_of_lookup hc))⟩

/-- The program of `R` defines each sort of the signature as it gives it: with its type parameters,
its invariant and without an equality, with its constructors and no others
(`Inox.Typing.SortsIn`). -/
def sortsIn (S : CSig) (R : InputRead) : Bool :=
  S.sorts.all fun (s, tps, cs) =>
    (match lookup_sort R.sorts s with
      | .Ok (.Sort s' tps' inv none) =>
        decide (s' = s) && decide (tps' = tps) && decide (inv = S.invs.lookup s)
      | _ => false) &&
    cs.all (fun (c, ps) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor c' s' ps') => decide (c' = c) && decide (s' = s) && paramsEq ps' ps
      | _ => false) &&
    R.ctors.all fun
      | .Constructor c s' ps => !decide (s' = s) || cs.any fun (c', ps') => decide (c' = c) && paramsEq ps ps'

theorem sorts_of {S : CSig} {R : InputRead} (h : sortsIn S R = true) :
    Inox.Typing.SortsIn S.sig.sorts S.sig.invs R.program := by
  intro s tps cs hs
  have h := List.all_eq_true.1 h _ (mem_of_lookup hs)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun c ps hm => ?_, fun c c' ps hc => ?_⟩
  · split at h1
    · next s' tps' inv hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact hl
    · cases h1
  · have h2 := List.all_eq_true.1 h2 _ hm
    dsimp only at h2
    split at h2
    · next c' s' ps' hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := h2
      rw [hl, paramsEq_eq hp]
    · cases h2
  · obtain ⟨hm, s0, fs, he⟩ := Inox.Simplified.lookup_ctor_mem hc
    cases he
    have h3 := List.all_eq_true.1 h3 _ hm
    simp only [decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h3
    obtain ⟨⟨c'', ps'⟩, hm', rfl, hp⟩ := h3
    rw [paramsEq_eq hp]
    exact hm'

/-! ## Types of elements in the bodies of functions -/

mutual
/-- `T` resolves to `U` where its type parameters resolve as `ps` gives, and the type parameters that
`ps` doesn't bind (uninterpreted sorts) and the types without type parameters resolve to themselves
(`resolvesTo_sound`). -/
def resolvesTo (ps : List (Id × Ty)) : Ty → Ty → Bool
  | .TypeParameter a, U => match ps.lookup a with
    | some V => tyEq V U
    | none => tyEq (.TypeParameter a) U
  | .TupleType ts, U => match U with
    | .TupleType us => resolvesAll ps ts us
    | _ => false
  | .SetType t, U => match U with
    | .SetType u => resolvesTo ps t u
    | _ => false
  | .BagType t, U => match U with
    | .BagType u => resolvesTo ps t u
    | _ => false
  | .MapType t t', U => match U with
    | .MapType u u' => resolvesTo ps t u && resolvesTo ps t' u'
    | _ => false
  | .FunctionType ts t, U => match U with
    | .FunctionType us u => resolvesAll ps ts us && resolvesTo ps t u
    | _ => false
  | .ADTType s ts, U => match U with
    | .ADTType s' us => decide (s = s') && resolvesAll ps ts us
    | _ => false
  | .IntegerType, U => tyEq .IntegerType U
  | .BooleanType, U => tyEq .BooleanType U
  | .UnitType, U => tyEq .UnitType U
  | .CharType, U => tyEq .CharType U
  | .RealType, U => tyEq .RealType U
  | .StringType, U => tyEq .StringType U
  | .BVType s n, U => tyEq (.BVType s n) U
  | .FPType e s, U => tyEq (.FPType e s) U
  | .RoundingModeType, U => tyEq .RoundingModeType U
  | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => false
/-- `resolvesTo` of each type. -/
def resolvesAll (ps : List (Id × Ty)) : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => resolvesTo ps t u && resolvesAll ps ts us
  | _, _ => false
end

section
variable {O : Oracle} {ps : List (Id × Ty)} {env : List TypeBinding}

mutual
/-- A type of `resolvesTo` resolves to the type it is checked against, where the type parameters
that `ps` binds resolve to their types there and the others to themselves. -/
theorem resolvesTo_sound (hO : O.Sound)
    (hps : ∀ a V, ps.lookup a = some V → O.resolve env (.TypeParameter a) = V)
    (hpn : ∀ a, ps.lookup a = none → O.resolve env (.TypeParameter a) = .TypeParameter a) :
    ∀ (T U : Ty), resolvesTo ps T U = true → O.resolve env T = U
  | .TypeParameter a, U, h => by
    simp only [resolvesTo] at h
    split at h
    · next V hl => rw [hps a V hl, tyEq_eq h]
    · next hl => rw [hpn a hl, tyEq_eq h]
  | .TupleType ts, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesAll_sound hO hps hpn ts _ h]
  | .SetType t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesTo_sound hO hps hpn t _ h]
  | .BagType t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesTo_sound hO hps hpn t _ h]
  | .MapType t t', U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesTo_sound hO hps hpn t _ h.1, resolvesTo_sound hO hps hpn t' _ h.2]
  | .FunctionType ts t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesAll_sound hO hps hpn ts _ h.1, resolvesTo_sound hO hps hpn t _ h.2]
  | .ADTType s ts, U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    rw [hO.resolve]; simp only [resolvesAll_sound hO hps hpn ts _ h]
  | .IntegerType, U, h | .BooleanType, U, h | .UnitType, U, h | .CharType, U, h
  | .RealType, U, h | .StringType, U, h | .BVType _ _, U, h | .FPType _ _, U, h
  | .RoundingModeType, U, h => by
    simp only [resolvesTo] at h
    rw [← tyEq_eq h, hO.resolve]
  | .RefinementType _ _ _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [resolvesTo] at h
/-- Types of `resolvesAll` resolve to the types they are checked against. -/
theorem resolvesAll_sound (hO : O.Sound)
    (hps : ∀ a V, ps.lookup a = some V → O.resolve env (.TypeParameter a) = V)
    (hpn : ∀ a, ps.lookup a = none → O.resolve env (.TypeParameter a) = .TypeParameter a) :
    ∀ (ts us : List Ty), resolvesAll ps ts us = true →
    O.resolve_all env ts = us
  | [], [], _ => by rw [hO.resolve_all]
  | t :: ts, u :: us, h => by
    simp only [resolvesAll, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp only [resolvesTo_sound hO hps hpn t u h.1, resolvesAll_sound hO hps hpn ts us h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [resolvesAll] at h
end

end

/-- The type parameters `tparams`, bound to types that resolve to `vals`, resolve to these. -/
theorem bind_resolves {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} :
    ∀ (tparams : List Id) (tps vals : List Ty), O.resolve_all tys tps = vals →
      ∀ a V, (tparams.zip vals).lookup a = some V →
        O.resolve (bind_types tparams tps tys) (.TypeParameter a) = V
  | [], _, _, _, a, V, h => by simp at h
  | _ :: _, [], vals, hr, a, V, h => by
    rw [hO.resolve_all] at hr
    subst hr
    simp at h
  | x :: xs, t :: ts, vals, hr, a, V, h => by
    rw [hO.resolve_all] at hr
    subst hr
    rw [hO.resolve]
    by_cases hax : a = x
    · subst hax
      simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at h
      simp only [bind_types, lookup_type, dite_true, h]
    · have hb : (a == x) = false := by simp [hax]
      simp only [List.zip_cons_cons, List.lookup, hb] at h
      have := bind_resolves hO xs ts _ rfl a V h
      rw [hO.resolve] at this
      simp only [bind_types, lookup_type, hax, dite_false]
      exact this

/-- **A type parameter that the bindings don't bind resolves to itself**: an instance of a function
binds the type parameters of the function only. -/
theorem resolve_unbound {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} :
    ∀ (tparams : List Id) (tps vals : List Ty), O.resolve_all tys tps = vals →
      ∀ a, (tparams.zip vals).lookup a = none →
        O.resolve (bind_types tparams tps tys) (.TypeParameter a) = .TypeParameter a
  | [], _, _, _, a, _ => by rw [hO.resolve]; simp [bind_types, lookup_type]
  | _ :: _, [], _, _, a, _ => by rw [hO.resolve]; simp [bind_types, lookup_type]
  | x :: xs, t :: ts, vals, hr, a, h => by
    rw [hO.resolve_all] at hr
    subst hr
    by_cases hax : a = x
    · subst hax; simp at h
    · have hb : (a == x) = false := by simp [hax]
      simp only [List.zip_cons_cons, List.lookup, hb] at h
      have := resolve_unbound hO xs ts _ rfl a h
      rw [hO.resolve] at this ⊢
      simp only [bind_types, lookup_type, hax, dite_false]
      exact this

mutual
/-- The type parameters of `T` are of `p`. -/
def paramsAll (p : Id → Bool) : Ty → Bool
  | .TypeParameter a => p a
  | .TupleType ts => paramsAllL p ts
  | .SetType t | .BagType t => paramsAll p t
  | .MapType t t' => paramsAll p t && paramsAll p t'
  | .FunctionType ts t => paramsAllL p ts && paramsAll p t
  | .ADTType _ ts => paramsAllL p ts
  | .RefinementType _ t _ => paramsAll p t
  | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
/-- `paramsAll` of each type. -/
def paramsAllL (p : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => paramsAll p t && paramsAllL p ts
end

section
variable {O : Oracle} {ps : List (Id × Ty)} {env : List TypeBinding}

mutual
/-- A type of `resolvesTo` resolves to the type it is checked against up to refinements, where the
type parameters that `ps` binds resolve to their types there up to refinements. -/
theorem resolvesTo_erase (hO : O.Sound)
    (hps : ∀ a V, ps.lookup a = some V → erase (O.resolve env (.TypeParameter a)) = V)
    (hpn : ∀ a, ps.lookup a = none → erase (O.resolve env (.TypeParameter a)) = .TypeParameter a) :
    ∀ (T U : Ty), resolvesTo ps T U = true → erase (O.resolve env T) = U
  | .TypeParameter a, U, h => by
    simp only [resolvesTo] at h
    split at h
    · next V hl => rw [hps a V hl, tyEq_eq h]
    · next hl => rw [hpn a hl, tyEq_eq h]
  | .TupleType ts, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [erase, resolvesAll_erase hO hps hpn ts _ h]
  | .SetType t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [erase, resolvesTo_erase hO hps hpn t _ h]
  | .BagType t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [erase, resolvesTo_erase hO hps hpn t _ h]
  | .MapType t t', U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [erase, resolvesTo_erase hO hps hpn t _ h.1, resolvesTo_erase hO hps hpn t' _ h.2]
  | .FunctionType ts t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [erase, resolvesAll_erase hO hps hpn ts _ h.1, resolvesTo_erase hO hps hpn t _ h.2]
  | .ADTType s ts, U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    rw [hO.resolve]; simp only [erase, resolvesAll_erase hO hps hpn ts _ h]
  | .IntegerType, U, h | .BooleanType, U, h | .UnitType, U, h | .CharType, U, h
  | .RealType, U, h | .StringType, U, h | .BVType _ _, U, h | .FPType _ _, U, h
  | .RoundingModeType, U, h => by
    simp only [resolvesTo] at h
    rw [← tyEq_eq h, hO.resolve]; rfl
  | .RefinementType _ _ _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [resolvesTo] at h
/-- `resolvesTo_erase` of each type. -/
theorem resolvesAll_erase (hO : O.Sound)
    (hps : ∀ a V, ps.lookup a = some V → erase (O.resolve env (.TypeParameter a)) = V)
    (hpn : ∀ a, ps.lookup a = none → erase (O.resolve env (.TypeParameter a)) = .TypeParameter a) :
    ∀ (ts us : List Ty), resolvesAll ps ts us = true → erase_all (O.resolve_all env ts) = us
  | [], [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, u :: us, h => by
    simp only [resolvesAll, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp only [erase_all, resolvesTo_erase hO hps hpn t u h.1, resolvesAll_erase hO hps hpn ts us h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [resolvesAll] at h
end

mutual
/-- `resolvesTo_sound`, where only the type parameters of `p` resolve as `ps` gives, and `T` has no
other type parameters. -/
theorem resolvesTo_sound_of (hO : O.Sound) {p : Id → Bool}
    (hps : ∀ a V, ps.lookup a = some V → p a = true → O.resolve env (.TypeParameter a) = V)
    (hpn : ∀ a, ps.lookup a = none → O.resolve env (.TypeParameter a) = .TypeParameter a) :
    ∀ (T U : Ty), resolvesTo ps T U = true → paramsAll p T = true → O.resolve env T = U
  | .TypeParameter a, U, h, hp => by
    simp only [resolvesTo] at h
    simp only [paramsAll] at hp
    split at h
    · next V hl => rw [hps a V hl hp, tyEq_eq h]
    · next hl => rw [hpn a hl, tyEq_eq h]
  | .TupleType ts, U, h, hp => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    simp only [paramsAll] at hp
    rw [hO.resolve]; simp only [resolvesAll_sound_of hO hps hpn ts _ h hp]
  | .SetType t, U, h, hp => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    simp only [paramsAll] at hp
    rw [hO.resolve]; simp only [resolvesTo_sound_of hO hps hpn t _ h hp]
  | .BagType t, U, h, hp => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    simp only [paramsAll] at hp
    rw [hO.resolve]; simp only [resolvesTo_sound_of hO hps hpn t _ h hp]
  | .MapType t t', U, h, hp => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [paramsAll, Bool.and_eq_true] at hp
    rw [hO.resolve]
    simp only [resolvesTo_sound_of hO hps hpn t _ h.1 hp.1, resolvesTo_sound_of hO hps hpn t' _ h.2 hp.2]
  | .FunctionType ts t, U, h, hp => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [paramsAll, Bool.and_eq_true] at hp
    rw [hO.resolve]
    simp only [resolvesAll_sound_of hO hps hpn ts _ h.1 hp.1, resolvesTo_sound_of hO hps hpn t _ h.2 hp.2]
  | .ADTType s ts, U, h, hp => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    simp only [paramsAll] at hp
    rw [hO.resolve]; simp only [resolvesAll_sound_of hO hps hpn ts _ h hp]
  | .IntegerType, U, h, _ | .BooleanType, U, h, _ | .UnitType, U, h, _ | .CharType, U, h, _
  | .RealType, U, h, _ | .StringType, U, h, _ | .BVType _ _, U, h, _ | .FPType _ _, U, h, _
  | .RoundingModeType, U, h, _ => by
    simp only [resolvesTo] at h
    rw [← tyEq_eq h, hO.resolve]
  | .RefinementType _ _ _, _, h, _ | .PropType, _, h, _ | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by
    simp [resolvesTo] at h
/-- `resolvesTo_sound_of` of each type. -/
theorem resolvesAll_sound_of (hO : O.Sound) {p : Id → Bool}
    (hps : ∀ a V, ps.lookup a = some V → p a = true → O.resolve env (.TypeParameter a) = V)
    (hpn : ∀ a, ps.lookup a = none → O.resolve env (.TypeParameter a) = .TypeParameter a) :
    ∀ (ts us : List Ty), resolvesAll ps ts us = true → paramsAllL p ts = true → O.resolve_all env ts = us
  | [], [], _, _ => by rw [hO.resolve_all]
  | t :: ts, u :: us, h, hp => by
    simp only [resolvesAll, Bool.and_eq_true] at h
    simp only [paramsAllL, Bool.and_eq_true] at hp
    rw [hO.resolve_all]
    simp only [resolvesTo_sound_of hO hps hpn t u h.1 hp.1, resolvesAll_sound_of hO hps hpn ts us h.2 hp.2]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [resolvesAll] at h
end

end

theorem lookup_zip_none {α β γ : Type} [BEq α] {a : α} :
    ∀ {xs : List α} {l1 : List β} {l2 : List γ}, (xs.zip l1).lookup a = none → l1.length = l2.length →
      (xs.zip l2).lookup a = none
  | [], _, _, _, _ => rfl
  | _ :: _, [], [], _, _ => rfl
  | _ :: _, [], _ :: _, _, hl => by simp at hl
  | _ :: _, _ :: _, [], _, hl => by simp at hl
  | x :: xs, b :: l1, c :: l2, h, hl => by
    simp only [List.zip_cons_cons, List.lookup] at h ⊢
    cases hb : a == x <;> simp only [hb] at h ⊢
    · exact lookup_zip_none h (by simpa using hl)
    · cases h

theorem _root_.Inox.Encoded.ResElems.length_eq {Q : Nat → Bool} {T0 : Nat → Ty} :
    ∀ {is : List Nat} {us : List Ty}, ResElems Q T0 is us → (is.map T0).length = us.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hr => by
    simp only [List.map_cons, List.length_cons, Nat.add_right_cancel_iff]
    exact Inox.Encoded.ResElems.length_eq hr

/-- The type parameters `tparams`, bound to types that are those of the elements `is` up to
refinements and exactly where the elements are of `Q`, resolve to the types of their elements up to
refinements, and exactly to these where their first element is of `Q`. -/
theorem bind_resElems {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} {Q : Nat → Bool}
    {T0 : Nat → Ty} :
    ∀ (tparams : List Id) (tps : List Ty) (is : List Nat), ResElems Q T0 is (O.resolve_all tys tps) →
      ∀ a V, (tparams.zip (is.map T0)).lookup a = some V →
        erase (O.resolve (bind_types tparams tps tys) (.TypeParameter a)) = V ∧
          ((tparams.zip (is.map Q)).lookup a = some true →
            O.resolve (bind_types tparams tps tys) (.TypeParameter a) = V)
  | [], _, _, _, a, V, h => by simp at h
  | _ :: _, _, [], _, a, V, h => by simp at h
  | _ :: _, [], _ :: _, hr, a, V, h => by
    rw [hO.resolve_all] at hr
    cases hr
  | x :: xs, t :: ts, i :: is, hr, a, V, h => by
    rw [hO.resolve_all] at hr
    cases hr with
    | cons hu hr =>
    rw [hO.resolve]
    by_cases hax : a = x
    · subst hax
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true,
        Option.some.injEq] at h ⊢
      subst h
      simp only [bind_types, lookup_type, dite_true]
      exact ⟨hu.1, fun hq => hu.2 hq⟩
    · have hb : (a == x) = false := by simp [hax]
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, hb] at h ⊢
      have := bind_resElems hO xs ts is hr a V h
      rw [hO.resolve] at this
      simp only [bind_types, lookup_type, hax, dite_false]
      exact this

/-! ## Functions -/

/-- The program of `R` defines the function `f` with the type parameters `tparams`, the
parameters `params` and the body `body` (`Inox.Encoded.FunIn`). -/
def funIn (R : InputRead) (f : Id) (tparams params : List Id) (body : Expr) : Bool :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef f' tps ps _ _ b) =>
    decide (f' = f) && decide (tps = tparams) && decide (ps = params) && exprEq b body
  | _ => false

theorem funIn_sound {R : InputRead} {f : Id} {tparams params : List Id} {body : Expr}
    (h : funIn R f tparams params body = true) : FunIn f tparams params body R.program := by
  unfold funIn at h
  split at h
  · next f' tps ps pts r b hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := h
    rw [exprEq_eq hb] at hl
    exact ⟨pts, r, hl⟩
  · cases h

/-- Both programs define the functions of the coverage `C` as `Coverage.FunsDefs` assumes, where the
elements of bags are of the types `T0`: the input `R0` with their bodies in the input, the encoded
input `Re` with their encoded bodies, and the types of the elements in their bodies resolve to those
of the elements they are of. The uninterpreted functions are not checked here: their
interpretations are those of the theorems on the input. -/
def funsCheck (C : Coverage) (T0 : Nat → Ty) (R0 Re : InputRead) : Bool :=
  (C.sig.funs.all fun (f, is, _, _) =>
    match C.defs.lookup f, entryAt C.scopes f is with
    | some (tparams, params, body, body'), some c =>
      funIn R0 f tparams params body && funIn Re f tparams params body' &&
        c.types.all fun (i, T) => resolvesTo (tparams.zip (is.map T0)) T (T0 i) &&
          (!C.sig.sig.quant i || paramsAll (fun a => (tparams.zip (is.map C.sig.sig.quant)).lookup a != some false) T)
    | _, _ => false) &&
  C.sig.funsAt.all fun (f, tps, _, _) =>
    match C.defs.lookup f, entryOf C.scopesAt f tps with
    | some (tparams, params, body, body'), some c =>
      funIn R0 f tparams params body && funIn Re f tparams params body' &&
        Inox.Local.tysGround tps && c.types.all fun (i, T) => resolvesTo (tparams.zip tps) T (T0 i)
    | _, none => true
    | none, _ => false

/-- A key that is bound to a value at `f` is bound to `true` at `g` where it isn't bound to `false`. -/
theorem lookup_true_of {f : Nat → Ty} {g : Nat → Bool} {a : Id} {V : Ty} : ∀ {xs : List Id} {is : List Nat},
    (xs.zip (is.map f)).lookup a = some V → ¬ (xs.zip (is.map g)).lookup a = some false →
      (xs.zip (is.map g)).lookup a = some true
  | [], _, h, _ | _ :: _, [], h, _ => by simp at h
  | x :: xs, i :: is, h, hn => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h hn ⊢
    split
    · next hx => simp only [hx] at hn; cases hg : g i <;> simp_all
    · next hx => simp only [hx] at h hn; exact lookup_true_of h hn

/-- Where `funsCheck` holds, the programs of both inputs are what `Coverage.encoded` assumes of their
functions but the uninterpreted ones. -/
theorem funsDefs_of {O : Oracle} (hO : O.Sound) {C : Coverage} {T0 : Nat → Ty} {R0 Re : InputRead}
    (he : ∀ i, erase (T0 i) = T0 i) (h : funsCheck C T0 R0 Re = true) : C.FunsDefs O R0.program Re.program T0 := by
  simp only [funsCheck, Bool.and_eq_true] at h
  obtain ⟨hf, ha⟩ := h
  refine ⟨fun f is ks k tparams params body body' c hl hd hc => ?_,
    fun f tps ks k tparams params body body' c hl hd hc => ?_⟩
  · have h := List.all_eq_true.1 hf _ (entryAt_mem hl)
    simp only [hd, hc, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨funIn_sound h1, funIn_sound h2, fun Q tys tps hr => ⟨fun i T hm => ?_, fun i T hm hq => ?_⟩⟩
    · have h3 := h3 _ hm
      exact resolvesTo_erase hO (fun a V hl => (bind_resElems hO tparams tps is hr a V hl).1)
        (fun a hl => by rw [resolve_unbound hO tparams tps _ rfl a (lookup_zip_none hl hr.length_eq)]; rfl)
        T (T0 i) h3.1
    · have h3 := h3 _ hm
      have hpn := fun a (hl : (tparams.zip (is.map T0)).lookup a = none) =>
        resolve_unbound hO tparams tps _ rfl a (lookup_zip_none hl hr.length_eq)
      rcases hq with ⟨rfl, hq⟩ | rfl
      · simp only [Bool.or_eq_true, Bool.not_eq_true', hq, Bool.true_eq_false, false_or] at h3
        exact resolvesTo_sound_of hO (fun a V hl hp => (bind_resElems hO tparams tps is hr a V hl).2
          (lookup_true_of hl (by simpa using hp))) hpn T (T0 i) h3.1 h3.2
      · exact resolvesTo_sound hO (fun a V hl => by simp at hl) hpn T (T0 i) h3.1
  · have h := List.all_eq_true.1 ha _ (entryOf_mem hl)
    simp only [hd, hc, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩ := h
    have hx : ∀ tys i T, (i, T) ∈ c.types → O.resolve (bind_types tparams tps tys) T = T0 i :=
      fun tys i T hm => resolvesTo_sound hO
        (bind_resolves hO tparams tps _ (Inox.Local.resolve_all_ground hO tys hg))
        (resolve_unbound hO tparams tps _ (Inox.Local.resolve_all_ground hO tys hg)) T (T0 i) (h3 _ hm)
    exact ⟨funIn_sound h1, funIn_sound h2, fun tys =>
      ⟨fun i T hm => by rw [hx tys i T hm, he], fun i T hm _ => hx tys i T hm⟩⟩

/-- `funsDefs_of`, with the uninterpreted functions where the coverage has none. -/
theorem funsIn_of {O : Oracle} (hO : O.Sound) {C : Coverage} {T0 : Nat → Ty} {R0 Re : InputRead}
    (he : ∀ i, erase (T0 i) = T0 i) (h : funsCheck C T0 R0 Re = true) (hu : C.sig.unint = []) :
    C.FunsIn O R0.program Re.program T0 :=
  have h := funsDefs_of hO he h
  ⟨h.1, fun f is _ _ hl => by simp [CSig.sig, hu, entryAt] at hl, h.2⟩

/-! ## Merges of maps -/

/-- The encoded program `R` has the function `f` of the encoder of merges of maps, with two type
parameters and three parameters, whose body calls the uninterpreted function `g`
(`Inox.Encoded.MergeIn`). -/
def mergeOnlyCheck (S : CSig) (R : InputRead) : Bool :=
  match S.merge with
  | none => true
  | some (f, g) => match lookup_fun R.funs f with
    | .Ok (.FunDef _ [A, B] [x, y, z] _ _ _) =>
      decide (A ≠ B) && decide (x ≠ y) && decide (x ≠ z) && decide (y ≠ z) &&
        funIn R f [A, B] [x, y, z] (.UninterpretedCall g [.TypeParameter A, .TypeParameter B]
          [.Variable x, .Variable y, .Variable z])
    | _ => false

/-- The functions that drop the keys of multiplicity 0 are two, other than the uninterpreted functions of the
signature and of merges, which the checker interprets too, and they are at types without type parameters and
refinements. -/
def dropCheck (S : CSig) (_ : InputRead) : Bool :=
  match S.drop with
  | none => true
  | some (w, d) => w != d && (match S.merge with | some (_, g) => g != w && g != d | none => true) &&
    S.unint.all (fun u => u.1 != w && u.1 != d) && S.dropTys.all (fun T => closedTy T && tyEq (erase T) T)

/-- Whether the equality of the program holds only between equal values at the type (`exactTy`), or the type is of
the encoder's bags of elements of such a type: the tidy encodings of the bags of elements of these types are then typed
where they relate to typed bags (`dropTyped_exact`). -/
def exactW (N : Inox.Bags.Names) (P : Program) (n : Nat) : Ty → Bool
  | .ADTType s [Y] => Inox.Encoded.exactTy P n (.ADTType s [Y]) || (s == N.wbag && exactW N P n Y)
  | T => Inox.Encoded.exactTy P n T

/-- Whether the type is of the encoder's bags. -/
def isWbag (N : Inox.Bags.Names) : Ty → Bool
  | .ADTType s [_] => s == N.wbag
  | _ => false

/-- Where the signature drops the keys of multiplicity 0: the types at which it does are of `exactW` in the encoded
program of `R`, and they hold the types of the elements of those of the encoder's bags; the elements whose encoded type
`walk` drops the inner keys of are bags of elements of that type (`Base.dropKey`); and no quantifier ranges over
elements of the types of the encoder's bags at which it drops keys. -/
def dropKeysCheck (C : Coverage) (T0 : Nat → Ty) (R : InputRead) : Bool :=
  match C.sig.drop with
  | none => true
  | some (_, d) =>
    C.sig.dropTys.all (fun T => exactW C.names (.Program [] R.ctors R.sorts [] .NoFunctionEquality .TotalFunctions)
      (R.sorts.length + 1) T) &&
    C.sig.dropTys.all (fun T => match T with
      | .ADTType s [Y] => s != C.names.wbag || C.sig.sig.dropTys Y
      | _ => true) &&
    (List.range C.sig.elems.length).all fun i =>
      (match Inox.Bags.innerOf C.names d C.sig.sig.dropTys (encTy C.names (T0 i)) with
        | some (_, A) => match C.sig.sig.elemKind i with
          | .bag j => tyEq (encTy C.names (T0 j)) A
          | _ => false
        | none => true) &&
      (!C.sig.sig.quant i || match Inox.Bags.innerOf C.names d C.sig.sig.dropTys (encTy C.names (T0 i)) with
        | some _ => (match C.sig.sig.elemKind i with
          | .bag j => C.sig.sig.quant j
          | _ => false)
        | none => true)

/-- What the checker takes of the functions that the encoder adds to the encoded program: the encoder's function of
merges (`mergeOnlyCheck`) and the functions that drop the keys of multiplicity 0 (`dropCheck`). -/
def mergeCheck (S : CSig) (R : InputRead) : Bool := mergeOnlyCheck S R && dropCheck S R

/-- The interpretations of the uninterpreted function of merges as the merge, at the type arguments of
the merges of maps (`CSig.mergeAt`), with the parameters of the encoder's function of merges. -/
def mergeInterps (S : CSig) (R : InputRead) : List Interpretation :=
  match S.merge with
  | some (f, g) => match lookup_fun R.funs f with
    | .Ok (.FunDef _ tparams [x, y, z] pts r _) => S.mergeAt.map fun tps =>
      .Interpretation g tps [x, y, z] (pts.map (Inox.Local.tsubst fun a => (tparams.zip tps).lookup a))
        (Inox.Local.tsubst (fun a => (tparams.zip tps).lookup a) r)
        (.MapMerge (.Variable x) (.Variable y) (.Variable z))
    | _ => []
  | none => []

/-- The interpretations of the functions that drop the keys of multiplicity 0 from the encodings of bags, at the
types of `CSig.dropTys`. -/
def dropInterpsOf (N : Inox.Bags.Names) (S : CSig) : List Interpretation :=
  match S.drop with
  | some (w, d) => Inox.Bags.dropInterps N w d S.dropTys
  | none => []

/-- The interpretations that the checker adds to the encoded program: those of merges and of the functions that
drop the keys of multiplicity 0. -/
def addedInterps (N : Inox.Bags.Names) (S : CSig) (R : InputRead) : List Interpretation :=
  mergeInterps S R ++ dropInterpsOf N S

theorem lookup_mergeInterps (g : Id) (ps : List Id) (pts : List Ty → List Ty) (r : List Ty → Ty)
    (b : Expr) {tps : List Ty} :
    ∀ {L : List (List Ty)}, L.any (tysEq tps) = true →
      lookup_interpretation (L.map fun us => .Interpretation g us ps (pts us) (r us) b) g tps =
        .Ok (.Interpretation g tps ps (pts tps) (r tps) b)
  | [], h => by simp at h
  | us :: L, h => by
    simp only [List.map_cons, lookup_interpretation]
    by_cases e : tps = us
    · subst e; simp
    · rw [dite_eq_right_of_eq_false (by simp [e])]
      simp only [List.any_cons, Bool.or_eq_true] at h
      exact lookup_mergeInterps g ps pts r b (h.resolve_left fun h' => e (tysEq_eq h'))

/-- The interpretations `is` have those of `js`: where `js` has one, `is` has the same one. -/
def Interprets (is js : List Interpretation) : Prop :=
  ∀ f tps i, lookup_interpretation js f tps = .Ok i → lookup_interpretation is f tps = .Ok i

theorem Interprets.merges {is : List Interpretation} {N : Inox.Bags.Names} {S : CSig} {R : InputRead}
    (h : Interprets is (addedInterps N S R)) : Interprets is (mergeInterps S R) :=
  fun f tps i hl => h f tps i (Inox.Bags.lookup_interpretation_append_left hl)

theorem Interprets.of_eq {is js : List Interpretation} (h : is = js) : Interprets is js :=
  fun _ _ _ hl => h ▸ hl

/-- Where `mergeCheck` holds, the program of `R`, which has the interpretations `mergeInterps`, has the
encoder's function of merges, and interprets its uninterpreted function as the merge at the type
arguments of the merges of maps. -/
theorem mergeIn_of {S : CSig} {R : InputRead} (h : mergeCheck S R = true)
    (hi : Interprets R.interps (mergeInterps S R)) (T0 : Nat → Ty) :
    ∀ f g, S.merge = some (f, g) → MergeIn f g (S.sig.mergeTys T0) R.program := by
  intro f g hS
  have h : mergeOnlyCheck S R = true := (Bool.and_eq_true _ _ ▸ h).1
  unfold mergeOnlyCheck at h
  rw [hS] at h
  simp only at h
  split at h
  · next A B x y z pts r _ hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hAB, hxy⟩, hxz⟩, hyz⟩, hf⟩ := h
    refine ⟨A, B, x, y, z, x, y, z, hAB, hxy, hxz, hyz, hxy, hxz, hyz,
      funIn_sound hf, fun tps htps => ⟨pts.map (Inox.Local.tsubst fun a => ([A, B].zip tps).lookup a),
        Inox.Local.tsubst (fun a => ([A, B].zip tps).lookup a) r, hi _ _ _ ?_⟩⟩
    simp only [mergeInterps, hS, hl]
    exact lookup_mergeInterps g [x, y, z]
      (fun tps => pts.map (Inox.Local.tsubst fun a => ([A, B].zip tps).lookup a))
      (fun tps => Inox.Local.tsubst (fun a => ([A, B].zip tps).lookup a) r) _ htps
  · cases h

/-- The functions of `erasedOfAt` don't depend on the interpretations of the program, nor on its
equality of functions and the totality of these. -/
theorem erasedFunsAt_program {ap : Bool} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {eq eq' : FunctionEquality} {ft ft' : FunctionTypes} : ∀ (n : Nat) (F : List Id),
    Inox.TypeFree.erasedFunsAt ap (.Program fs cs ss is eq ft) n F =
      Inox.TypeFree.erasedFunsAt ap (.Program fs cs ss is' eq' ft') n F
  | 0, _ => rfl
  | n + 1, F => by
    have hf : Inox.TypeFree.erasedFunsAt.free ap (.Program fs cs ss is eq ft) F =
        Inox.TypeFree.erasedFunsAt.free ap (.Program fs cs ss is' eq' ft') F := rfl
    rw [Inox.TypeFree.erasedFunsAt, Inox.TypeFree.erasedFunsAt, hf, erasedFunsAt_program n]

theorem erasedOfAt_sorted (ap : Bool) (R : InputRead) :
    Inox.TypeFree.erasedOfAt ap R.sorted = Inox.TypeFree.erasedOfAt ap R.program := by
  simp only [Inox.TypeFree.erasedOfAt, InputRead.sorted, InputRead.program]
  exact erasedFunsAt_program _ _

/-- The functions of `Coverage.erased` give equivalent values at type arguments and at their erasures in both
programs: their bodies, and those of the functions they call, may build, capture and apply closures, but
don't read the type arguments otherwise (`Inox.TypeFree.erasedOfAt`, `erasedOfAt_calls`). -/
def erasedCheck (C : Coverage) (R0 Re : InputRead) : Bool :=
  C.erased.isEmpty || (C.erased.all fun f =>
    (Inox.TypeFree.erasedOfAt false R0.sorted).contains f && (Inox.TypeFree.erasedOfAt false Re.sorted).contains f)

/-- The functions of `Coverage.erased` are of `erasedOfAt false` in both programs. -/
theorem erasedCheck_sound {C : Coverage} {R0 Re : InputRead} (h : erasedCheck C R0 Re = true) {f : Id}
    (hf : C.erased.contains f = true) :
    (Inox.TypeFree.erasedOfAt false R0.program).contains f = true ∧
      (Inox.TypeFree.erasedOfAt false Re.program).contains f = true := by
  simp only [erasedCheck, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.and_eq_true] at h
  have hm : f ∈ C.erased := by simpa using hf
  rw [← erasedOfAt_sorted, ← erasedOfAt_sorted]
  rcases h with h | h
  · rw [h] at hm; cases hm
  · exact h f hm

/-- Both programs define the signature of the coverage `C` as the encoding theorem assumes: the
constructors and the sorts (`ctorsIn`, `sortsIn`), of fields without functions where `foOf` says so (`foCtors`), and
without bags where `nbOf` says so (`nbCheck`), the functions (`funsCheck`), the encoded program has the
encoder's function of merges of maps where the signature has one (`mergeCheck`), and both programs count the
values of each type and of its encoding alike (`countsCheckP`). The sorts with an equality are quotients by
decided formulas (`Inox.Encoded.quotsCheck`). -/
def programsCheck (C : Coverage) (T0 : Nat → Ty) (R0 Re : InputRead) : Bool :=
  quotsCheck C.sig R0.funs Re.funs && mergeCheck C.sig Re && foCtors C.sig && nbCheck C.sig && ctorsIn C.sig R0 && ctorsIn C.sig Re &&
    sortsIn C.sig R0 && (sortsIn C.sig Re && Inox.Encoded.countsCheckP C.names R0.program Re.program) &&
    ((funsCheck C T0 R0 Re && erasedCheck C R0 Re) && (dropKeysCheck C T0 Re && keysCheck C R0))

/-- The interpretations of merges are of the uninterpreted function of merges only. -/
theorem mergeInterps_names {S : CSig} {R : InputRead} {g0 : Id} {us : List Ty} {ps : List Id} {pts : List Ty}
    {rt : Ty} {body : Expr} (h : Interpretation.Interpretation g0 us ps pts rt body ∈ mergeInterps S R) :
    ∃ f, S.merge = some (f, g0) := by
  unfold mergeInterps at h
  split at h
  · next f g hS =>
    split at h
    · obtain ⟨tps, -, e⟩ := List.mem_map.1 h
      cases e
      exact ⟨f, hS⟩
    · cases h
  · cases h

theorem lookup_stuck_of_names {pre : List Interpretation} {f : Id} (tps : List Ty)
    (h : ∀ g us ps pts rt body, Interpretation.Interpretation g us ps pts rt body ∈ pre → g ≠ f) :
    lookup_interpretation pre f tps = .Stuck := by
  induction pre with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | Interpretation g us ps pts rt body =>
    rw [lookup_interpretation, dite_eq_right fun e => h g us ps pts rt body List.mem_cons_self e.1.symm]
    exact ih fun g us ps pts rt body hm => h g us ps pts rt body (List.mem_cons_of_mem _ hm)

/-- The interpretations of the functions that drop the keys of multiplicity 0 are at one type argument. -/
theorem dropInterpsOf_tps {N : Inox.Bags.Names} {S : CSig} {g : Id} {us : List Ty} {ps : List Id} {pts : List Ty}
    {rt : Ty} {body : Expr} (h : Interpretation.Interpretation g us ps pts rt body ∈ dropInterpsOf N S) :
    ∃ T, us = [T] := by
  unfold dropInterpsOf at h
  split at h
  · simp only [Inox.Bags.dropInterps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨T, -, e | e⟩ := h <;>
      simp only [Inox.Bags.walkInterp, Inox.Bags.dropInterp, Interpretation.Interpretation.injEq] at e <;>
      exact ⟨T, e.2.1⟩
  · cases h

theorem exactW_of_same {N : Inox.Bags.Names} {fs fs' : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {e e' : FunctionEquality} {f f' : FunctionTypes} (n : Nat) :
    ∀ (T : Ty), exactW N (.Program fs cs ss is e f) n T = true → exactW N (.Program fs' cs ss is' e' f') n T = true
  | .ADTType s [Y], h => by
    simp only [exactW, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp (Inox.Encoded.exactTy_of_same _ _) fun h => ⟨h.1, exactW_of_same n Y h.2⟩
  | .ADTType s [], h | .ADTType s (_ :: _ :: _), h | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h
  | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .PropType, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp only [exactW] at h ⊢; exact Inox.Encoded.exactTy_of_same _ _ h

/-- Where `dropKeysCheck` holds and the signature drops keys of multiplicity 0, the types of elements where it does
are of `exactW` in the program of `R`. -/
theorem exact_of_drop {C : Coverage} {T0 : Nat → Ty} {R : InputRead} (hc : dropKeysCheck C T0 R = true)
    (hd : C.sig.sig.drop.isSome = true) {T : Ty} (hT : C.sig.sig.dropTys T = true) :
    exactW C.names R.program (R.sorts.length + 1) T = true := by
  unfold InputRead.program
  refine exactW_of_same (fs := []) (is := []) (e := .NoFunctionEquality) (f := .TotalFunctions) _ _ ?_
  change (C.sig.drop.map Prod.snd).isSome = true at hd
  obtain ⟨⟨w, d'⟩, hS⟩ := Option.isSome_iff_exists.1 (by simpa using hd)
  unfold dropKeysCheck at hc
  rw [hS] at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  change C.sig.dropTys.any (tyEq T) = true at hT
  obtain ⟨T', hm, he⟩ := List.any_eq_true.1 hT
  cases tyEq_eq he
  exact hc.1.1 _ hm

/-- Where `dropKeysCheck` holds, the types at which the signature drops keys hold the types of the elements of those
of the encoder's bags. -/
theorem dropTys_inner {C : Coverage} {T0 : Nat → Ty} {R : InputRead} (hc : dropKeysCheck C T0 R = true)
    (hd : C.sig.sig.drop.isSome = true) {Y : Ty} (hT : C.sig.sig.dropTys (.ADTType C.names.wbag [Y]) = true) :
    C.sig.sig.dropTys Y = true := by
  change (C.sig.drop.map Prod.snd).isSome = true at hd
  obtain ⟨⟨w, d'⟩, hS⟩ := Option.isSome_iff_exists.1 (by simpa using hd)
  unfold dropKeysCheck at hc
  rw [hS] at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have hT' := hT
  change C.sig.dropTys.any (tyEq _) = true at hT'
  obtain ⟨T', hm, he⟩ := List.any_eq_true.1 hT'
  cases tyEq_eq he
  have := hc.1.2 _ hm
  simpa using this

/-- Where `dropKeysCheck` holds, the elements whose encoded type `walk` drops the inner keys of are bags of elements of
that type, as `Base.dropKey` asks. -/
theorem dropKey_of {C : Coverage} {T0 : Nat → Ty} {R : InputRead} (hc : dropKeysCheck C T0 R = true) :
    ∀ d, C.sig.sig.drop = some d → ∀ i, C.sig.sig.foElem i = true → ∀ A,
      Inox.Bags.innerOf C.names d C.sig.sig.dropTys (encTy C.names (T0 i)) = some (d, A) →
      ∃ j, C.sig.sig.elemKind i = .bag j ∧ encTy C.names (T0 j) = A := by
  intro d hd i hi A hA
  change C.sig.drop.map Prod.snd = some d at hd
  obtain ⟨⟨w, d'⟩, hS, rfl⟩ := Option.map_eq_some_iff.1 hd
  have hl : i < C.sig.elems.length := by
    by_contra hn
    have : C.sig.sig.foElem i = false := by simp [CSig.sig, hn]
    rw [this] at hi; cases hi
  unfold dropKeysCheck at hc
  rw [hS] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := (hc.2 i hl).1
  simp only at hA
  rw [hA] at h
  simp only at h
  split at h
  · next j hk => exact ⟨j, hk, tyEq_eq h⟩
  · cases h

/-- Where `dropKeysCheck` holds, the quantifiers that range over elements whose encoded type `walk` drops the inner
keys of also range over the elements of these bags. -/
theorem quant_inner {C : Coverage} {T0 : Nat → Ty} {R : InputRead} (hc : dropKeysCheck C T0 R = true)
    {d : Id} (hd : C.sig.sig.drop = some d) {i : Nat} (hq : C.sig.sig.quant i = true) {A : Ty}
    (hA : Inox.Bags.innerOf C.names d C.sig.sig.dropTys (encTy C.names (T0 i)) = some (d, A)) :
    ∃ j, C.sig.sig.elemKind i = .bag j ∧ C.sig.sig.quant j = true := by
  change C.sig.drop.map Prod.snd = some d at hd
  obtain ⟨⟨w, d'⟩, hS, rfl⟩ := Option.map_eq_some_iff.1 hd
  have hl : i < C.sig.elems.length := by
    by_contra hn
    have : C.sig.sig.quant i = false := by simp [CSig.sig, hn]
    rw [this] at hq; cases hq
  unfold dropKeysCheck at hc
  rw [hS] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := (hc.2 i hl).2
  simp only at hA
  rw [hq, hA] at h
  simp only [Bool.not_true, Bool.false_or] at h
  split at h
  · next j hk => exact ⟨j, hk, h⟩
  · cases h

/-- Where `mergeCheck` holds, a program that has the interpretations that the checker adds interprets the
functions that drop the keys of multiplicity 0 as `dropInterps` does, at the types of `CSig.dropTys`, which have
no type parameters and no refinements: as `Base.drop` asks. -/
theorem drop_of_added {N : Inox.Bags.Names} {S : CSig} {R : InputRead} (hc : mergeCheck S R = true)
    (hi : Interprets R.interps (addedInterps N S R)) :
    ∀ d, S.sig.drop = some d → ∃ walk, ∀ T, S.sig.dropTys T = true →
      Inox.Bags.HasDrop N walk d (Inox.Bags.innerOf N d S.sig.dropTys T) T R.program ∧ closedTy T = true ∧
        erase T = T := by
  intro d hd
  have hc : dropCheck S R = true := (Bool.and_eq_true _ _ ▸ hc).2
  change S.drop.map Prod.snd = some d at hd
  obtain ⟨⟨w, d'⟩, hS, rfl⟩ := Option.map_eq_some_iff.1 hd
  unfold dropCheck at hc
  rw [hS] at hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hwd, hg⟩, -⟩, hT⟩ := hc
  refine ⟨w, fun T hT' => ?_⟩
  change S.dropTys.any (tyEq T) = true at hT'
  obtain ⟨T', hm, he⟩ := List.any_eq_true.1 hT'
  cases tyEq_eq he
  have hT := hT _ hm
  have hpre : ∀ f, (f = w ∨ f = d') → lookup_interpretation (mergeInterps S R) f [T] = .Stuck := by
    intro f hf
    refine lookup_stuck_of_names _ fun g us ps pts rt body hm' => ?_
    obtain ⟨f', hS'⟩ := mergeInterps_names hm'
    rw [hS'] at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
    rcases hf with rfl | rfl
    · exact hg.1
    · exact hg.2
  have hl := Inox.Bags.lookup_dropInterps (N := N) (Us := S.dropTys) hwd hm []
  rw [List.append_nil] at hl
  refine ⟨⟨hi _ _ _ ?_, hi _ _ _ ?_⟩, hT.1, tyEq_eq hT.2⟩
  · rw [addedInterps, Inox.Bags.lookup_interpretation_append (hpre _ (.inl rfl)), dropInterpsOf, hS]; exact hl.1
  · rw [addedInterps, Inox.Bags.lookup_interpretation_append (hpre _ (.inr rfl)), dropInterpsOf, hS]; exact hl.2

end Inox.BagInput
