/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
public import Inox.KeyTy
public import Inox.KeyKinds
public import Inox.ExprEq
public import Inox.ClosedTyping
import all Inox.Semantics

@[expose] public section


/-!
# The check of the encoding of bags

`encodesCheck` decides whether an expression is what the encoder of bags makes of another
(`Inox.Encoded.Encodes`), for a signature `CSig` that the check computes with and the types of
the elements of bags (`Types`), and `sigOk` whether a signature is well formed. `Inox.Input` reads
these of a certificate.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing

theorem lookup_cons (x y : Id) (kx : Kind) (Γ : List (Id × Kind)) :
    ((x, kx) :: Γ).lookup y = if y = x then some kx else Γ.lookup y := by
  by_cases h : y = x
  · simp [List.lookup, h]
  · have hb : (y == x) = false := by simpa using h
    simp [List.lookup, h, hb]

/-- A signature as the checks compute with it. -/
structure CSig where
  ctors : List (Id × Id × List (Id × Kind))
  /-- The functions, with the elements of bags that their type parameters stand for and the kinds
  of their parameters and of their result. -/
  funs : List (Id × List Nat × List Kind × Kind)
  unint : List (Id × List Nat × List Kind × Kind)
  flat : List (Id × List Nat)
  sorts : List (Id × List Id × List (Id × List Param))
  /-- Of the elements of bags of each type, the kind of the values, whether they have no bags in
  them, and whether quantifiers may range over them. -/
  elems : List (Kind × Bool × Bool)
  /-- The kind of the type parameters of the sorts of `sorts`. -/
  paramKind : Kind
  /-- The functions with type parameters called at types that aren't those of elements: the
  function, the type arguments and the kinds of its parameters and result. -/
  funsAt : List (Id × List Ty × List Kind × Kind) := []
  /-- The constructors of the sorts with type parameters, whose fields refer to them by their
  position. -/
  pctors : List (Id × Id × List (Id × Kind)) := []
  /-- The number of type parameters of the sorts with type parameters, for those that `sorts` doesn't
  list (`CSig.arity`). -/
  arities : List (Id × Nat) := []
  merge : Option (Id × Id) := none
  /-- The type arguments of the merges of maps, which have no type parameters: where the encoded
  program interprets the uninterpreted function of merges as the merge. -/
  mergeAt : List (List Ty) := []
  /-- The encoder's functions `walk` and `drop`, which drop the keys of multiplicity 0 from the encodings of bags
  and which the checker interprets (`dropInterps`), and the encoded types of the elements where it does. -/
  drop : Option (Id × Id) := none
  dropTys : List Ty := []
  /-- The functions that the predicates of refined types of quantified parameters may call,
  with their parameters and their bodies, the same on both sides of the encoders. -/
  calls : List (Id × List Id × Expr) := []
  /-- The invariants of the sorts: the sort and the function of `calls`. -/
  invs : List (Id × Id) := []
  /-- Whether the bodies of lambdas, and which bodies of functions, have values in the input where
  their encodings do. -/
  totalFns : Bool := false
  /-- Whether bodies may have assumptions of propositions where they keep the converse: the
  encodings are then all checked to keep it. -/
  asms : Bool := false
  /-- Whether quantifiers skip the instances that get stuck, whose bodies then keep the converse. -/
  skips : Bool := false
  total : List (Id × List Nat) := []
  totalAt : List (Id × List Ty) := []
  /-- The kinds of the arguments of the functions that the input compares. -/
  cmpArgs : List (List Kind) := []
  /-- What the kinds of the parameters of lambdas are checked to be to their types, where the types of the
  elements are these. -/
  lam : Option (List (Nat × Ty) × (List Ty → List Kind → Bool)) := none
  /-- The predicates that refine the types of quantified parameters on values that hold bags: the types
  of the elements of bags where they are, the variables before the value that the predicate may mention
  with their kinds, the last first (those of the components before it of a dependent tuple), the kind of
  the value, the variable of the predicate, and the predicate in the input and after the encoder. -/
  preds : List (List (Nat × Ty) × List (Id × Kind) × Kind × Id × Expr × Expr) := []
  /-- The types of quantified parameters whose typing need not be determined in the input, such as those
  of functions: the types of the elements of bags where they are, the kind of the values, and the type
  in the input and after the encoder. -/
  fns : List (List (Nat × Ty) × Kind × Ty × Ty) := []
  /-- The elements that are only passed around: no bag holds them, nothing compares them and no
  quantifier ranges over them (`Sig.foElem`), such as those of type parameters that functions are
  called at with types of functions. -/
  nonFo : List Nat := []
  /-- The equalities of the sorts of `ctors`, such as those of quotients: the sort and the function
that compares its values, the same in the input and after the encoder (`Inox.Encoded.Sig.eqs`). -/
  eqs : List (Id × Id) := []

/-- The entry of `f` at the elements `is`. -/
def entryAt {β : Type} (l : List (Id × List Nat × β)) (f : Id) (is : List Nat) : Option β :=
  (l.find? fun e => e.1 == f && e.2.1 == is).map (·.2.2)

theorem entryAt_mem {β : Type} {l : List (Id × List Nat × β)} {f : Id} {is : List Nat} {x : β}
    (h : entryAt l f is = some x) : (f, is, x) ∈ l := by
  unfold entryAt at h
  obtain ⟨⟨f', is', x'⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact List.mem_of_find?_eq_some he

/-- The entry of `f` at the type arguments `tps`. -/
def entryOf {β : Type} (l : List (Id × List Ty × β)) (f : Id) (tps : List Ty) : Option β :=
  (l.find? fun e => e.1 == f && tysEq e.2.1 tps).map (·.2.2)

theorem entryOf_mem {β : Type} {l : List (Id × List Ty × β)} {f : Id} {tps : List Ty} {x : β}
    (h : entryOf l f tps = some x) : (f, tps, x) ∈ l := by
  unfold entryOf at h
  obtain ⟨⟨f', tps', x'⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, h2⟩ := hp
  cases tysEq_eq h2
  exact List.mem_of_find?_eq_some he

/-- How many type parameters the signature gives the sort `s`: none to those whose constructors have no
kinds in terms of these, such as the sorts whose fields hold bags, and for the sorts with type parameters
that `sorts` doesn't list, those of `arities`. -/
def CSig.arity (S : CSig) (s : Id) : Option Nat :=
  match S.sorts.lookup s with
  | some (tps, _) => some tps.length
  | none => if S.ctors.any (·.2.1 == s) && !S.pctors.any (·.2.1 == s) then some 0 else S.arities.lookup s

def CSig.sig (S : CSig) : Sig where
  ctors c := S.ctors.lookup c
  funs f is := entryAt S.funs f is
  unint f is := entryAt S.unint f is
  flat f is := S.flat.contains (f, is)
  sorts s := S.sorts.lookup s
  elemKind i := match S.elems[i]? with | some e => e.1 | none => .elem i
  paramKind := S.paramKind
  flatElem i := match S.elems[i]? with | some e => e.2.1 | none => false
  quant i := match S.elems[i]? with | some e => e.2.2 | none => false
  funsAt f tps := entryOf S.funsAt f tps
  pctors c := S.pctors.lookup c
  merge := S.merge
  mergeTys _ tps := S.mergeAt.any (tysEq tps)
  drop := S.drop.map Prod.snd
  dropTys T := S.dropTys.any (tyEq T)
  keyTy Te k t := KTy S.arity S.paramKind (fun i => match S.elems[i]? with | some e => e.1 | none => .elem i)
    (fun i T => Te i T ∧ (decide (i < S.elems.length) && !S.nonFo.contains i) = true) k t
  calls f := S.calls.lookup f
  invs s := S.invs.lookup s
  totalFns := S.totalFns
  asms := S.asms
  skips := S.skips
  total f is := S.total.contains (f, is)
  totalAt f tps := S.totalAt.any fun e => e.1 == f && tysEq e.2 tps
  cmpArgs ks := S.cmpArgs.any (kindsEq ks)
  lamTys Te ts ks := ∀ L p, S.lam = some (L, p) → Te = (fun i T => (i, T) ∈ L) → p ts ks = true
  foElem i := decide (i < S.elems.length) && !S.nonFo.contains i
  refine Te Γ k x p p' := ∃ L, (L, Γ, k, x, p, p') ∈ S.preds ∧ Te = fun i T => (i, T) ∈ L
  oneWay Te _ k t t' := ∃ L, (L, k, t, t') ∈ S.fns ∧ Te = fun i T => (i, T) ∈ L
  eqs s := S.eqs.lookup s

/-- The types of the keys of maps of the signature are those of `KTy`. -/
theorem CSig.keysK (S : CSig) : KeysK S.sig S.arity S.sig.foElem := fun _ _ _ => Iff.rfl

/-- The types of the elements of bags in a context: each with the elements that it is the type of.
Several types may be of the same elements, such as a type parameter of a function and the type that
it stands for. -/
abbrev Types := List (Nat × Ty)

/-- `T` is a type of the elements `i`. -/
def TeOf (Te : Types) (i : Nat) (T : Ty) : Prop := (i, T) ∈ Te

/-- The types `tps` are of the elements `is`. -/
def typesAt (Te : Types) : List Nat → List Ty → Bool
  | [], [] => true
  | i :: is, t :: ts => Te.any (fun p => p.1 == i && tyEq p.2 t) && typesAt Te is ts
  | _, _ => false

theorem typesAt_sound {Te : Types} : ∀ {is : List Nat} {ts : List Ty},
    typesAt Te is ts = true → ElemTys (TeOf Te) is ts
  | [], [], _ => .nil
  | i :: is, t :: ts, h => by
    simp only [typesAt, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨j, u⟩, hm, rfl, hu⟩, hr⟩ := h
    cases tyEq_eq hu
    exact .cons hm (typesAt_sound hr)
  | [], _ :: _, h | _ :: _, [], h => by simp [typesAt] at h

/-- The kinds of the parameters and of the result of `f` in `l` at the type arguments `tps`, where
these are types of elements; without operations of bags, where `u`, and with values where their
encodings have some, where `cl`. -/
def CSig.entry (S : CSig) (l : List (Id × List Nat × List Kind × Kind)) (Te : Types) (f : Id)
    (tps : List Ty) (cl u : Bool) : Option (List Kind × Kind) :=
  l.findSome? fun e =>
    if e.1 == f && typesAt Te e.2.1 tps && (!u || S.flat.contains (f, e.2.1)) &&
        (!cl || S.total.contains (f, e.2.1)) then
      entryAt l f e.2.1
    else none

theorem CSig.entry_sound {S : CSig} {l : List (Id × List Nat × List Kind × Kind)} {Te : Types}
    {f : Id} {tps : List Ty} {cl u : Bool} {x : List Kind × Kind}
    (h : S.entry l Te f tps cl u = some x) :
    ∃ is, entryAt l f is = some x ∧ ElemTys (TeOf Te) is tps ∧
      (u = true → S.sig.flat f is = true) ∧ (cl = true → S.sig.total f is = true) := by
  obtain ⟨e, _, he⟩ := List.exists_of_findSome?_eq_some h
  split at he
  · next hc =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    exact ⟨_, he, typesAt_sound hc.1.1.2, fun hu => hc.1.2.resolve_left (by simp [hu]),
      fun hc' => hc.2.resolve_left (by simp [hc'])⟩
  · cases he

/-- Whether a kind is one of those of the results of invariants. -/
def truthOf : Kind → Bool
  | .bool | .prop => true
  | _ => false

/-- Whether the sort `s` has no invariant, or one that `InvCall` describes. -/
def invCheck (S : CSig) (Te : Types) (cl u : Bool) (s : Id) (tps : List Ty) (k : Kind) : Bool :=
  match S.invs.lookup s with
  | none => true
  | some g =>
    match S.entry S.funs Te g tps cl u with
    | some ([k'], kb) => kindEq k' k && truthOf kb
    | some _ => false
    | none => !u && (match entryOf S.funsAt g tps with
      | some ([k'], kb) => kindEq k' k && truthOf kb && (!cl || S.sig.totalAt g tps)
      | _ => false)

theorem truthOf_sound : ∀ {k : Kind}, truthOf k = true → k = .bool ∨ k = .prop
  | .bool, _ => .inl rfl
  | .prop, _ => .inr rfl

theorem invCheck_sound {S : CSig} {Te : Types} {cl u : Bool} {s : Id} {tps : List Ty} {k : Kind}
    (h : invCheck S Te cl u s tps k = true) :
    ∀ g, S.sig.invs s = some g → InvCall S.sig (TeOf Te) cl u g tps k := by
  intro g hg
  unfold invCheck at h
  rw [show S.invs.lookup s = some g from hg] at h
  dsimp only at h
  split at h
  · next k' kb he =>
    simp only [Bool.and_eq_true] at h
    cases kindEq_eq h.1
    obtain ⟨is, he, hts, hu, hcl⟩ := S.entry_sound he
    exact ⟨kb, truthOf_sound h.2, .inl ⟨is, he, .inl hts, hu, hcl⟩⟩
  · cases h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hu, h⟩ := h
    split at h
    · next k' kb he =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      cases kindEq_eq h.1.1
      exact ⟨kb, truthOf_sound h.1.2, .inr ⟨he, hu, fun hc => h.2.resolve_left (by simp [hc])⟩⟩
    · cases h

/-- Whether a type is of `FlatTy`. -/
def flatCheck : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | .RefinementType _ t _ => flatCheck t
  | _ => false

theorem flatCheck_sound : ∀ {t : Ty}, flatCheck t = true → FlatTy t
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .UnitType, _ => .prim .unit
  | .CharType, _ => .prim .char
  | .RealType, _ => .prim .real
  | .StringType, _ => .prim .string
  | .BVType _ _, h => .prim (.bv (by simpa [flatCheck] using h))
  | .FPType _ _, h => .prim (.fp (by simpa [flatCheck] using h))
  | .RoundingModeType, _ => .prim .rm
  | .RefinementType _ t _, h => .refine (flatCheck_sound (by simpa [flatCheck] using h))

/-- Whether the predicate of a component of a dependent tuple, if it has one, calls only the
functions of `S.calls` and refers only to its own variable and to those of `X`. -/
def sigPredCheck (S : CSig) (X : List Id) : Ty → Bool
  | .RefinementType y _ p => Inox.CallPred.callCheck S.sig.calls (y :: predVars p) p p &&
      (predVars p).all (fun z => z == y || X.contains z)
  | _ => true

/-- Whether the predicates of the components of a dependent tuple satisfy `sigPredCheck`, each
in scope of the earlier components. -/
def sigCheck (S : CSig) : List Id → List Param → Ty → Bool
  | X, [], u => sigPredCheck S X u
  | X, .Param x t :: ps, u => sigPredCheck S X t && sigCheck S (x :: X) ps u

theorem sigPredCheck_sound {S : CSig} {X : List Id} :
    ∀ {t : Ty}, sigPredCheck S X t = true → SigPred (Inox.CallPred.Pred S.sig.calls) X t
  | .RefinementType y t p, h => by
    simp only [sigPredCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at h
    exact ⟨(Inox.CallPred.callCheck_sound h.1).2, h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .ADTType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => trivial

theorem sigCheck_sound {S : CSig} {u : Ty} :
    ∀ {X : List Id} {ps : List Param}, sigCheck S X ps u = true →
      SigOk (Inox.CallPred.Pred S.sig.calls) X ps u
  | X, [], h => by simp only [sigCheck] at h; exact sigPredCheck_sound h
  | X, .Param x t :: ps, h => by
    simp only [sigCheck, Bool.and_eq_true] at h
    exact ⟨sigPredCheck_sound h.1, sigCheck_sound h.2⟩

theorem sizeOf_baseTy_le (t : Ty) : sizeOf (baseTy t) ≤ sizeOf t := by
  cases t <;> simp [baseTy]; omega

mutual
/-- Whether a type is of `PureTy`, with the type parameters `B`. -/
def pureCheck (S : CSig) (B : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | .TypeParameter a => B.contains a
  | .ADTType s args =>
    (match S.sorts.lookup s with
      | some (tps, _) => args.length == tps.length
      | none => false) && pureChecks S B args
  | .RefinementType x t p => pureCheck S B t &&
      Inox.CallPred.callCheck S.sig.calls (x :: predVars p) p p && (predVars p).all (· == x)
  | .MapType k t => pureCheck S B k && flatCheck k && pureCheck S B t && flatCheck t && flatKey k
  | .TupleType ts => pureAll S B ts
  | .SetType t => pureCheck S B t && flatCheck t
  | .SigmaType ps u => pureParams S B ps && pureCheck S B (baseTy u) && sigCheck S [] ps u
  | _ => false
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals (try have := sizeOf_baseTy_le u)
  all_goals omega
/-- Whether the types of parameters, without their refinements at the top, are of `PureTy`. -/
def pureParams (S : CSig) (B : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => pureCheck S B (baseTy t) && pureParams S B ps
termination_by ps => sizeOf ps
decreasing_by all_goals (simp_wf; first | omega | (have := sizeOf_baseTy_le t; omega))
def pureAll (S : CSig) (B : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => pureCheck S B t && pureAll S B ts
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
def pureChecks (S : CSig) (B : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => pureCheck S B t && kindEq (pureKind S.paramKind t) S.paramKind && pureChecks S B ts
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

mutual
theorem pureCheck_sound {S : CSig} {B : List Id} :
    ∀ {t : Ty}, pureCheck S B t = true →
      PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B t
  | .IntegerType, _ => .int B
  | .BooleanType, _ => .bool B
  | .UnitType, _ => .prim B .unit
  | .CharType, _ => .prim B .char
  | .RealType, _ => .prim B .real
  | .StringType, _ => .prim B .string
  | .BVType _ _, h => .prim B (.bv (by simpa [pureCheck] using h))
  | .FPType _ _, h => .prim B (.fp (by simpa [pureCheck] using h))
  | .RoundingModeType, _ => .prim B .rm
  | .TypeParameter a, h => .tparam (by simpa [pureCheck] using h)
  | .ADTType s args, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · next tps ctors hl =>
      obtain ⟨ha, hok⟩ := pureChecks_sound h2
      exact .adt (by simpa [CSig.sig] using hl) (by simpa using h1) ha hok
    · cases h1
  | .RefinementType x t p, h => by
    simp only [pureCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact .refine (pureCheck_sound h.1.1) (Inox.CallPred.callCheck_sound h.1.2).2 h.2
  | .SigmaType ps u, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    exact .sigma (pureParams_sound h.1.1) (pureCheck_sound h.1.2) (sigCheck_sound h.2)
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by
    simp [pureCheck] at h
  | .MapType k t, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    exact .map (pureCheck_sound h.1.1.1.1) (flatCheck_sound h.1.1.1.2) (pureCheck_sound h.1.1.2)
      (flatCheck_sound h.1.2) h.2
  | .TupleType ts, h => by
    simp only [pureCheck] at h
    exact .tuple (pureAll_sound h)
  | .SetType t, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    exact .set (pureCheck_sound h.1) (flatCheck_sound h.2)
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals (try have := sizeOf_baseTy_le u)
  all_goals omega
theorem pureParams_sound {S : CSig} {B : List Id} :
    ∀ {ps : List Param}, pureParams S B ps = true →
      ∀ p ∈ ps, PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B (baseTy (paramTy p))
  | [], _ => by simp
  | .Param x t :: ps, h => by
    have key : pureCheck S B (baseTy t) = true ∧ pureParams S B ps = true := by
      simpa [pureParams] using h
    have p1 := pureCheck_sound key.1
    have p2 := pureParams_sound key.2
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · simpa [paramTy] using p1
    · exact p2 p hp
termination_by ps _ => sizeOf ps
decreasing_by
  all_goals simp_wf
  all_goals (have := sizeOf_baseTy_le t; omega)
theorem pureAll_sound {S : CSig} {B : List Id} :
    ∀ {ts : List Ty}, pureAll S B ts = true →
      ∀ t ∈ ts, PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B t
  | [], _ => by simp
  | t :: ts, h => by
    simp only [pureAll, Bool.and_eq_true] at h
    have p1 := pureCheck_sound h.1
    have p2 := pureAll_sound h.2
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact p1
    · exact p2 t' ht'
termination_by ts _ => sizeOf ts
decreasing_by
  all_goals simp_wf
  all_goals omega
theorem pureChecks_sound {S : CSig} {B : List Id} :
    ∀ {ts : List Ty}, pureChecks S B ts = true →
      (∀ t ∈ ts, PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B t) ∧
        (∀ t ∈ ts, S.sig.ok t)
  | [], _ => ⟨by simp, by simp⟩
  | t :: ts, h => by
    simp only [pureChecks, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2⟩ := pureChecks_sound h3
    have p1 := pureCheck_sound h1
    refine ⟨fun t' ht' => ?_, fun t' ht' => ?_⟩
    · rcases List.mem_cons.1 ht' with rfl | ht'
      · exact p1
      · exact g1 t' ht'
    · rcases List.mem_cons.1 ht' with rfl | ht'
      · exact kindEq_eq h2
      · exact g2 t' ht'
termination_by ts _ => sizeOf ts
decreasing_by all_goals simp_wf; omega
end

/-- Whether a constructor of `S.pctors` is of the sort `s`. -/
def hasPCtor (S : CSig) (s : Id) : Bool := S.pctors.any fun e => (S.pctors.lookup e.1).any (·.1 == s)

theorem hasPCtor_sound {S : CSig} {s : Id} (h : hasPCtor S s = true) : ∃ c fs, S.sig.pctors c = some (s, fs) := by
  obtain ⟨e, -, he⟩ := List.any_eq_true.1 h
  obtain ⟨⟨s', fs⟩, h1, h2⟩ := (Option.any_eq_true _ _).1 he
  simp only [beq_iff_eq] at h2
  subst h2
  exact ⟨e.1, fs, by simpa [CSig.sig] using h1⟩

theorem hasPCtor_of {S : CSig} {s c : Id} {fs : List (Id × Kind)} (h : S.sig.pctors c = some (s, fs)) :
    hasPCtor S s = true := by
  have h' : S.pctors.lookup c = some (s, fs) := by simpa [CSig.sig] using h
  exact List.any_eq_true.2 ⟨(c, s, fs), mem_of_lookup h', by simp [h']⟩

mutual
/-- The kind of the values of a type of `InstKind`, whose type parameters have the kinds `G`. -/
def instCheck (S : CSig) (G : List (Id × Kind)) : Ty → Option Kind
  | .TypeParameter a => G.lookup a
  | .TupleType ts =>
    if pureCheck S [] (.TupleType ts) then some (pureKind S.paramKind (.TupleType ts)) else
      (instsCheck S G ts).map .tuple
  | .ADTType s args =>
    if pureCheck S [] (.ADTType s args) then some (pureKind S.paramKind (.ADTType s args)) else
      match S.sorts.lookup s with
      | some (tps, _) =>
        if args.length == tps.length && hasPCtor S s then (instsCheck S G args).map (.app s) else none
      | none => none
  | t => if pureCheck S [] t then some (pureKind S.paramKind t) else none
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  omega
/-- The kinds of the types of a type of tuples. -/
def instsCheck (S : CSig) (G : List (Id × Kind)) : List Ty → Option (List Kind)
  | [] => some []
  | t :: ts => (instCheck S G t).bind fun k => (instsCheck S G ts).map (k :: ·)
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

theorem instCheck_sound {S : CSig} {G : List (Id × Kind)} : ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n →
    instCheck S G t = some k → S.sig.inst G t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, h => by
    have tuple : ∀ {ts : List Ty} {ks : List Kind}, sizeOf ts < n → instsCheck S G ts = some ks →
        S.sig.inst G (.TupleType ts) (.tuple ks) := by
      intro ts
      induction ts with
      | nil => intro ks _ h; simp only [instsCheck, Option.some.injEq] at h; subst h; exact .tupleNil
      | cons t ts ih =>
        intro ks hs h
        simp only [instsCheck] at h
        obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ks', hk', rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [List.cons.sizeOf_spec] at hs
        exact .tupleCons (instCheck_sound n (by omega) hk) (ih (by omega) hk')
    rw [instCheck.eq_def] at h
    split at h
    · exact .tparam h
    · split at h
      · next hc => cases h; exact .pure (pureCheck_sound hc)
      · obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.1 h
        exact tuple (by simp at hn; omega) hk
    · split at h
      · next hc => cases h; exact .pure (pureCheck_sound hc)
      · split at h
        · next tps ctors hl =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.1 h
            exact .app (by simpa [CSig.sig] using hl) hc.1 (tuple (by simp at hn; omega) hk)
              (hasPCtor_sound hc.2)
          · cases h
        · cases h
    · split at h
      · next hc => cases h; exact .pure (pureCheck_sound hc)
      · cases h

/-- The fields `ps` of a constructor are of the kinds `ks` (`PFields`). -/
def pfieldsCheck (S : CSig) (tps : List Id) : List Param → List Kind → Bool
  | [], [] => true
  | p :: ps, k :: ks =>
    (instCheck S (paramKindsAt 0 tps) (paramTy p)).any (kindEq · k) && pfieldsCheck S tps ps ks
  | _, _ => false

theorem pfieldsCheck_sound {S : CSig} {tps : List Id} : ∀ {ps : List Param} {ks : List Kind},
    pfieldsCheck S tps ps ks = true → PFields S.sig.inst tps ps ks
  | [], [], _ => trivial
  | p :: ps, k :: ks, h => by
    simp only [pfieldsCheck, Bool.and_eq_true] at h
    obtain ⟨k', h1, h2⟩ := (Option.any_eq_true _ _).1 h.1
    cases kindEq_eq h2
    exact ⟨instCheck_sound _ (Nat.lt_succ_self _) h1, pfieldsCheck_sound h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [pfieldsCheck] at h

/-- Whether the constructors of the sorts of `S.pctors` have fields of the kinds of their types
(`Sig.PCtorsOk`). -/
def pctorsCheck (S : CSig) : Bool :=
  S.sorts.all fun (s, tps, ctors) => !hasPCtor S s || ctors.all fun (c, ps) =>
    match S.pctors.lookup c with
    | some (s', fs) => s' == s && pfieldsCheck S tps ps (fs.map Prod.snd)
    | none => false

theorem pctorsCheck_sound {S : CSig} (h : pctorsCheck S = true) : S.sig.PCtorsOk := by
  intro s tps ctors hs hp c ps hc
  have hs' : S.sorts.lookup s = some (tps, ctors) := by simpa [CSig.sig] using hs
  have h1 := List.all_eq_true.1 h _ (mem_of_lookup hs')
  obtain ⟨c0, fs0, hc0⟩ := hp
  simp only [hasPCtor_of hc0, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.1 h1 _ hc
  simp only at h2
  split at h2
  · next s' fs hl =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨rfl, h3⟩ := h2
    exact ⟨fs, by simpa [CSig.sig] using hl, pfieldsCheck_sound h3⟩
  · cases h2

/-- The equality of lists of fields. -/
def fieldsEq : List (Id × Kind) → List (Id × Kind) → Bool
  | [], [] => true
  | (f, k) :: r, (f', k') :: r' => f == f' && kindEq k k' && fieldsEq r r'
  | _, _ => false

theorem fieldsEq_eq : ∀ {a b : List (Id × Kind)}, fieldsEq a b = true → a = b
  | [], [], _ => rfl
  | (f, k) :: r, (f', k') :: r', h => by
    simp only [fieldsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, kindEq_eq h.1.2, fieldsEq_eq h.2]

/-- Whether the sorts of the signature are well formed and their constructors have the kinds of
their fields. -/
def sortOk (S : CSig) : Id × List Id × List (Id × List Param) → Bool
  | (s, tps, ctors) => ctors.all fun (c, ps) =>
    ps.all (fun p => pureCheck S tps (paramTy p)) &&
      match S.ctors.lookup c with
      | some (s', fs) => s' == s &&
          fieldsEq fs (ps.map fun p => (paramId p, pureKind S.paramKind (paramTy p)))
      | none => false

def sigOk (S : CSig) : Bool :=
  S.sorts.all (sortOk S) && S.invs.all (fun (s, f) => (S.sorts.lookup s).isNone || (S.calls.lookup f).isSome)

theorem sigOk_sound {S : CSig} (h : sigOk S = true) : S.sig.Ok := by
  have get : ∀ s tps ctors, S.sig.sorts s = some (tps, ctors) → ∀ c ps, (c, ps) ∈ ctors →
      (ps.all (fun p => pureCheck S tps (paramTy p)) &&
        match S.ctors.lookup c with
        | some (s', fs) => s' == s &&
            fieldsEq fs (ps.map fun p => (paramId p, pureKind S.paramKind (paramTy p)))
        | none => false) = true := by
    intro s tps ctors hs c ps hc
    have h1 := List.all_eq_true.1 (by simp only [sigOk, Bool.and_eq_true] at h; exact h.1) _
      (mem_of_lookup (by simpa [CSig.sig] using hs))
    exact List.all_eq_true.1 h1 _ hc
  refine ⟨fun s tps ctors hs c ps hc p hp => ?_, fun s tps ctors hs c ps hc => ?_,
    fun s d f hd hf => ?_⟩
  rotate_left 2
  · simp only [sigOk, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 _ (mem_of_lookup (by simpa [CSig.sig] using hf))
    rw [show S.sorts.lookup s = some d by simpa [CSig.sig] using hd] at this
    simp only [Option.isNone_some, Bool.false_or, Option.isSome_iff_exists] at this
    obtain ⟨⟨ps, body⟩, hb⟩ := this
    exact ⟨ps, body, by simpa [CSig.sig] using hb⟩
  · have h2 := get s tps ctors hs c ps hc
    simp only [Bool.and_eq_true, List.all_eq_true] at h2
    exact pureCheck_sound (h2.1 p hp)
  · have h2 := get s tps ctors hs c ps hc
    simp only [Bool.and_eq_true] at h2
    obtain ⟨_, h2⟩ := h2
    split at h2
    · next s' fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, h3⟩ := h2
      simp only [CSig.sig, hl, fieldsEq_eq h3]
    · cases h2

/-- The equality of parameters. -/
def paramsEq : List Param → List Param → Bool
  | [], [] => true
  | .Param x t :: ps, .Param x' t' :: ps' => x == x' && tyEq t t' && paramsEq ps ps'
  | _, _ => false

theorem paramsEq_eq : ∀ {a b : List Param}, paramsEq a b = true → a = b
  | [], [], _ => rfl
  | .Param x t :: ps, .Param x' t' :: ps', h => by
    simp only [paramsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyEq_eq h.1.2, paramsEq_eq h.2]

/-- Whether a type is of `Inhab`. -/
def inhabCheck (S : CSig) (Te : Types) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .TypeParameter a => Te.any fun p => tyEq p.2 (.TypeParameter a) && S.sig.quant p.1 &&
      inhKind (S.sig.elemKind p.1)
  | _ => false

theorem inhabCheck_sound {S : CSig} {Te : Types} : ∀ {t : Ty}, inhabCheck S Te t = true →
    Inhab S.sig (TeOf Te) t
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .TypeParameter a, h => by
    simp only [inhabCheck, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨i, T⟩, hm, ⟨hT, hq⟩, hi⟩ := h
    cases tyEq_eq hT
    exact .elem hm hq hi
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [inhabCheck] at h

/-- The variables other than `ids`. -/
def dropIds (ids : List Id) (Γ : List (Id × Kind)) : List (Id × Kind) :=
  Γ.filter fun p => !ids.contains p.1

theorem lookup_drop (ids : List Id) : ∀ (Γ : List (Id × Kind)) (x : Id),
    (dropIds ids Γ).lookup x = if x ∈ ids then none else Γ.lookup x
  | [], x => by simp [dropIds]
  | (y, k) :: Γ, x => by
    have ih := lookup_drop ids Γ x
    simp only [dropIds] at ih ⊢
    rw [List.filter_cons]
    by_cases hy : y ∈ ids
    · have hc : ids.contains y = true := by simpa using hy
      simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, ih]
      by_cases hx : x ∈ ids
      · simp [hx]
      · have hb : (x == y) = false := by simpa using (fun e : x = y => hx (e ▸ hy))
        simp [hx, List.lookup, hb]
    · have hc : ids.contains y = false := by simpa using hy
      simp only [hc, Bool.not_false, ite_true]
      by_cases hxy : x = y
      · subst hxy
        simp [List.lookup, hy]
      · have hb : (x == y) = false := by simpa using hxy
        simp only [List.lookup, hb, ih]

mutual
/-- Whether two types of quantified parameters are the same: equal types of `tyEq`, where
refinements, also in the arguments of sorts and in maps, may have equal predicates of
`CallExpr`. -/
def paramTyEq (S : CSig) : Ty → Ty → Bool
  | .RefinementType y b p, .RefinementType y' b' p' =>
    y == y' && paramTyEq S b b' &&
      (exprEq p p' || Inox.CallPred.callCheck S.sig.calls (y :: predVars p) p p')
  | .ADTType s as, .ADTType s' bs => s == s' && paramTysEq S as bs
  | .MapType k v, .MapType k' v' => paramTyEq S k k' && paramTyEq S v v'
  | .TupleType as, .TupleType bs => paramTysEq S as bs
  | .SetType a, .SetType b => paramTyEq S a b
  | .SigmaType ps u, .SigmaType ps' u' => paramPsEq S ps ps' && paramTyEq S u u'
  | t, t' => tyEq t t'
def paramTysEq (S : CSig) : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => paramTyEq S t t' && paramTysEq S ts ts'
  | _, _ => false
def paramPsEq (S : CSig) : List Param → List Param → Bool
  | [], [] => true
  | .Param x t :: ps, .Param x' t' :: ps' => x == x' && paramTyEq S t t' && paramPsEq S ps ps'
  | _, _ => false
end

theorem paramTyEq_eq {S : CSig} {t t' : Ty} : paramTyEq S t t' = true → t = t' := by
  induction t, t' using paramTyEq.induct (motive_3 := fun ts ts' =>
      paramTysEq S ts ts' = true → ts = ts') (motive_2 := fun ps ps' =>
      paramPsEq S ps ps' = true → ps = ps') with
  | case1 y b p y' b' p' ih =>
    intro h
    simp only [paramTyEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hb⟩, hp⟩ := h
    rw [ih hb]
    rcases hp with hp | hp
    · rw [exprEq_eq hp]
    · rw [(Inox.CallPred.callCheck_sound hp).1]
  | case2 s as s' bs ih =>
    intro h
    simp only [paramTyEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, ih h.2]
  | case3 k v k' v' ihk ihv =>
    intro h
    simp only [paramTyEq, Bool.and_eq_true] at h
    rw [ihk h.1, ihv h.2]
  | case4 as bs ih =>
    intro h
    simp only [paramTyEq] at h
    rw [ih h]
  | case5 a b ih =>
    intro h
    simp only [paramTyEq] at h
    rw [ih h]
  | case6 ps u ps' u' ihp ihu =>
    intro h
    simp only [paramTyEq, Bool.and_eq_true] at h
    rw [ihp h.1, ihu h.2]
  | case7 =>
    intro h
    unfold paramTyEq at h
    split at h <;> first | (exact tyEq_eq h) | (exfalso; solve_by_elim)
  | case8 => rfl
  | case9 t ts t' ts' ih ihs =>
    rename_i h
    simp only [paramTysEq, Bool.and_eq_true] at h
    rw [ih h.1, ihs h.2]
  | case10 =>
    rename_i h
    unfold paramTysEq at h
    split at h <;> first | (simp at h; done) | (exfalso; solve_by_elim)
  | case11 => rfl
  | case12 x t ps x' t' ps' ih ihs =>
    rename_i h
    simp only [paramPsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, ih h.1.2, ihs h.2]
  | case13 =>
    rename_i h
    unfold paramPsEq at h
    split at h <;> first | (simp at h; done) | (exfalso; solve_by_elim)

mutual
/-- Whether a type is the type `T` or a refinement of it (`Refines`). -/
def refinesCheck (T : Ty) : Ty → Bool
  | .RefinementType x t p => tyEq T (.RefinementType x t p) || refinesCheck T t
  | .TupleType us => match T with
    | .TupleType ts => refinesChecks ts us
    | _ => false
  | .BagType u => match T with
    | .BagType t => refinesCheck t u
    | _ => false
  | .SetType u => match T with
    | .SetType t => refinesCheck t u
    | _ => false
  | .MapType k u => match T with
    | .MapType l t => refinesCheck l k && refinesCheck t u
    | _ => false
  | .ADTType s us => match T with
    | .ADTType s' ts => s' == s && refinesChecks ts us
    | _ => false
  | A => tyEq T A
/-- Whether types are of `Refines`, each of that at its position. -/
def refinesChecks (ts : List Ty) : List Ty → Bool
  | [] => ts.isEmpty
  | u :: us => match ts with
    | t :: ts => refinesCheck t u && refinesChecks ts us
    | [] => false
end

mutual
theorem refinesCheck_sound : ∀ {T A : Ty}, refinesCheck T A = true → Inox.Encoded.Refines T A
  | T, .RefinementType x t p, h => by
    simp only [refinesCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · cases tyEq_eq h; exact .refl
    · exact .refine (refinesCheck_sound h)
  | T, .TupleType us, h => by
    simp only [refinesCheck] at h
    split at h
    · exact refinesChecks_sound h
    · cases h
  | T, .BagType u, h => by
    simp only [refinesCheck] at h
    split at h
    · exact .bag (refinesCheck_sound h)
    · cases h
  | T, .SetType u, h => by
    simp only [refinesCheck] at h
    split at h
    · exact .set (refinesCheck_sound h)
    · cases h
  | T, .MapType k u, h => by
    simp only [refinesCheck] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact .map (refinesCheck_sound h.1) (refinesCheck_sound h.2)
    · cases h
  | T, .ADTType s us, h => by
    simp only [refinesCheck] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact .adt (refinesChecks_sound h)
    · cases h
  | _, .IntegerType, h | _, .BooleanType, h | _, .UnitType, h | _, .CharType, h | _, .RealType, h
  | _, .StringType, h | _, .BVType _ _, h | _, .FPType _ _, h | _, .RoundingModeType, h
  | _, .TypeParameter _, h | _, .FunctionType _ _, h | _, .PropType, h | _, .PiType _ _, h
  | _, .SigmaType _ _, h => by
    simp only [refinesCheck] at h
    cases tyEq_eq h
    exact .refl
theorem refinesChecks_sound : ∀ {ts us : List Ty}, refinesChecks ts us = true →
    Inox.Encoded.Refines (.TupleType ts) (.TupleType us)
  | ts, [], h => by
    simp only [refinesChecks, List.isEmpty_iff] at h
    subst h; exact .refl
  | [], _ :: _, h => by simp [refinesChecks] at h
  | t :: ts, u :: us, h => by
    simp only [refinesChecks, Bool.and_eq_true] at h
    exact .tupleCons (refinesCheck_sound h.1) (refinesChecks_sound h.2)
end

/-- The kind `k` is that of the elements `i` of bags (`BagKind`). -/
def bagKindCheck (S : CSig) (i : Nat) (k : Kind) : Bool :=
  (kindEq k (.elem i) || kindEq k (S.sig.elemKind i)) && S.sig.foElem i

theorem bagKindCheck_sound {S : CSig} {i : Nat} {k : Kind} (h : bagKindCheck S i k = true) :
    BagKind S.sig i k := by
  simp only [bagKindCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.imp kindEq_eq kindEq_eq, h.2⟩

/-- The constructors of the sorts, with and without type parameters. -/
def CSig.allCtors (S : CSig) : List (Id × Id × List (Id × Kind)) := S.ctors ++ S.pctors

/-- Whether no constructor of the sorts `A` has a function in its fields. -/
def foSig (S : CSig) (A : List Id) : Bool :=
  S.allCtors.all fun (_, s, fs) => !A.contains s ||
    foKinds A.contains (fs.map Prod.snd) && elemsFos S.sig.foElem (fs.map Prod.snd)

theorem foSig_sound {S : CSig} {A : List Id} (h : foSig S A = true) :
    S.sig.fo A.contains := by
  have key : ∀ c s fs, (c, s, fs) ∈ S.allCtors → A.contains s = true →
      foKinds A.contains (fs.map Prod.snd) = true ∧ elemsFos S.sig.foElem (fs.map Prod.snd) = true := by
    intro c s fs hmem hs
    have h := List.all_eq_true.1 h _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
    rw [hs] at h
    simpa using h
  exact ⟨fun c s fs hc => key c s fs (List.mem_append_left _ (mem_of_lookup hc)),
    fun c s fs hc => key c s fs (List.mem_append_right _ (mem_of_lookup hc))⟩

/-- The sorts that have no functions in them, removing those that do until none is left. -/
def foSorts (S : CSig) : List Id :=
  go (S.allCtors.length + 1) (S.allCtors.map (·.2.1))
where
  go : Nat → List Id → List Id
    | 0, A => A
    | n + 1, A =>
      let A' := A.filter fun s =>
        S.allCtors.all fun (_, s', fs) => s' != s || foKinds A.contains (fs.map Prod.snd)
      if A'.length == A.length then A else go n A'

/-- Whether the values of the kind `k` have no functions in them. -/
def foCheck (S : CSig) (k : Kind) : Bool :=
  foKind (foSorts S).contains k && foSig S (foSorts S) && elemsFo S.sig.foElem k

theorem foCheck_sound {S : CSig} {k : Kind} (h : foCheck S k = true) : Fo S.sig k := by
  simp only [foCheck, Bool.and_eq_true] at h
  exact ⟨_, foSig_sound h.1.2, h.1.1, h.2⟩

/-- Whether `A` and `A'` are refinements of a type without the datatype of the encoder and of what the
encoder makes of it. -/
def encOk (N : Inox.Bags.Names) (A A' : Ty) : Bool :=
  refinesCheck (erase A) A && refinesCheck (encTy N (erase A)) A' && noBag N (erase A)

theorem encOk_sound {N : Inox.Bags.Names} {A A' : Ty} (h : encOk N A A' = true) :
    Refines (erase A) A ∧ Refines (encTy N (erase A)) A' ∧ noBag N (erase A) = true := by
  simp only [encOk, Bool.and_eq_true] at h
  exact ⟨refinesCheck_sound h.1.1, refinesCheck_sound h.1.2, h.2⟩

/-- The types of the elements are the same. -/
def typesEq : Types → Types → Bool
  | [], [] => true
  | (i, T) :: l, (j, U) :: l' => i == j && tyEq T U && typesEq l l'
  | _, _ => false

theorem typesEq_eq : ∀ {l l' : Types}, typesEq l l' = true → l = l'
  | [], [], _ => rfl
  | (i, T) :: l, (j, U) :: l', h => by
    simp only [typesEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyEq_eq h.1.2, typesEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [typesEq] at h

/-- Whether two lists of variables with their kinds are equal. -/
def ctxEq : List (Id × Kind) → List (Id × Kind) → Bool
  | [], [] => true
  | (x, k) :: Γ, (y, k') :: Γ' => x == y && kindEq k k' && ctxEq Γ Γ'
  | _, _ => false

theorem ctxEq_eq : ∀ {Γ Γ' : List (Id × Kind)}, ctxEq Γ Γ' = true → Γ = Γ'
  | [], [], _ => rfl
  | (x, k) :: Γ, (y, k') :: Γ', h => by
    simp only [ctxEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, kindEq_eq h.1.2, ctxEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [ctxEq] at h

/-- Whether `p'` is what the encoder makes of the predicate `p` on `x`, a value of the kind `k` after the
variables `Γ` (the components before it of a dependent tuple), by the predicates of the signature. -/
def predCheck (S : CSig) (Te : Types) (Γ : List (Id × Kind)) (k : Kind) (x : Id) (p p' : Expr) : Bool :=
  S.preds.any fun e => ctxEq e.2.1 Γ && kindEq e.2.2.1 k && e.2.2.2.1 == x && exprEq e.2.2.2.2.1 p &&
    exprEq e.2.2.2.2.2 p' && typesEq e.1 Te

theorem predCheck_sound {S : CSig} {Te : Types} {Γ : List (Id × Kind)} {k : Kind} {x : Id} {p p' : Expr}
    (h : predCheck S Te Γ k x p p' = true) : S.sig.refine (TeOf Te) Γ k x p p' := by
  obtain ⟨⟨L, Γ2, k2, x2, q, q'⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, rfl⟩, h2⟩, h3⟩, h4⟩ := h
  cases ctxEq_eq h0
  cases kindEq_eq h1
  cases exprEq_eq h2
  cases exprEq_eq h3
  cases typesEq_eq h4
  exact ⟨Te, hm, rfl⟩

mutual
/-- The kind of a parameter of a quantifier, of the type `t` in the input and `t'` in its encoding
(`ParamKind`). -/
def paramKindCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) : Ty → Ty → Option Kind
  | .TypeParameter a, .TypeParameter b =>
    if a == b then
      (Te.find? fun p => tyEq p.2 (.TypeParameter a) && S.sig.quant p.1 && S.sig.foElem p.1).map
        fun p => S.sig.elemKind p.1
    else none
  | .BagType A, .ADTType s [A'] =>
    if s == N.wbag then
      (paramKindCheck N S Te A A').bind fun k =>
        (Te.find? fun p => refinesCheck p.2 A && refinesCheck (encTy N p.2) A' &&
          bagKindCheck S p.1 k && S.sig.quant p.1).map fun p => .bag p.1
    else none
  | .TupleType ts, .TupleType ts' => (paramKindsCheck N S Te ts ts').map .tuple
  | .SetType A, .SetType A' =>
    if tyEq A A' && pureCheck S [] (.SetType A) then some (pureKind S.paramKind (.SetType A)) else
      (paramKindCheck N S Te A A').bind fun k =>
        if foCheck S k && encOk N A A' then some (.set k) else none
  | .MapType A B, .MapType A' B' =>
    if tyEq A A' && tyEq B B' && pureCheck S [] (.MapType A B) then
      some (pureKind S.paramKind (.MapType A B)) else
      (paramKindCheck N S Te A A').bind fun k => (paramKindCheck N S Te B B').bind fun k' =>
        if foCheck S k && encOk N A A' && encOk N B B' && keyTyB S.arity S.paramKind S.sig.elemKind S.sig.foElem Te k A then some (.map k k') else none
  | .RefinementType x A p, .RefinementType y A' p' =>
    if paramTyEq S (.RefinementType x A p) (.RefinementType y A' p') &&
        pureCheck S [] (.RefinementType x A p) then
      some (pureKind S.paramKind (.RefinementType x A p)) else
      (paramKindCheck N S Te A A').bind fun k =>
        if x == y && predCheck S Te [] k x p p' then some k else none
  | t, t' =>
    if paramTyEq S t t' && pureCheck S [] t then some (pureKind S.paramKind t) else
      ((Te.find? fun p => tyEq p.2 t && S.sig.quant p.1 && S.sig.foElem p.1 && tyEq (encTy N t) t' &&
        noBag N t).map
        fun p => S.sig.elemKind p.1).or
      (if tyEq t t' && pctorsCheck S && (S.sorts.lookup N.wbag).isNone then instCheck S [] t else none)
/-- The kinds of the components of a tuple. -/
def paramKindsCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) :
    List Ty → List Ty → Option (List Kind)
  | [], [] => some []
  | t :: ts, t' :: ts' =>
    (paramKindCheck N S Te t t').bind fun k => (paramKindsCheck N S Te ts ts').map (k :: ·)
  | _, _ => none
end

mutual
theorem paramKindCheck_sound {N : Inox.Bags.Names} {S : CSig} {Te : Types} : ∀ {t t' : Ty} {k : Kind},
    paramKindCheck N S Te t t' = some k → ParamKind S.sig N (TeOf Te) t t' k := by
  intro t t' k h
  unfold paramKindCheck at h
  split at h
  · split at h
    · next hc =>
      obtain rfl := beq_iff_eq.1 hc
      obtain ⟨⟨i, T⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true] at hp
      have hm := List.mem_of_find?_eq_some hf
      rw [tyEq_eq hp.1.1] at hm
      exact .elem hm hp.1.2 ⟨.inr rfl, hp.2⟩ (by simp only [encTy]) (by simp only [noBag])
    · cases h
  · split at h
    · next hc =>
      obtain rfl := beq_iff_eq.1 hc
      obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨i, T⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true] at hp
      exact .bag (paramKindCheck_sound hk) (bagKindCheck_sound hp.1.2) (List.mem_of_find?_eq_some hf)
        (refinesCheck_sound hp.1.1.1) (refinesCheck_sound hp.1.1.2) hp.2
    · cases h
  · obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact paramKindsCheck_sound hk
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      cases tyEq_eq hc.1
      cases h
      exact .pure (pureCheck_sound hc.2)
    · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        cases h
        obtain ⟨h1, h2, h3⟩ := encOk_sound hc.2
        exact .set (paramKindCheck_sound hk) (foCheck_sound hc.1) h1 h2 h3
      · cases h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      cases tyEq_eq hc.1.1
      cases tyEq_eq hc.1.2
      cases h
      exact .pure (pureCheck_sound hc.2)
    · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k', hk', h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        cases h
        obtain ⟨h1, h2, h3⟩ := encOk_sound hc.1.1.2
        obtain ⟨g1, g2, g3⟩ := encOk_sound hc.1.2
        exact .map (paramKindCheck_sound hk) (paramKindCheck_sound hk') (foCheck_sound hc.1.1.1)
          h1 h2 h3 g1 g2 g3 (keyTyB_sound hc.2)
      · cases h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      cases paramTyEq_eq hc.1
      cases h
      exact .pure (pureCheck_sound hc.2)
    · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        cases h
        obtain ⟨rfl, hp⟩ := hc
        exact .refine (paramKindCheck_sound hk) (predCheck_sound hp)
      · cases h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      cases paramTyEq_eq hc.1
      cases h
      exact .pure (pureCheck_sound hc.2)
    · rcases Option.or_eq_some_iff.1 h with h | ⟨-, h2⟩
      · obtain ⟨⟨i, T⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true] at hp
        have hm := List.mem_of_find?_eq_some hf
        rw [tyEq_eq hp.1.1.1.1] at hm
        exact .elem hm hp.1.1.1.2 ⟨.inr rfl, hp.1.1.2⟩ (tyEq_eq hp.1.2).symm hp.2
      · split at h2
        · next hc =>
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          cases tyEq_eq hc.1.1
          exact .inst (instCheck_sound _ (Nat.lt_succ_self _) h2) (pctorsCheck_sound hc.1.2)
            fun d e => by simp [CSig.sig, hc.2] at e
        · cases h2
theorem paramKindsCheck_sound {N : Inox.Bags.Names} {S : CSig} {Te : Types} :
    ∀ {ts ts' : List Ty} {ks : List Kind}, paramKindsCheck N S Te ts ts' = some ks →
      ParamKind S.sig N (TeOf Te) (.TupleType ts) (.TupleType ts') (.tuple ks)
  | [], [], ks, h => by
    simp only [paramKindsCheck, Option.some.injEq] at h
    subst h
    exact .tupleNil
  | t :: ts, t' :: ts', ks, h => by
    simp only [paramKindsCheck] at h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ks', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact .tupleCons (paramKindCheck_sound hk) (paramKindsCheck_sound h')
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [paramKindsCheck] at h
end

/-- The kind of the values of the type `t` of the signature, whose typing need not be determined
in the input. -/
def oneWayCheck (S : CSig) (Te : Types) (t t' : Ty) : Option Kind :=
  (S.fns.find? fun e => typesEq e.1 Te && tyEq e.2.2.1 t && tyEq e.2.2.2 t').map (·.2.1)

theorem oneWayCheck_sound {S : CSig} {Te : Types} {t t' : Ty} {k : Kind}
    (h : oneWayCheck S Te t t' = some k) (Γ : List (Id × Kind)) : S.sig.oneWay (TeOf Te) Γ k t t' := by
  obtain ⟨⟨L, k', u, u'⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true] at hp
  cases typesEq_eq hp.1.1
  cases tyEq_eq hp.1.2
  cases tyEq_eq hp.2
  exact ⟨_, List.mem_of_find?_eq_some he, rfl⟩

/-- The kinds of the parameters of a quantifier (`ParamsOk`). -/
def paramsCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) (b : Bool) :
    List Param → List Param → Option (List Kind)
  | [], [] => some []
  | .Param x t :: ps, .Param x' t' :: ps' =>
    if x == x' then
      ((paramKindCheck N S Te t t').or (if b then none else oneWayCheck S Te t t')).bind fun k =>
        (paramsCheck N S Te b ps ps').map (k :: ·)
    else none
  | _, _ => none

theorem paramsCheck_sound {N : Inox.Bags.Names} {S : CSig} {Te : Types} {b : Bool} {Γ : Id → Option Kind} :
    ∀ {ps ps' : List Param} {ks : List Kind}, paramsCheck N S Te b ps ps' = some ks →
      ParamsOk S.sig N (TeOf Te) b Γ ps ps' ks
  | [], [], ks, h => by
    simp only [paramsCheck, Option.some.injEq] at h
    subst h
    exact .nil
  | .Param x t :: ps, .Param x' t' :: ps', ks, h => by
    simp only [paramsCheck] at h
    split at h
    · next hc =>
      obtain rfl := beq_iff_eq.1 hc
      obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ks', h', rfl⟩ := Option.map_eq_some_iff.1 h
      rcases Option.or_eq_some_iff.1 hk with hk | ⟨-, hk⟩
      · exact .cons (paramKindCheck_sound hk) (paramsCheck_sound h')
      · split at hk
        · cases hk
        · next hb =>
          exact .oneWay (by simpa using hb) (oneWayCheck_sound hk []) (fun _ _ h => by simp at h)
            (paramsCheck_sound h')
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [paramsCheck] at h

/-- Every constructor of the sort `s` that has the field `sel` has it of the kind `k`. -/
def selOk (S : CSig) (s sel : Id) (k : Kind) : Bool :=
  S.ctors.all fun (_, s2, fs) => s2 != s ||
    match fieldKind fs sel with
    | none => true
    | some k' => kindEq k' k

theorem selOk_sound {S : CSig} {s sel : Id} {k : Kind} (h : selOk S s sel k = true) :
    ∀ c fs, S.sig.ctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' → k' = k := by
  intro c fs hc k' hk'
  have hmem : (c, s, fs) ∈ S.ctors := mem_of_lookup hc
  have := List.all_eq_true.1 h _ hmem
  simp [hk'] at this
  exact kindEq_eq this

/-- `selOk` where the type arguments of the sort have the kinds `ks`. -/
def selOkApp (S : CSig) (s : Id) (ks : List Kind) (sel : Id) (k : Kind) : Bool :=
  S.pctors.all fun (_, s2, fs) => s2 != s ||
    match fieldKind fs sel with
    | none => true
    | some k' => kindEq (substKind ks k') k

theorem selOkApp_sound {S : CSig} {s : Id} {ks : List Kind} {sel : Id} {k : Kind}
    (h : selOkApp S s ks sel k = true) :
    ∀ c fs, S.sig.pctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' →
      substKind ks k' = k := by
  intro c fs hc k' hk'
  have hmem : (c, s, fs) ∈ S.pctors := mem_of_lookup hc
  have := List.all_eq_true.1 h _ hmem
  simp [hk'] at this
  exact kindEq_eq this

theorem sizeOf_string_pos (c : String) : 0 < sizeOf c := by
  cases c; simp +arith

/-- The kind of an expression that has a value wherever its variables have some (`Total`). -/
def totalKind (S : CSig) : List (Id × Kind) → Expr → Option Kind
  | Γ, .Variable x => Γ.lookup x
  | _, .IntegerLiteral _ => some .int
  | _, .BooleanLiteral _ => some .bool
  | _, .BVLiteral sg w _ => some (.prim (.bv sg w))
  | _, .StringLiteral _ => some (.prim .string)
  | Γ, .Plus a b | Γ, .Minus a b | Γ, .Times a b =>
    match totalKind S Γ a, totalKind S Γ b with
    | some .int, some .int => some .int
    | _, _ => none
  | Γ, .UMinus a => match totalKind S Γ a with | some .int => some .int | _ => none
  | Γ, .LessThan a b | Γ, .GreaterThan a b | Γ, .LessEquals a b | Γ, .GreaterEquals a b =>
    match totalKind S Γ a, totalKind S Γ b with
    | some .int, some .int => some .bool
    | _, _ => none
  | Γ, .Not a => match totalKind S Γ a with | some .bool => some .bool | _ => none
  | Γ, .IfExpr c a b =>
    match totalKind S Γ c, totalKind S Γ a, totalKind S Γ b with
    | some .bool, some k, some k' => if kindEq k' k then some k else none
    | _, _, _ => none
  | Γ, .Let x a b => (totalKind S Γ a).bind fun k => totalKind S ((x, k) :: Γ) b
  | _, .Tuple [] => some (.tuple [])
  | Γ, .Tuple (e :: es) =>
    match totalKind S Γ e, totalKind S Γ (.Tuple es) with
    | some k, some (.tuple ks) => some (.tuple (k :: ks))
    | _, _ => none
  | Γ, .ADT c _ es =>
    match S.ctors.lookup c, totalKind S Γ (.Tuple es) with
    | some (s, fs), some k =>
      if kindEq k (.tuple (fs.map Prod.snd)) && (S.invs.lookup s).isNone then some (.adt s) else none
    | _, _ => none
  | _, _ => none
termination_by _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_string_pos c; omega)

theorem totalKind_sound {S : CSig} {Γ : List (Id × Kind)} {e : Expr} : ∀ {k : Kind},
    totalKind S Γ e = some k → Total S.sig (fun x => Γ.lookup x) e k := by
  induction hn : sizeOf e using Nat.strongRecOn generalizing Γ e with
  | ind n ih =>
  subst hn
  intro k h
  unfold totalKind at h
  split at h
  · exact .var _ _ h
  · cases h; exact .int _
  · cases h; exact .bool _
  · cases h; exact .bvLit _ _ _
  · cases h; exact .strLit _
  iterate 3
    · split at h
      · next h1 h2 =>
        cases h
        constructor
        · exact ih _ (by simp +arith) rfl h1
        · exact ih _ (by simp +arith) rfl h2
      · cases h
  · split at h
    · next h1 => cases h; exact .uminus (ih _ (by simp +arith) rfl h1)
    · cases h
  iterate 4
    · split at h
      · next h1 h2 =>
        cases h
        constructor
        · exact ih _ (by simp +arith) rfl h1
        · exact ih _ (by simp +arith) rfl h2
      · cases h
  · split at h
    · next h1 => cases h; exact .not (ih _ (by simp +arith) rfl h1)
    · cases h
  · split at h
    · next hc ha hb =>
      split at h
      · next he =>
        cases h
        cases kindEq_eq he
        exact .ite (ih _ (by simp +arith) rfl hc) (ih _ (by simp +arith) rfl ha)
          (ih _ (by simp +arith) rfl hb)
      · cases h
    · cases h
  · obtain ⟨kx, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    have hb := ih _ (by simp +arith) rfl hb
    simp only [lookup_cons] at hb
    exact .let_ _ (ih _ (by simp +arith) rfl ha) hb
  · cases h; exact .tupleNil
  · split at h
    · next h1 h2 =>
      cases h
      exact .tupleCons (ih _ (by simp +arith) rfl h1) (ih _ (by simp +arith) rfl h2)
    · cases h
  · next c _ _ =>
    split at h
    · next hc ha =>
      split at h
      · next he =>
        cases h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at he
        cases kindEq_eq he.1
        exact .adt _ hc he.2 (ih _ (by have := sizeOf_string_pos c; simp +arith; omega) rfl ha)
      · cases h
    · cases h
  · cases h

/-- Whether an expression has a value of the kind `k` wherever its variables have some, or where
`cl` doesn't ask for it. -/
def totalCheck (S : CSig) (cl : Bool) (Γ : List (Id × Kind)) (e : Expr) (k : Kind) : Bool :=
  !cl || match totalKind S Γ e with | some k' => kindEq k' k | none => false

theorem totalCheck_sound {S : CSig} {cl : Bool} {Γ : List (Id × Kind)} {e : Expr} {k : Kind}
    (h : totalCheck S cl Γ e k = true) :
    cl = true → Total S.sig (fun x => Γ.lookup x) e k := by
  intro hc
  simp only [totalCheck, hc, Bool.not_true, Bool.false_or] at h
  split at h
  · next k' hk => cases kindEq_eq h; exact totalKind_sound hk
  · cases h

/-- The kind of the values of an argument of a compared function, of the type `t`, is `k`
(`ArgTy`). -/
def argTyCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) : Ty → Kind → Bool
  | t, k =>
    (pureCheck S [] (erase t) && closedTy t && tyEq (encTy N t) t &&
      kindEq (pureKind S.paramKind (erase t)) k) ||
    (closedTy t && tyEq (encTy N t) t && pctorsCheck S && (S.sorts.lookup N.wbag).isNone &&
      (instCheck S [] (erase t)).any (kindEq · k)) ||
    (Te.any fun p => tyEq p.2 t && S.sig.quant p.1 && bagKindCheck S p.1 k) ||
    match t, k with
    | .RefinementType _ t _, k => argTyCheck N S Te t k
    | .BagType t, .bag i => (Te.any fun p => p.1 == i && tyEq p.2 t) && S.sig.foElem i &&
        (argTyCheck N S Te t (.elem i) || argTyCheck N S Te t (S.sig.elemKind i))
    | .SetType t, .set k => argTyCheck N S Te t k && foCheck S k && noBag N t
    | .MapType t u, .map k k' => argTyCheck N S Te t k && argTyCheck N S Te u k' && foCheck S k &&
        noBag N t && noBag N u && keyTyB S.arity S.paramKind S.sig.elemKind S.sig.foElem Te k t
    | .TupleType [], .tuple [] => true
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      argTyCheck N S Te t k && argTyCheck N S Te (.TupleType ts) (.tuple ks)
    | _, _ => false
termination_by t => sizeOf t

theorem argTyCheck_sound {N : Inox.Bags.Names} {S : CSig} {Te : Types} : ∀ (n : Nat) {t : Ty}
    {k : Kind}, sizeOf t < n → argTyCheck N S Te t k = true → ArgTy S.sig N (TeOf Te) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, h => by
    rw [argTyCheck.eq_def] at h
    simp only [Bool.or_eq_true, or_assoc] at h
    rcases h with h | h | h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      cases kindEq_eq h4
      exact .pure (pureCheck_sound h1) h2 (tyEq_eq h3)
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      obtain ⟨k', hk', e⟩ := (Option.any_eq_true _ _).1 h5
      cases kindEq_eq e
      exact .inst (instCheck_sound _ (Nat.lt_succ_self _) hk') h1 (tyEq_eq h2) (pctorsCheck_sound h3)
        fun d e => by simp [CSig.sig, h4] at e
    · simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨i, T⟩, hm, ⟨ht, hq⟩, hk⟩ := h
      cases tyEq_eq ht
      exact .elem hm hq (bagKindCheck_sound hk)
    · split at h
      · exact .refine (argTyCheck_sound n (by simp at hn; omega) h)
      · simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨i, T⟩, hm, rfl, ht⟩, hfo⟩, h⟩ := h
        dsimp only at hm ht
        cases tyEq_eq ht
        rcases h with h | h
        · exact .bag (argTyCheck_sound n (by simp at hn; omega) h) ⟨.inl rfl, hfo⟩ hm
        · exact .bag (argTyCheck_sound n (by simp at hn; omega) h) ⟨.inr rfl, hfo⟩ hm
      · simp only [Bool.and_eq_true] at h
        exact .set (argTyCheck_sound n (by simp at hn; omega) h.1.1) (foCheck_sound h.1.2) h.2
      · simp only [Bool.and_eq_true] at h
        exact .map (argTyCheck_sound n (by simp at hn; omega) h.1.1.1.1.1)
          (argTyCheck_sound n (by simp at hn; omega) h.1.1.1.1.2) (foCheck_sound h.1.1.1.2) h.1.1.2
          h.1.2 (keyTyB_sound h.2)
      · exact .tupleNil
      · simp only [Bool.and_eq_true] at h
        exact .tupleCons (argTyCheck_sound n (by simp at hn; omega) h.1)
          (argTyCheck_sound n (by simp at hn ⊢; omega) h.2)
      · cases h

/-- The kinds of the parts of the values of a kind (`ExtParts`). -/
def partsOf (S : CSig) : Kind → List Kind
  | .tuple ks => ks
  | .set k => [k]
  | .adt s => S.ctors.flatMap fun (_, s', fs) => if s' == s then fs.map Prod.snd else []
  | .app s ks => S.pctors.flatMap fun (_, s', fs) =>
      if s' == s then (substFields ks fs).map Prod.snd else []
  | _ => []

/-- The kinds of `l`, and those of the parts of their values, up to a number `n` of steps. -/
def closeKinds (S : CSig) : Nat → List Kind → List Kind → List Kind
  | 0, _, done => done
  | _, [], done => done
  | n + 1, k :: l, done =>
    if done.any (kindEq k) then closeKinds S n l done else closeKinds S n (partsOf S k ++ l) (k :: done)

/-- Whether the input may compare values of the kind `k` extensionally (`CmpExt`), with functions in
them up to the depth `n`. -/
def extCheck (S : CSig) : Nat → Kind → Bool
  | 0, _ => false
  | n + 1, k =>
    let K := closeKinds S 1000 [k] []
    K.any (kindEq k) && K.all fun k' =>
      (partsOf S k').all (fun p => K.any (kindEq p)) &&
        match k' with
        | .fn ks r => S.totalFns && !S.asms && S.cmpArgs.any (kindsEq ks) && extCheck S n r
        | .prop => false
        | .elem i => S.sig.foElem i
        | _ => true

theorem extCheck_sound {S : CSig} : ∀ (n : Nat) {k : Kind}, extCheck S n k = true → CmpExt S.sig k
  | 0, _, h => by simp [extCheck] at h
  | n + 1, k, h => by
    simp only [extCheck, Bool.and_eq_true, List.all_eq_true] at h
    generalize closeKinds S 1000 [k] [] = K at h
    have get : ∀ {k'}, K.any (kindEq k') = true → k' ∈ K := fun h => by
      simp only [List.any_eq_true] at h
      obtain ⟨_, hm, he⟩ := h
      exact kindEq_eq he ▸ hm
    refine .mk (K := (· ∈ K)) (F := fun ks r => .fn ks r ∈ K) (fun k' hk => ?_)
      (fun ks r hk => ?_) (fun ks r hk => ?_) (fun ks r hk => ?_) (get h.1)
    · have hp := fun p hp => get ((h.2 k' hk).1 p hp)
      have h2 := (h.2 k' hk).2
      cases k' with
      | fn => exact hk
      | prop => cases h2
      | tuple ks => exact hp
      | set k => exact hp k (by simp [partsOf])
      | adt s =>
        exact fun c fs hc p hm => hp p (List.mem_flatMap.2 ⟨_, mem_of_lookup hc, by simpa using hm⟩)
      | app s ks =>
        exact fun c fs hc p hm => hp p (List.mem_flatMap.2 ⟨_, mem_of_lookup hc, by simpa using hm⟩)
      | elem i => exact h2
      | _ => trivial
    all_goals
      have h2 := (h.2 _ hk).2
      simp only [Bool.and_eq_true] at h2
    · exact ⟨h2.1.1.1, by simpa [CSig.sig] using h2.1.1.2⟩
    · exact h2.1.2
    · exact extCheck_sound n h2.2

theorem sizeOf_expr_pos (e : Expr) : 0 < sizeOf e := by
  cases e <;> simp +arith

/-- Whether no constructor of the sorts `B` has a bag in its fields. -/
def nbSig (S : CSig) (B : List Id) : Bool :=
  S.allCtors.all fun (_, s, fs) =>
    !B.contains s || nbKinds S.sig.flatElem B.contains (fs.map Prod.snd)

theorem nbSig_sound {S : CSig} {B : List Id} (h : nbSig S B = true) :
    S.sig.nb B.contains := by
  have key : ∀ c s fs, (c, s, fs) ∈ S.allCtors → B.contains s = true →
      nbKinds S.sig.flatElem B.contains (fs.map Prod.snd) = true := by
    intro c s fs hmem hs
    have h := List.all_eq_true.1 h _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hs] at h
    simpa using h
  exact ⟨fun c s fs hc => key c s fs (List.mem_append_left _ (mem_of_lookup hc)),
    fun c s fs hc => key c s fs (List.mem_append_right _ (mem_of_lookup hc))⟩

/-- The sorts that have no bags in them, removing those that do until none is left. -/
def nbSorts (S : CSig) : List Id :=
  go (S.allCtors.length + 1) (S.allCtors.map (·.2.1))
where
  go : Nat → List Id → List Id
    | 0, B => B
    | n + 1, B =>
      let B' := B.filter fun s => S.allCtors.all fun (_, s', fs) =>
        s' != s || nbKinds S.sig.flatElem B.contains (fs.map Prod.snd)
      if B'.length == B.length then B else go n B'

/-- Whether, where `u`, the encodings of values of the kind `k` are compared with no more fuel than
the values. -/
def cmpCheck (S : CSig) (k : Kind) (u : Bool) : Bool :=
  !u || nbKind S.sig.flatElem (nbSorts S).contains k && nbSig S (nbSorts S)

theorem cmpCheck_sound {S : CSig} {k : Kind} {u : Bool} (h : cmpCheck S k u = true) :
    u = true → Nb S.sig k := by
  intro hu
  simp only [cmpCheck, hu, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨_, nbSig_sound h.2, h.1⟩

/-- The kind that an operand of a proposition is encoded at: that of propositions for one, which
its truth reads, and that of the Booleans for another expression, whose value is its truth. -/
def propKind (e : Expr) : Kind := if Inox.FMono.propForm e = true then .prop else .bool

/-- The kind of an operand of a proposition, given that of its value: a proposition by its form, or by its
value where `TruthKind` has it, and otherwise a Boolean. -/
def truthKind (k : Kind) (e : Expr) (u cl : Bool) : Kind :=
  if !u && !cl && kindEq k .prop then .prop else propKind e

theorem truthKind_ok (k : Kind) (e : Expr) (u cl : Bool) : TruthKind (truthKind k e u cl) e u cl := by
  unfold truthKind propKind
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .inr (.inr ⟨rfl, h.1.1, h.1.2⟩)
  · split
    · next h => exact .inr (.inl h)
    · exact .inl rfl

/-- The variables that a function keeps: those that have the kind that they are listed with. -/
def keep (Γ : List (Id × Kind)) : List (Id × Kind) :=
  Γ.filter fun p => match Γ.lookup p.1 with | some k => kindEq k p.2 | none => false

theorem keep_sound {Γ : List (Id × Kind)} : ∀ p ∈ keep Γ, Γ.lookup p.1 = some p.2 := by
  intro p hp
  have h := (List.mem_filter.1 hp).2
  split at h
  · next k hl => rw [hl, kindEq_eq h]
  · cases h

/-- The variables of a context that satisfy `P` have the kinds that the whole context gives
them. -/
theorem lookup_filter_key {P : Id → Bool} {x : Id} (hx : P x = true) :
    ∀ Γ : List (Id × Kind), (Γ.filter fun q => P q.1).lookup x = Γ.lookup x
  | [] => rfl
  | (y, k) :: Γ => by
    by_cases hy : P y = true
    · simp only [List.filter_cons, hy, ite_true, List.lookup_cons]
      split <;> simp [lookup_filter_key hx Γ]
    · have hxy : x ≠ y := fun h => by subst h; exact hy hx
      simp only [List.filter_cons, hy, Bool.false_eq_true, ite_false, List.lookup_cons,
        lookup_filter_key hx Γ]
      split
      · next h => exact absurd (by simpa using h) hxy
      · rfl

/-- The variables kept from those of a context that satisfy `P` satisfy it. -/
theorem keep_free {P : Id → Bool} {Γ : List (Id × Kind)} :
    ∀ p ∈ keep (Γ.filter fun q => P q.1), P p.1 = true :=
  fun _p hp => (List.mem_filter.1 (List.mem_filter.1 hp).1).2

/-- The variables that a lambda keeps: those that it and its encoding have free. -/
def lamKeep (Γ : List (Id × Kind)) (l l' : Expr) : List (Id × Kind) :=
  keep (Γ.filter fun p => occurs_free p.1 l && occurs_free p.1 l')

theorem lamKeep_sound {Γ : List (Id × Kind)} {l l' : Expr} {p : Id × Kind}
    (hp : p ∈ lamKeep Γ l l') : Γ.lookup p.1 = some p.2 := by
  unfold lamKeep at hp
  have hk : (fun x => occurs_free x l && occurs_free x l') p.1 = true :=
    keep_free (P := fun x => occurs_free x l && occurs_free x l') p hp
  have e := lookup_filter_key (P := fun x => occurs_free x l && occurs_free x l') hk Γ
  exact e ▸ keep_sound p hp

theorem lamKeep_free {Γ : List (Id × Kind)} {l l' : Expr} {p : Id × Kind}
    (hp : p ∈ lamKeep Γ l l') : occurs_free p.1 l = true ∧ occurs_free p.1 l' = true := by
  unfold lamKeep at hp
  simpa using keep_free (P := fun x => occurs_free x l && occurs_free x l') p hp

/-- The bag that `t` is the operand of, when it is read as its tree: the bag of the field
`tree`, the bags of the branches of a conditional, and otherwise the bag built from `t`. -/
def unop (N : Names) (Te : Ty) : Expr → Expr
  | .ADTSelector x sel => if sel = N.tree then x else .ADT N.wrap [Te] [.ADTSelector x sel]
  | .IfExpr c p q => .IfExpr c (unop N Te p) (unop N Te q)
  | t => .ADT N.wrap [Te] [t]

theorem unop_operand {N : Names} {Te : Ty} (t : Expr) : IsOperand N (unop N Te t) t := by
  fun_induction unop N Te t <;> first
    | exact .wrapped _ _
    | exact .sel _
    | exact .ite (by assumption) (by assumption)

/-- `b'`, which `encodesCheck` accepts as the encoding of the bag `b` in one of the two
ways that `t` may be its operand, has `t` as its operand. -/
theorem operand_sound {N : Names} {Te : Ty} {P : Expr → Prop} {t : Expr} {c1 c2 : Bool}
    (h1 : c1 = true → P (unop N Te t)) (h2 : c2 = true → P (.ADT N.wrap [Te] [t]))
    (h : (c1 || c2) = true) : ∃ b', P b' ∧ IsOperand N b' t := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ⟨_, h1 h, unop_operand t⟩
  · exact ⟨_, h2 h, .wrapped _ _⟩

/-- Whether `A` is a type of the elements `i` in the encoded program. -/
def encAt (N : Names) (Te : Types) (i : Nat) (A : Ty) : Bool :=
  Te.any fun p => p.1 == i && tyEq A (encTy N p.2)

theorem encAt_sound {N : Names} {Te : Types} {i : Nat} {A : Ty} (h : encAt N Te i A = true) :
    ∃ T, TeOf Te i T ∧ A = encTy N T := by
  simp only [encAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨j, T⟩, hm, rfl, ht⟩ := h
  exact ⟨T, hm, tyEq_eq ht⟩

/-- Whether `base` and `A` refine a type of the elements `i` in the input and in the encoded
program. -/
def litAt (N : Names) (Te : Types) (i : Nat) (base A : Ty) : Bool :=
  Te.any fun p => p.1 == i && refinesCheck p.2 base && refinesCheck (encTy N p.2) A

theorem litAt_sound {N : Names} {Te : Types} {i : Nat} {base A : Ty}
    (h : litAt N Te i base A = true) :
    ∃ T, TeOf Te i T ∧ Refines T base ∧ Refines (encTy N T) A := by
  simp only [litAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨j, T⟩, hm, ⟨rfl, h1⟩, h2⟩ := h
  exact ⟨T, hm, refinesCheck_sound h1, refinesCheck_sound h2⟩

/-- The type argument `A` of a call that drops keys of the bags of elements `i` resolves to the
encoding of their type. -/
theorem dropTys_sound {N : Names} {Te : Types} {i : Nat} {A : Ty} (h : encAt N Te i A = true) :
    ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O N (fun _ => false) (TeOf Te) T0 tys tys' →
      erase_all (O.resolve_all tys' [A]) = [encTy N (T0 i)] := by
  intro O hO T0 tys tys' hT
  obtain ⟨T, hTe, rfl⟩ := encAt_sound h
  rw [hO.resolve_all]; dsimp only; rw [hO.resolve_all]
  simp [erase_all, hT.2.1 _ _ hTe]

/-- The width of the bit vectors of a kind. -/
def bvWidth : Kind → Int
  | .prim (.bv _ w) => w
  | _ => 0

/-- The sign of the bit vectors of a kind. -/
def bvSign : Kind → Bool
  | .prim (.bv sg _) => sg
  | _ => false

/-- The class of the primitive values of a kind. -/
def primClass : Kind → Inox.Prim.PrimC
  | .prim c => c
  | _ => .real

/-- The type arguments of a merge of maps: two types without type parameters, of `S.mergeAt`. -/
def mergeTysCheck (S : CSig) (tps : List Ty) : Bool :=
  tps.length == 2 && Inox.Local.tysGround tps && S.mergeAt.any (tysEq (erase_all tps))

theorem mergeTysCheck_sound {S : CSig} {tps : List Ty} (h : mergeTysCheck S tps = true) :
    tps.length = 2 ∧ ∀ (O : Oracle), O.Sound → ∀ tys,
      S.mergeAt.any (tysEq (erase_all (O.resolve_all tys tps))) = true := by
  simp only [mergeTysCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, fun O hO tys => by rw [Inox.Local.resolve_all_ground hO tys h.1.2]; exact h.2⟩

set_option maxHeartbeats 8000000 in
/-- Whether `e'` is what the encoder of bags makes of `e`, an expression of the kind `k`.
`g` gives the kinds of subexpressions where the check needs one: the check holds for any `g`,
and accepts more with one that gives the right kinds. -/
def encodesCheck (N : Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind) :
    Bool → List (Id × Kind) → Expr → Expr → Kind → Bool → Bool
  | _, Γ, .Variable x, .Variable y, k, _ =>
    x == y && (match Γ.lookup x with | some k' => kindEq k' k | none => false)
  | _, _, .IntegerLiteral n, .IntegerLiteral m, .int, _ => n == m
  | _, _, .BooleanLiteral b, .BooleanLiteral c, .bool, _ => b == c
  | cl, Γ, .Plus a b, .Plus a' b', .int, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u
  | cl, Γ, .Minus a b, .Minus a' b', .int, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u
  | cl, Γ, .Times a b, .Times a' b', .int, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u
  | cl, Γ, .Division a b, .Division a' b', .int, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u
  | cl, Γ, .Remainder a b, .Remainder a' b', .int, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u
  | cl, Γ, .Modulo a b, .Modulo a' b', .int, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u
  | cl, Γ, .UMinus a, .UMinus a', .int, u => encodesCheck N S Te g cl Γ a a' .int u
  | cl, Γ, .LessThan a b, .LessThan a' b', .bool, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u ||
      encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .GreaterThan a b, .GreaterThan a' b', .bool, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u ||
      encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .LessEquals a b, .LessEquals a' b', .bool, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u ||
      encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .GreaterEquals a b, .GreaterEquals a' b', .bool, u =>
    encodesCheck N S Te g cl Γ a a' .int u && encodesCheck N S Te g cl Γ b b' .int u ||
      encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .Equals a b, .Equals a' b', .bool, u =>
    cmpCheck S (g Γ a) u &&
      encodesCheck N S Te g cl Γ a a' (g Γ a) u && encodesCheck N S Te g cl Γ b b' (g Γ a) u
  | cl, Γ, .Not a, .Not a', .bool, u => encodesCheck N S Te g cl Γ a a' .bool u
  | _, _, .And [], .And [], .bool, _ => true
  | cl, Γ, .And (a :: as), .And (a' :: as'), .bool, u =>
    encodesCheck N S Te g cl Γ a a' .bool u && encodesCheck N S Te g cl Γ (.And as) (.And as') .bool u
  | _, _, .Or [], .Or [], .bool, _ => true
  | cl, Γ, .Or (a :: as), .Or (a' :: as'), .bool, u =>
    encodesCheck N S Te g cl Γ a a' .bool u && encodesCheck N S Te g cl Γ (.Or as) (.Or as') .bool u
  | cl, Γ, .Implies a b, .Implies a' b', .bool, u =>
    encodesCheck N S Te g cl Γ a a' .bool u && encodesCheck N S Te g cl Γ b b' .bool u
  | cl, Γ, .IfExpr c a b, .IfExpr c' a' b', k, u =>
    encodesCheck N S Te g cl Γ c c' .bool u && encodesCheck N S Te g cl Γ a a' k u &&
      encodesCheck N S Te g cl Γ b b' k u
  | cl, Γ, .Let x a b, .Let y a' b', k, u =>
    x == y && encodesCheck N S Te g cl Γ a a' (g Γ a) u &&
      encodesCheck N S Te g cl ((x, g Γ a) :: Γ) b b' k u
  | cl, Γ, .Assume p b, .Assume p' b', k, u =>
    encodesCheck N S Te g cl Γ p p' .bool u && encodesCheck N S Te g cl Γ b b' k u
  | _, _, .FiniteBag [] base, .ADT w [tw] [.ADT c [t] []], .bag i, false =>
    litAt N Te i base tw && (w == N.wrap && c == N.leaf && tyEq t tw) && S.sig.foElem i
  | cl, Γ, .FiniteBag [.ExprPair e m] base,
      .ADT w [tw] [.IfExpr (.BooleanLiteral b) (.ADT c0 [t0] [])
        (.ADT c [t] [.IntegerLiteral op, .ADT c1 [t1] [], x])], .bag i, false =>
    litAt N Te i base tw && (w == N.wrap && !b && c0 == N.leaf && tyEq t0 tw && c == N.node && tyEq t tw && op == 0 &&
      c1 == N.leaf && tyEq t1 tw &&
      (match x with
        | .ADT c2 [t2] [e', .IntegerLiteral n'] =>
          c2 == N.elem && tyEq t2 tw &&
            (match m with
              | .IntegerLiteral n => n' == if 0 < n then n else 0
              | _ => false) &&
            bagKindCheck S i (g Γ e) && encodesCheck N S Te g cl Γ e e' (g Γ e) false
        | .ADT c2 [t2] [e', .IfExpr (.GreaterThan m' (.IntegerLiteral z)) m'' (.IntegerLiteral z')] =>
          z == 0 && c2 == N.elem && tyEq t2 tw && z' == 0 &&
            bagKindCheck S i (g Γ e) && encodesCheck N S Te g cl Γ e e' (g Γ e) false &&
            encodesCheck N S Te g cl Γ m m' .int false && encodesCheck N S Te g cl Γ m m'' .int false
        | _ => false))
  | cl, Γ, .BagAdd b e,
      .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, b', .ADT c2 [t2] [e', .IntegerLiteral one]]],
      .bag i, false =>
    w == N.wrap && encAt N Te i tw &&
    c == N.node && tyEq t tw && op == 0 && c2 == N.elem && tyEq t2 tw && one == 1 &&
      (encodesCheck N S Te g cl Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g cl Γ b (.ADT N.wrap [tw] [b']) (.bag i) false) &&
      bagKindCheck S i (g Γ e) && encodesCheck N S Te g cl Γ e e' (g Γ e) false
  | cl, Γ, .BagUnion a b, .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, a', b']], .bag i, false =>
    w == N.wrap && encAt N Te i tw && c == N.node && tyEq t tw && op == 0 &&
      (encodesCheck N S Te g cl Γ a (unop N tw a') (.bag i) false ||
        encodesCheck N S Te g cl Γ a (.ADT N.wrap [tw] [a']) (.bag i) false) &&
      (encodesCheck N S Te g cl Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g cl Γ b (.ADT N.wrap [tw] [b']) (.bag i) false)
  | cl, Γ, .BagDifference a b, .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, a', b']], .bag i, false =>
    w == N.wrap && encAt N Te i tw && c == N.node && tyEq t tw && op == 1 &&
      (encodesCheck N S Te g cl Γ a (unop N tw a') (.bag i) false ||
        encodesCheck N S Te g cl Γ a (.ADT N.wrap [tw] [a']) (.bag i) false) &&
      (encodesCheck N S Te g cl Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g cl Γ b (.ADT N.wrap [tw] [b']) (.bag i) false)
  | cl, Γ, .BagIntersection a b, .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, a', b']], .bag i, false =>
    w == N.wrap && encAt N Te i tw && c == N.node && tyEq t tw && op == 2 &&
      (encodesCheck N S Te g cl Γ a (unop N tw a') (.bag i) false ||
        encodesCheck N S Te g cl Γ a (.ADT N.wrap [tw] [a']) (.bag i) false) &&
      (encodesCheck N S Te g cl Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g cl Γ b (.ADT N.wrap [tw] [b']) (.bag i) false)
  | cl, Γ, .MultiplicityInBag e b, .FunctionInvocation f [t] [e', b'], .int, false =>
    match g Γ b with
    | .bag i =>
      f == N.get && encAt N Te i t && bagKindCheck S i (g Γ e) &&
        encodesCheck N S Te g cl Γ e e' (g Γ e) false &&
        (encodesCheck N S Te g cl Γ b (unop N t b') (.bag i) false ||
          encodesCheck N S Te g cl Γ b (.ADT N.wrap [t] [b']) (.bag i) false)
    | _ => false
  | _, _, .Tuple [], .Tuple [], .tuple [], _ => true
  | cl, Γ, .Tuple (e :: es), .Tuple (e' :: es'), .tuple (k :: ks), u =>
    encodesCheck N S Te g cl Γ e e' k u &&
      encodesCheck N S Te g cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u
  | cl, Γ, .TupleSelect t i, .TupleSelect t' j, k, u =>
    i == j && (match g Γ t with
      | .tuple ks =>
        (match nthKind ks i with | some k' => kindEq k' k | none => false) &&
          encodesCheck N S Te g cl Γ t t' (.tuple ks) u
      | _ => false)
  | cl, Γ, .ADT c tps es, .ADT c' tps' es', .adt s, u =>
    c == c' && tysEq tps' (encTys N tps) && noBags N tps && (match S.ctors.lookup c with
      | some (s2, fs) =>
        s == s2 && invCheck S Te cl u s tps (.adt s) &&
          encodesCheck N S Te g cl Γ (.Tuple es) (.Tuple es') (.tuple (fs.map Prod.snd)) u
      | none => false)
  | cl, Γ, .ADT c tps es, .ADT c' tps' es', .app s ks, u =>
    c == c' && tysEq tps' (encTys N tps) && noBags N tps && (match S.pctors.lookup c with
      | some (s2, fs) =>
        s == s2 && invCheck S Te cl u s tps (.app s ks) && encodesCheck N S Te g cl Γ (.Tuple es) (.Tuple es')
          (.tuple ((substFields ks fs).map Prod.snd)) u
      | none => false)
  | cl, Γ, .ADTSelector e sel, .ADTSelector e' sel', k, u =>
    sel == sel' && (match g Γ e with
      | .adt s => selOk S s sel k && encodesCheck N S Te g cl Γ e e' (.adt s) u
      | .app s ks => selOkApp S s ks sel k && encodesCheck N S Te g cl Γ e e' (.app s ks) u
      | _ => false)
  | cl, Γ, .IsConstructor e c, .IsConstructor e' c', .bool, u =>
    c == c' && (match g Γ e with
      | .adt s => encodesCheck N S Te g cl Γ e e' (.adt s) u
      | .app s ks => encodesCheck N S Te g cl Γ e e' (.app s ks) u
      | _ => false)
  | cl, Γ, .FunctionInvocation f tps es, .FunctionInvocation f' tps' es', k, u =>
    f == f' && tysEq tps' (encTys N tps) && noBags N tps && (match S.entry S.funs Te f tps cl u with
      | some (ks, k2) =>
        kindEq k2 k && encodesCheck N S Te g cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | none => !u && (match entryOf S.funsAt f tps with
        | some (ks, k2) =>
          kindEq k2 k && (!cl || S.sig.totalAt f tps) &&
            encodesCheck N S Te g cl Γ (.Tuple es) (.Tuple es') (.tuple ks) false
        | none => false))
  | cl, Γ, .Lambda ps body, .Lambda ps' body', .fn ks k, u =>
    decide (param_ids ps' = param_ids (encParams N ps)) &&
      tysEq (param_types ps') (param_types (encParams N ps)) && noBagPs N ps &&
      (!S.sig.cmpArgs ks || argTyCheck N S Te (.TupleType (param_types ps)) (.tuple ks)) &&
      (match S.lam with | some lp => lp.2 (param_types ps) ks | none => true) &&
      (encodesCheck N S Te g (S.totalFns || cl)
        ((param_ids ps).zip ks ++ lamKeep Γ (.Lambda ps body) (.Lambda ps' body')) body body' k u ||
        match body', k, u with
        | .UninterpretedCall d [T] [b0], .bag i, false =>
          S.sig.drop == some d && S.dropTys.any (tyEq T) && encAt N Te i T && !Inox.FMono.propForm body &&
            encodesCheck N S Te g (S.totalFns || cl)
              ((param_ids ps).zip ks ++ lamKeep Γ (.Lambda ps body) (.Lambda ps' body')) body b0 (.bag i) false
        | _, _, _ => false)
  | cl, Γ, .Application callee es, .Application callee' es', k, u =>
    (match g Γ callee with
      | .fn ks k2 =>
        !u && (!cl || S.totalFns) && kindEq k2 k && encodesCheck N S Te g cl Γ callee callee' (.fn ks k2) u &&
          encodesCheck N S Te g cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | _ => false)
  | cl, Γ, .UninterpretedCall f tps es, .UninterpretedCall f' tps' es', k, u =>
    f == f' && tysEq tps' (encTys N tps) && noBags N tps && (match S.entry S.unint Te f (erase_all tps) cl u with
      | some (ks, k2) =>
        kindEq k2 k && encodesCheck N S Te g cl Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | none => false)
  | _, _, .Error, .Error, _, _ => true
  | cl, Γ, .Forall ps body, .Forall ps' body', .prop, u =>
    -- With the converse (`cl`), the parameters may not range over the types of functions of `S.fns`: the
    -- converse of determination reads the input's typing of the parameters, and that of a closure whose body
    -- has an undetermined assumption is undetermined, also with total functions. `truthCheck` lets them
    -- where the quantifier's truth is only read (see `doc/input.md`).
    (match paramsCheck N S Te (u || cl) ps ps' with
      | some ks =>
        encodesCheck N S Te g (cl || S.skips) ((param_ids ps).zip ks ++ Γ) body body'
          (truthKind (g ((param_ids ps).zip ks ++ Γ) body) body u (cl || S.skips)) u
      | none => paramsEq ps ps' && ps.all (fun p => inhabCheck S Te (paramTy p)) &&
          encodesCheck N S Te g (cl || S.skips) (dropIds (param_ids ps) Γ) body body'
            (truthKind (g (dropIds (param_ids ps) Γ) body) body u (cl || S.skips)) u)
  | _, _, .FractionLiteral n d, .FractionLiteral n' d', .prim .real, _ => n == n' && d == d'
  | _, _, .BVLiteral sg w x, .BVLiteral sg' w' x', .prim (.bv sg2 w2), _ =>
    sg2 == sg && w2 == w && sg == sg' && w == w' && x == x' && decide (0 ≤ x ∧ x < pow2 w)
  | cl, Γ, .Division a b, .Division a' b', .prim c, u =>
    encodesCheck N S Te g cl Γ a a' (.prim c) u && encodesCheck N S Te g cl Γ b b' (.prim c) u
  | cl, Γ, .BVUnsignedToSigned a, .BVUnsignedToSigned a', .prim (.bv true w), u =>
    encodesCheck N S Te g cl Γ a a' (.prim (.bv (bvSign (g Γ a)) w)) u
  | _, _, .StringLiteral cs, .StringLiteral cs', .prim .string, _ => cs == cs' && valid_chars cs
  | cl, Γ, .StringConcat a b, .StringConcat a' b', .prim .string, u =>
    encodesCheck N S Te g cl Γ a a' (.prim .string) u && encodesCheck N S Te g cl Γ b b' (.prim .string) u
  | cl, Γ, .StringLength a, .StringLength a', .int, u => encodesCheck N S Te g cl Γ a a' (.prim .string) u
  | cl, Γ, .SubString a b c, .SubString a' b' c', .prim .string, u =>
    encodesCheck N S Te g cl Γ a a' (.prim .string) u && encodesCheck N S Te g cl Γ b b' .int u &&
      encodesCheck N S Te g cl Γ c c' .int u
  | cl, Γ, .BVSignedToUnsigned a, .BVSignedToUnsigned a', .prim (.bv false w), u =>
    encodesCheck N S Te g cl Γ a a' (.prim (.bv (bvSign (g Γ a)) w)) u
  | _, _, .CharLiteral c, .CharLiteral c', .prim .char, _ => c == c' && decide (0 ≤ c ∧ c < 65536)
  | _, _, .UnitLiteral, .UnitLiteral, .prim .unit, _ => true
  | _, _, .FPLiteral e sg b, .FPLiteral e' sg' b', .prim (.fp e2 sg2), _ =>
    e2 == e && sg2 == sg && e == e' && sg == sg' && b == b' && decide (1 ≤ e ∧ 2 ≤ sg) &&
      decide (0 ≤ fp_canonical e sg b ∧ fp_canonical e sg b < pow2 (e + sg))
  | _, _, .RoundNearestTiesToEven, .RoundNearestTiesToEven, .prim .rm, _ => true
  | _, _, .RoundNearestTiesToAway, .RoundNearestTiesToAway, .prim .rm, _ => true
  | _, _, .RoundTowardPositive, .RoundTowardPositive, .prim .rm, _ => true
  | _, _, .RoundTowardNegative, .RoundTowardNegative, .prim .rm, _ => true
  | _, _, .RoundTowardZero, .RoundTowardZero, .prim .rm, _ => true
  | cl, Γ, .Plus a b, .Plus a' b', .prim c, u => encodesCheck N S Te g cl Γ a a' (.prim c) u && encodesCheck N S Te g cl Γ b b' (.prim c) u
  | cl, Γ, .Minus a b, .Minus a' b', .prim c, u => encodesCheck N S Te g cl Γ a a' (.prim c) u && encodesCheck N S Te g cl Γ b b' (.prim c) u
  | cl, Γ, .Times a b, .Times a' b', .prim c, u => encodesCheck N S Te g cl Γ a a' (.prim c) u && encodesCheck N S Te g cl Γ b b' (.prim c) u
  | cl, Γ, .Remainder a b, .Remainder a' b', .prim c, u => encodesCheck N S Te g cl Γ a a' (.prim c) u && encodesCheck N S Te g cl Γ b b' (.prim c) u
  | cl, Γ, .Modulo a b, .Modulo a' b', .prim c, u => encodesCheck N S Te g cl Γ a a' (.prim c) u && encodesCheck N S Te g cl Γ b b' (.prim c) u
  | cl, Γ, .UMinus a, .UMinus a', .prim c, u => encodesCheck N S Te g cl Γ a a' (.prim c) u
  | cl, Γ, .BVNot a, .BVNot a', .prim (.bv sg w), u => encodesCheck N S Te g cl Γ a a' (.prim (.bv sg w)) u
  | cl, Γ, .BVAnd a b, .BVAnd a' b', .prim (.bv sg w), u => encodesCheck N S Te g cl Γ a a' (.prim (.bv sg w)) u && encodesCheck N S Te g cl Γ b b' (.prim (.bv sg w)) u
  | cl, Γ, .BVOr a b, .BVOr a' b', .prim (.bv sg w), u => encodesCheck N S Te g cl Γ a a' (.prim (.bv sg w)) u && encodesCheck N S Te g cl Γ b b' (.prim (.bv sg w)) u
  | cl, Γ, .BVXor a b, .BVXor a' b', .prim (.bv sg w), u => encodesCheck N S Te g cl Γ a a' (.prim (.bv sg w)) u && encodesCheck N S Te g cl Γ b b' (.prim (.bv sg w)) u
  | cl, Γ, .BVShiftLeft a b, .BVShiftLeft a' b', .prim (.bv sg w), u => encodesCheck N S Te g cl Γ a a' (.prim (.bv sg w)) u && encodesCheck N S Te g cl Γ b b' (.prim (.bv sg w)) u
  | cl, Γ, .BVAShiftRight a b, .BVAShiftRight a' b', .prim (.bv sg w), u => encodesCheck N S Te g cl Γ a a' (.prim (.bv sg w)) u && encodesCheck N S Te g cl Γ b b' (.prim (.bv sg w)) u
  | cl, Γ, .BVLShiftRight a b, .BVLShiftRight a' b', .prim (.bv sg w), u => encodesCheck N S Te g cl Γ a a' (.prim (.bv sg w)) u && encodesCheck N S Te g cl Γ b b' (.prim (.bv sg w)) u
  | cl, Γ, .BVNarrowingCast a w, .BVNarrowingCast a' w', .prim (.bv sg w2), u =>
    w2 == w && w == w' && encodesCheck N S Te g cl Γ a a' (.prim (.bv sg (bvWidth (g Γ a)))) u
  | cl, Γ, .BVWideningCast a w, .BVWideningCast a' w', .prim (.bv sg w2), u =>
    w2 == w && w == w' && encodesCheck N S Te g cl Γ a a' (.prim (.bv sg (bvWidth (g Γ a)))) u
  | cl, Γ, .BVToInt a, .BVToInt a', .int, u =>
    encodesCheck N S Te g cl Γ a a' (.prim (.bv (bvSign (g Γ a)) (bvWidth (g Γ a)))) u
  | cl, Γ, .IntToBV w sg a, .IntToBV w' sg' a', .prim (.bv sg2 w2), u =>
    sg2 == sg && w2 == w && w == w' && sg == sg' && encodesCheck N S Te g cl Γ a a' .int u
  | cl, Γ, .FPEquals a b, .FPEquals a' b', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPAdd m a b, .FPAdd m' a' b', .prim (.fp e s), u =>
    encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ b b' (.prim (.fp e s)) u
  | cl, Γ, .FPSub m a b, .FPSub m' a' b', .prim (.fp e s), u =>
    encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ b b' (.prim (.fp e s)) u
  | cl, Γ, .FPMul m a b, .FPMul m' a' b', .prim (.fp e s), u =>
    encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ b b' (.prim (.fp e s)) u
  | cl, Γ, .FPDiv m a b, .FPDiv m' a' b', .prim (.fp e s), u =>
    encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ b b' (.prim (.fp e s)) u
  | cl, Γ, .FPFMA m a b c, .FPFMA m' a' b' c', .prim (.fp e s), u =>
    encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ b b' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ c c' (.prim (.fp e s)) u
  | cl, Γ, .FPUMinus a, .FPUMinus a', .prim (.fp e s), u => encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u
  | cl, Γ, .FPAbs a, .FPAbs a', .prim (.fp e s), u => encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u
  | cl, Γ, .FPMax a b, .FPMax a' b', .prim (.fp e s), u => encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ b b' (.prim (.fp e s)) u
  | cl, Γ, .FPMin a b, .FPMin a' b', .prim (.fp e s), u => encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u && encodesCheck N S Te g cl Γ b b' (.prim (.fp e s)) u
  | cl, Γ, .FPRound m a, .FPRound m' a', .prim (.fp e s), u => encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u
  | cl, Γ, .Sqrt m a, .Sqrt m' a', .prim (.fp e s), u => encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (.fp e s)) u
  | cl, Γ, .FPCast e sg m a, .FPCast e' sg' m' a', .prim (.fp e2 sg2), u =>
    e2 == e && sg2 == sg && e == e' && sg == sg' && decide (1 ≤ e ∧ 2 ≤ sg) && encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPFromBinary e sg a, .FPFromBinary e' sg' a', .prim (.fp e2 sg2), u =>
    e2 == e && sg2 == sg && e == e' && sg == sg' && decide (1 ≤ e ∧ 2 ≤ sg) && encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPToBV w sg m a, .FPToBV w' sg' m' a', .prim (.bv sg2 w2), u =>
    sg2 == sg && w2 == w && w == w' && sg == sg' && encodesCheck N S Te g cl Γ m m' (.prim .rm) u && encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPToReal a, .FPToReal a', .prim .real, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPLessThan a b, .FPLessThan a' b', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPGreaterThan a b, .FPGreaterThan a' b', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPLessEquals a b, .FPLessEquals a' b', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPGreaterEquals a b, .FPGreaterEquals a' b', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g cl Γ b b' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPIsZero a, .FPIsZero a', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPIsInfinite a, .FPIsInfinite a', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPIsNaN a, .FPIsNaN a', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPIsNegative a, .FPIsNegative a', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPIsPositive a, .FPIsPositive a', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPIsNormal a, .FPIsNormal a', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | cl, Γ, .FPIsSubnormal a, .FPIsSubnormal a', .bool, u => encodesCheck N S Te g cl Γ a a' (.prim (primClass (g Γ a))) u
  | _, _, .FiniteSet [] t, .FiniteSet [] t', .set _k, _ => tyEq t' (encTy N t) && noBag N t
  | cl, Γ, .SetAdd a e, .SetAdd a' e', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g cl Γ a a' (.set k) u && encodesCheck N S Te g cl Γ e e' k u
  | cl, Γ, .ElementOfSet e a, .ElementOfSet e' a', .bool, u =>
    cmpCheck S (g Γ e) u && encodesCheck N S Te g cl Γ e e' (g Γ e) u && encodesCheck N S Te g cl Γ a a' (.set (g Γ e)) u
  | cl, Γ, .SubsetOf a b, .SubsetOf a' b', .bool, u =>
    match g Γ a with
    | .set k => cmpCheck S k u &&
      encodesCheck N S Te g cl Γ a a' (.set k) u && encodesCheck N S Te g cl Γ b b' (.set k) u
    | _ => false
  | cl, Γ, .SetUnion a b, .SetUnion a' b', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g cl Γ a a' (.set k) u && encodesCheck N S Te g cl Γ b b' (.set k) u
  | cl, Γ, .SetIntersection a b, .SetIntersection a' b', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g cl Γ a a' (.set k) u && encodesCheck N S Te g cl Γ b b' (.set k) u
  | cl, Γ, .SetDifference a b, .SetDifference a' b', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g cl Γ a a' (.set k) u && encodesCheck N S Te g cl Γ b b' (.set k) u
  | cl, Γ, .MapMerge m a b, .FunctionInvocation f tps [m', a', b'], .map kk kv, u =>
    !u && (match S.merge with | some (f0, _) => f == f0 | none => false) &&
      mergeTysCheck S tps && encodesCheck N S Te g cl Γ m m' (.set kk) false &&
      encodesCheck N S Te g cl Γ a a' (.map kk kv) false &&
      encodesCheck N S Te g cl Γ b b' (.map kk kv) false
  | cl, Γ, .MapMerge m a b, .MapMerge m' a' b', .map kk kv, u =>
    !u && encodesCheck N S Te g cl Γ m m' (.set kk) false &&
      encodesCheck N S Te g cl Γ a a' (.map kk kv) false &&
      encodesCheck N S Te g cl Γ b b' (.map kk kv) false
  | cl, Γ, .FiniteMap [] d kt vt, .FiniteMap [] d' kt' vt', .map kk kv, u =>
    tyEq kt' (encTy N kt) && noBag N kt && tyEq vt' (encTy N vt) && noBag N vt &&
      encodesCheck N S Te g cl Γ d d' kv u && keyTyB S.arity S.paramKind S.sig.elemKind S.sig.foElem Te kk kt
  | cl, Γ, .MapApply m k, .MapApply m' k', kv, u =>
    cmpCheck S (g Γ k) u && encodesCheck N S Te g cl Γ m m' (.map (g Γ k) kv) u && encodesCheck N S Te g cl Γ k k' (g Γ k) u
  | cl, Γ, .MapUpdated m k w, .MapUpdated m' k' w', .map kk kv, u =>
    cmpCheck S kk u && encodesCheck N S Te g cl Γ m m' (.map kk kv) u && encodesCheck N S Te g cl Γ k k' kk u &&
      encodesCheck N S Te g cl Γ w w' kv u
  | cl, Γ, .PropNot a, .PropNot a', .prop, u => encodesCheck N S Te g cl Γ a a' (truthKind (g Γ a) a u cl) u
  | cl, Γ, .PropImplies a b, .PropImplies a' b', .prop, u =>
    encodesCheck N S Te g cl Γ a a' (truthKind (g Γ a) a u cl) u && encodesCheck N S Te g cl Γ b b' (truthKind (g Γ b) b u cl) u
  | cl, Γ, .PropEquals a b, .PropEquals a' b', .prop, u =>
    encodesCheck N S Te g cl Γ a a' (truthKind (g Γ a) a u cl) u && encodesCheck N S Te g cl Γ b b' (truthKind (g Γ b) b u cl) u
  | cl, Γ, .PropIf c a b, .PropIf c' a' b', .prop, u =>
    encodesCheck N S Te g cl Γ c c' (truthKind (g Γ c) c u cl) u && encodesCheck N S Te g cl Γ a a' (truthKind (g Γ a) a u cl) u &&
      encodesCheck N S Te g cl Γ b b' (truthKind (g Γ b) b u cl) u
  | _, _, .PropAnd [], .PropAnd [], .prop, _ => true
  | cl, Γ, .PropAnd (a :: as), .PropAnd (a' :: as'), .prop, u =>
    encodesCheck N S Te g cl Γ a a' (truthKind (g Γ a) a u cl) u &&
      encodesCheck N S Te g cl Γ (.PropAnd as) (.PropAnd as') .prop u
  | _, _, .PropOr [], .PropOr [], .prop, _ => true
  | cl, Γ, .PropOr (a :: as), .PropOr (a' :: as'), .prop, u =>
    encodesCheck N S Te g cl Γ a a' (truthKind (g Γ a) a u cl) u &&
      encodesCheck N S Te g cl Γ (.PropOr as) (.PropOr as') .prop u
  | cl, Γ, .PropAssume p b, .PropAssume p' b', k, u =>
    (!cl || S.asms) && encodesCheck N S Te g cl Γ p p' (truthKind (g Γ p) p u cl) u &&
      encodesCheck N S Te g cl Γ b b' k u
  | cl, Γ, .ExtEquals a b, .ExtEquals a' b', .prop, u =>
    extCheck S 100 (g Γ a) && encodesCheck N S Te g cl Γ a a' (g Γ a) u &&
      encodesCheck N S Te g cl Γ b b' (g Γ a) u
  | cl, Γ, .ExtElementOfSet a b, .ExtElementOfSet a' b', .prop, u =>
    extCheck S 100 (g Γ a) && encodesCheck N S Te g cl Γ a a' (g Γ a) u &&
      encodesCheck N S Te g cl Γ b b' (.set (g Γ a)) u
  | cl, Γ, .ExtSubsetOf a b, .ExtSubsetOf a' b', .prop, u =>
    match g Γ a with
    | .set k => extCheck S 100 k && encodesCheck N S Te g cl Γ a a' (.set k) u &&
      encodesCheck N S Te g cl Γ b b' (.set k) u
    | _ => false
  | _, _, _, _, _, _ => false
termination_by _ _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_string_pos c; omega)
    | (have := sizeOf_string_pos f; omega)
    | (have := sizeOf_expr_pos callee; omega)

theorem encodesCheck_sound {N : Names} {S : CSig} {Te : Types}
    {g : List (Id × Kind) → Expr → Kind} {cl : Bool} {Γ : List (Id × Kind)} {e e' : Expr} {k : Kind}
    {u : Bool} : encodesCheck N S Te g cl Γ e e' k u = true →
      Encodes N S.sig (TeOf Te) cl (fun x => Γ.lookup x) e e' k u := by
  fun_induction encodesCheck N S Te g cl Γ e e' k u <;> intro h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hk⟩ := h
    split at hk
    · next k' hl => cases kindEq_eq hk; exact .var _ _ hl
    · cases hk
  · simp only [beq_iff_eq] at h
    subst h
    exact .int _
  · simp only [beq_iff_eq] at h
    subst h
    exact .bool _
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .plus (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .minus (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .times (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .idiv (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .irem (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .imod (iha h.1) (ihb h.2)
  · next iha => exact .uminus (iha h)
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .lt (iha h.1) (ihb h.2)
    · exact .primOp (.lt (k := .prim _) _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .gt (iha h.1) (ihb h.2)
    · exact .primOp (.gt (k := .prim _) _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .le (iha h.1) (ihb h.2)
    · exact .primOp (.le (k := .prim _) _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .ge (iha h.1) (ihb h.2)
    · exact .primOp (.ge (k := .prim _) _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .eq hu (iha h.1.2) (ihb h.2)
  · next iha => exact .not (iha h)
  · exact .andNil
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .andCons (iha h.1) (ihb h.2)
  · exact .orNil
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .orCons (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .implies (iha h.1) (ihb h.2)
  · next ihc iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .ite (ihc h.1.1) (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    simp only [lookup_cons] at ihb
    exact .let_ _ (iha ha) (ihb hb)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .assume (iha h.1) (ihb h.2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hl, ⟨rfl, rfl⟩, ht⟩, hfo⟩ := h
    cases tyEq_eq ht
    obtain ⟨T, hT, hbase, htw⟩ := litAt_sound hl
    exact .empty _ hT hbase htw hfo
  · rename_i ihe ihm
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨hl, ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ht0⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, ht1⟩, hx⟩ := h
    obtain ⟨T, hT, hbase, htw⟩ := litAt_sound hl
    cases tyEq_eq ht0
    cases tyEq_eq ht
    cases tyEq_eq ht1
    split at hx
    · simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨⟨⟨rfl, ht2⟩, hm⟩, hk⟩, he⟩ := hx
      cases tyEq_eq ht2
      split at hm
      · simp only [beq_iff_eq] at hm
        subst hm
        split
        · next hn => exact .single _ hT hbase htw _ hn (bagKindCheck_sound hk) (ihe _ he)
        · next hn =>
          exact .singleZero _ hT hbase htw _ (by omega) (bagKindCheck_sound hk) (ihe _ he)
      · cases hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ht2⟩, rfl⟩, hk⟩, he⟩, hm⟩, hm2⟩ := hx
      cases tyEq_eq ht2
      exact .singleIf _ hT hbase htw (bagKindCheck_sound hk) (ihe _ he) (ihm _ hm) (ihm _ hm2)
    · cases hx
  · next ihb1 ihb2 ihe =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, ht2⟩, rfl⟩, hb⟩, hk⟩, he⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    cases tyEq_eq ht2
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .add _ hT (bagKindCheck_sound hk) hb ob (ihe he)
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .union _ hT ha oa hb ob
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .difference _ hT ha oa hb ob
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .intersection _ hT ha oa hb ob
  · next ihe ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ht⟩, hk⟩, he⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound ht
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N)
      (P := fun x => Encodes N S.sig (TeOf Te) _ _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .mult _ hT (bagKindCheck_sound hk) (ihe he) hb ob
  · cases h
  · exact .tupleNil
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .tupleCons (iha h.1) (ihb h.2)
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next ks hg =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hk, ht⟩ := h
      split at hk
      · next k' hn => cases kindEq_eq hk; exact .tupleSelect _ (ih ks ht) hn
      · cases hk
    · cases h
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    split at h
    · next s2 fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hi⟩, ha⟩ := h
      exact .adt _ _ hl (tysEq_eq ht) hnb (invCheck_sound hi) (ih fs ha)
    · cases h
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    split at h
    · next s2 fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hi⟩, ha⟩ := h
      exact .adtApp _ _ hl (ih fs ha) (tysEq_eq ht) hnb (invCheck_sound hi)
    · cases h
  · next ih ih2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next s hg =>
      simp only [Bool.and_eq_true] at h
      exact .sel _ (ih s h.2) (selOk_sound h.1)
    · next s ks hg =>
      simp only [Bool.and_eq_true] at h
      exact .selApp _ (ih2 s ks h.2) (selOkApp_sound h.1)
    · cases h
  · next ih ih2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next s hg => exact .isCtor _ (ih s h)
    · next s ks hg => exact .isCtorApp _ (ih2 s ks h)
    · cases h
  · next ih1 ih2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    cases tysEq_eq ht
    split at h
    · next ks k2 hl =>
      simp only [Bool.and_eq_true] at h
      cases kindEq_eq h.1
      obtain ⟨is, he, hts, hu, hcl⟩ := S.entry_sound hl
      exact .callPoly he (.inl hts) hnb hu hcl (ih1 _ h.2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hu, h⟩ := h
      subst hu
      split at h
      · next ks k2 ha =>
        simp only [Bool.and_eq_true] at h
        cases kindEq_eq h.1.1
        exact .callAt ha (ih2 _ h.2) hnb fun hc => by simpa [hc] using h.1.2
      · cases h
  · next ih ihd =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hps := params_eq_of h.1.1.1.1.1 (tysEq_eq h.1.1.1.1.2)
    have hlt := h.1.2
    rcases h.2 with h2 | h2
    · exact .lambda (fun hu => hu.elim (fun h => by simp [CSig.sig] at h) id)
        (fun hc => by simpa [CSig.sig] using hc) _
        (fun p hp => lamKeep_sound hp) (fun p hp => (lamKeep_free hp).1)
        (fun p hp => (lamKeep_free hp).2) (by rw [hps, param_ids_encParams]) (ih h2) hps h.1.1.1.2
        (fun hc => (argTyCheck_sound _ (Nat.lt_succ_self _) (by simpa [hc] using h.1.1.2)).at)
        (fun L p hS _ => by rw [hS] at hlt; exact hlt)
    · split at h2
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
        obtain ⟨⟨⟨⟨hd, hdt⟩, hT⟩, hp⟩, h2⟩ := h2
        exact .lambda (ub := false) (fun hu => hu.elim (fun h => by simp [CSig.sig] at h) (fun h => by simp at h))
          (fun hc => by simpa [CSig.sig] using hc) _
          (fun p hp => lamKeep_sound hp) (fun p hp => (lamKeep_free hp).1)
          (fun p hp => (lamKeep_free hp).2) (by rw [hps, param_ids_encParams])
          (.drop hd hdt (dropTys_sound hT) hp (ihd _ _ h2)) hps h.1.1.1.2
          (fun hc => (argTyCheck_sound _ (Nat.lt_succ_self _) (by simpa [hc] using h.1.1.2)).at)
          (fun L p hS _ => by rw [hS] at hlt; exact hlt)
      · cases h2
  · next ihf iha =>
    simp only [Bool.and_eq_true] at h
    cases kindEq_eq h.1.1.2
    exact .app (fun hu => by simp [hu] at h) (fun hc => show S.totalFns = true by simpa [hc] using h.1.1.1.2) (ihf h.1.2) (iha h.2)
  · cases h
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    split at h
    · next ks k2 hl =>
      simp only [Bool.and_eq_true] at h
      cases tysEq_eq ht
      cases kindEq_eq h.1
      obtain ⟨is, he, hts, hu, hcl⟩ := S.entry_sound hl
      exact .uninterp he hts hnb hu hcl (ih ks h.2)
    · cases h
  · exact .error _
  · next ih =>
    have hok := fun G => paramsCheck_sound (Γ := G) ‹paramsCheck N S Te _ _ _ = some _›
    have hb := ih h
    simp only [List.lookup_append] at hb
    exact .forall_ id (fun h => by simpa [CSig.sig] using h) (fun h => by rcases h with h | h <;> simp [h]) (hok _)
      (truthKind_ok _ _ _ _) hb
  · next ih =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hp, hi⟩, hb⟩ := h
    cases paramsEq_eq hp
    have hb := ih hb
    simp only [lookup_drop] at hb
    exact .forallUnused id (fun h => by simpa [CSig.sig] using h) (fun p hp => inhabCheck_sound (hi p hp)) (truthKind_ok _ _ _ _) hb
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .frac _ _
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hx⟩ := h
    exact .bvLit _ _ _ (by simpa using hx)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .div (iha h.1) (ihb h.2)
  · next iha => exact .toSigned (iha h)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hc⟩ := h
    exact .strLit _ hc
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .strConcat (iha h.1) (ihb h.2)
  · next iha => exact .strLen (iha h)
  · next iha ihb ihc =>
    simp only [Bool.and_eq_true] at h
    exact .substr (iha h.1.1) (ihb h.1.2) (ihc h.2)
  · next iha => exact .toUnsigned (iha h)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hc⟩ := h
    exact .primOp (.char hc) .tupleNil rfl
  · exact .primOp .unit .tupleNil rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hf⟩, hb⟩ := h
    exact .primOp (.fpLit (by simpa using hf) (by simpa using hb)) .tupleNil rfl
  · exact .primOp .rne .tupleNil rfl
  · exact .primOp .rna .tupleNil rfl
  · exact .primOp .rtp .tupleNil rfl
  · exact .primOp .rtn .tupleNil rfl
  · exact .primOp .rtz .tupleNil rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.plus (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.minus (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.times (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.rem (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.mod (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha => exact .primOp (.uminus (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.bvNot (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvAnd (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvOr (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvXor (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvShl (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvAShr (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvLShr (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact .primOp (.narrow _ _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact .primOp (.widen _ _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.bvToInt _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
    exact .primOp (.intToBV _ _ _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpEq (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpAdd (k := .prim _) _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpSub (k := .prim _) _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpMul (k := .prim _) _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpDiv (k := .prim _) _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb ihc =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpFMA (k := .prim _) _ _ _ _ _ _ _ _) (.tupleCons (ihm h.1.1.1)
      (.tupleCons (iha h.1.1.2) (.tupleCons (ihb h.1.2) (.tupleCons (ihc h.2) .tupleNil)))) rfl
  · next iha => exact .primOp (.fpNeg (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpAbs (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpMax (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpMin (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpRound (k := .prim _) _ _ _ _) (.tupleCons (ihm h.1) (.tupleCons (iha h.2) .tupleNil)) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.sqrt (k := .prim _) _ _ _ _) (.tupleCons (ihm h.1) (.tupleCons (iha h.2) .tupleNil)) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hf⟩, h1⟩, h2⟩ := h
    exact .primOp (.fpCast (k := .prim _) _ _ _ _ _ _ (by simpa using hf)) (.tupleCons (ihm h1) (.tupleCons (iha h2) .tupleNil)) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hf⟩, h⟩ := h
    exact .primOp (.fpFromBinary (k := .prim _) _ _ _ _ (by simpa using hf)) (.tupleCons (iha h) .tupleNil) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
    exact .primOp (.fpToBV (k := .prim _) _ _ _ _ _ _) (.tupleCons (ihm h1) (.tupleCons (iha h2) .tupleNil)) rfl
  · next iha => exact .primOp (.fpToReal (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpLt (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpGt (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpLe (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpGe (k := .prim _) _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha => exact .primOp (.fpIsZero (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsInfinite (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsNaN (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsNegative (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsPositive (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsNormal (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsSubnormal (k := .prim _) _ _) (.tupleCons (iha h) .tupleNil) rfl
  · simp only [Bool.and_eq_true] at h
    cases tyEq_eq h.1
    exact .setEmpty _ h.2
  · next iha ihe =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .setAdd hu (iha h.1.2) (ihe h.2)
  · next ihe iha =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .member hu (ihe h.1.2) (iha h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .subset hu (iha h.1.2) (ihb h.2)
  · simp at h
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .setUnion hu (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .setInter hu (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .setDiff hu (iha h.1.2) (ihb h.2)
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hu, h0⟩, ht⟩, hm⟩, ha⟩, hb⟩ := h
    simp only [Bool.not_eq_true'] at hu
    subst hu
    obtain ⟨hl, ht⟩ := mergeTysCheck_sound ht
    split at h0
    · next f0 g hS =>
      simp only [beq_iff_eq] at h0
      subst h0
      exact .mapMerge hS hl (fun O hO _ _ tys' _ => ht O hO tys') (ihm hm) (iha ha) (ihb hb)
    · cases h0
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hu, hm⟩, ha⟩, hb⟩ := h
    simp only [Bool.not_eq_true'] at hu
    subst hu
    exact .mapMergeOp (ihm hm) (iha ha) (ihb hb)
  · next ihd =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    cases tyEq_eq h1
    cases tyEq_eq h3
    exact .mapEmpty h2 h4 (ihd h5) (keyTyB_sound h6)
  · next ihm ihk =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1
    exact .mapApply hu (ihm h.1.2) (ihk h.2)
  · next ihm ihk ihw =>
    simp only [Bool.and_eq_true] at h
    have hu := cmpCheck_sound h.1.1.1
    exact .mapUpdated hu (ihm h.1.1.2) (ihk h.1.2) (ihw h.2)
  · next iha => exact .propNot (truthKind_ok _ _ _ _) (iha h)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propImplies (truthKind_ok _ _ _ _) (iha h.1) (truthKind_ok _ _ _ _) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propEquals (truthKind_ok _ _ _ _) (iha h.1) (truthKind_ok _ _ _ _) (ihb h.2)
  · next ihc iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propIf (truthKind_ok _ _ _ _) (ihc h.1.1) (truthKind_ok _ _ _ _) (iha h.1.2) (truthKind_ok _ _ _ _) (ihb h.2)
  · exact .propAndNil
  · next iha ihr =>
    simp only [Bool.and_eq_true] at h
    exact .propAndCons (truthKind_ok _ _ _ _) (iha h.1) (ihr h.2)
  · exact .propOrNil
  · next iha ihr =>
    simp only [Bool.and_eq_true] at h
    exact .propOrCons (truthKind_ok _ _ _ _) (iha h.1) (ihr h.2)
  · next ihp ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propAssume (fun hc => by subst hc; simpa [CSig.sig] using h.1.1) (truthKind_ok _ _ _ _)
      (ihp h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .extEquals (extCheck_sound _ h.1.1) (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .extMember (extCheck_sound _ h.1.1) (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .extSubset (extCheck_sound _ h.1.1) (iha h.1.2) (ihb h.2)
  · simp at h
  · cases h

end Inox.Input
