/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Bridge.Binders
public import Inox.PrimValid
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
# The values of a type are of it for `OfTy`

Inox types the values of a type (`has_type`) as `OfTy` does, where the type is without bags, and the
fields of the datatypes in it are too (`ofTy_of_typed`, `ofTy_of_fnClosed`). The sorts may have type
parameters and invariants, as those of the encoder of bags do.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Input Inox.Joined Inox.Lowered Inox.Simplified

/-- The scalar types of which the values that Inox types are of their types for `OfTy`: those of
no parts, bit-vectors of a positive width, and floating-point numbers of a format of at least one
exponent bit and two significand bits. -/
def readTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .UnitType
  | .RoundingModeType => true
  | .FPType e s => decide (1 ≤ e ∧ 2 ≤ s)
  | .BVType _ w => decide (0 < w)
  | _ => false

theorem erase_readTy {T : Ty} (h : readTy T = true) : erase T = T := by
  cases T <;> simp_all [readTy, erase]

/-- A real whose denominator is positive and coprime with its numerator is a rational. -/
theorem rat_of_canon {n d : Int} (h0 : 0 < d) (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
    ∃ q : ℚ, n = q.num ∧ d = q.den := by
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, Inox.Prim.Valid.gcd_nat] at hg
  have hc : n.natAbs.Coprime d.toNat := by exact_mod_cast hg
  exact ⟨⟨n, d.toNat, by omega, hc⟩, rfl, hd⟩

/-- Inox types the values of scalar types as `OfTy` does. -/
theorem ofTy_readTy {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {r : Value} {T : Ty} (hT : readTy T = true)
    (h : O.has_type P env r T = true) : OfTy cs ss T r := by
  cases T <;> (simp only [readTy, decide_eq_true_eq, Bool.false_eq_true] at hT) <;>
    (rw [(hTW.so hO).has_type] at h <;> try twf) <;> cases r <;> simp at h
  · exact .int _
  · exact .bool _
  · exact .unit
  · exact .char h
  · exact .real (rat_of_canon h.1 h.2)
  · exact .str ((Inox.Bridge.valid_chars_iff _).mp h)
  · obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
    exact .bv ⟨hT, h1, by rw [← pow2_eq_toNat]; exact h2⟩
  · obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := h
    exact .fp ⟨h1, by rw [← pow2_eq_toNat]; exact h2⟩ h3.symm hT
  · exact .rm _

/-- A sort of `n` type parameters. -/
def sortOf (ss : List ADTSort) (s : Id) (n : Nat) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tps _ _) => tps.length == n
  | _ => false

mutual
/-- Types without function types and bags, where `free` gives whether they may have
type parameters. -/
def closedOk (ss : List ADTSort) (free : Bool) : Ty → Bool
  | .TypeParameter _ => free
  | .RefinementType _ T _ => closedOk ss free T
  | .SetType T => closedOk ss free T
  | .MapType K V => closedOk ss free K && closedOk ss free V
  | .TupleType Ts => closedsOk ss free Ts
  | .SigmaType ps U => closedParamsOk ss free ps && closedOk ss free U
  | .ADTType s args => sortOf ss s args.length && closedsOk ss free args
  | T => readTy T
/-- `closedOk` of each type. -/
def closedsOk (ss : List ADTSort) (free : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => closedOk ss free T && closedsOk ss free Ts
/-- `closedOk` of the type of each parameter. -/
def closedParamsOk (ss : List ADTSort) (free : Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => closedOk ss free T && closedParamsOk ss free ps
end

mutual
/-- The types of `closedOk` without type parameters, where types of functions of such types may also
appear. -/
def fnClosedOk (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => fnClosedsOk ss Ts && fnClosedOk ss U
  | .RefinementType _ T _ => fnClosedOk ss T
  | .SetType T => fnClosedOk ss T
  | .MapType K V => fnClosedOk ss K && fnClosedOk ss V
  | .TupleType Ts => fnClosedsOk ss Ts
  | .SigmaType ps U | .PiType ps U => fnClosedParamsOk ss ps && fnClosedOk ss U
  | .ADTType s args => sortOf ss s args.length && fnClosedsOk ss args
  | .TypeParameter _ => false
  | T => readTy T
/-- `fnClosedOk` of each type. -/
def fnClosedsOk (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => fnClosedOk ss T && fnClosedsOk ss Ts
/-- `fnClosedOk` of the type of each parameter. -/
def fnClosedParamsOk (ss : List ADTSort) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => fnClosedOk ss T && fnClosedParamsOk ss ps
end

mutual
/-- The types of the fields of a sort of the type parameters `tps`: types without bags and other type
parameters. -/
def fieldTyOk (ss : List ADTSort) (tps : List Id) : Ty → Bool
  | .TypeParameter a => decide (a ∈ tps)
  | .ADTType s args => sortOf ss s args.length && fieldTysOk ss tps args
  | .FunctionType Ts U => fieldTysOk ss tps Ts && fieldTyOk ss tps U
  | .RefinementType _ T _ => fieldTyOk ss tps T
  | .SetType T => fieldTyOk ss tps T
  | .MapType K V => fieldTyOk ss tps K && fieldTyOk ss tps V
  | .TupleType Ts => fieldTysOk ss tps Ts
  | .SigmaType ps U | .PiType ps U => fieldParamsOk ss tps ps && fieldTyOk ss tps U
  | T => readTy T
/-- `fieldTyOk` of each type. -/
def fieldTysOk (ss : List ADTSort) (tps : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => fieldTyOk ss tps T && fieldTysOk ss tps Ts
/-- `fieldTyOk` of the type of each parameter. -/
def fieldParamsOk (ss : List ADTSort) (tps : List Id) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => fieldTyOk ss tps T && fieldParamsOk ss tps ps
end

/-- The fields of the constructors are of `fieldTyOk`. -/
def ctorsTyOk (cs : List Constructor) (ss : List ADTSort) : Bool :=
  cs.all fun
    | .Constructor _ s fs =>
      match lookup_sort ss s with
      | .Ok (.Sort _ tps _ _) => fs.all fun | .Param _ T => fieldTyOk ss tps T
      | _ => true

/-- `T` is, in the environment of types `tenv`, the type `G`. -/
inductive At (ss : List ADTSort) : List TypeBinding → Ty → Ty → Prop where
  | prim {tenv : List TypeBinding} {T : Ty} (h : readTy T = true) : At ss tenv T T
  | free {tenv : List TypeBinding} {a : Id} (h : lookup_type tenv a = none) :
      At ss tenv (.TypeParameter a) (.TypeParameter a)
  | bound {tenv uenv : List TypeBinding} {a b : Id} {u G : Ty}
      (hl : lookup_type tenv a = some (.TypeBinding b u uenv)) (h : At ss uenv u G) :
      At ss tenv (.TypeParameter a) G
  | refine {tenv : List TypeBinding} {x : Id} {T G : Ty} {p : Expr} (h : At ss tenv T G) :
      At ss tenv (.RefinementType x T p) (.RefinementType x G p)
  | set {tenv : List TypeBinding} {T G : Ty} (h : At ss tenv T G) :
      At ss tenv (.SetType T) (.SetType G)
  | map {tenv : List TypeBinding} {K K' T G : Ty} (hk : At ss tenv K K') (h : At ss tenv T G) :
      At ss tenv (.MapType K T) (.MapType K' G)
  | tupleNil {tenv : List TypeBinding} : At ss tenv (.TupleType []) (.TupleType [])
  | tupleCons {tenv : List TypeBinding} {T G : Ty} {Ts Gs : List Ty} (h : At ss tenv T G)
      (hr : At ss tenv (.TupleType Ts) (.TupleType Gs)) :
      At ss tenv (.TupleType (T :: Ts)) (.TupleType (G :: Gs))
  | adt {tenv : List TypeBinding} {s : Id} {args Gs : List Ty}
      (hs : sortOf ss s args.length = true) (h : At ss tenv (.TupleType args) (.TupleType Gs)) :
      At ss tenv (.ADTType s args) (.ADTType s Gs)
  | fn {tenv : List TypeBinding} {Ts Gs : List Ty} {U G : Ty}
      (h : At ss tenv (.TupleType Ts) (.TupleType Gs)) (hu : At ss tenv U G) :
      At ss tenv (.FunctionType Ts U) (.FunctionType Gs G)
  | sigmaNil {tenv : List TypeBinding} {U G : Ty} (h : At ss tenv U G) :
      At ss tenv (.SigmaType [] U) (.SigmaType [] G)
  | sigmaCons {tenv : List TypeBinding} {x : Id} {T T' U G : Ty} {ps qs : List Param} (h : At ss tenv T T')
      (hr : At ss tenv (.SigmaType ps U) (.SigmaType qs G)) :
      At ss tenv (.SigmaType (.Param x T :: ps) U) (.SigmaType (.Param x T' :: qs) G)
  | pi {tenv : List TypeBinding} {U G : Ty} {ps qs : List Param}
      (h : At ss tenv (.SigmaType ps U) (.SigmaType qs G)) : At ss tenv (.PiType ps U) (.PiType qs G)

mutual
theorem at_closed {ss : List ADTSort} {free : Bool} {tenv : List TypeBinding}
    (hf : free = true → tenv = []) : ∀ T : Ty, closedOk ss free T = true → At ss tenv T T
  | .TypeParameter a, h => by
    simp only [closedOk] at h
    exact .free (by rw [hf h]; rfl)
  | .RefinementType _ T _, h => .refine (at_closed hf T (by simpa only [closedOk] using h))
  | .SetType T, h => .set (at_closed hf T (by simpa only [closedOk] using h))
  | .MapType K V, h => by
    simp only [closedOk, Bool.and_eq_true] at h
    exact .map (at_closed hf K h.1) (at_closed hf V h.2)
  | .TupleType Ts, h => ats_closed hf Ts (by simpa only [closedOk] using h)
  | .ADTType s args, h => by
    simp only [closedOk, Bool.and_eq_true] at h
    exact .adt h.1 (ats_closed hf args h.2)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => .prim rfl
  | .FPType _ _, h | .BVType _ _, h => .prim (by simpa only [closedOk] using h)
  | .SigmaType ps U, h => by
    simp only [closedOk, Bool.and_eq_true] at h
    exact sigma_closed hf (at_closed hf U h.2) ps h.1
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by
    simp [closedOk, readTy] at h
theorem ats_closed {ss : List ADTSort} {free : Bool} {tenv : List TypeBinding}
    (hf : free = true → tenv = []) :
    ∀ Ts : List Ty, closedsOk ss free Ts = true → At ss tenv (.TupleType Ts) (.TupleType Ts)
  | [], _ => .tupleNil
  | T :: Ts, h => by
    simp only [closedsOk, Bool.and_eq_true] at h
    exact .tupleCons (at_closed hf T h.1) (ats_closed hf Ts h.2)
theorem sigma_closed {ss : List ADTSort} {free : Bool} {tenv : List TypeBinding}
    (hf : free = true → tenv = []) {U : Ty} (hU : At ss tenv U U) :
    ∀ ps : List Param, closedParamsOk ss free ps = true → At ss tenv (.SigmaType ps U) (.SigmaType ps U)
  | [], _ => .sigmaNil hU
  | .Param _ T :: ps, h => by
    simp only [closedParamsOk, Bool.and_eq_true] at h
    exact .sigmaCons (at_closed hf T h.1) (sigma_closed hf hU ps h.2)
end

mutual
theorem at_fnClosed {ss : List ADTSort} {tenv : List TypeBinding} :
    ∀ T : Ty, fnClosedOk ss T = true → At ss tenv T T
  | .FunctionType Ts U, h => by
    simp only [fnClosedOk, Bool.and_eq_true] at h
    exact .fn (ats_fnClosed Ts h.1) (at_fnClosed U h.2)
  | .RefinementType _ T _, h => .refine (at_fnClosed T (by simpa only [fnClosedOk] using h))
  | .SetType T, h => .set (at_fnClosed T (by simpa only [fnClosedOk] using h))
  | .MapType K V, h => by
    simp only [fnClosedOk, Bool.and_eq_true] at h
    exact .map (at_fnClosed K h.1) (at_fnClosed V h.2)
  | .TupleType Ts, h => ats_fnClosed Ts (by simpa only [fnClosedOk] using h)
  | .ADTType s args, h => by
    simp only [fnClosedOk, Bool.and_eq_true] at h
    exact .adt h.1 (ats_fnClosed args h.2)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => .prim rfl
  | .BVType _ _, h | .FPType _ _, h => .prim (by simpa only [fnClosedOk] using h)
  | .SigmaType ps U, h => by
    simp only [fnClosedOk, Bool.and_eq_true] at h
    exact sigma_fnClosed (at_fnClosed U h.2) ps h.1
  | .PiType ps U, h => by
    simp only [fnClosedOk, Bool.and_eq_true] at h
    exact .pi (sigma_fnClosed (at_fnClosed U h.2) ps h.1)
  | .TypeParameter _, h | .BagType _, h | .PropType, h => by simp [fnClosedOk, readTy] at h
theorem ats_fnClosed {ss : List ADTSort} {tenv : List TypeBinding} :
    ∀ Ts : List Ty, fnClosedsOk ss Ts = true → At ss tenv (.TupleType Ts) (.TupleType Ts)
  | [], _ => .tupleNil
  | T :: Ts, h => by
    simp only [fnClosedsOk, Bool.and_eq_true] at h
    exact .tupleCons (at_fnClosed T h.1) (ats_fnClosed Ts h.2)
theorem sigma_fnClosed {ss : List ADTSort} {tenv : List TypeBinding} {U : Ty} (hU : At ss tenv U U) :
    ∀ ps : List Param, fnClosedParamsOk ss ps = true → At ss tenv (.SigmaType ps U) (.SigmaType ps U)
  | [], _ => .sigmaNil hU
  | .Param _ T :: ps, h => by
    simp only [fnClosedParamsOk, Bool.and_eq_true] at h
    exact .sigmaCons (at_fnClosed T h.1) (sigma_fnClosed hU ps h.2)
end

theorem at_length {ss : List ADTSort} {tenv : List TypeBinding} : ∀ {Ts Gs : List Ty},
    At ss tenv (.TupleType Ts) (.TupleType Gs) → Ts.length = Gs.length
  | _, _, .prim h => rfl
  | _, _, .tupleNil => rfl
  | _, _, .tupleCons _ hr => by simp [at_length hr]

theorem at_lookup {ss : List ADTSort} {tenv : List TypeBinding} {a : Id} :
    ∀ {tps : List Id} {args Gs : List Ty}, At ss tenv (.TupleType args) (.TupleType Gs) →
      tps.length = args.length → a ∈ tps →
      ∃ u G, lookup_type (bind_types tps args tenv) a = some (.TypeBinding a u tenv) ∧
        (tps.zip Gs).lookup a = some G ∧ At ss tenv u G
  | [], _, _, _, _, hm => by simp at hm
  | b :: tps, _, _, .prim h, _, _ => by simp [readTy] at h
  | b :: tps, _, _, .tupleNil, hl, _ => by simp at hl
  | b :: tps, _, _, @At.tupleCons _ _ T G args Gs hT hr, hl, hm => by
    by_cases hab : a = b
    · subst hab
      exact ⟨T, G, by simp [bind_types, lookup_type], by simp, hT⟩
    · have hm' : a ∈ tps := by simpa [hab] using hm
      obtain ⟨u, G', h1, h2, h3⟩ := at_lookup hr (by simpa using hl) hm'
      refine ⟨u, G', ?_, ?_, h3⟩
      · simp [bind_types, lookup_type, hab, h1]
      · have : (a == b) = false := by simpa using hab
        simp [List.lookup, this, h2]

mutual
theorem at_field {ss : List ADTSort} {tenv : List TypeBinding} {tps : List Id}
    {args Gs : List Ty} (hG : At ss tenv (.TupleType args) (.TupleType Gs))
    (hl : tps.length = args.length) :
    ∀ F : Ty, fieldTyOk ss tps F = true →
      At ss (bind_types tps args tenv) F (Inox.Simplified.substTy (tps.zip Gs) F)
  | .TypeParameter a, h => by
    simp only [fieldTyOk, decide_eq_true_eq] at h
    obtain ⟨u, G, h1, h2, h3⟩ := at_lookup hG hl h
    simp only [Inox.Simplified.substTy, h2, Option.getD_some]
    exact .bound h1 h3
  | .ADTType s args', h => by
    simp only [fieldTyOk, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTy]
    exact .adt h.1 (ats_field hG hl args' h.2)
  | .FunctionType Ts U, h => by
    simp only [fieldTyOk, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTy]
    exact .fn (ats_field hG hl Ts h.1) (at_field hG hl U h.2)
  | .RefinementType _ T _, h => by
    simp only [Inox.Simplified.substTy]
    exact .refine (at_field hG hl T (by simpa only [fieldTyOk] using h))
  | .SetType T, h => by
    simp only [Inox.Simplified.substTy]
    exact .set (at_field hG hl T (by simpa only [fieldTyOk] using h))
  | .MapType K V, h => by
    simp only [fieldTyOk, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTy]
    exact .map (at_field hG hl K h.1) (at_field hG hl V h.2)
  | .TupleType Ts, h => by
    simp only [Inox.Simplified.substTy]
    exact ats_field hG hl Ts (by simpa only [fieldTyOk] using h)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => .prim rfl
  | .FPType _ _, h | .BVType _ _, h => .prim (by simpa only [fieldTyOk] using h)
  | .SigmaType ps U, h => by
    simp only [fieldTyOk, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTy]
    exact sigma_field hG hl (at_field hG hl U h.2) ps h.1
  | .PiType ps U, h => by
    simp only [fieldTyOk, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTy]
    exact .pi (sigma_field hG hl (at_field hG hl U h.2) ps h.1)
  | .BagType _, h | .PropType, h => by simp [fieldTyOk, readTy] at h
theorem ats_field {ss : List ADTSort} {tenv : List TypeBinding} {tps : List Id}
    {args Gs : List Ty} (hG : At ss tenv (.TupleType args) (.TupleType Gs))
    (hl : tps.length = args.length) :
    ∀ Fs : List Ty, fieldTysOk ss tps Fs = true →
      At ss (bind_types tps args tenv) (.TupleType Fs) (.TupleType (Inox.Simplified.substTys (tps.zip Gs) Fs))
  | [], _ => by simp only [Inox.Simplified.substTys]; exact .tupleNil
  | F :: Fs, h => by
    simp only [fieldTysOk, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substTys]
    exact .tupleCons (at_field hG hl F h.1) (ats_field hG hl Fs h.2)
theorem sigma_field {ss : List ADTSort} {tenv : List TypeBinding} {tps : List Id}
    {args Gs : List Ty} (hG : At ss tenv (.TupleType args) (.TupleType Gs))
    (hl : tps.length = args.length) {U G : Ty} (hU : At ss (bind_types tps args tenv) U G) :
    ∀ ps : List Param, fieldParamsOk ss tps ps = true →
      At ss (bind_types tps args tenv) (.SigmaType ps U)
        (.SigmaType (Inox.Simplified.substPs (tps.zip Gs) ps) G)
  | [], _ => by simp only [Inox.Simplified.substPs]; exact .sigmaNil hU
  | .Param _ T :: ps, h => by
    simp only [fieldParamsOk, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substPs]
    exact .sigmaCons (at_field hG hl T h.1) (sigma_field hG hl hU ps h.2)
end

section
variable {O : Oracle}

theorem append_types_inj {t u : Ty} : ∀ {ts us : List Ty},
    append_types ts [t] = append_types us [u] → ts = us ∧ t = u
  | [], [], h => by simpa [append_types] using h
  | [], b :: us, h => by cases us <;> simp [append_types] at h
  | a :: ts, [], h => by cases ts <;> simp [append_types] at h
  | a :: ts, b :: us, h => by
    simp only [append_types, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := append_types_inj h.2
    exact ⟨by rw [h.1, h1], h2⟩

/-- The type that Inox resolves a type to is the type that it is in the environment, but for the
refinements. -/
theorem at_resolve (hO : O.Sound) {ss : List ADTSort} {tenv : List TypeBinding} {T G : Ty}
    (h : At ss tenv T G) : erase (O.resolve tenv T) = erase G := by
  induction h with
  | prim h => cases ‹Ty› <;> simp_all [readTy, hO.resolve]
  | free h => rw [hO.resolve]; simp only [h]
  | bound hl _ ih => rw [hO.resolve]; simp only [hl]; exact ih
  | refine _ ih => rw [hO.resolve]; simp only [erase, ih]
  | set _ ih => rw [hO.resolve]; simp only [erase, ih]
  | map _ _ ih1 ih2 => rw [hO.resolve]; simp only [erase, ih1, ih2]
  | tupleNil => rw [hO.resolve]; simp only [hO.resolve_all]
  | tupleCons _ _ ih1 ih2 =>
    rw [hO.resolve] at ih2 ⊢
    simp only [hO.resolve_all _ (_ :: _), erase, erase_all, ih1, Ty.TupleType.injEq,
      List.cons.injEq, true_and] at ih2 ⊢
    exact ih2
  | adt _ _ ih =>
    rw [hO.resolve] at ih ⊢
    simp only [erase, Ty.TupleType.injEq] at ih
    simp only [erase, ih]
  | fn _ _ ih ihu =>
    rw [hO.resolve] at ih ⊢
    simp only [erase, Ty.TupleType.injEq] at ih
    simp only [erase, ih, ihu]
  | sigmaNil _ ih => rw [hO.resolve]; simp only [hO.resolve_params, erase, erase_params, ih]
  | sigmaCons _ _ ih ihr =>
    rw [hO.resolve] at ihr ⊢
    simp only [hO.resolve_params _ (_ :: _), erase, erase_params, append_types, ih, Ty.TupleType.injEq,
      List.cons.injEq, true_and] at ihr ⊢
    exact ihr
  | pi _ ih =>
    rw [hO.resolve] at ih ⊢
    simp only [erase, Ty.TupleType.injEq] at ih
    obtain ⟨h1, h2⟩ := append_types_inj ih
    simp only [erase, h1, h2]

variable {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}

theorem ofTys_of_params (hO : O.Sound)
    (hTW : O.Answered) {tenv : List TypeBinding}
    {tps : List Id} {args Gs : List Ty} (hG : At ss tenv (.TupleType args) (.TupleType Gs))
    (hl : tps.length = args.length) {vs : List Value}
    (ih : ∀ (v : Value) (T G : Ty) (vars : List Binding), v ∈ vs →
      At ss (bind_types tps args tenv) T G →
      O.has_type (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) v T = true →
      OfTy cs ss G v) :
    ∀ (fs : List Param) (vars : List Binding),
      (∀ f T, Param.Param f T ∈ fs → fieldTyOk ss tps T = true) →
      O.params_have_types (.Program fns cs ss is eqs ft) (.Env (bind_types tps args tenv) vars) vs
        fs = true →
      OfTys cs ss (substParams (tps.zip Gs) fs) vs := by
  induction vs with
  | nil =>
    intro fs vars _ h
    cases fs with
    | nil => exact .nil
    | cons _ _ => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | cons v vs ihv =>
    intro fs vars hf h
    cases fs with
    | nil => (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
    | cons p fs =>
    cases p with
    | Param f T =>
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simp only [substParams]
    exact .cons (ih v _ _ _ (.head _) (at_field hG hl T (hf f T (.head _))) h.1)
      (ihv (fun w U G e hw => ih w U G e (.tail _ hw)) fs _
        (fun g U hq => hf g U (.tail _ hq)) h.2)

/-- `ofTy_of_typed` for values of size up to `k`, given those that are smaller. -/
theorem ofTy_at (hO : O.Sound) (hTW : O.Answered)
    (hC : ctorsTyOk cs ss = true) (k : Nat)
    (ih : ∀ (v : Value) (T G : Ty) (tenv : List TypeBinding) (vars : List Binding),
      sizeOf v < k → At ss tenv T G →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true → OfTy cs ss G v)
    {tenv : List TypeBinding} {T G : Ty} (hT : At ss tenv T G) :
    ∀ (v : Value) (vars : List Binding), sizeOf v < k + 1 →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true → OfTy cs ss G v := by
  induction hT with
  | prim hr => exact fun v _ _ h => ofTy_readTy hO hTW hr h
  | free hl =>
    intro v vars _ h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [env_types, hl] at h
    cases v <;> simp at h
    subst h
    exact .tparam _ _
  | bound hl _ ihT =>
    intro v vars hk h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [env_types, hl] at h
    exact ihT v [] hk h
  | refine _ ihT =>
    intro v vars hk h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact .refine (ihT v vars hk h.1)
  | set hT _ =>
    intro v vars hk h
    obtain ⟨b, xs, rfl, he, hxs, fuel, hd⟩ := (has_type_set hO hTW).mp h
    refine .set (fun x hx => ih x _ _ _ vars ?_ hT (hxs x hx)) (he.trans (at_resolve hO hT))
      (nodup_of_distinct_values hO hd)
    have := List.sizeOf_lt_of_mem hx
    simp only [Value.SetV.sizeOf_spec] at hk
    omega
  | map hK hT _ _ =>
    intro v vars hk h
    obtain ⟨kt, vt, xs, d, rfl, hek, hev, hd, hxs, fuel, hn⟩ := (has_type_map hO hTW).mp h
    simp only [Value.MapV.sizeOf_spec] at hk
    have hs : ∀ a b, MapEntry.MapEntry a b ∈ xs → sizeOf a < k ∧ sizeOf b < k := by
      intro a b hm
      have := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      omega
    exact .map (fun a b hm => ih a _ _ _ vars (hs a b hm).1 hK (hxs a b hm).1)
      (fun a b hm => ih b _ _ _ vars (hs a b hm).2 hT (hxs a b hm).2)
      (ih d _ _ _ vars (by omega) hT hd) (hek.trans (at_resolve hO hK))
      (hev.trans (at_resolve hO hT)) (nodup_of_distinct_values hO hn)
  | tupleNil =>
    intro v vars _ h
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp h
    cases hvs
    exact .tuple .nil
  | tupleCons hT hr _ ihr =>
    intro v vars hk h
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp h
    cases hvs with
    | cons h1 h2 =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hk
    have h2 := ihr (.TupleV _) vars (by simp only [Value.TupleV.sizeOf_spec]; omega)
      ((has_type_tuple hO hTW).mpr ⟨_, rfl, h2⟩)
    cases h2 with
    | tuple h2 => exact .tuple (.cons (ih _ _ _ _ vars (by omega) hT h1) h2)
  | fn _ _ _ _ =>
    intro v vars _ h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV => exact .fn
    | _ => simp at h
  | pi _ _ =>
    intro v vars _ h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV => exact .pi
    | _ => simp at h
  | sigmaNil hU _ =>
    intro v vars hk h
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp h
    match vs, hvs with
    | [u], hu =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hk
      exact .sigma (.cons (ih u _ _ _ vars (by omega) hU (by simpa only [SigmaTyped] using hu)) .nil)
  | @sigmaCons tenv x T T' U G ps qs hT hr _ ihr =>
    intro v vars hk h
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp h
    match vs, hvs with
    | u :: vs, hu =>
      simp only [SigmaTyped] at hu
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hk
      have h2 := ihr (.TupleV vs) (.Binding x u :: vars) (by simp only [Value.TupleV.sizeOf_spec]; omega)
        ((has_type_sigma hO hTW).mpr ⟨_, rfl, hu.2⟩)
      cases h2 with
      | sigma h2 => exact .sigma (.cons (ih u _ _ _ vars (by omega) hT hu.1) h2)
  | @adt tenv s args Gs hs hg _ =>
    intro v vars hk h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ADTV c tps vs =>
      simp only at h
      split at h
      · next c' s2 fs hc =>
        split at h
        · next s' tparams inv eq hsort =>
          simp only [sortOf, hsort] at hs
          have hl' : tparams.length = args.length := by simpa using hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
          obtain ⟨⟨rfl, htps⟩, hp, -⟩ := h
          have htps' : tps = erase_all Gs := by
            have h1 := @of_decide_eq_true _
              (@instDecidableEqList _ (fun a b => Classical.propDecidable (a = b)) _ _) htps
            have h2 := at_resolve hO hg
            rw [hO.resolve] at h2
            simp only [erase, Ty.TupleType.injEq] at h2
            exact h1.trans h2
          subst htps'
          obtain ⟨_, _, _, hk'⟩ := lookup_ctor_mem hc
          cases hk'
          obtain rfl := lookup_sort_name hsort
          have hfs : ∀ f T, Param.Param f T ∈ fs → fieldTyOk ss tparams T = true := by
            have hm := (lookup_ctor_mem hc).1
            have := List.all_eq_true.mp hC _ hm
            simp only [hsort, List.all_eq_true] at this
            intro f T hp
            exact this _ hp
          refine OfTy.adt hc hsort (by rw [hl', at_length hg]) ?_
          refine ofTys_of_params hO hTW hg hl'
            (fun w U G e hw hU hwt => ih w U G _ e ?_ hU hwt) fs _ hfs hp
          have := List.sizeOf_lt_of_mem hw
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        · simp at h
      · simp at h
    | _ => simp at h

theorem ofTy_at_all (hO : O.Sound) (hTW : O.Answered)
    (hC : ctorsTyOk cs ss = true) : ∀ (k : Nat) (v : Value) (T G : Ty)
      (tenv : List TypeBinding) (vars : List Binding), sizeOf v < k → At ss tenv T G →
      O.has_type (.Program fns cs ss is eqs ft) (.Env tenv vars) v T = true → OfTy cs ss G v
  | 0, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, _, _, _, vars, hk, h, hv =>
    ofTy_at hO hTW hC k (ofTy_at_all hO hTW hC k) h v vars hk hv

/-- Inox types the values of a type of `closedOk` as `OfTy` does, where the fields of the
constructors are of `fieldTyOk`. -/
theorem ofTy_of_typed (hO : O.Sound) (hTW : O.Answered)
    (hC : ctorsTyOk cs ss = true) {T : Ty} (hT : closedOk ss true T = true) {v : Value}
    {vars : List Binding}
    (h : O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T = true) : OfTy cs ss T v :=
  ofTy_at_all hO hTW hC _ v T T [] vars (Nat.lt_succ_self _) (at_closed (fun _ => rfl) T hT) h

/-- The same for a type of `fnClosedOk`. -/
theorem ofTy_of_fnClosed (hO : O.Sound) (hTW : O.Answered)
    (hC : ctorsTyOk cs ss = true) {T : Ty} (hT : fnClosedOk ss T = true) {v : Value}
    {vars : List Binding}
    (h : O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) v T = true) : OfTy cs ss T v :=
  ofTy_at_all hO hTW hC _ v T T [] vars (Nat.lt_succ_self _) (at_fnClosed T hT) h

end

end Inox.BagInput
