/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.KindLike
public import Inox.Lowered.TypingClauses
public import Inox.Bridge.Translation
public import Inox.Joined.Retype
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Typing symbols as functions of the SMT values

The intended model gives each function of the query without a definition a graph that answers
the same for arguments with the same SMT values (`GraphTy`). The typing of the lowered values
(`typingG`) doesn't, where two lowered values are the same SMT value, such as two lists of the
same elements in another order that are the same set. `typingGS` is its closure under the SMT
values: the typing symbol of `T` holds of a value where some value of the same SMT value is the
lowering of a value of `T`.

A kind of function values names the graph that applies them, which is of a variable and not of its
type, so the values of a type are those of all the kinds that are the same up to these graphs
(`LK.like`, `TypingAt`).

- `graphTy_typingGS`: a graph that answers a typing symbol, a function of one parameter to the
  Booleans, by `typingGS` answers it as `GraphTy` asks, for every type.
- `typingGB`: the same with a choice of the meaning (`Mng`): at types of function values, which guards
  of arguments need to be the strict one (below), and of the type of the value that it finds
  (`typingGB_typed`).
- `typingGS_true`: where the call is `true`, a value of the same SMT value is the lowering of a
  value of the type of the input, which a quantifier guarded by the typing symbol needs.
- `typingGS_of`: the call is `true` at the lowering of a value of the type, which the typings of
  the variables of the query need.

The typing of a function value may be undetermined: whether it is of a type of refined parameters
or results may depend on evaluations that have no value. A quantifier over the function values of a
type holds of the ones whose typing isn't determined to fail, so the typing symbol of a type of
function values holds of these too, where they are of its erasure (`OpenAt`): otherwise a function
value of which it doesn't hold might have no arguments where its typing fails
(`Inox.Joined.fun_type_witness`), which the solver names.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

/-- A type of function values, possibly refined. -/
def isFnTy : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ T _ => isFnTy T
  | _ => false

/-- The erasure of a type of function values is one. -/
theorem isFnTy_erase : ∀ {T : Ty}, isFnTy T = true → isFnTy (erase T) = true
  | .FunctionType _ _, _ | .PiType _ _, _ => rfl
  | .RefinementType _ B _, h => by
    rw [erase_refinement]; exact isFnTy_erase (T := B) h

/-- A type is one of function values where its erasure is. -/
theorem isFnTy_erase_eq : ∀ T : Ty, isFnTy (erase T) = isFnTy T
  | .RefinementType _ B _ => by
    simp only [erase_refinement, isFnTy]; exact isFnTy_erase_eq B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [erase, isFnTy]

/-- A function value `v` of the erasure of the type `T` of function values whose typing at `T` isn't
determined to fail. -/
def OpenFn (O : Oracle) (Ps : Program) (env : Env) (T : Ty) (v : Value) : Prop :=
  isFnTy T = true ∧ O.has_type Ps env v (erase T) = true ∧
    ¬O.DetC QEquiv.SQ (.has_type Ps env v T) false

/-- The value `v'` of the lowered program is the lowering of a function value of `OpenFn` of the
type `T`, at the kind `k` or one like it. -/
def OpenAt (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (env : Env) (k : LK)
    (T : Ty) (v' : Value) : Prop :=
  ∃ k', k.like k' = true ∧ ∃ v, OpenFn O Ps env T v ∧ VK K C k' v v'

open Classical in
/-- The interpretation of the typing symbol of the type `T` at the kind `k` in `env` in the
intended model, as a function of the SMT values: `true` at the values of the same SMT value as
the lowering of a value of `T`, or of a function value whose typing at `T` isn't determined to
fail. -/
noncomputable def typingGS (D : List Data) (O : Oracle) (Ps : Program) (K : CMap)
    (C : Codes) (env : Env) (k : LK) (T : Ty) : List Value → Result Value
  | [w] => .Ok (.BoolV (decide (∃ v', trV D v' = trV D w ∧
      (TypingAt O Ps K C env k T v' ∨ OpenAt O Ps K C env k T v'))))
  | _ => .Stuck

theorem OpenAt.isFn {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {env : Env} {k : LK} {T : Ty}
    {v' : Value} (h : OpenAt O Ps K C env k T v') : isFnTy T = true :=
  let ⟨_, _, _, hv, _⟩ := h
  hv.1

/-- What the call of a typing symbol means. With `opn`, it is `true` also of the function values whose
typing isn't determined to fail. Without it, it is the strict meaning, which the guards of the
arguments of a function need: the input says that a contract of its result holds only of arguments
that are of the types of the parameters. With a type `ty`, that of the parameter of the symbol, it
also says that the argument with the stored types of `ty` (`retype`) has the SMT value of the
lowering of one of the type, which is of `ty` where the argument is: a lowering (`VK`) says nothing of
the types that sets and maps store, which their SMT values have. The codes of the function values
inside this lowering are of those that `ct` accepts, which says which function value a code stands
for where a dispatcher applies it. -/
structure Mng where
  opn : Bool
  ty : Option Ty := none
  ct : DCodes := .all

/-- The value `v'` of the lowered program is what the symbol with the meaning `m` holds of: the
lowering of a value of the type `T`, or, with `opn`, of a function value of `OpenFn`. -/
@[reducible] def Mng.Holds (m : Mng) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (env : Env)
    (k : LK) (T : Ty) (v' : Value) : Prop :=
  TypingAt O Ps K C env k T v' ∨ m.opn = true ∧ OpenAt O Ps K C env k T v'

/-- `Mng.Holds`, with the lowering of a value of a type `T` of values other than function values at the
codes of `m.ct`. -/
@[reducible] def Mng.HoldsC (m : Mng) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (env : Env)
    (k : LK) (T : Ty) (v' : Value) : Prop :=
  m.Holds O Ps K C env k T v' ∧ (isFnTy T = false → TypingAtC O Ps K C m.ct env k T v')

theorem holdsC_of {m : Mng} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {env : Env}
    {k : LK} {T : Ty} {v' : Value} (h : TypingAtC O Ps K C m.ct env k T v') :
    m.HoldsC O Ps K C env k T v' := ⟨.inl h.at, fun _ => h⟩

theorem holdsC_fn {m : Mng} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {env : Env} {k : LK}
    {T : Ty} {v' : Value} (hT : isFnTy T = true) (h : m.Holds O Ps K C env k T v') :
    m.HoldsC O Ps K C env k T v' := ⟨h, fun hF => by rw [hT] at hF; cases hF⟩

/-- `w` with the stored types of `ty` has the SMT value of one of `H`, which is of the type `ty` if
this value is. -/
def TyKept (D : List Data) (ty : Option Ty) (H : Value → Prop) (w : Value) : Prop :=
  ∀ A, ty = some A → ∃ v, trV D v = trV D (retype D A w) ∧ H v ∧
    (HasV D (retype D A w) A → HasV D v A)

theorem holdsC_retype {D : List Data} {m : Mng} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes}
    {env : Env} {k : LK} {T : Ty} {w : Value} (A : Ty) (h : m.HoldsC O Ps K C env k T w) :
    m.HoldsC O Ps K C env k T (retype D A w) := by
  refine ⟨?_, fun hT => let ⟨k', hk, v, ht, hv⟩ := h.2 hT; ⟨k', hk, v, ht, vk_retype A hv⟩⟩
  replace h := h.1
  rcases h with ⟨k', hk, v, ht, hv⟩ | ⟨ho, k', hk, v, ht, hv⟩
  · exact .inl ⟨k', hk, v, ht, vk_retype A hv⟩
  · exact .inr ⟨ho, k', hk, v, ht, vk_retype A hv⟩

theorem TyKept.of {D : List Data} {ty : Option Ty} {m : Mng} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value} (h : m.HoldsC O Ps K C env k T w) :
    TyKept D ty (m.HoldsC O Ps K C env k T) w :=
  fun A _ => ⟨_, rfl, holdsC_retype A h, id⟩

/-- What the symbol with the meaning `m` says of a value that it holds of. -/
theorem holds_self {D : List Data} {ty : Option Ty} {m : Mng} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value} (h : m.HoldsC O Ps K C env k T w) :
    ∃ v', trV D v' = trV D w ∧ m.Holds O Ps K C env k T v' ∧ TyKept D ty (m.HoldsC O Ps K C env k T) w :=
  ⟨w, rfl, h.1, .of h⟩

/-- `TyKept` at values with one SMT value. -/
theorem TyKept.congr {D : List Data} {ty : Option Ty} {H : Value → Prop} {v w : Value}
    (e : trV D v = trV D w) (hv : ∀ A, ty = some A → HasV D v A) (hw : ∀ A, ty = some A → HasV D w A)
    (h : TyKept D ty H v) : TyKept D ty H w := fun A hA => by
  obtain ⟨u, h1, h2, h3⟩ := h A hA
  refine ⟨u, ?_, h2, fun _ => h3 (hasV_retype_self (hv A hA))⟩
  rw [h1, trV_retype (hv A hA), trV_retype (hw A hA), e]

theorem TyKept.none {D : List Data} {H : Value → Prop} {w : Value} : TyKept D Option.none H w :=
  fun _ h => by cases h

open Classical in
/-- `typingGS` with a choice of its meaning (`Mng`). -/
noncomputable def typingGB (opn : Mng) (D : List Data) (O : Oracle) (Ps : Program) (K : CMap)
    (C : Codes) (env : Env) (k : LK) (T : Ty) : List Value → Result Value
  | [w] => .Ok (.BoolV (decide (∃ v', trV D v' = trV D w ∧
      opn.Holds O Ps K C env k T v' ∧ TyKept D opn.ty (opn.HoldsC O Ps K C env k T) w)))
  | _ => .Stuck

theorem typingGB_open {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {env : Env}
    {k : LK} {T : Ty} : typingGB ⟨true, none, .all⟩ D O Ps K C env k T = typingGS D O Ps K C env k T := by
  funext vs
  match vs with
  | [_] =>
    unfold typingGB typingGS
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_decide.mpr (by
      simp only [Mng.Holds, true_and, TyKept, reduceCtorEq, false_implies, implies_true, and_true]))
  | [] | _ :: _ :: _ => rfl

/-- A graph that answers a typing symbol by `typingGB` answers it as `GraphTy` asks. -/
theorem graphTy_typingGB {opn : Mng} {G : Graph} {D : List Data} {O : Oracle} {Ps : Program}
    {K : CMap} {C : Codes} {env : Env} {k : LK} {T : Ty} {s : Sig} {A : Ty}
    (hG : G s.name = some (typingGB opn D O Ps K C env k T)) (hp : s.params.map Prod.snd = [A])
    (hr : s.ret = .BooleanType) (hA : ∀ A', opn.ty = some A' → A' = A) : GraphTy G D s := by
  refine ⟨_, hG, fun vs v hvs hv => ?_⟩
  rw [hp] at hvs
  obtain ⟨w, rfl⟩ : ∃ w, vs = [w] := by
    cases hvs with
    | cons _ h => cases h; exact ⟨_, rfl⟩
  simp only [typingGB, Result.Ok.injEq] at hv
  subst hv
  refine ⟨by rw [hr]; exact trivial, fun vs' v' hvs' heq hv' => ?_⟩
  rw [hp] at hvs'
  obtain ⟨w', rfl⟩ : ∃ w', vs' = [w'] := by
    cases hvs' with
    | cons _ h => cases h; exact ⟨_, rfl⟩
  have e : trV D w = trV D w' := by simpa using heq
  simp only [typingGB, Result.Ok.injEq] at hv'
  subst hv'
  have h1 : HasV D w A := by cases hvs with | cons h _ => exact h
  have h2 : HasV D w' A := by cases hvs' with | cons h _ => exact h
  refine congrArg (fun b => trV D (Value.BoolV b)) (decide_eq_decide.mpr (exists_congr fun v' => ?_))
  rw [e]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨.congr e ?_ ?_, .congr e.symm ?_ ?_⟩ <;>
    intro B hB <;> cases hA B hB <;> assumption

open Classical in
/-- Where the call of a typing symbol with either meaning is `true`, a value of the same SMT value is
the lowering of a value of the type, or, with `opn`, of a function value whose typing isn't
determined to fail. -/
theorem typingGB_true {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧
      opn.Holds O Ps K C env k T v' ∧ TyKept D opn.ty (opn.HoldsC O Ps K C env k T) w := by
  unfold typingGB at h
  simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
  exact of_decide_eq_true h

open Classical in
/-- The call of a typing symbol with either meaning is `true` at the lowering of a value of the
type. -/
theorem typingGB_of {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v' : Value}
    (h : TypingAtC O Ps K C opn.ct env k T v') :
    typingGB opn D O Ps K C env k T [v'] = .Ok (.BoolV true) := by
  unfold typingGB
  exact congrArg (fun b => Result.Ok (Value.BoolV b))
    (decide_eq_true (show ∃ u', trV D u' = trV D v' ∧
      opn.Holds O Ps K C env k T u' ∧ TyKept D opn.ty (opn.HoldsC O Ps K C env k T) v'
        from ⟨v', rfl, .inl h.at, .of (holdsC_of h)⟩))

open Classical in
/-- Where the call of a typing symbol is `true`, a value of the same SMT value is the lowering of
a value of the type, or of a function value whose typing isn't determined to fail, at a kind like
that of the symbol. -/
theorem typingGS_true_or {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGS D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v,
      (O.has_type Ps env v T = true ∨ OpenFn O Ps env T v) ∧ VK K C k' v v' := by
  unfold typingGS at h
  simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
  obtain ⟨v', he, ⟨k', hk, v, ht, hv⟩ | ⟨k', hk, v, ht, hv⟩⟩ := of_decide_eq_true h
  · exact ⟨v', he, k', hk, v, .inl ht, hv⟩
  · exact ⟨v', he, k', hk, v, .inr ht, hv⟩

/-- Where the call of a typing symbol of a type of values other than function values is `true`, a
value of the same SMT value is the lowering of a value of the type, at a kind like that of the
symbol. -/
theorem typingGS_true {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value} (hT : isFnTy T = false)
    (h : typingGS D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v, LTyped O Ps K C env k' T v v' := by
  obtain ⟨v', he, k', hk, v, ht | ht, hv⟩ := typingGS_true_or h
  · exact ⟨v', he, k', hk, v, ht, hv⟩
  · rw [ht.1] at hT; cases hT

open Classical in
/-- With `opn`, the call of a typing symbol is `true` at the lowering of a function value whose typing
isn't determined to fail. -/
theorem typingGB_of_open {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v' : Value} (ho : opn.opn = true)
    (h : OpenAt O Ps K C env k T v') :
    typingGB opn D O Ps K C env k T [v'] = .Ok (.BoolV true) := by
  unfold typingGB
  exact congrArg (fun b => Result.Ok (Value.BoolV b))
    (decide_eq_true (show ∃ u', trV D u' = trV D v' ∧
      opn.Holds O Ps K C env k T u' ∧ TyKept D opn.ty (opn.HoldsC O Ps K C env k T) v'
        from ⟨v', rfl, .inr ⟨ho, h⟩, .of (holdsC_fn h.isFn (.inr ⟨ho, h⟩))⟩))

open Classical in
/-- Where the call of a typing symbol is `true` with one of its meanings, it is with that of
`typingGS`. -/
theorem typingGS_of_typingGB {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    typingGS D O Ps K C env k T [w] = .Ok (.BoolV true) := by
  obtain ⟨v', he, ht, -⟩ := typingGB_true h
  unfold typingGS
  exact congrArg (fun b => Result.Ok (Value.BoolV b))
    (decide_eq_true (show ∃ u', trV D u' = trV D w ∧
      (TypingAt O Ps K C env k T u' ∨ OpenAt O Ps K C env k T u')
        from ⟨v', he, ht.imp_right And.right⟩))

open Classical in
/-- `typingGS_true_or` with either meaning of the typing symbol. -/
theorem typingGB_true_or {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v,
      (O.has_type Ps env v T = true ∨ OpenFn O Ps env T v) ∧ VK K C k' v v' := by
  obtain ⟨v', he, ⟨k', hk, v, ht, hv⟩ | ⟨-, k', hk, v, ht, hv⟩, -⟩ := typingGB_true h
  · exact ⟨v', he, k', hk, v, .inl ht, hv⟩
  · exact ⟨v', he, k', hk, v, .inr ht, hv⟩

/-- `typingGS_true` with either meaning of the typing symbol. -/
theorem typingGB_noFn {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value} (hT : isFnTy T = false)
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v, LTyped O Ps K C env k' T v v' := by
  obtain ⟨v', he, k', hk, v, ht | ht, hv⟩ := typingGB_true_or h
  · exact ⟨v', he, k', hk, v, ht, hv⟩
  · rw [ht.1] at hT; cases hT

/-- `typingGB_noFn` for a symbol whose meaning names the type `A` of its parameter: an argument with
the stored types of `A` has the SMT value of the lowering of a value of the type, which is of `A`
where the argument is. -/
theorem typingGB_retype {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T A : Ty} {w : Value} (hT : isFnTy T = false)
    (hA : opn.ty = some A) (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D (retype D A w) ∧ (HasV D (retype D A w) A → HasV D v' A) ∧
      TypingAtC O Ps K C opn.ct env k T v' := by
  obtain ⟨-, -, -, hs⟩ := typingGB_true h
  obtain ⟨v', he, hv, hH⟩ := hs A hA
  exact ⟨v', he, hH, hv.2 hT⟩

/-- `typingGB_noFn` for a symbol whose meaning says that the value it finds is of the type `A` of its
parameter. -/
theorem typingGB_typed {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T A : Ty} {w : Value} (hT : isFnTy T = false)
    (hA : opn.ty = some A) (hw : HasV D w A)
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ HasV D v' A ∧
      TypingAtC O Ps K C opn.ct env k T v' := by
  obtain ⟨v', he, hv, ht⟩ := typingGB_retype hT hA h
  exact ⟨v', he.trans (trV_retype hw), hv (hasV_retype_self hw), ht⟩

end Inox.Joined
