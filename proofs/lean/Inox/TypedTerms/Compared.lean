/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ContainsFunction
public import Inox.Countless
public import Inox.TypeSubst
public import Inox.TypedTerms.PredData
public import Inox.TypedTerms.SetParts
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
# The types whose values without functions the semantics compares

The semantics types a set where its elements are distinct, but for those that contain functions
(`distinct_values`). Two values of one type without functions are compared by their normal forms
(`eqC2_typed`), whatever the type: of sets, maps, tuples, dependent or not, datatypes, refinements and
type parameters of others. Where `F` does not hold, `CmpT` leaves out the types that reach function
values too, so that every value of the type is first-order (`foV_typed`). The types that `CmpT` leaves out are those that reach a sort with an equality
of its own, propositions, and bags, whose normal form is not that of their equality.

`cmpTy` checks it of a type, for sorts that `cmpSorts` finds in the program; `cmpTy_ok` is what
`build` asks of it.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered Inox.Joined

/-- The types of the values that have no others in them. -/
def leafTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType => true
  | _ => false

/-- The type `T`, in the environment `tenv` of type parameters, is one that the program counts as
infinite (`countless`), whatever its sorts; type parameters that `tenv` doesn't bind count as such
types where `tp` holds. -/
inductive InfT (tp : Bool) : List TypeBinding → Ty → Prop where
  | int {tenv : List TypeBinding} : InfT tp tenv .IntegerType
  | real {tenv : List TypeBinding} : InfT tp tenv .RealType
  | str {tenv : List TypeBinding} : InfT tp tenv .StringType
  | bound {tenv uenv : List TypeBinding} {x y : Id} {U : Ty}
      (hl : lookup_type tenv x = some (.TypeBinding y U uenv)) (h : InfT tp uenv U) :
      InfT tp tenv (.TypeParameter x)
  | free {tenv : List TypeBinding} {x : Id} (ht : tp = true) (hl : lookup_type tenv x = none) :
      InfT tp tenv (.TypeParameter x)
  | tuple {tenv : List TypeBinding} {Ts : List Ty} {T : Ty} (hT : T ∈ Ts) (h : InfT tp tenv T) :
      InfT tp tenv (.TupleType Ts)
  | set {tenv : List TypeBinding} {U : Ty} (h : InfT tp tenv U) : InfT tp tenv (.SetType U)
  | mapK {tenv : List TypeBinding} {U W : Ty} (h : InfT tp tenv U) : InfT tp tenv (.MapType U W)
  | mapV {tenv : List TypeBinding} {U W : Ty} (h : InfT tp tenv W) : InfT tp tenv (.MapType U W)
  | ref {tenv : List TypeBinding} {x : Id} {U : Ty} {p : Expr} (h : InfT tp tenv U) :
      InfT tp tenv (.RefinementType x U p)

theorem resolve_mem {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} : ∀ {Ts : List Ty} {T : Ty},
    T ∈ Ts → O.resolve tenv T ∈ O.resolve_all tenv Ts
  | U :: Ts, T, h => by
    rw [hO.resolve_all]
    rcases List.mem_cons.mp h with rfl | h
    · exact .head _
    · exact .tail _ (resolve_mem hO h)

theorem countlessAny_mem : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → countless T = true → countlessAny Ts = true
  | U :: Ts, T, hT, h => by
    simp only [countlessAny, Bool.or_eq_true]
    rcases List.mem_cons.mp hT with rfl | hT
    · exact .inl h
    · exact .inr (countlessAny_mem hT h)

/-- The types of `InfT` are `countless` with the types that the environment gives their parameters. -/
theorem InfT.countless {O : Oracle} (hO : O.Sound) {tp : Bool} {tenv : List TypeBinding} {T : Ty}
    (h : InfT tp tenv T) : countless (O.resolve tenv T) = true := by
  induction h with
  | int | real | str => rw [hO.resolve]; rfl
  | bound hl _ ih => rw [hO.resolve]; simp only [hl]; exact ih
  | free _ hl => rw [hO.resolve]; simp only [hl]; rfl
  | tuple hT _ ih =>
    rw [hO.resolve]; simp only [Semantics.countless]
    exact countlessAny_mem (resolve_mem hO hT) ih
  | set _ ih | ref _ ih => rw [hO.resolve]; simpa only [Semantics.countless] using ih
  | mapK _ ih => rw [hO.resolve]; simp only [Semantics.countless, Bool.or_eq_true]; exact .inl ih
  | mapV _ ih => rw [hO.resolve]; simp only [Semantics.countless, Bool.or_eq_true]; exact .inr ih

/-- `InfT` of a type is that of its instances, at types that `InfT` holds of where `tp` holds. -/
theorem InfT.inst {tp : Bool} {tenv : List TypeBinding} {T : Ty} (h : InfT tp [] T)
    (hE : tp = true → ∀ x y U uenv, lookup_type tenv x = some (.TypeBinding y U uenv) → InfT true uenv U) :
    InfT true tenv T := by
  generalize he : ([] : List TypeBinding) = E at h
  induction h with
  | int => exact .int
  | real => exact .real
  | str => exact .str
  | bound hl => subst he; simp [lookup_type] at hl
  | @free _ x ht =>
    cases h : lookup_type tenv x with
    | none => exact .free rfl h
    | some b => obtain ⟨y, U, uenv⟩ := b; exact .bound h (hE ht _ _ _ _ h)
  | tuple hT _ ih => exact .tuple hT (ih he)
  | set _ ih => exact .set (ih he)
  | mapK _ ih => exact .mapK (ih he)
  | mapV _ ih => exact .mapV (ih he)
  | ref _ ih => exact .ref (ih he)

/-- The values without functions of the type `T`, in the environment `tenv` of type parameters, are
compared by their normal forms, where so are those of the sorts `S`: `S s false` at all type arguments,
and `S s true` where these are of `InfT`. The keys of maps are of `InfT` (`tp`), as the semantics doesn't
compare the defaults of maps whose keys cover their type. It reaches types of functions only where `F` holds. -/
inductive CmpT (F : Prop) (S : Id → Bool → Prop) (tp : Bool) : List TypeBinding → Ty → Prop where
  | prim {tenv : List TypeBinding} {T : Ty} (h : leafTy T = true) : CmpT F S tp tenv T
  | bound {tenv uenv : List TypeBinding} {x y : Id} {U : Ty}
      (hl : lookup_type tenv x = some (.TypeBinding y U uenv)) (h : CmpT F S tp uenv U) :
      CmpT F S tp tenv (.TypeParameter x)
  | free {tenv : List TypeBinding} {x : Id} (hl : lookup_type tenv x = none) :
      CmpT F S tp tenv (.TypeParameter x)
  | tuple {tenv : List TypeBinding} {Ts : List Ty} (h : ∀ T ∈ Ts, CmpT F S tp tenv T) :
      CmpT F S tp tenv (.TupleType Ts)
  | sigma {tenv : List TypeBinding} {ps : List Param} {U : Ty}
      (h : ∀ T ∈ param_types ps ++ [U], CmpT F S tp tenv T) : CmpT F S tp tenv (.SigmaType ps U)
  | set {tenv : List TypeBinding} {U : Ty} (h : CmpT F S tp tenv U) : CmpT F S tp tenv (.SetType U)
  | map {tenv : List TypeBinding} {U W : Ty} (hi : InfT tp tenv U) (hk : CmpT F S tp tenv U) (hv : CmpT F S tp tenv W) :
      CmpT F S tp tenv (.MapType U W)
  | func {tenv : List TypeBinding} {Ts : List Ty} {U : Ty} (hf : F) : CmpT F S tp tenv (.FunctionType Ts U)
  | pi {tenv : List TypeBinding} {ps : List Param} {U : Ty} (hf : F) : CmpT F S tp tenv (.PiType ps U)
  | adt {tenv : List TypeBinding} {s : Id} {args : List Ty} {b : Bool} (hs : S s b)
      (h : ∀ T ∈ args, CmpT F S tp tenv T) (hb : b = true → ∀ T ∈ args, InfT tp tenv T) : CmpT F S tp tenv (.ADTType s args)
  | ref {tenv : List TypeBinding} {x : Id} {U : Ty} {p : Expr} (h : CmpT F S tp tenv U) :
      CmpT F S tp tenv (.RefinementType x U p)

/-- The sorts `S` have no equality of their own, and the fields of their constructors are of types that
`CmpT` holds of, where the type parameters count as infinite only for `S s true`. -/
def CmpSorts (F : Prop) (S : Id → Bool → Prop) (cs : List Constructor) (ss : List ADTSort) : Prop :=
  ∀ c s b fs, Constructor.Constructor c s fs ∈ cs → S s b →
    (∀ s0 tps inv eq, lookup_sort ss s = .Ok (.Sort s0 tps inv eq) → eq = none) ∧
      ∀ T ∈ param_types fs, CmpT F S b [] T

/-- `CmpT` of a type is that of its instances at types that it holds of, and `InfT` where `tp` holds. -/
theorem CmpT.inst {F : Prop} {S : Id → Bool → Prop} {tp : Bool} {tenv : List TypeBinding} {T : Ty}
    (h : CmpT F S tp [] T)
    (hE : ∀ x y U uenv, lookup_type tenv x = some (.TypeBinding y U uenv) → CmpT F S true uenv U)
    (hI : tp = true → ∀ x y U uenv, lookup_type tenv x = some (.TypeBinding y U uenv) → InfT true uenv U) :
    CmpT F S true tenv T := by
  generalize he : ([] : List TypeBinding) = E at h
  induction h with
  | prim h => exact .prim h
  | bound hl => subst he; simp [lookup_type] at hl
  | @free _ x hl =>
    cases h : lookup_type tenv x with
    | none => exact .free h
    | some b => obtain ⟨y, U, uenv⟩ := b; exact .bound h (hE _ _ _ _ h)
  | tuple _ ih => exact .tuple fun T hT => ih T hT he
  | sigma _ ih => exact .sigma fun T hT => ih T hT he
  | set _ ih => exact .set (ih he)
  | map hi _ _ ih1 ih2 => subst he; exact .map (hi.inst hI) (ih1 rfl) (ih2 rfl)
  | func hf => exact .func hf
  | pi hf => exact .pi hf
  | adt hs _ hb ih => subst he; exact .adt hs (fun T hT => ih T hT rfl) fun h T hT => (hb h T hT).inst hI
  | ref _ ih => exact .ref (ih he)

section Sound
variable {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
  (hTW : O.TypingWF (.Program fns cs ss is fe ft))

include hO in
/-- Tuples of components that the semantics compares. -/
theorem eqC2_tuple_of {P : Program} {Q : Value → Ty → Prop} : ∀ {vs ws : List Value} {Ts : List Ty},
    List.Forall₂ Q vs Ts → List.Forall₂ Q ws Ts →
      (∀ v ∈ vs, ∀ w ∈ ws, ∀ T ∈ Ts, Q v T → Q w T → EqC2 O P v w) →
        EqC2 O P (.TupleV vs) (.TupleV ws)
  | _, _, _, .nil, .nil, _ => eqC2_tuple_nil hO
  | _, _, _, .cons h1 r1, .cons h2 r2, h =>
    eqC2_tuple_cons hO (h _ (.head _) _ (.head _) _ (.head _) h1 h2)
      (eqC2_tuple_of r1 r2 fun v hv w hw T hT => h v (.tail _ hv) w (.tail _ hw) T (.tail _ hT))

include hO hTW in
/-- The semantics compares two values without functions of one type by their normal forms. -/
theorem eqC2_typed {F : Prop} {S : Id → Bool → Prop} (hS : CmpSorts F S cs ss) : ∀ (m : Nat)
    {tenv : List TypeBinding} {T : Ty}, CmpT F S true tenv T → ∀ {bs bs' : List Binding} {a b : Value},
      sizeOf a < m → sizeOf b < m →
        O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) a T = true →
          O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs') b T = true →
            contains_function a = false → contains_function b = false →
              EqC2 O (.Program fns cs ss is fe ft) a b
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, tenv, T, hT, bs, bs', a, b, na, nb, ha, hb, fa, fb => by
    have ih := fun {tenv : List TypeBinding} {T : Ty} (h : CmpT F S true tenv T) {bs bs' : List Binding}
      {a b : Value} => eqC2_typed hS m h (bs := bs) (bs' := bs') (a := a) (b := b)
    have ihs : ∀ {tenv : List TypeBinding} {Ts : List Ty}, (∀ T ∈ Ts, CmpT F S true tenv T) →
        ∀ {vs ws : List Value}, sizeOf vs ≤ m → sizeOf ws ≤ m →
          List.Forall₂ (fun v T => ∃ bs,
            O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true) vs Ts →
          List.Forall₂ (fun v T => ∃ bs,
            O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true) ws Ts →
          any_contains_function vs = false → any_contains_function ws = false →
            EqC2 O (.Program fns cs ss is fe ft) (.TupleV vs) (.TupleV ws) := by
      intro tenv Ts h vs ws nv nw hv hw fv fw
      refine eqC2_tuple_of hO hv hw fun v h1 w h2 T hT ⟨_, hv⟩ ⟨_, hw⟩ => ?_
      have := List.sizeOf_lt_of_mem h1
      have := List.sizeOf_lt_of_mem h2
      exact ih (h T hT) (by omega) (by omega) hv hw (any_no_closure_iff.mp fv v h1)
        (any_no_closure_iff.mp fw w h2)
    induction hT generalizing bs bs' with
    | @prim tenv T h =>
      cases T <;> simp only [leafTy, Bool.false_eq_true] at h
      all_goals
        have ha := (has_type_prim hO hTW (by simp)).mp ha
        have hb := (has_type_prim hO hTW (by simp)).mp hb
        cases a <;> simp only [prim_has_type, Bool.false_eq_true] at ha
        cases b <;> simp only [prim_has_type, Bool.false_eq_true] at hb
        constructor <;> intro n <;> rw [hO.value_eq] <;> simp only [canonD] <;> congr
    | bound hl _ ih =>
      exact ih _ _ ((has_type_tparam_bound hO hTW (env := .Env _ _) hl).mp ha)
        ((has_type_tparam_bound hO hTW (env := .Env _ _) hl).mp hb)
    | free hl =>
      obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW (env := .Env _ _) hl).mp ha
      obtain ⟨j, rfl⟩ := (has_type_tparam_free hO hTW (env := .Env _ _) hl).mp hb
      constructor <;> intro n <;> rw [hO.value_eq] <;> simp only [canonD] <;> congr
    | ref _ ih => exact ih _ _ ((has_type_ref hO hTW).mp ha).1 ((has_type_ref hO hTW).mp hb).1
    | tuple h =>
      obtain ⟨vs, rfl, hv⟩ := (has_type_tuple hO hTW).mp ha
      obtain ⟨ws, rfl, hw⟩ := (has_type_tuple hO hTW).mp hb
      simp only [Value.TupleV.sizeOf_spec] at na nb
      exact ihs h (by omega) (by omega) (hv.imp fun _ _ h => ⟨_, h⟩) (hw.imp fun _ _ h => ⟨_, h⟩)
        (by simpa only [contains_function] using fa) (by simpa only [contains_function] using fb)
    | sigma h =>
      obtain ⟨vs, rfl, hv⟩ := (has_type_sigma hO hTW).mp ha
      obtain ⟨ws, rfl, hw⟩ := (has_type_sigma hO hTW).mp hb
      simp only [Value.TupleV.sizeOf_spec] at na nb
      exact ihs h (by omega) (by omega) (sigmaTyped_forall hv) (sigmaTyped_forall hw)
        (by simpa only [contains_function] using fa) (by simpa only [contains_function] using fb)
    | set h =>
      obtain ⟨_, xs, rfl, -, hx, -⟩ := (has_type_set hO hTW).mp ha
      obtain ⟨_, ys, rfl, -, hy, -⟩ := (has_type_set hO hTW).mp hb
      simp only [Value.SetV.sizeOf_spec] at na nb
      simp only [contains_function] at fa fb
      refine eqC2_set hO fun x h1 y h2 => ?_
      have := List.sizeOf_lt_of_mem h1
      have := List.sizeOf_lt_of_mem h2
      exact ih h (by omega) (by omega) (hx x h1) (hy y h2) (any_no_closure_iff.mp fa x h1)
        (any_no_closure_iff.mp fb y h2)
    | @map tenv U W hi hk hv =>
      obtain ⟨_, _, xs, d, rfl, eA, -, hd, hx, -⟩ := (has_type_map hO hTW).mp ha
      obtain ⟨_, _, ys, e, rfl, eB, -, he, hy, -⟩ := (has_type_map hO hTW).mp hb
      simp only [Value.MapV.sizeOf_spec] at na nb
      simp only [contains_function, Bool.or_eq_false_iff] at fa fb
      have key : ∀ {k}, k ∈ entryKeys xs ∨ k ∈ entryKeys ys → sizeOf k < m ∧
          (∃ bs, O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) k U = true) ∧
            contains_function k = false := by
        rintro k (h | h) <;> obtain ⟨w, h⟩ := entryKeys_mem h <;> have := entry_lt h
        · exact ⟨by omega, ⟨_, (hx _ _ h).1⟩, (any_no_closure_map_iff.mp fa.1 _ _ h).1⟩
        · exact ⟨by omega, ⟨_, (hy _ _ h).1⟩, (any_no_closure_map_iff.mp fb.1 _ _ h).1⟩
      refine eqC2_map hO (by rw [keysInf_erase eA]; exact keysInf_countless (hi.countless hO))
        (by rw [keysInf_erase eB]; exact keysInf_countless (hi.countless hO))
        (fun a b ha hb => ?_) fun a b ha hb => ?_
      · obtain ⟨n1, ⟨_, h1⟩, f1⟩ := key ha
        obtain ⟨n2, ⟨_, h2⟩, f2⟩ := key hb
        exact ih hk n1 n2 h1 h2 f1 f2
      · have va : sizeOf a < m ∧ O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) a W = true ∧
            contains_function a = false := by
          rcases ha with rfl | ⟨k, h⟩
          · exact ⟨by omega, hd, fa.2⟩
          · have := entry_lt h
            exact ⟨by omega, (hx _ _ h).2, (any_no_closure_map_iff.mp fa.1 _ _ h).2⟩
        have vb : sizeOf b < m ∧ O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs') b W = true ∧
            contains_function b = false := by
          rcases hb with rfl | ⟨k, h⟩
          · exact ⟨by omega, he, fb.2⟩
          · have := entry_lt h
            exact ⟨by omega, (hy _ _ h).2, (any_no_closure_map_iff.mp fb.1 _ _ h).2⟩
        exact ih hv va.1 vb.1 va.2.1 vb.2.1 va.2.2 vb.2.2
    | func | pi =>
      (rw [(hTW.so hO).has_type] at ha <;> try twf)
      cases a <;> simp only [Bool.false_eq_true] at ha
      cases fa
    | adt hs h hi =>
      obtain ⟨c, tps, vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hsr, -, hv, -⟩ :=
        (Lowered.has_type_adt hO hTW).mp ha
      obtain ⟨d, tps', ws, d0, fs', s0', tparams', inv', eq', rfl, hc', hsr', -, hw, -⟩ :=
        (Lowered.has_type_adt hO hTW).mp hb
      simp only [env_types] at hv hw
      obtain ⟨rfl, hcm⟩ := lookup_ctor_mem hc
      obtain ⟨rfl, hcm'⟩ := lookup_ctor_mem hc'
      have he := (hS _ _ _ _ hcm hs).1 _ _ _ _ hsr
      rw [hsr] at hsr'
      cases hsr'
      subst he
      simp only [Value.ADTV.sizeOf_spec] at na nb
      refine eqC2_adt hO (by simp only [sort_equality, hc, hsr]) (by simp only [sort_equality, hc', hsr])
        fun hcd => ?_
      subst hcd
      rw [hc] at hc'
      cases hc'
      refine ihs (fun T hT => ((hS _ _ _ _ hcm hs).2 T hT).inst (fun x y U uenv hl => ?_) fun hb' x y U uenv hl => ?_) (by omega)
        (by omega) (paramsTyped_forall hv) (paramsTyped_forall hw)
        (by simpa only [contains_function] using fa) (by simpa only [contains_function] using fb)
      · obtain ⟨rfl, hU⟩ := Inox.TypeSubst.lookup_bind_types _ _ hl
        exact h U hU
      · obtain ⟨rfl, hU⟩ := Inox.TypeSubst.lookup_bind_types _ _ hl
        exact hi hb' U hU

include hO hTW in
/-- The values of a type that reaches no function type are first-order. -/
theorem foV_typed {S : Id → Bool → Prop} (hS : CmpSorts False S cs ss) : ∀ (m : Nat)
    {tenv : List TypeBinding} {T : Ty}, CmpT False S true tenv T → ∀ {bs : List Binding} {a : Value},
      sizeOf a < m → O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) a T = true → FoV a
  | 0, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, tenv, T, hT, bs, a, na, ha => by
    have ihs : ∀ {tenv : List TypeBinding} {Ts : List Ty}, (∀ T ∈ Ts, CmpT False S true tenv T) →
        ∀ {vs : List Value}, sizeOf vs ≤ m →
          List.Forall₂ (fun v T => ∃ bs,
            O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true) vs Ts →
          ∀ v ∈ vs, FoV v := by
      intro tenv Ts h vs nv hv v hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      obtain ⟨hl, h2⟩ := List.forall₂_iff_get.mp hv
      obtain ⟨bs, h2⟩ := h2 i hi (hl ▸ hi)
      have := List.sizeOf_lt_of_mem hm
      exact foV_typed hS m (h _ (List.get_mem _ _)) (by omega) h2
    induction hT generalizing bs with
    | @prim tenv T h =>
      cases T <;> simp only [leafTy, Bool.false_eq_true] at h
      all_goals
        have ha := (has_type_prim hO hTW (by simp)).mp ha
        cases a <;> simp only [prim_has_type, Bool.false_eq_true] at ha
        exact .prim rfl
    | bound hl _ ih => exact ih _ ((has_type_tparam_bound hO hTW (env := .Env _ _) hl).mp ha)
    | free hl =>
      obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW (env := .Env _ _) hl).mp ha
      exact .prim rfl
    | ref _ ih => exact ih _ ((has_type_ref hO hTW).mp ha).1
    | tuple h =>
      obtain ⟨vs, rfl, hv⟩ := (has_type_tuple hO hTW).mp ha
      simp only [Value.TupleV.sizeOf_spec] at na
      exact .tuple (ihs h (by omega) (hv.imp fun _ _ h => ⟨_, h⟩))
    | sigma h =>
      obtain ⟨vs, rfl, hv⟩ := (has_type_sigma hO hTW).mp ha
      simp only [Value.TupleV.sizeOf_spec] at na
      exact .tuple (ihs h (by omega) (sigmaTyped_forall hv))
    | set h =>
      obtain ⟨_, xs, rfl, -, hx, -⟩ := (has_type_set hO hTW).mp ha
      simp only [Value.SetV.sizeOf_spec] at na
      exact .set fun x h1 => foV_typed hS m h (by have := List.sizeOf_lt_of_mem h1; omega) (hx x h1)
    | map _ hk hv =>
      obtain ⟨_, _, xs, d, rfl, -, -, hd, hx, -⟩ := (has_type_map hO hTW).mp ha
      simp only [Value.MapV.sizeOf_spec] at na
      exact .map (foV_typed hS m hv (by omega) hd)
        (fun a b h => foV_typed hS m hk (by have := entry_lt h; omega) (hx a b h).1)
        fun a b h => foV_typed hS m hv (by have := entry_lt h; omega) (hx a b h).2
    | func hf | pi hf => exact hf.elim
    | adt hs h hi =>
      obtain ⟨c, tps, vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hsr, -, hv, -⟩ :=
        (Lowered.has_type_adt hO hTW).mp ha
      simp only [env_types] at hv
      obtain ⟨rfl, hcm⟩ := lookup_ctor_mem hc
      simp only [Value.ADTV.sizeOf_spec] at na
      refine .adt (ihs (fun T hT => ((hS _ _ _ _ hcm hs).2 T hT).inst (fun x y U uenv hl => ?_) fun hb' x y U uenv hl => ?_) (by omega)
        (paramsTyped_forall hv))
      · obtain ⟨rfl, hU⟩ := Inox.TypeSubst.lookup_bind_types _ _ hl
        exact h U hU
      · obtain ⟨rfl, hU⟩ := Inox.TypeSubst.lookup_bind_types _ _ hl
        exact hi hb' U hU

end Sound

/-! ## The check -/

/-- Checks `InfT` of the type `T`. -/
def infTy (tp : Bool) : Nat → List TypeBinding → Ty → Bool
  | 0, _, _ => false
  | n + 1, tenv, T => match T with
    | .IntegerType | .RealType | .StringType => true
    | .TypeParameter x => match lookup_type tenv x with
      | some (.TypeBinding _ U uenv) => infTy tp n uenv U
      | none => tp
    | .TupleType Ts => Ts.any (infTy tp n tenv)
    | .SetType U | .RefinementType _ U _ => infTy tp n tenv U
    | .MapType U W => infTy tp n tenv U || infTy tp n tenv W
    | _ => false

theorem infTy_sound {tp : Bool} : ∀ {n : Nat} {tenv : List TypeBinding} {T : Ty},
    infTy tp n tenv T = true → InfT tp tenv T
  | n + 1, tenv, T, h => by
    unfold infTy at h
    split at h
    · exact .int
    · exact .real
    · exact .str
    · split at h
      · next hl => exact .bound hl (infTy_sound h)
      · next hl => exact .free h hl
    · obtain ⟨T, hT, h⟩ := List.any_eq_true.mp h
      exact .tuple hT (infTy_sound h)
    · exact .set (infTy_sound h)
    · exact .ref (infTy_sound h)
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact .mapK (infTy_sound h)
      · exact .mapV (infTy_sound h)
    · cases h

/-- Checks `CmpT` of the type `T`, for the sorts `S`, with types of functions where `F` says so. The type
parameters without a binding count as infinite types where `tp` holds. -/
def cmpTyAt (F : Bool) (S : List (Id × Bool)) (tp : Bool) : Nat → List TypeBinding → Ty → Bool
  | 0, _, _ => false
  | n + 1, tenv, T => leafTy T || match T with
    | .FunctionType _ _ | .PiType _ _ => F
    | .TypeParameter x => match lookup_type tenv x with
      | some (.TypeBinding _ U uenv) => cmpTyAt F S tp n uenv U
      | none => true
    | .TupleType Ts => Ts.all (cmpTyAt F S tp n tenv)
    | .SigmaType ps U => (param_types ps ++ [U]).all (cmpTyAt F S tp n tenv)
    | .SetType U | .RefinementType _ U _ => cmpTyAt F S tp n tenv U
    | .MapType U W => infTy tp n tenv U && cmpTyAt F S tp n tenv U && cmpTyAt F S tp n tenv W
    | .ADTType s args => args.all (cmpTyAt F S tp n tenv) &&
      (S.contains (s, false) || S.contains (s, true) && args.all (infTy tp n tenv))
    | _ => false

theorem cmpTyAt_sound {F : Bool} {S : List (Id × Bool)} {tp : Bool} : ∀ {n : Nat} {tenv : List TypeBinding} {T : Ty},
    cmpTyAt F S tp n tenv T = true → CmpT (F = true) (fun s b => S.contains (s, b) = true) tp tenv T
  | n + 1, tenv, T, h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .prim h
    split at h
    · exact .func h
    · exact .pi h
    · split at h
      · next hl => exact .bound hl (cmpTyAt_sound h)
      · next hl => exact .free hl
    · exact .tuple fun T hT => cmpTyAt_sound (List.all_eq_true.mp h T hT)
    · exact .sigma fun T hT => cmpTyAt_sound (List.all_eq_true.mp h T hT)
    · exact .set (cmpTyAt_sound h)
    · exact .ref (cmpTyAt_sound h)
    · simp only [Bool.and_eq_true] at h
      exact .map (infTy_sound h.1.1) (cmpTyAt_sound h.1.2) (cmpTyAt_sound h.2)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have ha := fun T hT => cmpTyAt_sound (List.all_eq_true.mp h.1 T hT)
      rcases h.2 with hs | ⟨hs, hi⟩
      · exact .adt hs ha fun hb => by cases hb
      · exact .adt hs ha fun _ T hT => infTy_sound (List.all_eq_true.mp hi T hT)
    · cases h

/-- Checks `CmpT` of the type `T` of values of the program, for the sorts `S`. -/
def cmpTy (F : Bool) (S : List (Id × Bool)) (n : Nat) (tenv : List TypeBinding) (T : Ty) : Bool :=
  cmpTyAt F S true n tenv T

/-- The depth of the types that the check reads. -/
def cmpDepth : Nat := 1000

/-- The constructor is not of the sort of `p`, or this sort has no equality of its own and its fields
are of types that `cmpTyAt` accepts, with the type parameters as `p` counts them. -/
def cmpCtor (F : Bool) (ss : List ADTSort) (S : List (Id × Bool)) (p : Id × Bool) : Constructor → Bool
  | .Constructor _ s fs => s != p.1 ||
    (match lookup_sort ss s with | .Ok (.Sort _ _ _ eq) => eq.isNone | _ => true) &&
      (param_types fs).all (cmpTyAt F S p.2 cmpDepth [])

/-- The sorts among `S` whose constructors `cmpCtor` accepts, after at most `n` removals. -/
def cmpSortsFrom (F : Bool) (cs : List Constructor) (ss : List ADTSort) :
    Nat → List (Id × Bool) → List (Id × Bool)
  | 0, S => if S.all fun p => cs.all (cmpCtor F ss S p) then S else []
  | n + 1, S =>
    if S.all fun p => cs.all (cmpCtor F ss S p) then S
    else cmpSortsFrom F cs ss n (S.filter fun p => cs.all (cmpCtor F ss S p))

/-- The sorts of a program whose values without functions the semantics compares, at all type arguments
(`(s, false)`) or at those that count as infinite (`(s, true)`), of those with functions only where `F`
says so. -/
def cmpSorts (F : Bool) (cs : List Constructor) (ss : List ADTSort) : List (Id × Bool) :=
  cmpSortsFrom F cs ss (2 * ss.length) (ss.flatMap fun | .Sort s _ _ _ => [(s, false), (s, true)])

theorem cmpSortsFrom_ok (F : Bool) (cs : List Constructor) (ss : List ADTSort) : ∀ (n : Nat) (S : List (Id × Bool)),
    ∀ p ∈ cmpSortsFrom F cs ss n S, cs.all (cmpCtor F ss (cmpSortsFrom F cs ss n S) p) = true
  | 0, S => by
    unfold cmpSortsFrom
    split
    · next h => exact List.all_eq_true.mp h
    · simp
  | n + 1, S => by
    unfold cmpSortsFrom
    split
    · next h => exact List.all_eq_true.mp h
    · exact cmpSortsFrom_ok F cs ss n _

theorem cmpSorts_ok (F : Bool) (cs : List Constructor) (ss : List ADTSort) :
    CmpSorts (F = true) (fun s b => (cmpSorts F cs ss).contains (s, b) = true) cs ss := by
  intro c s b fs hc hs
  unfold cmpSorts at hs ⊢
  have h := List.all_eq_true.mp (cmpSortsFrom_ok F cs ss _ _ (s, b) (List.contains_iff_mem.mp hs)) _ hc
  simp only [cmpCtor, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
  refine ⟨fun s0 tps inv eq he => ?_, fun T hT => cmpTyAt_sound (List.all_eq_true.mp h.2 T hT)⟩
  simpa only [he, Option.isNone_iff_eq_none] using h.1

/-- What `cmpTy` accepts for the sorts of the program is as `CmpOk` asks. -/
theorem cmpTy_ok {F : Bool} {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program fns cs ss is fe ft)) :
    CmpOk O (.Program fns cs ss is fe ft) (cmpTy F (cmpSorts F cs ss) cmpDepth) :=
  fun _ _ h _ a b ha hb fa fb =>
    (eqC2_typed hO hTW (cmpSorts_ok F cs ss) (max (sizeOf a) (sizeOf b) + 1) (cmpTyAt_sound h)
      (by omega) (by omega) ha hb fa fb).1

/-- The values of the types that `cmpTy` accepts without those of functions are first-order. -/
theorem foTy_ok {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program fns cs ss is fe ft)) {tenv : List TypeBinding} {U : Ty}
    (h : cmpTy false (cmpSorts false cs ss) cmpDepth tenv U = true) {bs : List Binding} {a : Value}
    (ha : O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) a U = true) : FoV a := by
  have hS := cmpSorts_ok false cs ss
  have hU := cmpTyAt_sound h
  simp only [Bool.false_eq_true] at hS hU
  exact foV_typed hO hTW hS (sizeOf a + 1) hU (by omega) ha

end Inox.TypedTerms
