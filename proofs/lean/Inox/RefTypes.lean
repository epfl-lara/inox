/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnEncDet
public import Inox.Tidy
public import Inox.Sums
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
# The encodings of the values of types with refinements that hold functions

A type may refine the results and the arguments of its functions, at any depth: `Int → {r : Int | 0 ≤ r}`,
or `{x : Int | 0 ≤ x} → {f : Bag Int → Int | f(∅) = 0}`. The values of such a type have encodings as those
of the type without its refinements do (`posTy_enc`), and the predicates hold of the encodings where they hold
of the values. A function whose parameters have refinements may have no value outside of these, so it isn't
always of the type without them. What its encoding takes of it is that the program admits it, that it is
congruent, and that its results are of their type, which hold there too (`FnEnc`).

The result of a dependent type of functions `(x₁ : T₁, …, xₙ : Tₙ) → U` may mention the parameters, so
that the predicates of `U` hold in environments that bind them: the types of `RefTy` are those of
the variables `Γ` in scope, whose values relate, up to equivalence in the encoding (`VarsRel`).

`refTy_enc` (`Inox/RefColl.lean`) gives, for the types of `RefTy`, that what relates to a value of the type and type
checks is of the encoded type (`RefEnc.pair`), and that each value of the type relates to such a value (`RefEnc.fwd`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

/-- The elements of a tree make its keys. -/
theorem _root_.Inox.Bags.Tree.shape {N : Names} {K : Value → Prop} {t : Value} (h : Tree N K t) : ∃ d ks, Shape N K t d ks := by
  induction h with
  | leaf tps => exact ⟨_, _, .leaf tps⟩
  | elem tps v n hv _ => exact ⟨_, _, .elem tps v n hv⟩
  | node tps op a b _ _ ha hb =>
    obtain ⟨_, _, ha⟩ := ha
    obtain ⟨_, _, hb⟩ := hb
    exact ⟨_, _, .node tps op a b _ _ _ _ ha hb⟩

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- Variables that have equivalent values in two lists of bindings, or none in both. -/
def EnvEV (vars vars' : List Binding) : Prop := ∀ x, equiv_lookup x vars x vars' = true

theorem envEV_refl (vars : List Binding) : EnvEV vars vars := fun x =>
  Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v

theorem envEV_cons {vars vars' : List Binding} (h : EnvEV vars vars') (x : Id) {v w : Value}
    (hv : equiv_value v w = true) : EnvEV (.Binding x v :: vars) (.Binding x w :: vars') := by
  intro z
  rw [Inox.Equivalent.lookup_eq]
  have := h z
  rw [Inox.Equivalent.lookup_eq] at this
  by_cases e : z = x
  · subst e
    simpa [lookup_var, Inox.Equivalent.lk] using hv
  · simpa [lookup_var, e] using this

/-- A proposition holds alike in environments of equivalent values. -/
theorem holds_envEV (hT : O.Answered) {tys : List TypeBinding} {vars vars' : List Binding}
    (h : EnvEV vars vars') (Q : Program) (p : Expr) :
    O.holds Q (.Env tys vars) p = O.holds Q (.Env tys vars') p := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil p
  exact hT.respecting _ _ (.inr (.step (.holds ⟨tys, tys, vars, vars', [], rfl, rfl, ps, hps,
    Inox.Equivalent.Rel.same hd h⟩)))

/-- The variables `Γ` have values of their kinds in `vars` that relate to values in bindings equivalent to
`vars'`. -/
def VarsRel (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind))
    (vars vars' : List Binding) : Prop :=
  ∃ vars'', EnvEV vars'' vars' ∧ ∀ y ky, Γ.lookup y = some ky → ∃ w w', lookup_var vars y = .Ok w ∧
    lookup_var vars'' y = .Ok w' ∧ Rel O P N R E T0 S ky w w'

theorem varsRel_nil (vars vars' : List Binding) : VarsRel O P N R E T0 S [] vars vars' :=
  ⟨vars', envEV_refl _, fun _ _ h => by simp at h⟩

/-- Binding parameters to the components of tuples that relate, up to equivalence, extends `VarsRel` with the
parameters, of the kinds of the components. -/
theorem varsRel_bind {Γ : List (Id × Kind)} {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars') :
    ∀ {ids : List Id} {ks : List Kind} {vs ws vs' : List Value} {bs' : List Binding},
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws) → equiv_values ws vs' = true →
      bind_all ids vs' = .Ok bs' → ∃ bs, bind_all ids vs = .Ok bs ∧
        VarsRel O P N R E T0 S (ids.zip ks ++ Γ) (append_env bs vars) (append_env bs' vars')
  | [], ks, vs, ws, vs', bs', hr, hq, hb => by
    cases vs' with
    | cons _ _ => simp [bind_all] at hb
    | nil =>
      simp only [bind_all, Result.Ok.injEq] at hb
      subst hb
      cases ws with
      | cons _ _ => simp at hq
      | nil =>
        cases hr
        exact ⟨[], rfl, by simpa [append_env] using hΓ⟩
  | x :: xs, ks, vs, ws, vs', bs', hr, hq, hb => by
    cases vs' with
    | nil => simp [bind_all] at hb
    | cons v' rest' =>
      simp only [bind_all] at hb
      split at hb
      · next brest' hb' =>
        simp only [Result.Ok.injEq] at hb
        subst hb
        cases ws with
        | nil => simp at hq
        | cons w wrest =>
          simp only [equiv_values, Bool.and_eq_true] at hq
          cases hr with
          | @tupleCons k ks v _ vrest _ h1 h2 =>
            obtain ⟨brest, hbs, V, hE, hL⟩ := varsRel_bind hΓ h2 hq.2 hb'
            refine ⟨.Binding x v :: brest, by simp [bind_all, hbs], .Binding x w :: V,
              envEV_cons hE x hq.1, fun y ky hy => ?_⟩
            simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons] at hy
            by_cases e : y = x
            · subst e
              simp only [beq_self_eq_true, Option.some.injEq] at hy
              subst hy
              exact ⟨v, w, by simp [append_env, lookup_var], by simp [lookup_var], h1⟩
            · have e' : (y == x) = false := by simpa using e
              simp only [e'] at hy
              obtain ⟨a, a', h3, h4, h5⟩ := hL y ky hy
              exact ⟨a, a', by simpa [append_env, lookup_var, e] using h3, by simpa [lookup_var, e] using h4, h5⟩
      · simp at hb
      · simp at hb

/-- `terminates_at` for dependent types of functions. -/
theorem pi_terminates_at (hO : O.Sound) (hT : O.Answered)
    (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions) {vars : List Binding} {f : Value} {ps : List Param}
    {vs : List Value} (h : O.pi_terminates Ps (.Env [] vars) f ps = true)
    (tv : O.params_have_types Ps (.Env [] vars) vs ps = true) :
    ∃ n x, apply_with O O.answer Ps true n f vs = .Ok x := by
  have c := (hT.det hO (q := .pi_terminates Ps (.Env [] vars) f ps) h).rhs hT.consistentC
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  simp only [Inox.AsmConverse.ftOf] at hft
  subst hft
  simp only [Oracle.rhsWith, decide_eq_true_eq] at c
  have c := c vs
  have av : O.answer (.params_have_types _ (.Env [] vars) vs ps) = true := tv
  rw [av] at c
  simpa using c

/-- The type `T` of the input, what the encoder makes of it, and the kind of its values, where the variables
`Γ` are in scope: a type of `pos`, which `a` tells whether it is in an argument, or one that refines such types by predicates of `pred`, which may mention
the variables of `Γ`, also in the results of functions, and in their arguments as `fn` says, and dependent types
of functions as `pi` says, whose results may mention their parameters; tuples, sets and maps of these, and dependent
tuples, whose components may mention those before them; and the bags of `bag`, whose elements may be refined, and,
in the results of functions, for which `a` is `false`, are of types whose values are compared as they are; and sorts at such types, by their fields (`srt`) or as `inst`
says, which `d` tells whether the sort is in the result of a function or a type argument, so that its values needn't be
parts of the value of the whole type. The keys of maps are of the types of `key`. -/
inductive RefTy (N : Names) (pos : Bool → Ty → Kind → Prop)
    (pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop)
    (fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Prop)
    (pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Prop) (bag : Ty → Ty → Nat → Prop)
    (srt : Id → List Id → Prop) (inst : Bool → Bool → Id → List Ty → List Ty → Kind → Prop) (key : Kind → Ty → Prop) :
    Bool → Bool → List (Id × Kind) → Ty → Ty → Kind → Prop
  | base {a d : Bool} {Γ : List (Id × Kind)} {t : Ty} {k : Kind} (h : pos a t k) :
      RefTy N pos pred fn pi bag srt inst key a d Γ t (encTy N t) k
  | bag {d : Bool} {Γ : List (Id × Kind)} {A A' : Ty} {i : Nat} (h : bag A A' i) :
      RefTy N pos pred fn pi bag srt inst key true d Γ (.BagType A) (.ADTType N.wbag [A']) (.bag i)
  /-- A bag of refined elements that isn't an argument, such as the result of a function: its encodings are of the
  encoded type where they are tidy, and its elements are compared as they are (`baseRef`). -/
  | resBag {d : Bool} {Γ : List (Id × Kind)} {A A' : Ty} {i : Nat} (h : bag A A' i) (hr : Inox.Input.tyEq (erase A) A = false)
      (hb : baseRef A' = true) :
      RefTy N pos pred fn pi bag srt inst key false d Γ (.BagType A) (.ADTType N.wbag [A']) (.bag i)
  | refine {a d : Bool} {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr}
      (h : RefTy N pos pred fn pi bag srt inst key a d Γ t t' k) (hp : pred Γ k x p p') :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.RefinementType x t p) (.RefinementType x t' p') k
  | fn {a d : Bool} {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
      (hf : fn Γ ts ts' u ks k) (h : RefTy N pos pred fn pi bag srt inst key false true Γ u u' k) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k)
  | pi {a d : Bool} {Γ : List (Id × Kind)} {ps ps' : List Param} {u u' : Ty} {ks : List Kind} {k : Kind}
      (hf : pi Γ ps ps' u ks k) (h : RefTy N pos pred fn pi bag srt inst key false true ((param_ids ps).zip ks ++ Γ) u u' k) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.PiType ps u) (.PiType ps' u') (.fn ks k)
  | tupleCons {a d : Bool} {Γ : List (Id × Kind)} {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind}
      (h : RefTy N pos pred fn pi bag srt inst key a d Γ t t' k)
      (hr : RefTy N pos pred fn pi bag srt inst key a d Γ (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))
  | set {a d : Bool} {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (h : RefTy N pos pred fn pi bag srt inst key a d Γ A A' k)
      (hn : noBag N (erase A) = true) : RefTy N pos pred fn pi bag srt inst key a d Γ (.SetType A) (.SetType A') (.set k)
  | map {a d : Bool} {Γ : List (Id × Kind)} {A A' B B' : Ty} {kk kv : Kind} (h : RefTy N pos pred fn pi bag srt inst key a d Γ A A' kk)
      (h' : RefTy N pos pred fn pi bag srt inst key a d Γ B B' kv) (hn : noBag N (erase A) = true)
      (hn' : noBag N (erase B) = true) (hkk : key kk (erase A)) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.MapType A B) (.MapType A' B') (.map kk kv)
  | sigmaLast {a d : Bool} {Γ : List (Id × Kind)} {U U' : Ty} {k : Kind} (h : RefTy N pos pred fn pi bag srt inst key a d Γ U U' k) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.SigmaType [] U) (.SigmaType [] U') (.tuple [k])
  | sigmaCons {a d : Bool} {Γ : List (Id × Kind)} {x : Id} {A A' U U' : Ty} {ps ps' : List Param} {k : Kind}
      {ks : List Kind} (h : RefTy N pos pred fn pi bag srt inst key a d Γ A A' k)
      (hr : RefTy N pos pred fn pi bag srt inst key a d ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.SigmaType (.Param x A :: ps) U) (.SigmaType (.Param x A' :: ps') U')
        (.tuple (k :: ks))
  /-- A sort of the type parameters `tps` at type arguments, whose refinements mention no variables in scope. -/
  | sort {a d : Bool} {Γ : List (Id × Kind)} {s : Id} {tps : List Id} {args args' : List Ty} {ks : List Kind}
      (hs : srt s tps) (hl : args.length = tps.length) (hl' : args'.length = tps.length) (hk : ks.length = tps.length)
      (hn : noBags N (erase_all args) = true) (ha : ∀ (j : Nat) A A' k, args[j]? = some A → args'[j]? = some A' →
        ks[j]? = some k → RefTy N pos pred fn pi bag srt inst key a true [] A A' k) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.ADTType s args) (.ADTType s args') (.app s ks)
  /-- A sort at type arguments of `inst`, whatever its fields. -/
  | inst {a d : Bool} {Γ : List (Id × Kind)} {s : Id} {args args' : List Ty} {k : Kind} (h : inst a d s args args' k) :
      RefTy N pos pred fn pi bag srt inst key a d Γ (.ADTType s args) (.ADTType s args') k

/-- Whether values are of the types `ts`, in the variables `vars`. -/
abbrev HaveQ (Q : Program) (ts : List Ty) (vars : List Binding) (vs : List Value) : Question :=
  .have_types Q (.Env [] vars) vs ts

/-- Whether values are ones of the parameters `ps`, in the variables `vars`. -/
abbrev ParamsQ (Q : Program) (ps : List Param) (vars : List Binding) (vs : List Value) : Question :=
  .params_have_types Q (.Env [] vars) vs ps

/-- The arguments of the types `As` without refinements that the questions `qS` of the input ask for and those of the
types `As'` that `qP` ask for in the encoded program, where the variables `Γ` are in scope: whether arguments of the
encoding are typed is determined, those that are relate to ones that the input types, and, where bodies may have
assumptions, functions have to be total and `qS` asks for no more than the types `As`. -/
structure ArgsEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (As As' : List Ty)
    (qS qP : List Binding → List Value → Question) (ks : List Kind) : Prop where
  erased : As' = encTys N As
  argsWf : ∀ vars vars' vs', VarsRel O P N R E T0 S Γ vars vars' → O.WFC (qP vars' vs')
  argsBack : ∀ vars vars' vs', VarsRel O P N R E T0 S Γ vars vars' → O.answer (qP vars' vs') = true →
    ∃ vs, O.answer (qS vars vs) = true ∧
      RelA O P N R E T0 S (.TupleType As) (.tuple ks) (.TupleV vs) (.TupleV vs')
  asm : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧ ∀ vars vs,
    O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType As) = true ↔ O.answer (qS vars vs) = true

/-- What the encodings of the functions of the type `T` take, a type of functions `ts → u` or a dependent one, where
the variables `Γ` are in scope: `As` are the types of its parameters without their refinements, and `As'` those of the
encoding. The arguments of the types without refinements correspond, and are the same where their encodings are; the
results do in one direction; the encoded program admits the encodings of the functions of the type, and each admitted
function has one; and the arguments that the types ask for by `qS` and `qP` are as `ArgsEnc` says. -/
structure FnEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (T : Ty) (As As' : List Ty)
    (qS qP : List Binding → List Value → Question) (u : Ty) (ks : List Kind) (k : Kind) : Prop
    extends ArgsEnc O Ps P N R E T0 S Γ As As' qS qP ks where
  shape : erase T = .FunctionType As (erase u)
  args0 : ArgAlike O Ps P N R E T0 S (.TupleType As) (.tuple ks)
  sameA : SameTy O Ps P N R E T0 S (.TupleType As) (.tuple ks)
  res0 : ∀ vars vars' v v', RelA O P N R E T0 S (erase u) k v v' → Tidy O P N (keptAt N S) (erase u) v' →
    O.has_type Ps (.Env [] vars) v (erase u) = true → O.has_type P (.Env [] vars') v' (encTy N (erase u)) = true
  sameR : SameTy O Ps P N R E T0 S (erase u) k
  adm : ∀ vars f f', O.has_type Ps (.Env [] vars) f T = true → RelE O P N R E T0 S (.fn ks k) f f' →
    admissible O P (O.lambdas P) (encTy N (erase T)) f' = true → admitted O P (encTy N (erase T)) f' = true
  fwd : ∀ f, admitted O Ps (erase T) f = true → ∃ w f', equiv_value f w = true ∧
    Rel O P N R E T0 S (.fn ks k) w f' ∧ admissible O P (O.lambdas P) (encTy N (erase T)) f' = true ∧
      Tidy O P N (keptAt N S) T f'

theorem FnEnc.argsErased {Γ : List (Id × Kind)} {T : Ty} {As As' : List Ty}
    {qS qP : List Binding → List Value → Question} {u : Ty} {ks : List Kind} {k : Kind}
    (h : FnEnc O Ps P N R E T0 S Γ T As As' qS qP u ks k) : erase_all As = As := by
  have := erase_erase T
  rw [h.shape] at this
  simp only [erase, Ty.FunctionType.injEq] at this
  exact this.1

/-- The arguments of the types without refinements have arguments of the input that they encode. -/
theorem FnEnc.backAlike (hO : O.Sound) (hT : O.Answered) {Γ : List (Id × Kind)} {T : Ty} {As As' : List Ty}
    {qS qP : List Binding → List Value → Question} {u : Ty} {ks : List Kind} {k : Kind}
    (h : FnEnc O Ps P N R E T0 S Γ T As As' qS qP u ks k) (vars vars' : List Binding) : FnTyping.BackAlike O Ps P
      (fun vs vs' => RelA O P N R E T0 S (.TupleType As) (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (.Env [] vars) (.Env [] vars') As (encTys N As) := by
  have h := h.args0 vars vars'
  rw [encTy] at h
  refine ⟨fun vs' => hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (h.wf (.TupleV vs')), fun vs' hv => ?_⟩
  obtain ⟨v, hv, hr⟩ := h.back _ ((tupleV_iff hO hT).2 hv)
  obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.1.choose_spec.1 rfl
  exact ⟨vs, (tupleV_iff hO hT).1 hv, hr.1⟩

/-- The values whose size is below `m`, if any. -/
def SizeBelow (m : Option Nat) (v : Value) : Prop := ∀ n, m = some n → sizeOf v < n

theorem sizeBelow_none (v : Value) : SizeBelow none v := fun _ h => by cases h

theorem SizeBelow.of_lt {m : Option Nat} {v w : Value} (h : SizeBelow m v) (hs : sizeOf w < sizeOf v) : SizeBelow m w :=
  fun n e => Nat.lt_trans hs (h n e)

/-- The components of a tuple are below its size. -/
theorem SizeBelow.cons {m : Option Nat} {v : Value} {vs : List Value} (h : SizeBelow m (.TupleV (v :: vs))) :
    SizeBelow m v ∧ SizeBelow m (.TupleV vs) :=
  ⟨h.of_lt (by simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec]; omega),
    h.of_lt (by simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec]; omega)⟩

/-- The values of the type `T` of the input below the size `m`, if any, and those of the type `T'` of the encoded
program, where the variables `Γ` have values that relate: each value of `T` is equivalent to one that relates to a value of `T'`, and,
unless `a`, what relates to a value of `T`, type checks and is tidy is of `T'`. A bag of refined elements also relates
to trees whose keys of the multiplicity 0 are not refined, which aren't tidy (`Tidy`). -/
structure RefEncAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (m : Option Nat) (a : Bool) (Γ : List (Id × Kind))
    (T T' : Ty) (k : Kind) : Prop where
  erased : erase T' = encTy N (erase T)
  pair : a = false → ∀ vars vars' v v', SizeBelow m v → VarsRel O P N R E T0 S Γ vars vars' →
    RelA O P N R E T0 S (erase T) k v v' → Tidy O P N (keptAt N S) T v' → O.has_type Ps (.Env [] vars) v T = true →
      O.has_type P (.Env [] vars') v' T' = true
  fwd : ∀ vars vars0 v, SizeBelow m v → VarsRel O P N R E T0 S Γ vars vars0 → O.has_type Ps (.Env [] vars) v T = true →
    ∃ w v', equiv_value v w = true ∧ Rel O P N R E T0 S k w v' ∧ ∀ vars', VarsRel O P N R E T0 S Γ vars vars' →
      O.has_type P (.Env [] vars') v' T' = true

/-- `RefEncAt` of the values of any size. -/
def RefEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (a : Bool) (Γ : List (Id × Kind)) (T T' : Ty)
    (k : Kind) : Prop :=
  RefEncAt O Ps P N R E T0 S none a Γ T T' k

section
variable {a : Bool} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}

theorem RefEnc.of (erased : erase T' = encTy N (erase T))
    (pair : a = false → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
      RelA O P N R E T0 S (erase T) k v v' → Tidy O P N (keptAt N S) T v' → O.has_type Ps (.Env [] vars) v T = true →
        O.has_type P (.Env [] vars') v' T' = true)
    (fwd : ∀ vars vars0 v, VarsRel O P N R E T0 S Γ vars vars0 → O.has_type Ps (.Env [] vars) v T = true →
      ∃ w v', equiv_value v w = true ∧ Rel O P N R E T0 S k w v' ∧ ∀ vars', VarsRel O P N R E T0 S Γ vars vars' →
        O.has_type P (.Env [] vars') v' T' = true) : RefEnc O Ps P N R E T0 S a Γ T T' k :=
  ⟨erased, fun ha vars vars' v v' _ => pair ha vars vars' v v', fun vars vars0 v _ => fwd vars vars0 v⟩

variable (h : RefEnc O Ps P N R E T0 S a Γ T T' k)
include h

theorem RefEnc.erased : erase T' = encTy N (erase T) := RefEncAt.erased h

theorem RefEnc.pair (ha : a = false) (vars vars' : List Binding) (v v' : Value)
    (hΓ : VarsRel O P N R E T0 S Γ vars vars') (hr : RelA O P N R E T0 S (erase T) k v v') (ht : Tidy O P N (keptAt N S) T v')
    (hv : O.has_type Ps (.Env [] vars) v T = true) : O.has_type P (.Env [] vars') v' T' = true :=
  RefEncAt.pair h ha vars vars' v v' (sizeBelow_none v) hΓ hr ht hv

theorem RefEnc.fwd (vars vars0 : List Binding) (v : Value) (hΓ : VarsRel O P N R E T0 S Γ vars vars0)
    (hv : O.has_type Ps (.Env [] vars) v T = true) : ∃ w v', equiv_value v w = true ∧ Rel O P N R E T0 S k w v' ∧
      ∀ vars', VarsRel O P N R E T0 S Γ vars vars' → O.has_type P (.Env [] vars') v' T' = true :=
  RefEncAt.fwd h vars vars0 v (sizeBelow_none v) hΓ hv

/-- What holds of the values of any size holds of those below one. -/
theorem RefEnc.below (m : Option Nat) : RefEncAt O Ps P N R E T0 S m a Γ T T' k :=
  ⟨h.erased, fun ha vars vars' v v' _ => h.pair ha vars vars' v v', fun vars vars0 v _ => h.fwd vars vars0 v⟩

end

/-- The typing at a type without refinements is determined alike in any environment of no types. -/
theorem detC_vars (hO : O.Sound) (hT : O.Answered) {t : Ty} (he : erase t = t) {Q : Program}
    {vars vars' : List Binding} {v : Value} {γ : Bool} (d : O.DetC QEquiv.SQ (.has_type Q (.Env [] vars) v t) γ) :
    O.DetC QEquiv.SQ (.has_type Q (.Env [] vars') v t) γ := by
  obtain ⟨γ', d'⟩ := wfc_vars hO hT he Q vars vars' v ⟨γ, d⟩
  have e1 : O.has_type Q (.Env [] vars) v t = γ := hT.detC _ _ d
  have e2 : O.has_type Q (.Env [] vars') v t = γ' := hT.detC _ _ d'
  rw [has_type_vars hO hT he Q vars vars' v, e2] at e1
  exact e1 ▸ d'

/-- The typing of values of parameters whose types have no refinements is determined as that of the values
at the types of the parameters is, in any environments of no types. -/
theorem pht_of_have (hO : O.Sound) (hT : O.Answered) {Q : Program} :
    ∀ (ps : List Param) (vars vars0 : List Binding) (vs : List Value) (β : Bool),
      erase_params ps = param_types ps →
      O.DetC QEquiv.SQ (.have_types Q (.Env [] vars0) vs (param_types ps)) β →
        O.DetC QEquiv.SQ (.params_have_types Q (.Env [] vars) vs ps) β
  | [], vars, vars0, [], β, _, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, param_types] at this
    subst this
    exact hT.step fun qa _ => by simp [Oracle.rhsWith]
  | [], vars, vars0, v :: vs, β, _, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, param_types] at this
    subst this
    exact hT.step fun qa _ => by simp [Oracle.rhsWith]
  | .Param x t :: ps, vars, vars0, [], β, _, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, param_types] at this
    subst this
    exact hT.step fun qa _ => by simp [Oracle.rhsWith]
  | .Param x t :: ps, vars, vars0, v :: vs, β, he, h => by
    simp only [erase_params, param_types, List.cons.injEq] at he
    cases β with
    | true =>
      have hd := h.rhs hT.doubtful_consistentC
      simp only [Oracle.rhsWith, param_types, Oracle.doubtful, Bool.and_eq_true, decide_eq_true_eq] at hd
      have d1 := detC_vars hO hT he.1 (vars' := vars) hd.1
      have d2 := pht_of_have hO hT ps (.Binding x v :: vars) vars0 vs true he.2 hd.2
      exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ d1, hqa.2 _ _ d2, Bool.and_self]
    | false =>
      by_cases d1 : O.DetC QEquiv.SQ (.has_type Q (.Env [] vars0) v t) false
      · have d := detC_vars hO hT he.1 (vars' := vars) d1
        exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d, Bool.false_and]
      · have hd := h.rhs hT.consistentC_notFalse
        simp only [Oracle.rhsWith, param_types, d1, not_false_eq_true, decide_true, Bool.true_and,
          decide_eq_false_iff_not, not_not] at hd
        exact hT.params_cons_false_tail (pht_of_have hO hT ps (.Binding x v :: vars) vars0 vs false he.2 hd)

/-- The converse of `pht_of_have` for the typing that holds. -/
theorem have_of_pht (hO : O.Sound) (hT : O.Answered) {Q : Program} :
    ∀ (ps : List Param) (vars vars0 : List Binding) (vs : List Value),
      erase_params ps = param_types ps →
      O.DetC QEquiv.SQ (.params_have_types Q (.Env [] vars) vs ps) true →
        O.DetC QEquiv.SQ (.have_types Q (.Env [] vars0) vs (param_types ps)) true
  | [], vars, vars0, [], _, _ => hT.step fun qa _ => by simp [Oracle.rhsWith, param_types]
  | [], vars, vars0, v :: vs, _, h => by
    have := h.rhs hT.consistentC
    simp [Oracle.rhsWith] at this
  | .Param x t :: ps, vars, vars0, [], _, h => by
    have := h.rhs hT.consistentC
    simp [Oracle.rhsWith] at this
  | .Param x t :: ps, vars, vars0, v :: vs, he, h => by
    simp only [erase_params, param_types, List.cons.injEq] at he
    have hd := h.rhs hT.doubtful_consistentC
    simp only [Oracle.rhsWith, env_bind, Oracle.doubtful, Bool.and_eq_true, decide_eq_true_eq] at hd
    have d1 := detC_vars hO hT he.1 (vars' := vars0) hd.1
    have d2 := have_of_pht hO hT ps (.Binding x v :: vars) vars0 vs he.2 (by classical exact of_decide_eq_true hd.2)
    exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, param_types, hqa.2 _ _ d1, hqa.2 _ _ d2, Bool.and_self]

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hs ha

/-- The functions of a type with refinements have encodings where its results do. -/
theorem fn_refEnc {a : Bool} {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnEnc O Ps P N R E T0 S Γ (.FunctionType ts u) (erase_all ts) (erase_all ts') (HaveQ Ps ts) (HaveQ P ts')
      u ks k)
    (hu : RefEnc O Ps P N R E T0 S false Γ u u' k) :
    RefEnc O Ps P N R E T0 S a Γ (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := by simp only [erase]
  have e0 : erase (.FunctionType ts' u') = encTy N (erase (.FunctionType ts u)) := by
    rw [ee, encTy]; simp only [erase, h.erased, hu.erased]
  have pair : ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' →
      RelA O P N R E T0 S (erase (.FunctionType ts u)) (.fn ks k) f f' → Tidy O P N (keptAt N S) (.FunctionType ts u) f' →
      O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true →
        O.has_type P (.Env [] vars') f' (.FunctionType ts' u') = true := by
    intro vars vars' f f' hΓ hr htf hf
    obtain ⟨hps, hfn, hterm, hcg, -⟩ := fn_parts hO hT hf
    rw [ee] at hr
    have hF' : FnTyping.FnTys O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
          TArgs O P N ts vs')
        (fun r r' => RelA O P N R E T0 S (erase u) k r r' ∧ Tidy O P N (keptAt N S) u r') (.Env [] vars) (.Env [] vars')
        ts ts' u u' := by
      refine ⟨?_, ?_, FnTyping.BackAlike.withArgs
        (R := fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        ⟨fun vs' => h.argsWf vars vars' vs' hΓ, fun vs' hv => h.argsBack vars vars' vs' hΓ hv⟩
        (fun vs' hv => ⟨vars', .inl ⟨ts', h.erased, hv⟩⟩),
        ⟨fun v v' hr => hu.pair rfl vars vars' v v' hΓ hr.1 hr.2⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, h.erased]
        exact (h.backAlike hO hT vars vars').withArgs fun vs' hv =>
          ⟨vars', .inl ⟨_, by rw [erase_all_enc, erase_all_erase_all], hv⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hu.erased]
        exact ⟨fun v v' hr => h.res0 vars vars' v v' hr.1 hr.2.erase⟩
    -- the function of the input at arguments without their refinements
    have hets : erase_all (erase_all ts) = erase_all ts := erase_all_erase_all ts
    have res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_all ts)) = true →
        apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x (erase u) = true := by
      intro vs n x tv e
      rw [has_type_vars hO hT (by simp only [erase, hets]) Ps [] vars] at tv
      have := (Inox.Joined.fht_with hO hT hfn hT.consistentC e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO] using (tupleV_iff hO hT).1 tv)
      rw [has_type_vars hO hT (erase_erase u) Ps [] vars]
      simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this
    have cg := congr_fwd_of hB hSo hF htot hR (eqs_of_notBoth (h.asm.imp id And.left)) hFt hets h.args0 h.sameA h.sameR hr.1 hps hcg res
      (h.asm.imp id fun ⟨hft, he⟩ vs tv => terminates_at hO hT hft hterm
        ((tupleV_iff hO hT).2 ((he vars vs).1 tv)))
    refine hT.detC _ _ (FnTyping.fn_typed hO hT hs hF' ((apply_alike_ad hR hK ha hr).tidy htf.results) ?_ cg ?_ hf)
    · obtain ⟨g', hg, hE⟩ := hr.1
      refine paramsAre_ev hO hE ?_
      obtain ⟨ps, b, tys, vs, ps', b', tys', vs', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
      simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] at hps ⊢
      rw [het, hps, h.erased]
    · simp only [env_types, Inox.Bridge.resolve_empty hO]
      rw [admitted_erase (u := encTy N (erase (.FunctionType ts u))) (by rw [← e0, erase_erase])]
      exact h.adm vars f f' hf hr.1 (by rw [ee]; exact hr.2)
  refine .of e0 (fun _ => pair) fun vars _ f _ hf => ?_
  obtain ⟨-, -, -, -, had⟩ := fn_parts hO hT hf
  obtain ⟨w, f', q, hr, hc, htf⟩ := h.fwd f (by rwa [admitted_erase (u := .FunctionType ts u) (erase_erase _)])
  exact ⟨w, f', q, hr, fun vars' hΓ => pair vars vars' w f' hΓ ⟨hr.toE, hc⟩ htf
    (by rw [← has_type_ev hT q]; exact hf)⟩

/-- The functions of a dependent type with refinements have encodings where its results do, in the
environments that bind the parameters to arguments that relate. -/
theorem pi_refEnc {a : Bool} {Γ : List (Id × Kind)} {ps ps' : List Param} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnEnc O Ps P N R E T0 S Γ (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps)
      (ParamsQ P ps') u ks k) (hids : param_ids ps' = param_ids ps)
    (hu : RefEnc O Ps P N R E T0 S false ((param_ids ps).zip ks ++ Γ) u u' k) :
    RefEnc O Ps P N R E T0 S a Γ (.PiType ps u) (.PiType ps' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.PiType ps u) = .FunctionType (erase_params ps) (erase u) := by simp only [erase]
  have hets : erase_all (erase_params ps) = erase_params ps := erase_all_erase_params ps
  have e0 : erase (.PiType ps' u') = encTy N (erase (.PiType ps u)) := by
    rw [ee, encTy]; simp only [erase, h.erased, hu.erased]
  have pair : ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' →
      RelA O P N R E T0 S (erase (.PiType ps u)) (.fn ks k) f f' → Tidy O P N (keptAt N S) (.PiType ps u) f' →
      O.has_type Ps (.Env [] vars) f (.PiType ps u) = true →
        O.has_type P (.Env [] vars') f' (.PiType ps' u') = true := by
    intro vars vars' f f' hΓ hr htf hf
    obtain ⟨hps, hfn, hterm, hcg, -⟩ := FnTyping.pi_parts hO hT hf
    rw [ee] at hr
    have hF' : FnTyping.PiTys O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_params ps)) (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
          TArgs O P N (erase_params ps) vs')
        (fun r r' => RelA O P N R E T0 S (erase u) k r r' ∧ Tidy O P N (keptAt N S) u r') (.Env [] vars) (.Env [] vars')
        ps ps' u u' := by
      refine ⟨?_, ?_, fun vs' => h.argsWf vars vars' vs' hΓ, fun vs' hv => (h.argsBack vars vars' vs' hΓ hv).imp
        fun _ h' => ⟨h'.1, h'.2, ⟨vars', .inr ⟨ps', by rw [erase_all_erase_params]; exact h.erased, hv⟩⟩⟩, ?_⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO, h.erased]
        exact (h.backAlike hO hT vars vars').withArgs fun vs' hv =>
          ⟨vars', .inl ⟨_, by simp only [erase_all_enc, erase_all_erase_params], hv⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hu.erased]
        exact ⟨fun v v' hr => h.res0 vars vars' v v' hr.1 hr.2.erase⟩
      · intro vs vs' r r' bs' hra hrr hb
        rw [hids] at hb
        obtain ⟨ws, hw, hq⟩ := relE_tuple hra.1.1
        obtain ⟨bs, hbs, hV⟩ := varsRel_bind hΓ hw hq hb
        exact ⟨bs, hbs, fun ht => hu.pair rfl _ _ r r' hV hrr.1 hrr.2 ht⟩
    -- the function of the input at arguments without their refinements
    have res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_params ps)) = true →
        apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x (erase u) = true := by
      intro vs n x tv e
      obtain ⟨bs, hbs⟩ := bind_all_params ps vs
        (Inox.Typing.have_types_length hO vs _ ((tupleV_iff hO hT).1 tv))
      rw [has_type_vars hO hT (by simp only [erase, hets]) Ps [] vars] at tv
      have := (Inox.Joined.pht_with hO hT hfn hT.consistentC hbs e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO] using (tupleV_iff hO hT).1 tv)
      rw [has_type_vars hO hT (erase_erase u) Ps [] vars]
      simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this
    have cg := congr_fwd_of hB hSo hF htot hR (eqs_of_notBoth (h.asm.imp id And.left)) hFt hets h.args0 h.sameA h.sameR hr.1 hps hcg res
      (h.asm.imp id fun ⟨hft, himp⟩ vs tv => pi_terminates_at hO hT hft hterm ((himp vars vs).1 tv))
    refine hT.detC _ _ (FnTyping.pi_fn_typed hO hT hs hF' ((apply_alike_ad hR hK ha hr).tidy htf.pi_results) ?_
      cg ?_ hf)
    · obtain ⟨g', hg, hE⟩ := hr.1
      refine paramsAre_ev hO hE ?_
      obtain ⟨ps0, b, tys, vs, ps1, b', tys', vs', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
      simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_params_empty hO, erase_all_erase_params] at hps ⊢
      rw [het, hps, h.erased]
    · simp only [env_types, Inox.Bridge.resolve_empty hO]
      rw [admitted_erase (u := encTy N (erase (.PiType ps u))) (by rw [← e0, erase_erase])]
      exact h.adm vars f f' hf hr.1 (by rw [ee]; exact hr.2)
  refine .of e0 (fun _ => pair) fun vars _ f _ hf => ?_
  obtain ⟨-, -, -, -, had⟩ := FnTyping.pi_parts hO hT hf
  obtain ⟨w, f', q, hr, hc, htf⟩ := h.fwd f (by rwa [admitted_erase (u := .PiType ps u) (erase_erase _)])
  exact ⟨w, f', q, hr, fun vars' hΓ => pair vars vars' w f' hΓ ⟨hr.toE, hc⟩ htf
    (by rw [← has_type_ev hT q]; exact hf)⟩

end

/-- **A value of the encoding of a function at arguments that type check without refinements comes from the function**:
the arguments relate to those of the input, at which the function has a value that relates to that one, where bodies have
no assumptions. -/
theorem result_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects) {plain : Ty → Prop}
    (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S) (htot : S.totalFns = true) (hA : S.asms = false)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    {f f' : Value} (hf : RelA O P N R E T0 S (.FunctionType ts u) (.fn ks k) f f')
    (hal : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) {vs' : List Value}
    (tv : O.have_types P (.Env [] []) vs' (encTys N ts) = true) {n : Int} {r' : Value}
    (e : apply O P true n f' vs' = .Ok r') :
    ∃ vs m r, O.have_types Ps (.Env [] []) vs ts = true ∧ RelE O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
      apply O Ps true m f vs = .Ok r ∧ RelA O P N R E T0 S u k r r' := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨v, hv, hr⟩ := (hal [] []).back _ (by rw [encTy]; exact (tupleV_iff hO hT).2 tv)
  obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr.1.1.choose_spec.1 rfl
  obtain ⟨g', hg, hge⟩ := hf.1
  obtain ⟨ws', hw, hwe⟩ := relE_tuple hr.1.1
  rw [← apply_with_answer'] at e
  obtain ⟨m, r, e1⟩ := apply_backE hB hSo hF htot hR hg hge hw hwe hT.consistentC (.inl hA) e
  obtain ⟨m', x', x2, hx, hxe, e2⟩ := apply_fwdE hB hSo hF htot hR (fun h _ => by simp [hA] at h) hFt hg hge hw hwe hT.consistentC e1
  have e3 := e2 (max m' n) (Int.le_max_left _ _)
  have e4 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right m' n) _ _).ok e
  rw [e3] at e4
  cases e4
  refine ⟨vs, m, r, (tupleV_iff hO hT).1 hv, hr.1.1, by rw [← apply_with_answer']; exact e1, ⟨x', hx, hxe⟩, ?_⟩
  exact hK.apply _ _ _ _ (by have := hf.2; rwa [encTy] at this) (by have := hr.1.2; rwa [encTy] at this) _ hT.consistentC _ _ e

end Inox.Encoded
