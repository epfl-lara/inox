/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkCodes
public import Inox.Joined.CodedLow
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.SameTrV
public import Inox.Joined.ArgLow
public import Inox.Joined.PropCodes
public import Inox.Joined.ContractCheck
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
# The parameter types that the typing symbols of the arguments decide

The refinements of the result of an uninterpreted function hold where its arguments are of the
types of its parameters. The query guards them by the typing symbols of these types, at the
lowerings of the arguments. In the intended model such a symbol holds of a value where some value
of the same SMT value is the lowering of a value of the type (`typingGB`), which says that the
argument itself is of the type where its lowering determines its typing (`LowDecides`).

- `typingGB_iff`: the call of a typing symbol at the lowering of a value whose typing is so
  determined is the typing of that value.
- `lowDecides_unique`: the lowering determines the typing where it determines the value, and
  so it does at the kinds of primitive values with an encoding of their own
  (`lowDecides_encoded`).
- `has_type_of_csame`: values of one class at the erased type are of the same types with contracts
  at any depth (`CtOk`), so that the lowering determines the typing where it determines the class
  (`lowDecides_csame`).
- `lowDecides_fo`: it does for the values of types that are first-order when erased, such as tuples
  with contracts in their components.
- `lowDecides_fn`: with the codes of the link it does for function values, as codes and as the
  closures that apply them, and `typed_of_fn_symbol`: an argument that the typing symbol of a
  function type accepts is of that type, where a check accepts the type (`param_typed_fn`) and no
  typing at it is undetermined (`NoOpenFn`).
- `params_of_guards`: arguments that the typing symbols accept, each in the environment of those
  before it, are of the types of the parameters (`params_have_types`), the premise of
  `unint_typed_of_args`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Simplified

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] {br : ByResults} [NotByResults]
attribute [local instance] FunCodes.classes

/-- The lowering `v'` of `v` at the kind `k` determines that `v` is of the type `T` in `env`: where
a value of `T` has a lowering, at a kind like `k`, of the same SMT value, `v` is of `T`. -/
def LowDecides (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (env : Env) (k : LK) (T : Ty) (v v' : Value) : Prop :=
  ∀ k' u u', k.like k' = true → LTyped O Ps K C env k' T u u' → trV D u' = trV D v' →
    O.has_type Ps env v T = true

/-- The SMT value of `v'` is that of the lowering of a function value of the erasure of the type `T`
of function values whose typing at `T` is neither determined to hold nor to fail (`OpenAt`). With
`opn`, the typing symbol of `T` is `true` at `v'` then too (`typingGB`), which says nothing of `T`. -/
def OpenNear (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (env : Env) (k : LK) (T : Ty) (v' : Value) : Prop :=
  ∃ u', trV D u' = trV D v' ∧ OpenAt O Ps K C env k T u'

/-- A typing symbol that is `true` at the lowering of a value whose typing it determines says that
the value is of the type: always with the strict meaning of the symbol, and, with the other one,
where no function value of undetermined typing has this lowering. -/
theorem typed_of_typingGB {s : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v') (ho : s.opn = true → ¬ OpenNear D O Ps K C env k T v')
    (h : typingGB s D O Ps K C env k T [v'] = .Ok (.BoolV true)) : O.has_type Ps env v T = true :=
  match typingGB_true h with
  | ⟨u', he, .inl ⟨k', hk, u, hu⟩, _⟩ => hd k' u u' hk hu he
  | ⟨u', he, .inr ⟨hs, hu⟩, _⟩ => (ho hs ⟨u', he, hu⟩).elim

/-- Values of one class at the erased type are of the same types with contracts at any depth:
`has_type_csame` for the classes of the codes, in one environment. In a program that compares
functions, the classes are those of the oracle's answers only, and `opn` is `false`: the contracts
of the results of its functions are then those of total functions. -/
theorem has_type_of_csame {O : Oracle} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {nf : Prop} (hNF : nf → O.NoOpaque P)
    {opn : Bool} (hX : opn = true → ¬IsExt P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {vars : List Binding}
    (hE : ∀ W, EnvV (.admitted O P) W P Γ vars)
    {T : Ty}
    (hT : CtOk P GT nf true opn true true Γ T) {u v : Value} (h : CSame O P (erase T) u v)
    (htv : TCV O P (erase T) v)
    (hu : O.has_type P (.Env [] vars) u T = true)
    (hv : O.has_type P (.Env [] vars) v (erase T) = true) :
    O.has_type P (.Env [] vars) v T = true :=
  have env : ∀ O', CEnv (.admitted O P) O' P Γ vars vars := fun _ =>
    cenv_refl (hE _)
  has_type_csame hO hTW hGT hNF T hT (fun _ => rfl) (.inl rfl) (fun h => by cases h) (fun _ => rfl)
    (env _) (fun _ => env _)
    (fun ho => sameW_mono (fun _ hW => .inr ⟨⟨hX ho, NotByResults.off⟩, _, openAns_consistent hTW, hW⟩) h)
    (fun _ => sameW_mono (fun _ hW => .inl hW) h) htv hu (fun _ => hv) fun h => by cases h

/-- The lowering of a value determines its typing at a type with contracts at any depth whose
predicates type check, where it determines the class of the value at the erased type. -/
theorem lowDecides_csame {D : List Data} {O : Oracle} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {nf : Prop} (hNF : nf → O.NoOpaque P) {opn : Bool} (hX : opn = true → ¬IsExt P) {K : CMap} {C : Codes}
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV (.admitted O P) W P Γ vars)
    {k : LK} {T : Ty} (hT : CtOk P GT nf true opn true true Γ T) {v v' : Value}
    (hv : O.has_type P (.Env [] vars) v (erase T) = true) (htv : TCV O P (erase T) v)
    (h : ∀ k' u u', k.like k' = true → LTyped O P K C (.Env [] vars) k' T u u' →
      trV D u' = trV D v' → CSame O P (erase T) u v) :
    LowDecides D O P K C (.Env [] vars) k T v v' :=
  fun k' u u' hk hu he => has_type_of_csame hO hTW hNF hX hGT hE hT (h k' u u' hk hu he) htv hu.1 hv

section Link
variable {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}

/-- A code of the typing symbol of a type with a dispatcher stands for its function values. -/
theorem codeOf_fnCodes {T : Ty} (hg : (fnTyGraph (L.cg R) T).isSome = true)
    {ps : List Param} {b : Expr} {e : Env} {j : Int}
    (h : Own.CodeR (L.fnCodes O cd R (codesT O R.program cd) T) (.ClosureV ps b e) (.IntV j)) :
    CodeOf O R.program cd T (.ClosureV ps b e) j := by
  unfold Link.fnCodes at h
  rw [ite_eq_left hg] at h
  cases h with
  | mk hj hb => cases hj; exact hb.imp id And.right

/-- With the codes of the link, the lowering of a function value determines its typing at a
function type with contracts at any depth, as a code and as the closure that applies the code
through a dispatcher, for a typing symbol at a kind `k0` that relates the values that the kind of
the function value does (`symKind`). -/
theorem lowDecides_fn
    [KeepsAdmitted O R.program] {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    {nf : Prop} (hNF : nf → O.NoOpaque R.program)
    {opn : Bool} (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : CMap}
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk R.program GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV (.admitted O R.program) W R.program Γ vars) {k0 k : LK} (hk0 : symKind k0 k = true) {T : Ty}
    (hT : CtOk R.program GT nf true opn true true Γ T) (hg : (fnTyGraph (L.cg R) T).isSome = true)
    (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L)) :
    LowDecides D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T
      v v' := by
  obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp hg
  have hfn := isFnTy_of_graph hg0
  have clo : ∀ {U : Ty} {w : Value}, isFnTy U = true → erase U = erase T →
      O.has_type R.program (.Env [] vars) w U = true →
      TCV O R.program (erase T) w ∧ ∃ ps b e, w = .ClosureV ps b e := fun {U w} hU he hw => by
    obtain ⟨h1, h2⟩ := has_type_fn_clo hO hTW hU hw
    have := h1.2
    rw [← erase_baseTy, he] at this
    exact ⟨this, h2⟩
  obtain ⟨tv, ps, b, e, rfl⟩ := clo (by
    obtain ⟨Ts, U, -, he, -⟩ := fnTyGraph_cg hg0
    rw [← he]; simp only [erase, isFnTy]) (erase_erase T) hv
  -- the dispatcher of the kind is one of the function values of `T`
  obtain ⟨g, hkg, hd⟩ : ∃ g, (k = .code g ∨ ∃ n, k = .fn g n) ∧
      erase (L.dTy R g) = erase T := by
    simp only [Link.fnKindOk, hg0, Option.isNone_some, Bool.false_or] at hk
    split at hk
    case h_3 => cases hk
    all_goals
      rw [Option.any_eq_true] at hk
      obtain ⟨T', hT', he⟩ := hk
      refine ⟨_, by first | exact .inl rfl | exact .inr ⟨_, rfl⟩, ?_⟩
      rw [Link.dTy, hT', Option.getD_some]
      exact Inox.Lowered.tyEq_eq _ _ _ he
  obtain ⟨j, hj, hv'⟩ := vk_codeOf hkg hvk
  refine lowDecides_csame hO hTW hNF hX hGT hE hT hv tv fun k' u u' hl hu he => ?_
  obtain ⟨tu, ps1, b1, e1, rfl⟩ := clo hfn rfl hu.1
  have hu := hu.2
  suffices h : Own.CodeR (L.fnCodes O cd R (codesT O R.program cd) T) (.ClosureV ps1 b1 e1) (.IntV j) from
    codeOf_csame hC (codeOf_fnCodes hg h) (codeOf_erase hd hj) (.off tu) (.off tv)
  rcases hkg with rfl | ⟨n, rfl⟩
  · obtain ⟨rfl, -⟩ | ⟨qs, rfl⟩ := hv'
    · have hk1 : k0 = .code g ∨ k0 = .any := by
        cases k0 <;> simp_all [symKind, Inox.Lowered.Sub, LK.like, LK.eqB]
        exact hk0.elim Eq.symm id
      rcases hk1 with rfl | rfl
      · obtain rfl := like_eq (k := .code g) rfl hl
        obtain ⟨_, _, _, j1, B, -, rfl, -, -⟩ := vk_code_clo hu
        simp only [trV, Smtm.SmtValue.Numeral.injEq] at he
        subst he
        replace hu : Own.CodeR (codesAt .all g _) _ _ := hu
        rwa [codesAt_all] at hu
      · obtain rfl := like_eq (k := .any) rfl hl
        cases vk_any.mp hu with
        | prim h => simp [Inox.Encoded.IsPrim] at h
        | code hj1 hb1 =>
          simp only [trV, Smtm.SmtValue.Numeral.injEq] at he
          subst he
          exact .mk hj1 hb1
        | @kind k _ _ hk _ h => cases k <;> simp [LK.coll] at hk <;>
            first | cases vk_data.mp h | simp [VK] at h
    · obtain ⟨_, _, _, j1, _, -, h1, -, -⟩ := vk_code_clo hvk
      cases h1
  · obtain ⟨-, h⟩ | ⟨qs, rfl⟩ := hv'
    · cases h
    obtain ⟨g1, rfl⟩ : ∃ g1, k0 = .fn g1 n := by
      cases k0 <;> simp_all [symKind, Inox.Lowered.Sub, LK.like, LK.eqB]
      exact hk0.elim (fun h => h.2.symm) id
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at hl
    obtain ⟨j1, qs1, hr, rfl, -⟩ := hu
    have := Decidable.not_not.mp fun hne => trV_mkClo_ne (D := D) hne he
    obtain ⟨rfl, rfl⟩ := this
    rwa [codesAt_all] at hr

/-- **What a type check says of a function argument.** An argument of a function type with contracts
at any depth, at whose lowering the typing symbol of the type is `true`, is of the type: always with
the strict meaning of the symbol, and, with the other one, unless a function value of undetermined
typing has the same lowering (`OpenNear`). -/
theorem typed_of_fn_symbol
    [KeepsAdmitted O R.program] {s : Mng} {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    {nf : Prop} (hNF : nf → O.NoOpaque R.program)
    {opn : Bool} (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : CMap}
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk R.program GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV (.admitted O R.program) W R.program Γ vars) {k0 k : LK} (hk0 : symKind k0 k = true) {T : Ty}
    (hT : CtOk R.program GT nf true opn true true Γ T) (hg : (fnTyGraph (L.cg R) T).isSome = true)
    (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L))
    (ho : s.opn = true → ¬ OpenNear D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T v')
    (h : typingGB s D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_typingGB (lowDecides_fn hO hTW hNF hX hC hGT hE hk0 hT hg hk hv hvk) ho h

/-- `typed_of_fn_symbol` for a type that mentions no variables, whose contracts a check accepts
(`ctOk`): the type of a parameter that the link guards with a typing symbol. -/
theorem param_typed_fn
    [KeepsAdmitted O R.program] {s : Mng} {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    {nf : Bool} (hNF : nf = true → O.NoOpaque R.program)
    {opn : Bool} (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : CMap}
    {gt : List Inst} (hgt : instances_ok R.program gt gt = true) {vars : List Binding}
    {k0 k : LK} (hk0 : symKind k0 k = true) {T : Ty} (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) nf opn T = true)
    (hg : (fnTyGraph (L.cg R) T).isSome = true) (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L))
    (ho : s.opn = true → ¬ OpenNear D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T v')
    (h : typingGB s D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_fn_symbol hO hTW hNF hX hC (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ => envV_nil _) hk0 (ctOk_sound hT) hg hk hv hvk ho h

end Link

/-! ## First-order values -/

end Inox.Joined
