/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Joined.SameTrV
public import Inox.Lowered.RepK
public import Inox.Lowered.TypingOf
public import Inox.Joined.PartOf
public import Inox.Reached.Sound
public import Inox.Intended
public import Inox.SubtermsOnce
public import Std.Data.HashMap.Lemmas
import all Init.ShareCommon
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The terms of a script that the typing of a term types

A term `z` of the script that holds the lowering of a value of a type `T` of the input (`TRef`,
`RefHold`) gives such terms for the parts of the value, by cases on `T` (`steps`):

- the base of a refinement, at `z` itself;
- the components of a tuple or of a dependent tuple, and the fields of a value of a datatype under
  the tester of their constructor, those before each of a dependent type bound (`TRef.ctx`);
- the members of a set, each unless the term that says that it is one doesn't hold;
- the values of a map at the keys that the script selects, its default, and these keys, each
  unless the map has its default there;
- what a type parameter stands for, in its own type environment.

`steps_sound` proves each of them from the unfolding of the typing in the semantics
(`Inox.Lowered.typed_unfold`), for every type, so that they nest freely: `close` takes the steps of
the steps, and `close_sound` proves them all. What a term of a type gives as clauses is in
`Inox.TypedTerms.Clauses`.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered
open Inox.Joined (Part ParamPart)

set_option linter.unusedSectionVars false
set_option linter.internalConstructors false

/-! ## The terms of a type -/

/-- A variable of the environment of a type: the term `t` holds the lowering, of the kind `k` and
of the type `A` of the query, of its value, of the type `T` of the input. -/
structure CVar where
  x : Id
  k : LK
  T : Ty
  A : Ty
  t : SmtTerm

/-- A term `z` of the script that holds the lowering, of the kind `k` and of the type `A` of the
query, of a value of the type `T` of the input, in the type environment `tenv` and where the
variables of `ctx`, the last bound first, have the values of their terms. -/
structure TRef where
  tenv : List TypeBinding
  ctx : List CVar
  z : SmtTerm
  k : LK
  T : Ty
  A : Ty

section Defs
variable [FunTyping] [FunCodes] (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
  (M : SmtModel)

/-- The value of `t` in `M` is that of the lowering `w` of the value `v` of the type `T`, whose
function values have codes that `CT` accepts for their kinds. -/
def HoldsAt (E : Env) (t : SmtTerm) (k : LK) (T A : Ty) (v w : Value) : Prop :=
  __smtx_model_eval M t = trV D w ∧ HasV D w A ∧ LTyped O Ps K C E k T v w ∧ VK K C k v w CT

/-- The terms of `ctx` hold the lowerings of the values `bs` of their variables, each of its type
where those before it are bound. -/
def CtxOk (tenv : List TypeBinding) : List CVar → List Binding → Prop
  | [], [] => True
  | c :: cs, .Binding x v :: bs =>
    x = c.x ∧ (∃ w, HoldsAt D O Ps K C CT M (.Env tenv bs) c.t c.k c.T c.A v w) ∧ CtxOk tenv cs bs
  | _, _ => False

/-- The term of `r` holds the lowering of a value of its type. -/
def RefHold (r : TRef) : Prop :=
  ∃ bs, CtxOk D O Ps K C CT M r.tenv r.ctx bs ∧
    ∃ v w, HoldsAt D O Ps K C CT M (.Env r.tenv bs) r.z r.k r.T r.A v w

/-- Each of the terms `gs` holds the lowering of a value of its type, unless one of its conditions
holds. -/
def GHold (gs : List (List SmtTerm × TRef)) : Prop :=
  ∀ G r, (G, r) ∈ gs → (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ RefHold D O Ps K C CT M r

/-- The term of `r` holds the lowering of a value of its type of which `Q` holds, at the environment
of the type and the type. -/
def RefHoldAt (Q : Env → Ty → Value → Prop) (r : TRef) : Prop :=
  ∃ bs, CtxOk D O Ps K C CT M r.tenv r.ctx bs ∧
    ∃ v w, HoldsAt D O Ps K C CT M (.Env r.tenv bs) r.z r.k r.T r.A v w ∧ Q (.Env r.tenv bs) r.T v

/-- Each of the terms `gs` holds the lowering of a value of its type of which `Q` holds, unless one of
its conditions holds. -/
def GHoldAt (Q : Env → Ty → Value → Prop) (gs : List (List SmtTerm × TRef)) : Prop :=
  ∀ G r, (G, r) ∈ gs →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ RefHoldAt D O Ps K C CT M Q r

variable {D O Ps K C CT M}

theorem RefHoldAt.hold {Q : Env → Ty → Value → Prop} {r : TRef}
    (h : RefHoldAt D O Ps K C CT M Q r) : RefHold D O Ps K C CT M r :=
  let ⟨bs, hc, v, w, hv, _⟩ := h
  ⟨bs, hc, v, w, hv⟩

theorem GHoldAt.hold {Q : Env → Ty → Value → Prop} {gs : List (List SmtTerm × TRef)}
    (h : GHoldAt D O Ps K C CT M Q gs) : GHold D O Ps K C CT M gs :=
  fun G r hm => (h G r hm).imp_right RefHoldAt.hold

theorem refHoldAt_true {r : TRef} (h : RefHold D O Ps K C CT M r) :
    RefHoldAt D O Ps K C CT M (fun _ _ _ => True) r :=
  let ⟨bs, hc, v, w, hv⟩ := h
  ⟨bs, hc, v, w, hv, trivial⟩

end Defs

/-! ## What the steps read of the script -/

/-- The conjuncts of the clause `t`. -/
def andParts : SmtTerm → List SmtTerm
  | .and a b => andParts a ++ andParts b
  | t => [t]

/-- The definitions `(= c d)` of constants among the conjuncts of the clauses `Cs`, but of those of regular
languages, whose equality is not that of their values. -/
def constDefs (Cs : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  (Cs.flatMap andParts).filterMap fun t => match t with
    | .eq (.UConst s T) d =>
      if decide (__smtx_typeof (.UConst s T) ≠ .RegLan) &&
        decide (__smtx_typeof (.UConst s T) ≠ .None) then some (.UConst s T, d) else none
    | _ => none

/-- What the steps read of a script. -/
structure Scan where
  /-- the definitions of its constants -/
  defs : List (SmtTerm × SmtTerm)
  /-- the elements `(map_diff S (set_empty T))` that Logos chooses of sets -/
  chosen : List (SmtTerm × SmtType)
  /-- the memberships `(set_member a S)` -/
  members : List (SmtTerm × SmtTerm)
  /-- the constructors whose fields are selected, with the terms that they are selected of -/
  sels : List ((native_String × SmtDatatypeDecl × Nat) × SmtTerm)
  /-- the selections `(select m k)` of maps -/
  selects : List (SmtTerm × SmtTerm)
  /-- the differences, the intersections and the inclusions of sets -/
  subs : List SmtTerm
  /-- terms `(m, d)` where `d` is the default of the map `m` -/
  dflts : List (SmtTerm × SmtTerm)
  /-- the datatypes of the input whose values are lowered to values of one normal form -/
  fo : Id → Bool

/-- What the steps read of the clauses `Cs` and of the terms `ts`, where the terms `dflts` are the
defaults of maps, and the datatypes of `fo` are of fields of first-order kinds. -/
def scanOf (Cs ts : List SmtTerm) (dflts : List (SmtTerm × SmtTerm)) (fo : Id → Bool) : Scan :=
  let ss := distinctSubterms ts
  { defs := constDefs Cs
    chosen := ss.filterMap fun | .map_diff S (.set_empty T) => some (S, T) | _ => none
    members := ss.filterMap fun | .set_member a S => some (a, S) | _ => none
    sels := (ss.filterMap fun
      | .Apply (.DtSel s dd i _) t => some ((s, dd, i), t)
      | _ => none).eraseDups
    selects := ss.filterMap fun | .select m k => some (m, k) | _ => none
    subs := ss.filter fun | .set_minus _ _ | .set_inter _ _ | .set_subset _ _ => true | _ => false
    dflts, fo }

/-! ## The members of a set -/

/-- The sort of the elements of a sort of sets. -/
def elemTy : SmtType → SmtType
  | .Set A => A
  | _ => .None

/-- `S`, of the sort of `z`, is `z`, or the others `(set_minus S' (set_singleton c))` of the
element `c` that Logos chooses of such a set `S'`, or a constant that one of the definitions
`defs` defines as such a set, with `n` steps. -/
def chainB (defs : List (SmtTerm × SmtTerm)) (z : SmtTerm) : Nat → SmtTerm → Bool
  | 0, S => decide (S = z)
  | n + 1, S =>
    decide (S = z) ||
      decide (__smtx_typeof S = __smtx_typeof z) &&
      ((match S with
        | .set_minus s (.set_singleton (.map_diff s' (.set_empty T))) =>
          decide (s' = s) && decide (__smtx_typeof s = __smtx_typeof z) &&
            decide (__smtx_typeof (.map_diff s (.set_empty T)) = elemTy (__smtx_typeof z)) &&
            decide (elemTy (__smtx_typeof z) ≠ .None) && chainB defs z n s
        | _ => false) ||
       defs.any fun (c, d) => decide (c = S) && chainB defs z n d)

/-- The members of the set `z`, each with the condition under which it is not one: the elements
that Logos chooses of the sets `S` down a chain from it (`chainB`), unless `S` is empty, and the
terms `a` of memberships `(set_member a S)`, unless they don't hold. -/
def setMembers (sc : Scan) (z : SmtTerm) : List (SmtTerm × SmtTerm) :=
  let n := sc.defs.length + sc.chosen.length + 1
  (sc.chosen.filterMap fun (S, T) =>
    if decide (__smtx_typeof S = .Set T) && decide (T ≠ .None) && chainB sc.defs z n S then
      some (.eq S (.set_empty T), .map_diff S (.set_empty T))
    else none) ++
  (sc.members.filterMap fun (a, S) =>
    if decide (__smtx_typeof (.not (.set_member a S)) = .Bool) &&
        decide (__smtx_typeof S = .Set (__smtx_typeof a)) && chainB sc.defs z n S then
      some (.not (.set_member a S), a)
    else none)

theorem set_of_term (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {S : SmtTerm}
    {A : SmtType} (h : __smtx_typeof S = .Set A) :
    ∃ m, __smtx_model_eval M S = .Set m ∧ __smtx_typeof_value (.Set m) = .Set A ∧
      __smtx_value_canonical M.usortDom (.Set m) = true := by
  obtain ⟨hvt, hvc⟩ := hty.1 M S hwf (by rw [h]; simp)
  rw [h] at hvt
  obtain ⟨m, hm⟩ := set_value_canonical hvt
  rw [hm] at hvt hvc
  exact ⟨m, hm, hvt, hvc⟩

/-- The others of an element of a set are members of the set, and not that element. -/
theorem minus_sub (uc : SmtUSortDom) {A : SmtType} {m : SmtMap} {x : SmtValue}
    (ht : __smtx_typeof_value (.Set m) = .Set A) (hc : __smtx_value_canonical uc (.Set m) = true)
    (hxt : __smtx_typeof_value x = A) (hxc : __smtx_value_canonical uc x = true) :
    ∃ m', __smtx_model_eval_set_minus (.Set m) (__smtx_model_eval_set_singleton x) = .Set m' ∧
      (∀ d, __smtx_map_lookup m' d = .Boolean true → __smtx_map_lookup m d = .Boolean true) ∧
      __smtx_map_lookup m' x ≠ .Boolean true := by
  obtain ⟨hm, hks⟩ := set_inv uc ht hc
  have hk : ∀ w ∈ keys m, __smtx_value_canonical uc w = true ∧ __smtx_typeof_value w = A :=
    fun w hw => ⟨(hks w hw).2.1, (hks w hw).1⟩
  have h1 : ∀ w ∈ [x], __smtx_value_canonical uc w = true ∧ __smtx_typeof_value w = A := by
    intro w hw; rw [List.mem_singleton.mp hw]; exact ⟨hxc, hxt⟩
  have hf : ∀ w ∈ (keys m).filter (fun w => !decide (w ∈ [x])),
      __smtx_value_canonical uc w = true := fun w hw => (hk w (List.mem_filter.mp hw).1).1
  refine ⟨setOf A ((keys m).filter fun w => !decide (w ∈ [x])), ?_, fun d hd => ?_, ?_⟩
  · rw [singleton_eq, hxt]
    conv => lhs; arg 1; rw [hm]
    exact minus_eq uc A hk h1
  · rw [setOf_lookup uc A _ d hf] at hd
    rw [hm, setOf_lookup uc A _ d fun w hw => (hk w hw).1]
    simp only [SmtValue.Boolean.injEq, decide_eq_true_eq, List.mem_filter] at hd ⊢
    exact hd.1
  · rw [setOf_lookup uc A _ x hf]
    simp

theorem eval_eq_of_def (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {c d : SmtTerm}
    (hc : __smtx_typeof c ≠ .RegLan) (hN : __smtx_typeof c ≠ .None)
    (h : __smtx_model_eval_eq (__smtx_model_eval M c) (__smtx_model_eval M d) = .Boolean true) :
    __smtx_model_eval M c = __smtx_model_eval M d := by
  have ht := (hty.1 M c hwf hN).1
  revert h ht
  cases __smtx_model_eval M c with
  | RegLan r => intro _ ht; exact absurd ht.symm hc
  | _ => intro h _; simpa [__smtx_model_eval_eq, native_veq] using h

/-- The definitions `defs` hold in `M`. -/
def DefsOk (M : SmtModel) (defs : List (SmtTerm × SmtTerm)) : Prop :=
  ∀ p ∈ defs, __smtx_model_eval M p.1 = __smtx_model_eval M p.2

/-- The terms `dflts` are the defaults of their maps in `M`. -/
def DfltsOk (M : SmtModel) (dflts : List (SmtTerm × SmtTerm)) : Prop :=
  ∀ p ∈ dflts, ∀ m, __smtx_model_eval M p.1 = .Map m →
    __smtx_model_eval M p.2 = __smtx_map_get_default m

theorem andParts_ok {M : SmtModel} : ∀ (t : SmtTerm), __smtx_model_eval M t = .Boolean true →
    ∀ c ∈ andParts t, __smtx_model_eval M c = .Boolean true := by
  intro t
  fun_induction andParts t with
  | case1 a b ha hb =>
    intro h c hc
    simp only [__smtx_model_eval] at h
    cases h1 : __smtx_model_eval M a <;> cases h2 : __smtx_model_eval M b <;>
      simp only [h1, h2, __smtx_model_eval_and, SmtValue.Boolean.injEq, reduceCtorEq] at h
    simp only [native_and, Bool.and_eq_true] at h
    rcases List.mem_append.mp hc with hc | hc
    · exact ha (by rw [h1, h.1]) c hc
    · exact hb (by rw [h2, h.2]) c hc
  | case2 => intro h c hc; cases List.mem_singleton.mp hc; exact h

theorem constDefs_ok (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {Cs : List SmtTerm}
    (hC : ∀ c ∈ Cs, __smtx_model_eval M c = .Boolean true) : DefsOk M (constDefs Cs) := by
  intro p hp
  simp only [constDefs, List.mem_filterMap, List.mem_flatMap] at hp
  obtain ⟨t, ⟨c, hc, ht⟩, hp⟩ := hp
  split at hp
  · split at hp
    · next h =>
      cases hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact eval_eq_of_def hty hwf h.1 h.2 (andParts_ok c (hC c hc) _ ht)
    · cases hp
  · cases hp

/-- The sets down a chain from `z` (`chainB`) have members of `z` only. -/
theorem chain_sub (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : DefsOk M defs) {z : SmtTerm} :
    ∀ n S, chainB defs z n S = true → ∀ m mz, __smtx_model_eval M S = .Set m →
      __smtx_model_eval M z = .Set mz →
      ∀ d, __smtx_map_lookup m d = .Boolean true → __smtx_map_lookup mz d = .Boolean true
  | 0, S, h, m, mz, hm, hmz, d, hd => by
    simp only [chainB, decide_eq_true_eq] at h
    subst h
    rw [hm] at hmz; cases hmz; exact hd
  | n + 1, S, h, m, mz, hm, hmz, d, hd => by
    simp only [chainB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨hTS, h | ⟨⟨c, d0⟩, hmem, hc, hch⟩⟩
    · subst h
      rw [hm] at hmz; cases hmz; exact hd
    · split at h
      · next s s' T =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hs, hsT⟩, hcT⟩, hA⟩, hch⟩ := h
        rw [hs] at hm
        obtain ⟨A, hzA⟩ : ∃ A, __smtx_typeof z = .Set A := by
          revert hA
          cases __smtx_typeof z <;> simp [elemTy]
        rw [hzA] at hsT hcT hA
        simp only [elemTy] at hcT hA
        obtain ⟨ms, hms, hmst, hmsc⟩ := set_of_term hty hwf hsT
        obtain ⟨hxt, hxc⟩ := hty.1 M _ hwf (by rw [hcT]; exact hA)
        rw [hcT] at hxt
        obtain ⟨m', hm', hsub, -⟩ := minus_sub M.usortDom hmst hmsc hxt hxc
        have : __smtx_model_eval M (.set_minus s (.set_singleton (.map_diff s (.set_empty T)))) =
            .Set m' := by
          rw [__smtx_model_eval.eq_def]
          simp only
          rw [hms]
          conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
          exact hm'
        rw [hm] at this; cases this
        exact chain_sub hty hwf hdefs n s hch ms mz hms hmz d (hsub d hd)
      · cases h
    · simp only at hc
      subst hc
      have he := hdefs _ hmem
      simp only at he
      rw [hm] at he
      exact chain_sub hty hwf hdefs n d0 hch m mz he.symm hmz d hd

theorem eval_set_empty (M : SmtModel) (T : SmtType) : __smtx_model_eval M (SmtTerm.set_empty T) =
    SmtValue.Set (SmtMap.default T (SmtValue.Boolean false)) := by
  rw [__smtx_model_eval.eq_def]

/-- The element that Logos chooses of a set. -/
theorem eval_choose {M : SmtModel} {S : SmtTerm} {T : SmtType} {m : SmtMap}
    (hm : __smtx_model_eval M S = .Set m) :
    __smtx_model_eval M (.map_diff S (.set_empty T)) =
      native_eval_map_diff M m (.default T (.Boolean false)) := by
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hm, eval_set_empty]
  rfl

theorem typeof_or_bool {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.or x y) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> by_cases h2 : __smtx_typeof y = SmtType.Bool <;>
    simp_all

theorem typeof_not_bool {x : SmtTerm} (h : __smtx_typeof (SmtTerm.not x) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> simp_all

/-- A member of `setMembers` of `z` whose condition doesn't hold is a member of the set of `z`. -/
theorem setMembers_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {sc : Scan}
    (hdefs : DefsOk M sc.defs) {z : SmtTerm} {mz : SmtMap}
    (hmz : __smtx_model_eval M z = .Set mz) {g a : SmtTerm} (hm : (g, a) ∈ setMembers sc z)
    (hg : __smtx_model_eval M g ≠ .Boolean true) :
    __smtx_map_lookup mz (__smtx_model_eval M a) = .Boolean true := by
  simp only [setMembers, List.mem_append, List.mem_filterMap] at hm
  rcases hm with ⟨⟨S, T⟩, -, hm⟩ | ⟨⟨a', S⟩, -, hm⟩
  · split at hm
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hST, hTN⟩, hch⟩ := hc
      obtain ⟨m, hm, hmt, hmc⟩ := set_of_term hty hwf hST
      by_cases hne : m = .default T (.Boolean false)
      · exfalso; apply hg
        show __smtx_model_eval_eq _ _ = _
        rw [hm, hne, eval_set_empty]
        exact Inox.Fresh.eval_eq_self _
      · have hmem0 := choose_mem hwf.2.2.2 hmt hmc hne
        have hmem : __smtx_map_lookup m (__smtx_model_eval M (.map_diff S (.set_empty T))) =
            .Boolean true := by rw [eval_choose hm]; exact hmem0
        exact chain_sub hty hwf hdefs _ S hch m mz hm hmz _ hmem
    · cases hm
  · split at hm
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hnb, hST⟩, hch⟩ := hc
      have hmb := typeof_not_bool hnb
      obtain ⟨b, hb⟩ := eval_bool hty hwf hmb
      cases b
      · exfalso; apply hg
        show __smtx_model_eval_not _ = _
        rw [hb]; rfl
      · have hb' := hb
        rw [__smtx_model_eval.eq_def] at hb'
        simp only [__smtx_model_eval_set_member] at hb'
        obtain ⟨m, hm, -, -⟩ := set_of_term hty hwf hST
        rw [hm] at hb'
        exact chain_sub hty hwf hdefs _ S hch m mz hm hmz _ hb'
    · cases hm

/-! ## The subsets of a set -/

/-- The sets `S` that the term `t` makes subsets of a set `S'`, each with the conditions under which
it may not be one: a difference of the set that it takes from, an intersection of both, and the
first set of an inclusion, unless it doesn't hold. -/
def subsOf (t : SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  match t with
  | .set_minus a b => if setsB a b then [([], t, a)] else []
  | .set_inter a b => if setsB a b then [([], t, a), ([], t, b)] else []
  | .set_subset a b => if setsB a b then [([.not t], a, b)] else []
  | _ => []
where
  /-- The terms are sets of one sort. -/
  setsB (a b : SmtTerm) : Bool :=
    decide (__smtx_typeof a = .Set (elemTy (__smtx_typeof a))) &&
      decide (__smtx_typeof b = __smtx_typeof a)

theorem set_term_list (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {S : SmtTerm}
    {A : SmtType} (h : __smtx_typeof S = .Set A) :
    ∃ ws, __smtx_model_eval M S = .Set (setOf A ws) ∧
      ∀ w ∈ ws, __smtx_value_canonical M.usortDom w = true ∧ __smtx_typeof_value w = A := by
  obtain ⟨m, hm, ht, hc⟩ := set_of_term hty hwf h
  obtain ⟨he, hk⟩ := set_inv M.usortDom ht hc
  exact ⟨keys m, by rw [hm, ← he], fun w hw => ⟨(hk w hw).2.1, (hk w hw).1⟩⟩

/-- The sets of `subsOf` are subsets, unless one of their conditions holds. -/
theorem subsOf_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {t : SmtTerm}
    {G : List SmtTerm} {S a : SmtTerm} (hm : (G, S, a) ∈ subsOf t) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ ∃ A ws ws',
      __smtx_model_eval M S = .Set (setOf A ws) ∧ __smtx_model_eval M a = .Set (setOf A ws') ∧
      (∀ w ∈ ws', __smtx_value_canonical M.usortDom w = true ∧ __smtx_typeof_value w = A) ∧
      ∀ w ∈ ws, w ∈ ws' := by
  have hs : ∀ {x y}, subsOf.setsB x y = true → ∃ A xs ys,
      __smtx_model_eval M x = .Set (setOf A xs) ∧ __smtx_model_eval M y = .Set (setOf A ys) ∧
      (∀ w ∈ xs, __smtx_value_canonical M.usortDom w = true ∧ __smtx_typeof_value w = A) ∧
      ∀ w ∈ ys, __smtx_value_canonical M.usortDom w = true ∧ __smtx_typeof_value w = A := by
    intro x y h
    simp only [subsOf.setsB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨xs, hx, hxs⟩ := set_term_list hty hwf h.1
    obtain ⟨ys, hy, hys⟩ := set_term_list hty hwf (h.2.trans h.1)
    exact ⟨_, xs, ys, hx, hy, hxs, hys⟩
  unfold subsOf at hm
  split at hm
  · split at hm
    · next h =>
      obtain ⟨A, xs, ys, hx, hy, hxs, hys⟩ := hs h
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      refine .inr ⟨A, xs.filter fun w => !decide (w ∈ ys), xs, ?_, hx, hxs,
        fun w hw => (List.mem_filter.mp hw).1⟩
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hx, hy]
      exact minus_eq _ A hxs hys
    · cases hm
  · next x y =>
    split at hm
    · next h =>
      obtain ⟨A, xs, ys, hx, hy, hxs, hys⟩ := hs h
      have he : __smtx_model_eval M (.set_inter x y) =
          .Set (setOf A (xs.filter fun w => decide (w ∈ ys))) := by
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [hx, hy]
        exact inter_eq _ A hxs hys
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inr ⟨A, _, xs, he, hx, hxs, fun w hw => (List.mem_filter.mp hw).1⟩
      · exact .inr ⟨A, _, ys, he, hy, hys, fun w hw => by simpa using (List.mem_filter.mp hw).2⟩
    · cases hm
  · split at hm
    · next h =>
      obtain ⟨A, xs, ys, hx, hy, hxs, hys⟩ := hs h
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      by_cases hsub : ∀ w ∈ xs, w ∈ ys
      · exact .inr ⟨A, xs, ys, hx, hy, hys, hsub⟩
      · refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [hx, hy, subset_eq _ A hxs hys]
        simp [hsub, __smtx_model_eval_not, native_not]
    · cases hm
  · cases hm

/-! ## The steps -/

/-- The kinds of the `n` fields of the constructor `c` at the type arguments `θ`, at the kind `k` of
its datatype: those of the instance that the kind is of, and `.any` for each at `.any`. -/
def fieldKinds (K : CMap) (k : LK) (c : Id) (θ : List Ty) (n : Nat) : Option (List LK) :=
  match k with
  | .data s' => match K.kinds c θ with
    | some (s, ks) => if s = s' then some ks else none
    | none => none
  | .any => if (K c θ).all K.anyF then some (List.replicate n .any) else none
  | _ => none

/-- The fields of the constructors of `anyF` are of kinds in that of any value. -/
def AnyFields (K : CMap) : Prop := ∀ c θ c' s ks, K c θ = some c' → K.anyF c' = true →
  K.kinds c θ = some (s, ks) → SubAny ks = true

/-- The components of a tuple of the types `Ts` that `z` holds. -/
def tupleRefs (D : List Data) (r : TRef) (Ts : List Ty) : List TRef :=
  match r.A, trT D r.A with
  | .TupleType As, .Datatype s dd => (List.range Ts.length).filterMap fun j =>
    match Ts[j]?, As[j]?, (r.k.comps Ts.length)[j]? with
    | some T, some A, some k => some { r with z := .Apply (.DtSel s dd 0 j) r.z, k, T, A }
    | _, _, _ => none
  | _, _ => []

/-- The values of the parameters `ps`, of the kinds `ks` and of the types `As` of the query, from
the position `j`, whose terms are `sel j`, `sel (j + 1)`, …: each in the environment of those
before it. -/
def paramRefs (sel : Nat → SmtTerm) (As : List Ty) (tenv : List TypeBinding) :
    Nat → List CVar → List LK → List Param → List TRef
  | j, ctx, k :: ks, .Param x T :: ps => match As[j]? with
    | some A => ⟨tenv, ctx, sel j, k, T, A⟩ ::
        paramRefs sel As tenv (j + 1) (⟨x, k, T, A, sel j⟩ :: ctx) ks ps
    | none => []
  | _, _, _, _ => []

/-- The components of a dependent tuple of the parameters `ps` and of the last type `U` that `z`
holds. -/
def sigmaRefs (D : List Data) (r : TRef) (ps : List Param) (U : Ty) : List TRef :=
  match r.A, trT D r.A with
  | .TupleType As, .Datatype s dd =>
    paramRefs (fun j => .Apply (.DtSel s dd 0 j) r.z) As r.tenv 0 r.ctx
      (r.k.comps (ps.length + 1)) (ps ++ [.Param "" U])
  | _, _ => []

/-- `i` is the only constructor of the datatype `dd` of Logos, which is that of the sort `a` of the
query: the values of the sort are constructed by it. -/
def onlyCtor (D : List Data) (a : Id) (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) : Bool :=
  (dataOfSort D s dd).any fun d => d.name == a && d.ctors.length == 1 && i == 0

/-- The fields of the constructor `i` of the datatype `dd` of Logos in the sort `sI` of the input
that `z` holds a value of, of the type arguments `args`, where one constructor of the input is
lowered to it. -/
def ctorRefs (D : List Data) (cs : List Constructor) (ss : List ADTSort) (K : CMap)
    (r : TRef) (sI : Id) (args : List Ty) (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) :
    List TRef :=
  match dataOfSort D s dd, lookup_sort ss sI with
  | some d, .Ok (.Sort _ tparams _ _) => match d.ctors[i]? with
    | some (c', fs') => match cs.filter fun
        | .Constructor c s _ =>
          K c (erase_all (Intended.resolveA r.tenv args)) == some c' && s == sI with
      | [.Constructor cn _ fields] => match fieldKinds K r.k cn
          (erase_all (Intended.resolveA r.tenv args)) fields.length with
        | some ks =>
          paramRefs (fun j => .Apply (.DtSel s dd i j) r.z) (fs'.map Prod.snd)
            (bind_types tparams args r.tenv) 0 [] ks fields
        | none => []
      | _ => []
    | none => []
  | _, _ => []

/-- The SMT term `t` is of the sort of the keys of type `A`, where these are finite: a select at a
key of another sort is not a lookup of the map's entries, for a table of every key of its sort. -/
def keyTyped (D : List Data) (A : Ty) (t : SmtTerm) : Bool :=
  !finKey (trT D A) || decide (__smtx_typeof t = trT D A)

theorem keyTyped_eval {M : SmtModel} (hty : LogosTyping) (hwf : model_wf M) {D : List Data} {A : Ty} {t : SmtTerm}
    (h : keyTyped D A t = true) :
    finKey (trT D A) = true → __smtx_typeof_value (__smtx_model_eval M t) = trT D A := by
  intro hf
  simp only [keyTyped, hf, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  rw [(hty.1 M t hwf (by rw [h]; intro h0; rw [h0] at hf; simp [finKey] at hf)).1, h]

/-- The kind `k` of tables is of the keys of the type `A` of Booleans or bit-vectors. -/
def tabTyB : LK → Ty → Bool
  | .bool, .BooleanType => true
  | .bv s w, .BVType s' w' => s == s' && w == w'
  | _, _ => false

theorem tabTyB_spec {k : LK} {A : Ty} (h : tabTyB k A = true) : k.tabKeys = tagKeys A ∧ finTag A = true := by
  cases k <;> cases A <;> simp [tabTyB] at h
  · exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- The types of `tabTyB` are of sorts whose values the bridge lists. -/
theorem finKey_of_tabTyB {D : List Data} {k : LK} {A : Ty} (h : tabTyB k A = true) :
    finKey (trT D A) = true := by
  cases k <;> cases A <;> simp [tabTyB] at h <;> rfl

/-- The terms that hold values of the parts of the type of `r`, each with the conditions under
which it may not. -/
def partSteps (D : List Data) (cs : List Constructor) (ss : List ADTSort) (K : CMap)
    (sc : Scan) (r : TRef) : List (List SmtTerm × TRef) :=
  match r.T with
  | .RefinementType _ U _ => [([], { r with T := U })]
  | .TupleType Ts => (tupleRefs D r Ts).map ([], ·)
  | .SigmaType ps U => (sigmaRefs D r ps U).map ([], ·)
  | .SetType U => match r.A, r.k with
    | .SetType A, .mset _ e => ((setMembers sc r.z).map fun (g, a) =>
        ([g], { r with z := a, k := e, T := U, A })) ++
      (sc.subs.flatMap subsOf).filterMap fun (G, S, a) =>
        if a = r.z then some (G, { r with z := S }) else none
    | _, _ => []
  | .MapType U W => match r.A, r.k with
    | .MapType A B, .mmap A0 _ kk w =>
      -- a table is selected at keys of the type of its kind
      (sc.selects.filterMap fun (m, t) =>
        if m = r.z ∧ keyTyped D A t = true ∧ (tabAtB A0 kk = false ∨ tabTyB kk A = true) then
          some ([], { r with z := .select m t, k := w, T := W, A := B })
        else none) ++
      sc.dflts.flatMap fun (m, d) =>
        -- the default of a table of every key of a finite sort is that of the sort of its values
        if m = r.z ∧ finKey (trT D A) = false ∧ tabAtB A0 kk = false then
          ([], { r with z := d, k := w, T := W, A := B }) ::
          -- a key that finds another value than the default is one of an entry of the input,
          -- where a value has one lowering
          if foK sc.fo w then sc.selects.filterMap fun (m, t) =>
            if m = r.z ∧ keyTyped D A t = true then
              some ([.eq (.select m t) d], { r with z := t, k := kk, T := U, A })
            else none
          else []
        else []
    | _, _ => []
  | .ADTType sI args => match r.A with
    | .ADTType a [] => sc.sels.flatMap fun ((s, dd, i), t) =>
        if t = r.z then (ctorRefs D cs ss K r sI args s dd i).map
          (if onlyCtor D a s dd i then [] else [.not (.Apply (.DtTester s dd i) r.z)], ·)
        else []
    | _ => []
  | .TypeParameter x => match lookup_type r.tenv x with
    | some (.TypeBinding _ U uenv) => [([], { r with tenv := uenv, ctx := [], T := U })]
    | none => []
  | _ => []

/-- The terms that the definitions `defs` say are the term of `r`. -/
def aliasSteps (defs : List (SmtTerm × SmtTerm)) (r : TRef) : List (List SmtTerm × TRef) :=
  defs.filterMap fun (c, d) =>
    if d = r.z then some ([], { r with z := c })
    else if c = r.z then some ([], { r with z := d }) else none

/-- One step from the term of `r`. -/
def steps (D : List Data) (cs : List Constructor) (ss : List ADTSort) (K : CMap)
    (sc : Scan) (r : TRef) : List (List SmtTerm × TRef) :=
  aliasSteps sc.defs r ++ partSteps D cs ss K sc r

/-! ## The steps are sound -/

/-- The definitions of constants keep the typings of their terms, and what `Q` says of their values. -/
theorem aliasSteps_soundAt [FunTyping] [FunCodes] {D : List Data} {O : Oracle} {P : Program} {K : CMap}
    {C : Codes} {CT : DCodes} {M : SmtModel} {Q : Env → Ty → Value → Prop} {defs : List (SmtTerm × SmtTerm)}
    (hdefs : DefsOk M defs) {r : TRef} (hr : RefHoldAt D O P K C CT M Q r) :
    GHoldAt D O P K C CT M Q (aliasSteps defs r) := by
  intro G r' hm
  obtain ⟨⟨c, d⟩, hcd, hm⟩ := List.mem_filterMap.mp hm
  have hd := hdefs _ hcd
  obtain ⟨bs, hc, v, w, ⟨he, h⟩, hq⟩ := hr
  simp only at hm hd
  split at hm
  · next hz => cases hm; exact .inr ⟨bs, hc, v, w, ⟨by rw [← he, ← hz]; exact hd, h⟩, hq⟩
  · split at hm
    · next hz => cases hm; exact .inr ⟨bs, hc, v, w, ⟨by rw [← he, ← hz]; exact hd.symm, h⟩, hq⟩
    · cases hm

/-- The definitions of constants keep the typings of their terms. -/
theorem aliasSteps_sound [FunTyping] [FunCodes] {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes}
    {CT : DCodes} {M : SmtModel} {defs : List (SmtTerm × SmtTerm)} (hdefs : DefsOk M defs)
    {r : TRef} (hr : RefHold D O P K C CT M r) : GHold D O P K C CT M (aliasSteps defs r) :=
  (aliasSteps_soundAt hdefs (refHoldAt_true hr)).hold

section Sound
variable [FunTyping] [FunCodes] {D : List Data} {O : Oracle} {fns : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
  {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}

/-- The component `j` of a tuple. -/
theorem eval_tupSel (hD : DataOk D) {t : SmtTerm} {ws : List Value} {As : List Ty}
    {s : native_String} {dd : SmtDatatypeDecl} (ht : __smtx_model_eval M t = trV D (.TupleV ws))
    (hA : HasV D (.TupleV ws) (.TupleType As)) (hT : trT D (.TupleType As) = .Datatype s dd)
    {j : Nat} {w : Value} (hj : ws[j]? = some w) :
    __smtx_model_eval M (.Apply (.DtSel s dd 0 j) t) = trV D w := by
  obtain ⟨vs, he, hvs⟩ := hasV_tuple hA
  cases he
  obtain ⟨-, d, hf, -, hs, hT'⟩ := fragTy_tuple (hasV_fragTy hA)
  rw [hT'] at hT
  cases hT
  have hlen := hvs.length_eq
  simp only [__smtx_model_eval, ht, __smtx_model_eval_dt_sel,
    trV_tuple hD hf hvs, head_applyVs, __smtx_apply_head_value, native_veq, native_ite,
    decide_true, ↓reduceIte]
  rw [dt_num_sels d.decl, (tupSorts_spec hs).2]
  simp only [Option.map_some, trTs_eq, List.length_map, Option.getD_some, ← hlen]
  have := arg_nth_applyVs (.DtCons (nm d.name) d.decl 0) (ws.map (trV D)) j
    (trV D w) (by simp [hj])
  simpa using this

/-- A tuple that a kind lowers a tuple to is made of its own components. -/
theorem tupOf_tupleV {k : LK} {vs ws : List Value} (h : k.TupOf (.TupleV vs) ws) : ws = vs := by
  cases k <;> simp only [LK.TupOf, Value.TupleV.injEq, reduceCtorEq, exists_false] at h
  all_goals exact h.symm

/-- The components of a lowered tuple are the lowerings of its components, of their kinds. -/
theorem vk_comps {k : LK} {vs vs' : List Value} (h : VK K C k (.TupleV vs) (.TupleV vs') CT) :
    VKs K C (k.comps vs.length) vs vs' CT := by
  cases k with
  | tuple ks => exact h
  | tupd _ _ | mset _ _ | mmap _ _ _ _ => simp only [VK] at h
  | wrap _ => obtain ⟨_, _, h, -⟩ := h; cases h
  | char => obtain ⟨_, h, -⟩ := h; cases h
  | unit => obtain ⟨h, -⟩ := h; cases h
  | sbv _ => obtain ⟨_, h, -⟩ := h; cases h
  | fp _ _ => obtain ⟨_, h, -⟩ := h; cases h
  | rm => obtain ⟨_, h, -⟩ := h; cases h
  | truth => obtain ⟨⟨_, _, h⟩, -⟩ := h; cases h
  | fn _ _ => obtain ⟨_, _, h, -⟩ := h; cases h
  | data _ => cases vk_data.mp h
  | code _ => cases h
  | int | prim | bool | bv _ _ | real | str => simp [VK, Inox.Encoded.IsPrim] at h
  | any =>
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | tuple hs => exact anyRs_vks hs
    | @kind k _ _ hc _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      case data s => cases vk_data.mp h
      all_goals exact h.elim

/-- The fields of a lowered construction are the lowerings of the fields of its representative, of the
kinds of `fieldKinds`. -/
theorem vk_fieldKinds (hKF : KindsFn K.kinds) (hKA : AnyFields K) {k : LK} {c c' : Id}
    {tps tps' θ : List Ty} {vs vs' : List Value} {ks : List LK}
    (h : VK K C k (.ADTV c tps vs) (.ADTV c' tps' vs') CT) (hc' : K c θ = some c')
    (hks : fieldKinds K k c θ (C.rep c tps vs).length = some ks) : VKs K C ks (C.rep c tps vs) vs' CT := by
  unfold fieldKinds at hks
  split at hks
  · split at hks
    · next s ks0 hk =>
      split at hks
      · next hs =>
        subst hs; cases hks
        obtain ⟨_, _, _, _, _, he, _, hk', h⟩ := vk_adt_iff.mp h
        obtain rfl := hKF hk hk'
        rw [hk] at hk'; cases hk'; cases he
        exact h
      · cases hks
    · cases hks
  · split at hks <;> cases hks
    next hF =>
    rw [hc', Option.all_some] at hF
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | adt _ hs => exact anyRs_vks hs
    | @kind k _ _ hc _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      case data s =>
        obtain ⟨_, _, _, _, _, he, hc1, hk', h⟩ := vk_adt_iff.mp h
        cases he
        exact anyRs_vks (vks_anyRs (hKA _ _ _ _ _ hc1 hF hk') h)
      all_goals exact h.elim
  · cases hks

theorem lTypedL_get {P : Program} {E : Env} : ∀ {ks : List LK} {Ts : List Ty}
    {vs vs' : List Value}, LTypedL O P K C E ks Ts vs vs' → VKs K C ks vs vs' CT →
    ∀ {j : Nat} {k : LK} {T : Ty}, ks[j]? = some k → Ts[j]? = some T →
    ∃ v v', vs'[j]? = some v' ∧ vs[j]? = some v ∧ LTyped O P K C E k T v v' ∧ VK K C k v v' CT
  | k0 :: ks, T0 :: Ts, v0 :: vs, v0' :: vs', ⟨h, hs⟩, ⟨hc, hcs⟩, j, k, T, hk, hT => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hT
      subst hk hT
      exact ⟨v0, v0', rfl, rfl, h, hc⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hk hT ⊢
      exact lTypedL_get hs hcs hk hT
  | [], _, _, _, _, _, j, _, _, hk, _ => by simp at hk
  | _ :: _, [], _, _, _, _, j, _, _, _, hT => by simp at hT
  | _ :: _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [LTypedL] at h
  | _ :: _, _ :: _, _ :: _, [], h, _, _, _, _, _, _ => by simp [LTypedL] at h

theorem lTypedL_length {P : Program} {E : Env} : ∀ {ks : List LK} {Ts : List Ty}
    {vs vs' : List Value}, LTypedL O P K C E ks Ts vs vs' → vs.length = Ts.length
  | [], [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨_, hs⟩ => by simp [lTypedL_length hs]
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | [], [], [], _ :: _, h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h | _ :: _, _ :: _, _ :: _, [], h => by
    simp [LTypedL] at h

/-- The components of a dependent tuple are the values of its parameters and of one more. -/
theorem lTypedPs_of_sigma {P : Program} {U : Ty} : ∀ {ps : List Param} {E : Env} {ks : List LK}
    {vs vs' : List Value}, LTypedSigma O P K C E ks ps U vs vs' →
    LTypedPs O P K C E ks (ps ++ [.Param "" U]) vs vs' ∧ vs.length = ps.length + 1
  | [], E, ks, vs, vs', h => by
    rcases ks with _ | ⟨k, _ | _⟩ <;> rcases vs with _ | ⟨v, _ | _⟩ <;>
      rcases vs' with _ | ⟨v', _ | _⟩ <;> simp only [LTypedSigma] at h
    exact ⟨⟨h, trivial⟩, rfl⟩
  | .Param x t :: ps, E, ks, vs, vs', h => by
    rcases ks with _ | ⟨k, ks⟩ <;> rcases vs with _ | ⟨v, vs⟩ <;>
      rcases vs' with _ | ⟨v', vs'⟩ <;> simp only [LTypedSigma] at h
    obtain ⟨h1, h2⟩ := lTypedPs_of_sigma h.2
    exact ⟨⟨h.1, h1⟩, by simp [h2]⟩

/-- The terms of values of parameters hold them. -/
theorem paramRefs_sound {P : Program} {sel : Nat → SmtTerm} {As : List Ty}
    {tenv : List TypeBinding} : ∀ {ps : List Param} {j : Nat} {ctx : List CVar}
    {bs : List Binding} {ks : List LK} {vs vs' : List Value},
    LTypedPs O P K C (.Env tenv bs) ks ps vs vs' → VKs K C ks vs vs' CT →
    CtxOk D O P K C CT M tenv ctx bs →
    (∀ i w A, vs'[i]? = some w → As[j + i]? = some A →
      __smtx_model_eval M (sel (j + i)) = trV D w ∧ HasV D w A) →
    ∀ r ∈ paramRefs sel As tenv j ctx ks ps,
      RefHoldAt D O P K C CT M (ParamPart (.Env tenv bs) ps vs) r
  | [], _, _, _, ks, _, _, _, _, _, _ => by cases ks <;> simp [paramRefs]
  | .Param x T :: ps, j, ctx, bs, ks, vs, vs', h, hk, hc, hs => by
    rcases ks with _ | ⟨k, ks⟩ <;> rcases vs with _ | ⟨v, vs⟩ <;>
      rcases vs' with _ | ⟨v', vs'⟩ <;> simp only [LTypedPs] at h
    intro r hr
    simp only [paramRefs] at hr
    split at hr
    · next A hA =>
      obtain ⟨he, hv⟩ := hs 0 v' A rfl hA
      have h0 : HoldsAt D O P K C CT M (.Env tenv bs) (sel j) k T A v v' :=
        ⟨he, hv, h.1, hk.1⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨bs, hc, v, v', h0, .head⟩
      · obtain ⟨bs', hc', u, u', hu, hp⟩ := paramRefs_sound (ctx := ⟨x, k, T, A, sel j⟩ :: ctx) (bs := .Binding x v :: bs) h.2
          hk.2
          ⟨rfl, ⟨v', h0⟩, hc⟩
          (fun i w A hw hA => by
            have := hs (i + 1) w A (by simpa using hw) (by rw [← hA]; congr 1; omega)
            rwa [show j + (i + 1) = j + 1 + i by omega] at this) r hr
        exact ⟨bs', hc', u, u', hu, .tail hp⟩
    · cases hr

/-- The elements of a lowered set are lowerings of elements of the type. -/
theorem set_elems_typed (hO : O.Sound) (hTW : O.Answered) {P : Program}
    {E : Env} {A : Option Ty} {k : LK} {U : Ty} {v : Value} {B : Ty} {xs' : List Value}
    (h : LTyped O P K C E (.mset A k) (.SetType U) v (.SetV B xs'))
    (hc : VK K C (.mset A k) v (.SetV B xs') CT) :
    ∀ w ∈ xs', ∃ u, (LTyped O P K C E k U u w ∧ VK K C k u w CT) ∧
      ∀ rep cs ss, Part rep cs ss E (.SetType U) v E U u := by
  intro w hw
  obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp h.1
  obtain ⟨u, hu, r⟩ := hc.2 w hw
  exact ⟨u, ⟨⟨hxs u hu, vk_all r⟩, r⟩, fun _ _ _ => .elem hu⟩

theorem without_functions_sublist {xs ys : List Value} (h : ys.Sublist xs) :
    (without_functions ys).Sublist (without_functions xs) := by
  induction h with
  | slnil => exact .refl _
  | @cons _ _ a _ ih =>
    by_cases hc : contains_function a = true
    · rwa [without_functions, dite_eq_left hc]
    · rw [without_functions.eq_def (a :: _)]
      simpa only [dite_eq_right hc] using ih.cons a
  | @cons_cons _ _ a _ ih =>
    by_cases hc : contains_function a = true
    · rwa [without_functions, dite_eq_left hc, without_functions, dite_eq_left hc]
    · rw [without_functions, dite_eq_right hc, without_functions, dite_eq_right hc]
      exact ih.cons_cons a

/-- Lists without some elements of lists that the semantics finds distinct are distinct. -/
theorem distinct_sublist (hO : O.Sound) {P : Program} {fuel : Int} {xs ys : List Value}
    (hs : ys.Sublist xs) (h : distinct_values O P fuel xs = .Ok true) :
    distinct_values O P fuel ys = .Ok true := by
  have hc : ∀ {v : Value} {xs ys : List Value}, ys.Sublist xs →
      O.set_contains P fuel xs v = .Ok false → O.set_contains P fuel ys v = .Ok false := by
    intro v xs ys hs
    induction hs with
    | slnil => exact id
    | @cons l1 l2 a _ ih =>
      intro h
      rw [hO.set_contains] at h
      simp only at h
      split at h
      · split at h
        · cases h
        · exact ih h
      · cases h
      · cases h
    | @cons_cons l1 l2 a _ ih =>
      intro h
      rw [hO.set_contains] at h ⊢
      simp only at h ⊢
      split at h
      · split at h
        · cases h
        · next hbf => simpa [hbf] using ih h
      · cases h
      · cases h
  induction hs with
  | slnil => exact h
  | @cons l1 l2 a _ ih =>
    refine ih ?_
    unfold distinct_values at h
    split at h
    · exact h
    · split at h
      · split at h
        · cases h
        · exact h
      · cases h
      · cases h
  | @cons_cons l1 l2 a hs ih =>
    unfold distinct_values at h ⊢
    split at h
    · next hcl => rw [dite_eq_left hcl]; exact ih h
    · next hcl =>
      rw [dite_eq_right hcl]
      split at h
      · next b hb =>
        split at h
        · cases h
        · next hbf =>
          have : b = false := by simpa using hbf
          subst this
          rw [hc (without_functions_sublist hs) hb]
          simpa using ih h
      · cases h
      · cases h

/-- The subsets of a lowered set are lowerings of sets of the type. -/
theorem set_sub_typed (hO : O.Sound) (hTW : O.Answered) {P : Program}
    {E : Env} {A : Option Ty} {k : LK} {U : Ty} {v : Value} {B : Ty} {xs' : List Value}
    (h : LTyped O P K C E (.mset A k) (.SetType U) v (.SetV B xs'))
    (hc : VK K C (.mset A k) v (.SetV B xs') CT) (p : Value → Bool) :
    ∃ u, (LTyped O P K C E (.mset A k) (.SetType U) u (.SetV B (xs'.filter p)) ∧
      VK K C (.mset A k) u (.SetV B (xs'.filter p)) CT) ∧
      ∀ rep cs ss, Part rep cs ss E (.SetType U) v E (.SetType U) u := by
  classical
  obtain ⟨b, xs, rfl, hb, hxs, f, hd⟩ := (has_type_set hO hTW).mp h.1
  let ys := xs.filter fun x => decide (∃ x' ∈ xs'.filter p, VK K C k x x' CT)
  have hs : ys.Sublist xs := List.filter_sublist
  have hv : VK K C (.mset A k) (.SetV b ys) (.SetV B (xs'.filter p)) CT := by
    refine ⟨fun x hx => by simpa using (List.mem_filter.mp hx).2, fun x' hx' => ?_⟩
    obtain ⟨x, hx, hr⟩ := hc.2 x' (List.mem_filter.mp hx').1
    exact ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true ⟨x', hx', hr⟩⟩, hr⟩
  exact ⟨.SetV b ys, ⟨⟨(has_type_set hO hTW).mpr ⟨b, ys, rfl, hb,
    fun x hx => hxs x (hs.subset hx), f, distinct_sublist hO hs hd⟩, vk_all hv⟩, hv⟩,
    fun _ _ _ => .subset hs⟩

/-- The default and the values that keys find in a lowered map are lowerings of values of the
types, and, where a value has one lowering, so are the keys that find another than the default. -/
theorem map_typed (hO : O.Sound) (hTW : O.Answered) {P : Program}
    {E : Env} {A B : Option Ty} {k w : LK} {U W : Ty} {v : Value} {A' B' : Ty}
    {es : List MapEntry} {d : Value}
    (h : LTyped O P K C E (.mmap A B k w) (.MapType U W) v (.MapV A' B' es d))
    (hc : VK K C (.mmap A B k w) v (.MapV A' B' es d) CT) :
    (tabAt A k = none → ∃ u, (LTyped O P K C E w W u d ∧ VK K C w u d CT) ∧
        ∀ rep cs ss, Part rep cs ss E (.MapType U W) v E W u) ∧
      ∀ a ∈ entryKeys es, (tabAt A k = none →
          ∃ u, (LTyped O P K C E w W u (mget es d a) ∧ VK K C w u (mget es d a) CT) ∧
          ∀ rep cs ss, Part rep cs ss E (.MapType U W) v E W u) ∧
        (tabAt A k = none → FnD (fun x x' => VK K C w x x' CT) → canonD (mget es d a) ≠ canonD d →
          ∃ u, (LTyped O P K C E k U u a ∧ VK K C k u a CT) ∧
            ∀ rep cs ss, Part rep cs ss E (.MapType U W) v E U u) := by
  obtain ⟨kt, vt, xs, d0, rfl, -, -, hd, hxs, -⟩ := (has_type_map hO hTW).mp h.1
  obtain ⟨_, hr0, hc⟩ := hc
  cases hr0 with
  | leaf h => simp [isLeaf] at h
  | map hes hd0 =>
  obtain ⟨-, hc⟩ := hc
  have hd' := fun ht => vk_rep.mpr ⟨_, hd0, mapLooks_default ht hc⟩
  refine ⟨fun ht => ⟨d0, ⟨⟨hd, vk_all (hd' ht)⟩, hd' ht⟩, fun _ _ _ => .default⟩, fun a ha => ?_⟩
  suffices H : tabAt A k = none → (∃ u, (LTyped O P K C E w W u (mget es d a) ∧
      VK K C w u (mget es d a) CT) ∧
        ∀ rep cs ss, Part rep cs ss E (.MapType U W) (.MapV kt vt xs d0) E W u) ∧
      (FnD (fun x x' => VK K C w x x' CT) → canonD (mget es d a) ≠ canonD d →
        ∃ u, (LTyped O P K C E k U u a ∧ VK K C k u a CT) ∧
          ∀ rep cs ss, Part rep cs ss E (.MapType U W) (.MapV kt vt xs d0) E U u) from
    ⟨fun ht => (H ht).1, fun ht => (H ht).2⟩
  intro ht0
  obtain ⟨u, -, hk, hv⟩ := mapLooks_look hc a ha (.inl ht0)
  rcases mget_mem _ _ u with he | ⟨b', hb', he⟩
  · rw [he] at hv
    have hv := vk_rep.mpr ⟨_, hd0, hv⟩
    exact ⟨⟨d0, ⟨⟨hd, vk_all hv⟩, hv⟩, fun _ _ _ => .default⟩, fun hf hn => absurd (hf _ _ _ hv (hd' ht0)) hn⟩
  · obtain ⟨b, w0, hb, hbr, hwr⟩ := repVE_mem hes hb'
    have hk' := vk_rep.mpr ⟨_, hbr, Own.vk_leftD k _ _ _ hk he.symm⟩
    have hv := vk_rep.mpr ⟨_, hwr, hv⟩
    exact ⟨⟨_, ⟨⟨(hxs _ _ hb).2, vk_all hv⟩, hv⟩, fun _ _ _ => .value hb⟩,
      fun _ _ => ⟨b, ⟨⟨(hxs _ _ hb).1, vk_all hk'⟩, hk'⟩, fun _ _ _ => .key hb⟩⟩

/-- At a table, what each key of the table finds in the lowered map is a lowering of a value of the
type of the values. -/
theorem map_typed_tab (hO : O.Sound) (hTW : O.Answered) {P : Program}
    {E : Env} {A B : Option Ty} {k w : LK} {U W : Ty} {v : Value} {A' B' : Ty}
    {es : List MapEntry} {d : Value} {L : List Value} (hL : tabAt A k = some L)
    (h : LTyped O P K C E (.mmap A B k w) (.MapType U W) v (.MapV A' B' es d))
    (hc : VK K C (.mmap A B k w) v (.MapV A' B' es d) CT) :
    ∀ a' ∈ L, ∃ u, (LTyped O P K C E w W u (mgetK es d a') ∧ VK K C w u (mgetK es d a') CT) ∧
      ∀ rep cs ss, Part rep cs ss E (.MapType U W) v E W u := by
  obtain ⟨kt, vt, xs, d0, rfl, -, -, hd, hxs, -⟩ := (has_type_map hO hTW).mp h.1
  obtain ⟨_, hr0, hc⟩ := hc
  cases hr0 with
  | leaf h => simp [isLeaf] at h
  | map hes hd0 =>
  obtain ⟨-, hc⟩ := hc
  intro a' ha
  obtain ⟨u, -, -, hv⟩ := ((mapLooks_some hL).mp hc).1 a' ha
  rcases mget_mem _ _ u with he | ⟨b', hb', he⟩
  · rw [he] at hv
    have hv := vk_rep.mpr ⟨_, hd0, hv⟩
    exact ⟨d0, ⟨⟨hd, vk_all hv⟩, hv⟩, fun _ _ _ => .default⟩
  · obtain ⟨b, w0, hb, -, hwr⟩ := repVE_mem hes hb'
    have hv := vk_rep.mpr ⟨_, hwr, hv⟩
    exact ⟨_, ⟨⟨(hxs _ _ hb).2, vk_all hv⟩, hv⟩, fun _ _ _ => .value hb⟩

/-- The select of a map at a key is the lookup of its SMT entries. -/
theorem eval_select_lookup (hD : DataOk D) {t m : SmtTerm} {A B : Ty} {A' B' : Ty} {es : List MapEntry}
    {d : Value} (hm : __smtx_model_eval M m = trV D (.MapV A' B' es d))
    (hv : HasV D (.MapV A' B' es d) (.MapType A B))
    (ht : finKey (trT D A) = true → __smtx_typeof_value (__smtx_model_eval M t) = trT D A) :
    __smtx_model_eval M (.select m t) =
      lookupE (trV D d) (__smtx_model_eval M t) (trEs D es) := by
  obtain ⟨_, _, _, _, he, hAe, -, hA, hB, hkA, hd, hes⟩ := hasV_map hv
  cases he
  rw [__smtx_model_eval.eq_def]
  simp only
  rcases hkA with hkA | hkF
  swap
  · rw [hm]
    simp only [trV, hAe]
    have hdo := agrees_trV hD M.usortDom d B hd
    have hxc := entries_canonical hD M.usortDom hes
    rw [mapV_fin hkF.1, hdo.1]
    exact select_tableOf M.usortDom (default_table_canonical M.usortDom hkF.1 hkF.2)
      (fun x _ => lookupE_ok (P := fun v => __smtx_value_canonical M.usortDom v = true) hdo.2
        fun p hp => (hxc p hp).2)
      (mem_keysOf hkF.1 (ht hkF.1))
  rw [hm, trV, hAe, mapV_inf hkA.finKey]
  have hc := (agrees_trV hD M.usortDom _ _ hv).2
  rw [trV] at hc
  simp only [__smtx_value_canonical] at hc
  refine select_eq M.usortDom _ _ ?_ _ ?_ _
  · have hd1 := agrees_trV hD M.usortDom _ _
      (show HasV D (.MapV A' B' [] d) (.MapType A B) by
        simp only [HasV] at hv ⊢
        exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, trivial⟩)
    simpa only [trV, trEs, hAe, mapV_inf hkA.finKey, mapOf, __smtx_value_canonical] using hd1.2
  · intro e he
    rw [trEs_eq] at he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact ⟨(agrees_trV hD M.usortDom _ _ (hes e0 he0).1).2,
      (agrees_trV hD M.usortDom _ _ (hes e0 he0).2).2⟩

/-- The select of a map over the keys of a Boolean or bit-vector type is the lookup of its normal
form at the tag key that the key evaluates to. -/
theorem eval_select_tab (hD : DataOk D) {t m : SmtTerm} {A B : Ty} {A' B' : Ty} {es : List MapEntry}
    {d : Value} (hm : __smtx_model_eval M m = trV D (.MapV A' B' es d))
    (hv : HasV D (.MapV A' B' es d) (.MapType A B)) (hT : finTag A = true)
    (ht : __smtx_typeof_value (__smtx_model_eval M t) = trT D A) :
    ∃ a' ∈ tagKeys A, trV D a' = __smtx_model_eval M t ∧
      __smtx_model_eval M (.select m t) = trV D (mgetK es d a') ∧ HasV D (mgetK es d a') B := by
  have hE := (Inox.Joined.hasV_eqTys hv).1
  obtain ⟨_, _, _, _, he, -, -, hA, -, -, hd, hes⟩ := hasV_map hv
  cases he
  obtain ⟨a', ha', hta⟩ := Inox.Joined.tagKeys_onto hA hT ht
  have hsel := eval_select_lookup (t := t) hD hm hv fun _ => ht
  have hg := Inox.Joined.getE_clsK_eq (d := d) hD hE (fun e he => (hes e he).1)
    (Inox.Joined.hasV_tagKeys hA ha')
  refine ⟨a', ha', hta, ?_, ?_⟩
  · rw [hsel, ← hta, ← trV_getE, hg]; rfl
  · have := (getE_props (k := a') hd hes A' B').1
    rw [hg] at this
    exact this

/-- The value of a map at a key is its default or that which one of its keys finds. -/
theorem eval_select (hD : DataOk D) {t m : SmtTerm} {A B : Ty} {A' B' : Ty} {es : List MapEntry}
    {d : Value} (hm : __smtx_model_eval M m = trV D (.MapV A' B' es d))
    (hv : HasV D (.MapV A' B' es d) (.MapType A B))
    (ht : finKey (trT D A) = true → __smtx_typeof_value (__smtx_model_eval M t) = trT D A) :
    ∃ w, __smtx_model_eval M (.select m t) = trV D w ∧ HasV D w B ∧
      (w = d ∨ ∃ a ∈ entryKeys es, w = mget es d a ∧ HasV D a A ∧
        trV D a = __smtx_model_eval M t) := by
  have hE := (Inox.Joined.hasV_eqTys hv).1
  obtain ⟨_, _, _, _, he, hAe, -, hA, hB, hkA, hd, hes⟩ := hasV_map hv
  cases he
  have hsel := eval_select_lookup (t := t) hD hm hv ht
  rw [hsel]
  suffices h : ∃ w, lookupE (trV D d) (__smtx_model_eval M t) (trEs D es) = trV D w ∧
      HasV D w B ∧ (w = d ∨ ∃ e ∈ es, w = getE D d (entKey e) es ∧
        trV D (entKey e) = __smtx_model_eval M t) by
    obtain ⟨w, h1, h2, h3⟩ := h
    refine ⟨w, h1, h2, h3.imp_right fun ⟨e, he, h4, h5⟩ => ⟨entKey e, ?_, ?_, (hes e he).1, h5⟩⟩
    · obtain ⟨a, b⟩ := e; exact mem_entryKeys he
    · rw [h4, Inox.Joined.getE_mget hD hE (fun e he => (hes e he).1) (hes e he).1
        (Inox.Joined.noFin_keys hv) (Inox.Joined.noFin_keys hv e he)]
  clear hsel hm hv
  induction es with
  | nil => exact ⟨d, by simp [trEs, lookupE], hd, .inl rfl⟩
  | cons e es ih =>
    obtain ⟨w, hw, hwB, hor⟩ := ih fun e' he' => hes e' (.tail _ he')
    by_cases hk : trV D (entKey e) = __smtx_model_eval M t
    · refine ⟨entVal e, ?_, (hes e (.head _)).2, .inr ⟨e, .head _, by simp [getE], hk⟩⟩
      rw [trEs_eq]
      simp [lookupE, hk]
    · refine ⟨w, ?_, hwB, hor.imp_right fun ⟨e', he', h, h'⟩ => ⟨e', .tail _ he', ?_, h'⟩⟩
      swap
      · simp only [getE, h', hk, ite_false, h]
      rw [trEs_eq] at hw ⊢
      simpa [lookupE, hk] using hw

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c c0 s : Id} {fs : List Param},
    lookup_ctor cs c = .Ok (.Constructor c0 s fs) → c0 = c ∧ Constructor.Constructor c0 s fs ∈ cs
  | [], _, _, _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s' fs' :: cs, c, c0, s, fs, h => by
    unfold lookup_ctor at h
    simp only at h
    split at h
    · next hcd =>
      cases h
      exact ⟨hcd.symm, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := lookup_ctor_mem h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem lTypedPs_length {P : Program} : ∀ {ps : List Param} {E : Env} {ks : List LK}
    {vs vs' : List Value}, LTypedPs O P K C E ks ps vs vs' → vs.length = ps.length
  | [], _, ks, vs, vs', h => by
    cases ks <;> cases vs <;> cases vs' <;> simp_all [LTypedPs]
  | .Param _ _ :: ps, _, ks, vs, vs', h => by
    cases ks <;> cases vs <;> cases vs' <;> simp only [LTypedPs] at h
    simp [lTypedPs_length h.2]

/-- The values of a datatype of one constructor are constructed by it. -/
theorem onlyCtor_tester (hD : DataOk D) {a : Id} {s : native_String} {dd : SmtDatatypeDecl}
    {i : Nat} (h : onlyCtor D a s dd i = true) {w : Value} (hw : HasV D w (.ADTType a [])) :
    __smtx_model_eval_dt_tester s dd i (trV D w) = .Boolean true := by
  simp only [onlyCtor, Option.any_eq_true] at h
  obtain ⟨d, hd, h⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hn, hl⟩, rfl⟩ := h
  obtain ⟨hdm, rfl, rfl⟩ := dataOfSort_spec hd
  obtain ⟨c, vs, d', i', fs, rfl, hc, hn', -⟩ := hasV_data hw
  obtain ⟨hd', hi'⟩ := findCtor_spec hc
  have hdd : d' = d := data_eq_of_name hD.nodup hd' hdm (hn'.trans hn.symm)
  subst hdd
  have : i' = 0 := by
    have := (List.getElem?_eq_some_iff.mp hi').1
    omega
  subst this
  exact eval_tester_ctor hc

variable (hO : O.Sound) (hTW : O.Answered) (hD : DataOk D)
  (hR : C.RepTyped O (.Program fns cs ss is fe ft))
  (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
include hO hTW hD hR hK

/-- Each step from a term that holds a value of its type of which `Q` holds is one, unless one of its
conditions holds, where `Q` holds of the parts of the values that it holds of. -/
theorem partSteps_soundAt {Q : Env → Ty → Value → Prop}
    (hQ : ∀ {E T v E' T' v'}, Part C.rep cs ss E T v E' T' v' → Q E T v → Q E' T' v') (hty : LogosTyping) (hwf : model_wf M) {sc : Scan}
    (hdefs : DefsOk M sc.defs) (hdf : DfltsOk M sc.dflts) (hfo : FoCtors sc.fo K.kinds)
    (hKA : AnyFields K) {r : TRef}
    (hr : RefHoldAt D O (.Program fns cs ss is fe ft) K C CT M Q r) :
    GHoldAt D O (.Program fns cs ss is fe ft) K C CT M Q (partSteps D cs ss K sc r) := by
  obtain ⟨tenv, ctx, z, k, T, A⟩ := r
  obtain ⟨bs, hc, v, w, ⟨he, hA, hT, hV⟩, hq⟩ := hr
  simp only at hc he hA hT hV hq
  intro G r' hm
  unfold partSteps at hm
  simp only at hm
  split at hm
  · -- a refinement
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact .inr ⟨bs, hc, v, w, ⟨he, hA, (typed_unfold hO hTW hR hT).1, hV⟩, hQ .base hq⟩
  · -- a tuple
    next Ts =>
    obtain ⟨r0, hr0, heq⟩ := List.mem_map.mp hm
    cases heq
    unfold tupleRefs at hr0
    simp only at hr0
    split at hr0
    · next As s dd hTT =>
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hr0
      split at hj
      · next T A k' hTj hAj hkj =>
        cases hj
        obtain ⟨vs, vs', rfl, hw, hl⟩ := typed_unfold hO hTW hR hT
        obtain ⟨_, rfl, hvs⟩ := hasV_tuple hA
        cases tupOf_tupleV hw
        have hks := vk_comps hV
        rw [lTypedL_length hl] at hl hks
        obtain ⟨v1, v1', hv', hv1, h1⟩ := lTypedL_get hl hks hkj hTj
        exact .inr ⟨bs, hc, v1, v1', ⟨eval_tupSel hD he hA hTT hv', forall₂_getElem? hvs hv' hAj,
          h1⟩, hQ (.tuple hTj hv1) hq⟩
      · cases hj
    · cases hr0
  · -- a dependent tuple
    next ps U =>
    obtain ⟨r0, hr0, heq⟩ := List.mem_map.mp hm
    cases heq
    unfold sigmaRefs at hr0
    simp only at hr0
    split at hr0
    · next As s dd hTT =>
      obtain ⟨vs, vs', rfl, hw, hl⟩ := typed_unfold hO hTW hR hT
      obtain ⟨_, rfl, hvs⟩ := hasV_tuple hA
      cases tupOf_tupleV hw
      obtain ⟨hl, hlen⟩ := lTypedPs_of_sigma hl
      have hks := vk_comps hV
      rw [hlen] at hl hks
      obtain ⟨bs', hc', u, u', hu, hp⟩ := paramRefs_sound hl hks hc (fun i w A hw hAi => by
        rw [Nat.zero_add] at hAi ⊢
        exact ⟨eval_tupSel hD he hA hTT hw, forall₂_getElem? hvs hw hAi⟩) _ hr0
      exact .inr ⟨bs', hc', u, u', hu, hQ (.sigma hp) hq⟩
    · cases hr0
  · -- a set
    next U =>
    split at hm
    · next A' _ _ =>
      rcases List.mem_append.mp hm with hm | hm
      swap
      · -- a subset
        obtain ⟨⟨G', S, a⟩, hGS, hm⟩ := List.mem_filterMap.mp hm
        obtain ⟨t, -, hGS⟩ := List.mem_flatMap.mp hGS
        split at hm
        · next haz =>
          cases hm
          simp only at haz
          subst haz
          refine (subsOf_sound hty hwf hGS).imp_right fun ⟨A1, ws, ws', heS, hea, hws, hsub⟩ => ?_
          obtain ⟨B, xs', rfl, hB, hAF, hxs⟩ := hasV_set hA
          classical
          obtain ⟨u, ⟨hu, huV⟩, hp⟩ := set_sub_typed hO hTW hT hV
            fun x => decide (trV D x ∈ ws)
          have hz := he
          rw [hea] at hz
          have hA1 : A1 = trT D A' := by
            have h1 := (agrees_trV hD M.usortDom _ _ hA).1
            rw [← hz, __smtx_typeof_value, setOf_typeof A1 ws' fun w hw => (hws w hw).2] at h1
            simpa [trT, __smtx_map_to_set_type] using h1
          have hcx : ∀ w ∈ xs'.map (trV D), __smtx_value_canonical M.usortDom w = true := by
            intro w hw
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
            exact (agrees_trV hD M.usortDom _ _ (hxs y hy)).2
          have hBA : trT D (erase B) = A1 := by rw [hB, hA1]
          rw [trV, trVl_eq, hBA] at hz
          have hmem := setOf_inj M.usortDom A1 (fun w hw => (hws w hw).1) hcx (by simpa using hz)
          refine ⟨bs, hc, u, .SetV B (xs'.filter fun x => decide (trV D x ∈ ws)), ⟨?_, ?_, hu, huV⟩,
            hQ (hp _ _ _) hq⟩
          · rw [heS, trV, trVl_eq, hBA]
            congr 1
            refine setOf_ext M.usortDom A1 (fun w hw => (hws w (hsub w hw)).1)
              (fun w hw => ?_) fun w => ?_
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
              exact hcx _ (List.mem_map_of_mem (List.mem_filter.mp hy).1)
            simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
            constructor
            · intro hw
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((hmem w).mp (hsub w hw))
              exact ⟨y, ⟨hy, hw⟩, rfl⟩
            · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
          · simp only [HasV] at hA ⊢
            exact ⟨hA.1, hA.2.1, hasVall_iff.mpr fun x hx =>
              hasVall_iff.mp hA.2.2 x (List.mem_filter.mp hx).1⟩
        · cases hm
      obtain ⟨⟨g, a⟩, hga, heq⟩ := List.mem_map.mp hm
      cases heq
      by_cases hg : __smtx_model_eval M g = .Boolean true
      · exact .inl ⟨g, List.mem_singleton_self _, hg⟩
      right
      obtain ⟨B, xs', rfl, -, -, hxs⟩ := hasV_set hA
      have hz := he
      rw [trV] at hz
      have hl := setMembers_sound hty hwf hdefs hz hga hg
      rw [setOf_lookup M.usortDom _ _ _ (fun x hx => by
        rw [trVl_eq] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (agrees_trV hD M.usortDom _ _ (hxs y hy)).2)] at hl
      simp only [SmtValue.Boolean.injEq, decide_eq_true_eq, trVl_eq] at hl
      obtain ⟨w', hw', hea⟩ := List.mem_map.mp hl
      obtain ⟨u, hu, hp⟩ := set_elems_typed hO hTW hT hV w' hw'
      exact ⟨bs, hc, u, w', ⟨hea.symm, hxs w' hw', hu⟩, hQ (hp _ _ _) hq⟩
    · cases hm
  · -- a map
    next U W =>
    split at hm
    · next A' B A0 _ kk w' =>
      obtain ⟨A1, B1, es, d, rfl, hA1, -, hFA, -, -, hdB, hesB⟩ := hasV_map hA
      obtain ⟨hdu, hes⟩ := map_typed hO hTW hT hV
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨⟨m, t⟩, -, hmt⟩ := List.mem_filterMap.mp hm
        split at hmt
        · next hmz =>
          cases hmt
          obtain ⟨hmz, hkt, htab⟩ := hmz
          simp only at hmz
          subst hmz
          cases hL : tabAt A0 kk with
          | none =>
            obtain ⟨u, hu, hp⟩ := hdu hL
            obtain ⟨w', hw', hwB, hor⟩ := eval_select (t := t) hD he hA (keyTyped_eval hty hwf hkt)
            rcases hor with rfl | ⟨e, hee, rfl, -, -⟩
            · exact .inr ⟨bs, hc, u, _, ⟨hw', hwB, hu⟩, hQ (hp _ _ _) hq⟩
            · obtain ⟨u, hu, hp⟩ := (hes e hee).1 hL
              exact .inr ⟨bs, hc, u, _, ⟨hw', hwB, hu⟩, hQ (hp _ _ _) hq⟩
          | some L =>
            have hB : tabAtB A0 kk = true := by
              simp only [tabAt] at hL; split at hL <;> simp_all
            have h0 := htab.resolve_left (by simp [hB])
            obtain ⟨hLk, hfT⟩ := tabTyB_spec h0
            have hLL : L = tagKeys A' := by
              simp only [tabAt, hB, ite_true, Option.some.injEq] at hL; rw [← hL, hLk]
            have hfk : finKey (trT D A') = true := finKey_of_tabTyB h0
            obtain ⟨a', ha', -, hw', hwB⟩ :=
              eval_select_tab (t := t) hD he hA hfT (keyTyped_eval hty hwf hkt hfk)
            obtain ⟨u, hu, hp⟩ := map_typed_tab hO hTW hL hT hV a' (hLL ▸ ha')
            exact .inr ⟨bs, hc, u, _, ⟨hw', hwB, hu⟩, hQ (hp _ _ _) hq⟩
        · cases hmt
      · obtain ⟨⟨m, d'⟩, hmd, hm⟩ := List.mem_flatMap.mp hm
        split at hm
        · next hmz =>
          obtain ⟨hmz, hnf, hnt⟩ := hmz
          simp only at hmz
          subst hmz
          have hL : tabAt A0 kk = none := by simp [tabAt, hnt]
          obtain ⟨u, hu, hp⟩ := hdu hL
          have hz := he
          rw [trV, hA1, mapV_inf hnf] at hz
          have hd' := hdf _ hmd _ hz
          rw [mapOf_default] at hd'
          simp only at hd'
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm
            exact .inr ⟨bs, hc, u, d, ⟨hd', hdB, hu⟩, hQ (hp _ _ _) hq⟩
          · split at hm
            swap
            · cases hm
            next hfk =>
            have hf : FnD (fun x x' => VK K C w' x x' CT) := vk_fnD hK hfo hfk
            obtain ⟨⟨m', t⟩, -, hmt⟩ := List.mem_filterMap.mp hm
            split at hmt
            · next hmz =>
              cases hmt
              obtain ⟨hmz, hkt⟩ := hmz
              simp only at hmz
              subst hmz
              obtain ⟨w', hw', hwB, hor⟩ := eval_select (t := t) hD he hA (keyTyped_eval hty hwf hkt)
              by_cases hwd : trV D w' = trV D d
              · refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
                show __smtx_model_eval_eq _ _ = _
                rw [hw', hd', hwd]
                exact Inox.Fresh.eval_eq_self _
              · rcases hor with rfl | ⟨a, ha, rfl, haA, hkt⟩
                · exact absurd rfl hwd
                · obtain ⟨u, hu, hp⟩ := (hes a ha).2 hL hf fun h =>
                    hwd (Inox.Joined.trV_eq_of_canonD_eq hD (Inox.Joined.hasV_eqTys hA).2 hwB hdB h)
                  exact .inr ⟨bs, hc, u, _, ⟨hkt.symm, haA, hu⟩, hQ (hp _ _ _) hq⟩
            · cases hmt
        · cases hm
    · cases hm
  · -- a datatype
    next sI args =>
    split at hm
    · next a =>
      obtain ⟨⟨⟨s, dd, i⟩, t⟩, -, hm⟩ := List.mem_flatMap.mp hm
      split at hm
      · obtain ⟨r0, hr0, heq⟩ := List.mem_map.mp hm
        cases heq
        by_cases hg : onlyCtor D a s dd i = false ∧
            __smtx_model_eval M (.not (.Apply (.DtTester s dd i) z)) = .Boolean true
        · exact .inl ⟨_, by rw [hg.1]; exact List.mem_singleton_self _, hg.2⟩
        right
        have htst : __smtx_model_eval_dt_tester s dd i (trV D w) = .Boolean true := by
          cases hon : onlyCtor D a s dd i
          swap
          · exact onlyCtor_tester hD hon hA
          replace hg : ¬ _ := fun h => hg ⟨hon, h⟩
          have e1 : __smtx_model_eval M (.not (.Apply (.DtTester s dd i) z)) =
              __smtx_model_eval_not (__smtx_model_eval_dt_tester s dd i (trV D w)) := by
            simp only [__smtx_model_eval, he]
          rw [e1] at hg
          unfold __smtx_model_eval_dt_tester at hg ⊢
          revert hg
          cases native_veq _ _ <;> simp [__smtx_model_eval_not, native_not]
        unfold ctorRefs at hr0
        split at hr0
        · next d s0 tparams inv0 eq0 hds hls =>
          split at hr0
          · next c' fs' hci =>
            split at hr0
            · next cn sn fields hcands =>
              split at hr0
              swap
              · cases hr0
              next ks hks0 =>
              obtain ⟨hd, rfl, rfl⟩ := dataOfSort_spec hds
              obtain ⟨c2, vs2, d2, i2, fs2, rfl, hc2, -, hvs⟩ := hasV_data hA
              obtain ⟨c, tps, vs, c1', tps', vs', ks0, c0, fields0, s1, tparams1, inv, eq, rfl, hwe,
                ⟨θ0, hKc, -⟩, hlc, hls', htps, hps, -⟩ := typed_unfold hO hTW hR hT
              cases hwe
              rw [hls] at hls'
              cases hls'
              have hsel := fun j => eval_sel_of_tester (M := M) (j := j) hD hd hc2 hvs htst
              obtain ⟨rfl, rfl, -⟩ := hsel 0
              have hcf := (findCtor_spec hc2).2
              rw [hci] at hcf
              cases hcf
              obtain ⟨rfl, hmem⟩ := lookup_ctor_mem hlc
              -- `K` gives `c'` to one constructor alone, at whichever type arguments
              have hcn := (List.mem_filter.mp
                (hcands ▸ List.mem_singleton_self (Constructor.Constructor cn sn fields))).2
              simp only [Bool.and_eq_true, beq_iff_eq] at hcn
              obtain rfl := hK _ _ _ _ _ hKc hcn.1
              have hin := (List.mem_filter (p := fun (x : Constructor) => match x with
                | .Constructor c s _ =>
                  K c (erase_all (Intended.resolveA tenv args)) == some c' && s == sI)).mpr
                ⟨hmem, by simp [hcn.1]⟩
              rw [hcands] at hin
              simp only [List.mem_singleton, Constructor.Constructor.injEq] at hin
              obtain ⟨-, -, rfl⟩ := hin
              rw [← lTypedPs_length hps] at hks0
              have hks := vk_fieldKinds hfo.1 hKA hV hcn.1 hks0
              replace hps := lTypedPs_of (paramsTyped_of_lTypedPs hps) (vks_all hks)
              suffices h : ∀ j w A, _ → _ → _ by
                obtain ⟨bs', hc', u, u', hu, hp⟩ := paramRefs_sound
                  (tenv := bind_types tparams args tenv) (ctx := []) (bs := []) hps hks trivial h _ hr0
                exact ⟨bs', hc', u, u', hu, hQ (.field hlc hls hp) hq⟩
              intro j w A hw hAj
              rw [Nat.zero_add] at hAj ⊢
              refine ⟨?_, forall₂_getElem? hvs hw hAj⟩
              rw [List.getElem?_map] at hAj
              obtain ⟨⟨f, A1⟩, hfj, -⟩ := Option.map_eq_some_iff.mp hAj
              obtain ⟨v1, hv1, hse⟩ := (hsel j).2.2 f A1 hfj
              rw [hw] at hv1
              cases hv1
              simp only [__smtx_model_eval, he]
              exact hse
            · cases hr0
          · cases hr0
        · cases hr0
      · cases hm
    · cases hm
  · -- a type parameter
    next x =>
    split at hm
    · next y U uenv hl =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have := typed_unfold hO hTW hR hT
      simp only [Unfold, env_types] at this
      rw [hl] at this
      exact .inr ⟨[], trivial, v, w, ⟨he, hA, this, hV⟩, hQ (Part.param (E := .Env tenv bs) hl) hq⟩
    · cases hm
  · cases hm

/-- Each step from a term that holds a value of its type of which `Q` holds is one, unless one of its
conditions holds, where `Q` holds of the parts of the values that it holds of. -/
theorem steps_soundAt {Q : Env → Ty → Value → Prop}
    (hQ : ∀ {E T v E' T' v'}, Part C.rep cs ss E T v E' T' v' → Q E T v → Q E' T' v') (hty : LogosTyping) (hwf : model_wf M) {sc : Scan}
    (hdefs : DefsOk M sc.defs) (hdf : DfltsOk M sc.dflts) (hfo : FoCtors sc.fo K.kinds)
    (hKA : AnyFields K) {r : TRef}
    (hr : RefHoldAt D O (.Program fns cs ss is fe ft) K C CT M Q r) :
    GHoldAt D O (.Program fns cs ss is fe ft) K C CT M Q (steps D cs ss K sc r) := by
  intro G r' hm
  rcases List.mem_append.mp hm with hm | hm
  · exact aliasSteps_soundAt hdefs hr G r' hm
  · exact partSteps_soundAt hO hTW hD hR hK hQ hty hwf hdefs hdf hfo hKA hr G r' hm

/-- Each step from a term that holds a value of its type is one, unless one of its conditions
holds. -/
theorem steps_sound (hty : LogosTyping) (hwf : model_wf M) {sc : Scan}
    (hdefs : DefsOk M sc.defs) (hdf : DfltsOk M sc.dflts) (hfo : FoCtors sc.fo K.kinds)
    (hKA : AnyFields K) {r : TRef}
    (hr : RefHold D O (.Program fns cs ss is fe ft) K C CT M r) :
    GHold D O (.Program fns cs ss is fe ft) K C CT M (steps D cs ss K sc r) :=
  (steps_soundAt hO hTW hD hR hK (fun _ h => h) hty hwf hdefs hdf hfo hKA (refHoldAt_true hr)).hold

end Sound

/-! ## The steps of the steps -/

/-- The type environments `a` and `b` are the same. -/
def tenvBeq : List TypeBinding → List TypeBinding → Bool
  | [], [] => true
  | .TypeBinding x T e :: a, .TypeBinding y U e' :: b =>
    decide (x = y) && tyBeq T U && tenvBeq e e' && tenvBeq a b
  | _, _ => false

theorem tenvBeq_eq : ∀ {a b : List TypeBinding}, tenvBeq a b = true → a = b
  | [], [], _ => rfl
  | .TypeBinding x T e :: a, .TypeBinding y U e' :: b, h => by
    simp only [tenvBeq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hT⟩, he⟩, hab⟩ := h
    rw [tyBeq_eq _ _ hT, tenvBeq_eq he, tenvBeq_eq hab]
  | [], _ :: _, h | _ :: _, [], h => by simp [tenvBeq] at h

/-- The variables `c` and `c'` of a context are the same. -/
def CVar.same (c c' : CVar) : Bool :=
  decide (c.x = c'.x) && LK.eqB c.k c'.k && tyBeq c.T c'.T && tyBeq c.A c'.A &&
    decide (c.t = c'.t)

theorem CVar.same_eq {c c' : CVar} (h : c.same c' = true) : c = c' := by
  cases c; cases c'
  simp only [CVar.same, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨rfl, hk⟩, hT⟩, hA⟩, rfl⟩ := h
  rw [LK.eqB_eq _ _ hk, tyBeq_eq _ _ hT, tyBeq_eq _ _ hA]

/-- The contexts `a` and `b` are the same. -/
def ctxBeq : List CVar → List CVar → Bool
  | [], [] => true
  | c :: a, c' :: b => c.same c' && ctxBeq a b
  | _, _ => false

theorem ctxBeq_eq : ∀ {a b : List CVar}, ctxBeq a b = true → a = b
  | [], [], _ => rfl
  | c :: a, c' :: b, h => by
    simp only [ctxBeq, Bool.and_eq_true] at h
    rw [CVar.same_eq h.1, ctxBeq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [ctxBeq] at h

/-- The typed terms `r` and `r'` are the same. -/
def TRef.same (r r' : TRef) : Bool :=
  decide (r.z = r'.z) && LK.eqB r.k r'.k && tyBeq r.T r'.T && tyBeq r.A r'.A &&
    ctxBeq r.ctx r'.ctx && tenvBeq r.tenv r'.tenv

theorem TRef.same_eq {r r' : TRef} (h : r.same r' = true) : r = r' := by
  cases r; cases r'
  simp only [TRef.same, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, hk⟩, hT⟩, hA⟩, hc⟩, he⟩ := h
  rw [LK.eqB_eq _ _ hk, tyBeq_eq _ _ hT, tyBeq_eq _ _ hA, ctxBeq_eq hc, tenvBeq_eq he]

/-- The elements of `new` whose terms aren't among `seen`, nor before them in `new`, at the same or at
fewer conditions, which say more. -/
def fresh (seen : List (List SmtTerm × TRef)) :
    List (List SmtTerm × TRef) → List (List SmtTerm × TRef)
  | [] => []
  | g :: gs =>
    if seen.any fun g' => g'.2.same g.2 && g'.1.all g.1.contains then fresh seen gs
    else g :: fresh (g :: seen) gs

/-- Equality of terms, true of a term and itself in memory. -/
def termEqPtr (a b : SmtTerm) : Bool := withPtrEq a b (fun _ => decide (a = b)) (by simp)

theorem termEqPtr_eq (a b : SmtTerm) : termEqPtr a b = decide (a = b) := rfl

/-- `ctxBeq`, by `termEqPtr`. -/
def ctxEqPtr : List CVar → List CVar → Bool
  | [], [] => true
  | c :: a, c' :: b => decide (c.x = c'.x) && LK.eqB c.k c'.k && tyBeq c.T c'.T && tyBeq c.A c'.A &&
      termEqPtr c.t c'.t && ctxEqPtr a b
  | _, _ => false

theorem ctxEqPtr_eq : ∀ a b : List CVar, ctxEqPtr a b = ctxBeq a b
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | c :: a, c' :: b => by rw [ctxEqPtr, ctxBeq, ctxEqPtr_eq a b, termEqPtr_eq, CVar.same]

/-- `TRef.same`, by `termEqPtr`. -/
def TRef.samePtr (r r' : TRef) : Bool :=
  termEqPtr r.z r'.z && LK.eqB r.k r'.k && tyBeq r.T r'.T && tyBeq r.A r'.A &&
    ctxEqPtr r.ctx r'.ctx && tenvBeq r.tenv r'.tenv

theorem TRef.samePtr_eq (r r' : TRef) : r.samePtr r' = r.same r' := by
  rw [TRef.samePtr, TRef.same, ctxEqPtr_eq, termEqPtr_eq]

/-- A key of a typed term: the same ones have the same key. -/
def TRef.key (r : TRef) : UInt64 :=
  r.ctx.foldl (fun h c => mixHash h (mixHash (hash c.x) (smtHashD 6 c.t))) (smtHashD 6 r.z)

/-- The typed terms with each key. -/
abbrev KeyMap := Std.HashMap UInt64 (List (List SmtTerm × TRef))

/-- `m` with `g` at its key. -/
def KeyMap.add (m : KeyMap) (g : List SmtTerm × TRef) : KeyMap :=
  m.insert g.2.key (g :: m.getD g.2.key [])

/-- `fresh`, with the terms seen at their keys, so that a term is compared only with those of its
key. -/
def freshM (m : KeyMap) : List (List SmtTerm × TRef) → List (List SmtTerm × TRef)
  | [] => []
  | g :: gs =>
    if (m.getD g.2.key []).any fun g' => g'.2.samePtr g.2 && g'.1.all g.1.contains then freshM m gs
    else g :: freshM (m.add g) gs

theorem KeyMap.add_get {m : KeyMap} {seen : List (List SmtTerm × TRef)}
    (h : ∀ k, m.getD k [] = seen.filter (·.2.key == k)) (g : List SmtTerm × TRef) (k : UInt64) :
    (m.add g).getD k [] = (g :: seen).filter (·.2.key == k) := by
  simp only [KeyMap.add, Std.HashMap.getD_insert, List.filter_cons]
  split
  · next hk => rw [← eq_of_beq hk, h]
  · exact h k

theorem freshM_eq : ∀ (gs : List (List SmtTerm × TRef)) {m : KeyMap}
    {seen : List (List SmtTerm × TRef)}, (∀ k, m.getD k [] = seen.filter (·.2.key == k)) →
    freshM m gs = fresh seen gs
  | [], _, _, _ => rfl
  | g :: gs, m, seen, h => by
    have ha : ((m.getD g.2.key []).any fun g' => g'.2.samePtr g.2 && g'.1.all g.1.contains) =
        seen.any fun g' => g'.2.same g.2 && g'.1.all g.1.contains := by
      rw [h, List.any_filter]
      refine congrArg (List.any seen) (funext fun g' => ?_)
      rw [TRef.samePtr_eq]
      cases hs : g'.2.same g.2
      · simp
      · simp [TRef.same_eq hs]
    simp only [freshM, fresh, ha, freshM_eq gs h, freshM_eq gs (KeyMap.add_get h g)]

/-- `fresh`, with the terms seen at their keys. The equal parts of the terms are made the same in memory
first, where comparing them takes no time. -/
def freshOnce (seen gs : List (List SmtTerm × TRef)) : List (List SmtTerm × TRef) :=
  let p := ShareCommon.shareCommon' (seen, gs)
  freshM (p.1.foldr (fun g m => KeyMap.add m g) ∅) p.2

@[csimp] theorem fresh_eq_once : @fresh = @freshOnce := by
  funext seen gs
  unfold freshOnce ShareCommon.shareCommon'
  refine (freshM_eq gs ?_).symm
  induction seen with
  | nil => intro k; simp
  | cons g seen ih => exact KeyMap.add_get ih g

theorem fresh_sub : ∀ {new seen : List (List SmtTerm × TRef)}, ∀ g ∈ fresh seen new, g ∈ new
  | [], _, g, h => by simp [fresh] at h
  | g0 :: gs, seen, g, h => by
    unfold fresh at h
    split at h
    · exact .tail _ (fresh_sub g h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (fresh_sub g h)

/-- The terms that `n` steps from the terms `front` reach, with those `seen` before. -/
def close (step : TRef → List (List SmtTerm × TRef)) :
    Nat → List (List SmtTerm × TRef) → List (List SmtTerm × TRef) → List (List SmtTerm × TRef)
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, g :: gs =>
    let new := fresh seen ((g :: gs).flatMap fun (G, r) => (step r).map fun (G', r') =>
      ((G' ++ G).eraseDups, r'))
    close step n (seen ++ new) new

/-- What `close` reaches from terms that hold values of their types of which `Q` holds are such terms. -/
theorem close_soundAt [FunTyping] [FunCodes] {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
    {M : SmtModel} {Q : Env → Ty → Value → Prop} {step : TRef → List (List SmtTerm × TRef)}
    (hs : ∀ r, RefHoldAt D O P K C CT M Q r → GHoldAt D O P K C CT M Q (step r)) :
    ∀ (n : Nat) (seen front : List (List SmtTerm × TRef)), GHoldAt D O P K C CT M Q seen →
      GHoldAt D O P K C CT M Q front → GHoldAt D O P K C CT M Q (close step n seen front)
  | 0, _, _, h, _ => h
  | _ + 1, _, [], h, _ => h
  | n + 1, seen, g :: gs, h, hf => by
    have hnew : GHoldAt D O P K C CT M Q (fresh seen ((g :: gs).flatMap fun (G, r) =>
        (step r).map fun (G', r') => ((G' ++ G).eraseDups, r'))) := by
      intro G1 r1 hm
      obtain ⟨⟨G, r⟩, hgr, hm⟩ := List.mem_flatMap.mp (fresh_sub _ hm)
      obtain ⟨⟨G', r'⟩, hr', heq⟩ := List.mem_map.mp hm
      cases heq
      rcases hf G r hgr with ⟨g', hg', ht⟩ | hr
      · exact .inl ⟨g', List.mem_eraseDups.mpr (List.mem_append_right _ hg'), ht⟩
      · rcases hs r hr G' _ hr' with ⟨g', hg', ht⟩ | hr
        · exact .inl ⟨g', List.mem_eraseDups.mpr (List.mem_append_left _ hg'), ht⟩
        · exact .inr hr
    refine close_soundAt hs n _ _ (fun G r hm => ?_) hnew
    rcases List.mem_append.mp hm with hm | hm
    · exact h G r hm
    · exact hnew G r hm

/-- What `close` reaches from terms that hold values of their types are such terms. -/
theorem close_sound [FunTyping] [FunCodes] {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
    {M : SmtModel} {step : TRef → List (List SmtTerm × TRef)}
    (hs : ∀ r, RefHold D O P K C CT M r → GHold D O P K C CT M (step r))
    (n : Nat) (seen front : List (List SmtTerm × TRef)) (h : GHold D O P K C CT M seen)
    (hf : GHold D O P K C CT M front) : GHold D O P K C CT M (close step n seen front) :=
  (close_soundAt (Q := fun _ _ _ => True)
    (fun r hr G r' hm => (hs r hr.hold G r' hm).imp_right refHoldAt_true) n seen front
    (fun G r hm => (h G r hm).imp_right refHoldAt_true)
    fun G r hm => (hf G r hm).imp_right refHoldAt_true).hold

end Inox.TypedTerms
