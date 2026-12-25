/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Admitting
public import Inox.Joined.AdmissibleIff
public import Inox.Joined.TcESubst
public import Inox.Joined.TcvEquiv
public import Inox.Joined.TypedClosures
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
# The lambdas that a program comes to

The semantics admits the closures of the lambdas that its oracle lists for the program
(`O.lambdas P`), each with the types of its free variables. `progLams P` lists those that
evaluating the bodies of the functions of `P` and of its interpretations comes to, and those that
evaluating the bodies of these lambdas comes to: the list is closed (`progLams_closed`). The types
of the variables that `let` binds are those that the type check gives, which don't depend on the
instances of functions that it reads (`tcE_unique`).

The bodies are typed with their type parameters for themselves, under instances of the types that
the program declares (`GTSig`), with the types that `genSig P` declares of uninterpreted functions:
generic bodies call these at type arguments that no interpretation is at. `GenericBodies` says that
all bodies of functions that come to lambdas are typed so.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Bridge (lookup_fun_mem)
open Classical

/-- Consistent instances find the same types as others. -/
theorem instAgree_shadow_sig {P : Program} {S : USig} {GT1 GT2 : List (Callee × List Ty × List Ty × Ty)}
    (h1 : GTSig P S GT1) (h2 : GTSig P S GT2) : InstAgree GT2 (GT1 ++ GT2) := by
  intro k tps Ts U h
  obtain ⟨q2, hq2, hk2, hK2, hr2⟩ := findK_spec h
  cases hf : findK GT1 k tps with
  | none =>
    refine ⟨Ts, U, ?_, rfl, rfl⟩
    unfold findK at h hf ⊢
    rw [Option.map_eq_none_iff] at hf
    rw [List.find?_append, hf, Option.none_or, h]
  | some r1 =>
    obtain ⟨Ts1, U1⟩ := r1
    refine ⟨Ts1, U1, findK_append hf, ?_⟩
    obtain ⟨q1, hq1, hk1, hK1, hr1⟩ := findK_spec hf
    have hz : ∀ (xs : List Id) (pts : List Ty) (r : Ty),
        erase_all (pts.map (esubst fun x => (xs.zip q1.2.1).lookup x)) =
            erase_all (pts.map (esubst fun x => (xs.zip q2.2.1).lookup x)) ∧
          erase (esubst (fun x => (xs.zip q1.2.1).lookup x) r) =
            erase (esubst (fun x => (xs.zip q2.2.1).lookup x) r) := fun xs pts r =>
      ⟨by rw [erases_esubst_zip, hK1, ← hK2, ← erases_esubst_zip],
        by rw [erase_esubst_zip', hK1, ← hK2, ← erase_esubst_zip']⟩
    cases k with
    | DefinedFun g =>
      obtain ⟨_, _, _, _, _, _, hl1, -, e1, e2⟩ := h1.fn hq1 hk1
      obtain ⟨_, _, _, _, _, _, hl2, -, e3, e4⟩ := h2.fn hq2 hk2
      cases hl1.symm.trans hl2
      rw [hr1] at e1 e2; rw [hr2] at e3 e4
      exact ⟨e1.trans ((hz _ _ .UnitType).1.trans e3.symm), e2.trans ((hz _ [] _).2.trans e4.symm)⟩
    | UninterpretedFun f =>
      obtain ⟨-, e1, e2⟩ := h1.unint hq1 hk1
      obtain ⟨-, e3, e4⟩ := h2.unint hq2 hk2
      rw [hr1] at e1 e2; rw [hr2] at e3 e4
      exact ⟨e1.trans ((hz _ _ .UnitType).1.trans e3.symm), e2.trans ((hz _ [] _).2.trans e4.symm)⟩

/-- The type check gives an expression one type, whatever consistent instances it reads. -/
theorem tcE_unique {P : Program} {S : USig} {GT GT' : List (Callee × List Ty × List Ty × Ty)}
    (h : GTSig P S GT) (h' : GTSig P S GT') {σ Γ : List (Id × Ty)} {e : Expr} {T T' : Ty}
    (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hT' : tcE (pCs P) (pSs P) GT' σ Γ e = some T') :
    T = T' := by
  have h1 := tcE_mono (instAgree_append GT GT') e Γ T hT
  rw [tcE_mono (instAgree_shadow_sig h h') e Γ T' hT'] at h1
  exact (Option.some.inj h1).symm

/-- An expression type checks with its type parameters for themselves, in the context `Γ`, under
instances of the types that the program and `S` declare. -/
def Generic (P : Program) (S : USig) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∃ GT T, GTSig P S GT ∧ tcE (pCs P) (pSs P) GT [] Γ e = some T

/-- The type that the type check gives `a`, with some consistent instances of functions. -/
noncomputable def someTy (P : Program) (S : USig) (Γ : List (Id × Ty)) (a : Expr) : Ty :=
  if h : ∃ U GT, GTSig P S GT ∧ tcE (pCs P) (pSs P) GT [] Γ a = some U then h.choose
  else .UnitType

theorem someTy_eq {P : Program} {S : USig} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTSig P S GT) {Γ : List (Id × Ty)} {a : Expr} {U : Ty}
    (h : tcE (pCs P) (pSs P) GT [] Γ a = some U) : someTy P S Γ a = U := by
  have he : ∃ U GT, GTSig P S GT ∧ tcE (pCs P) (pSs P) GT [] Γ a = some U := ⟨U, GT, hGT, h⟩
  unfold someTy
  rw [dite_eq_left he]
  obtain ⟨GT', h1, h2⟩ := he.choose_spec
  exact tcE_unique h1 hGT h2 h

/-- The context of the body of a lambda in the context `Γ`. -/
def lamCtx (ps : List Param) (Γ : List (Id × Ty)) : List (Id × Ty) :=
  (param_ids ps).zip (erase_all (param_types ps)) ++ Γ

/-- The types of the free variables of a lambda in the context `Γ`. -/
def lamFrees (Γ : List (Id × Ty)) (ps : List Param) (b : Expr) : List Param :=
  freeCtx (.Lambda ps b) (eCtx Γ)

/-- The lambdas that evaluating `e` in the context `Γ` comes to, those that evaluating their bodies
in the context of their free variables comes to, and so on, each with its context, for an expression
smaller than the number. -/
noncomputable def lamsOf (P : Program) (S : USig) : Nat → List (Id × Ty) → Expr →
    List (List (Id × Ty) × List Param × Expr)
  | 0, _, _ => []
  | n + 1, Γ, .Lambda ps b => (Γ, ps, b) :: lamsOf P S n (lamCtx ps (ctxL (lamFrees Γ ps b))) b
  | n + 1, Γ, .Let y a c => lamsOf P S n Γ a ++ lamsOf P S n ((y, someTy P S Γ a) :: Γ) c
  | n + 1, Γ, e => (valKids e).flatMap (lamsOf P S n Γ)

theorem sizeOf_valKid {a e : Expr} (h : a ∈ valKids e) : sizeOf a < sizeOf e := by
  have hp : ∀ {es : List ExprPair}, a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) →
      sizeOf a < sizeOf es := by
    intro es h
    obtain ⟨⟨c, d⟩, hm, h⟩ := List.mem_flatMap.1 h
    have := List.sizeOf_lt_of_mem hm
    simp only [ExprPair.ExprPair.sizeOf_spec] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> omega
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals
    simp
    first
      | (rcases h with rfl | rfl | rfl | rfl <;> omega)
      | (have := List.sizeOf_lt_of_mem h; omega)
      | (have := hp h; omega)
      | (rcases h with rfl | h; · omega
         have := List.sizeOf_lt_of_mem h; omega)
      | (rcases h with rfl | h; · omega
         have := hp h; omega)

theorem lamsOf_kid {P : Program} {S : USig} {n : Nat} {Γ : List (Id × Ty)} {a e : Expr} (h : a ∈ valKids e) :
    lamsOf P S n Γ a ⊆ lamsOf P S (n + 1) Γ e := by
  intro x hx
  cases e <;> first
    | exact List.mem_flatMap.2 ⟨a, h, hx⟩
    | simp [valKids] at h

/-- `lamsOf` has the lambdas that evaluating the expression comes to. -/
theorem lamsOf_of_lamIn {P : Program} {S : USig} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTSig P S GT) {Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] Γ e Δ ps b) : ∀ {n : Nat}, sizeOf e < n → (Δ, ps, b) ∈ lamsOf P S n Γ e := by
  induction h with
  | lam => rintro (_ | n) hn
           · omega
           · exact .head _
  | kid ha _ ih =>
    rintro (_ | n) hn
    · omega
    · exact lamsOf_kid ha (ih (by have := sizeOf_valKid ha; omega))
  | letV ha _ ih =>
    rintro (_ | n) hn
    · omega
    · simp only [Expr.Let.sizeOf_spec] at hn
      simp only [lamsOf, someTy_eq hGT ha]
      exact List.mem_append_right _ (ih (by omega))
  | letA _ ih =>
    rintro (_ | n) hn
    · omega
    · simp only [Expr.Let.sizeOf_spec] at hn
      exact List.mem_append_left _ (ih (by omega))

/-- `lamsOf` has all of the lambdas of the bodies of those that it has. -/
theorem lamsOf_body {P : Program} {S : USig} : ∀ {n : Nat} {Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr}, sizeOf e < n → (Δ, ps, b) ∈ lamsOf P S n Γ e →
      ∃ m, sizeOf b < m ∧ lamsOf P S m (lamCtx ps (ctxL (lamFrees Δ ps b))) b ⊆ lamsOf P S n Γ e
  | 0, _, _, _, _, _, hn, _ => by omega
  | n + 1, Γ, Δ, e, ps, b, hn, h => by
    have hk : ∀ {a : Expr}, a ∈ valKids e → (Δ, ps, b) ∈ lamsOf P S n Γ a →
        ∃ m, sizeOf b < m ∧ lamsOf P S m (lamCtx ps (ctxL (lamFrees Δ ps b))) b ⊆ lamsOf P S (n + 1) Γ e := fun ha hm =>
      have ⟨m, h1, h2⟩ := lamsOf_body (by have := sizeOf_valKid ha; omega) hm
      ⟨m, h1, List.Subset.trans h2 (lamsOf_kid ha)⟩
    cases e
    case Lambda qs c =>
      simp only [Expr.Lambda.sizeOf_spec] at hn
      rcases List.mem_cons.1 h with h | h
      · cases h; exact ⟨n, by omega, List.subset_cons_self _ _⟩
      · obtain ⟨m, h1, h2⟩ := lamsOf_body (by omega) h
        exact ⟨m, h1, List.Subset.trans h2 (List.subset_cons_self _ _)⟩
    case Let y a c =>
      simp only [Expr.Let.sizeOf_spec] at hn
      rcases List.mem_append.1 h with h | h
      · obtain ⟨m, h1, h2⟩ := lamsOf_body (by omega) h
        exact ⟨m, h1, List.Subset.trans h2 (List.subset_append_left _ _)⟩
      · obtain ⟨m, h1, h2⟩ := lamsOf_body (by omega) h
        exact ⟨m, h1, List.Subset.trans h2 (List.subset_append_right _ _)⟩
    all_goals
      obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
      exact hk ha hm

/-- The entry of the list of lambdas for a lambda in a context. -/
def lamEntry : List (Id × Ty) × List Param × Expr → LambdaEntry
  | (Δ, ps, b) => .LambdaEntry ps b (lamFrees Δ ps b)

/-- The lambdas that evaluating `e` in the context `Γ` comes to, directly or in the bodies of
others. -/
noncomputable def lamsAll (P : Program) (S : USig) (Γ : List (Id × Ty)) (e : Expr) :
    List (List (Id × Ty) × List Param × Expr) := lamsOf P S (sizeOf e + 1) Γ e

/-- `lamsAll`, of an expression that type checks generically. -/
noncomputable def genLams (P : Program) (S : USig) (Γ : List (Id × Ty)) (e : Expr) :
    List (List (Id × Ty) × List Param × Expr) :=
  if Generic P S Γ e then lamsAll P S Γ e else []

theorem mem_genLams {P : Program} {S : USig} {Γ : List (Id × Ty)} {e : Expr}
    {x : List (Id × Ty) × List Param × Expr} :
    x ∈ genLams P S Γ e ↔ Generic P S Γ e ∧ x ∈ lamsAll P S Γ e := by
  unfold genLams; split <;> simp_all

/-- The lambdas that evaluating the bodies of functions and interpretations of `P` that type check
generically with the types of `S` comes to, directly or in the bodies of others. -/
noncomputable def progLamsWith (P : Program) (S : USig) : List (List (Id × Ty) × List Param × Expr) :=
  (progFuns P).flatMap (fun | .FunDef _ _ ids pts _ body => genLams P S (ids.zip (erase_all pts)) body) ++
    (pIs P).flatMap fun | .Interpretation _ _ ps pts _ body => genLams P S (ps.zip (erase_all pts)) body

/-- The lambdas of `progLamsWith` are those that evaluating some body that type checks generically comes
to. -/
theorem mem_progLamsWith {P : Program} {S : USig} {x : List (Id × Ty) × List Param × Expr} (h : x ∈ progLamsWith P S) :
    ∃ Γ e, Generic P S Γ e ∧ x ∈ lamsAll P S Γ e ∧ genLams P S Γ e ⊆ progLamsWith P S := by
  rcases List.mem_append.1 h with h | h <;> obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 h
  · obtain ⟨_, _, _, _, _, _⟩ := d
    exact ⟨_, _, (mem_genLams.1 hm).1, (mem_genLams.1 hm).2, fun y hy =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hd, hy⟩)⟩
  · obtain ⟨_, _, _, _, _, _⟩ := d
    exact ⟨_, _, (mem_genLams.1 hm).1, (mem_genLams.1 hm).2, fun y hy =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hd, hy⟩)⟩

/-- The lambdas of the functions of a program, which `progLamsWith` lists before those of the
interpretations. -/
noncomputable def funLamsWith (P : Program) (S : USig) : List (List (Id × Ty) × List Param × Expr) :=
  (progFuns P).flatMap fun | .FunDef _ _ ids pts _ body => genLams P S (ids.zip (erase_all pts)) body

/-- The lambdas that `Oracle.listing` lists, and that `LamsListed` asks an oracle to list: those of the
functions of the program, not those of its interpretations. The closures that evaluating the body of
an interpretation makes are admitted by the other case of `value_checks` alone, as closures of pure
lambdas without type bindings (`InterpsPure`). So an interpretation whose body has quantifiers
(`pure_expr`) is outside of the theorems. To list the lambdas of the interpretations too, this is
`progLamsWith`, and the interpretations no longer need to be pure. -/
noncomputable def listedLams (P : Program) (S : USig) : List (List (Id × Ty) × List Param × Expr) :=
  funLamsWith P S

theorem listedLams_sub {P : Program} {S : USig} {x : List (Id × Ty) × List Param × Expr}
    (h : x ∈ listedLams P S) : x ∈ progLamsWith P S :=
  List.mem_append_left _ h

/-- The lambdas of `listedLams` are those that evaluating some body that type checks generically comes
to. -/
theorem mem_listedLams {P : Program} {S : USig} {x : List (Id × Ty) × List Param × Expr}
    (h : x ∈ listedLams P S) :
    ∃ Γ e, Generic P S Γ e ∧ x ∈ lamsAll P S Γ e ∧ genLams P S Γ e ⊆ listedLams P S := by
  obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨_, _, _, _, _, _⟩ := d
  exact ⟨_, _, (mem_genLams.1 hm).1, (mem_genLams.1 hm).2, fun y hy => List.mem_flatMap.2 ⟨_, hd, hy⟩⟩

/-- The interpretations of `P` have pure bodies, without quantifiers, and those whose evaluation comes
to lambdas have parameters of declared types: the closures of these lambdas are admitted as closures
of pure lambdas, without listing them. -/
def InterpsPure (P : Program) : Prop :=
  ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P →
    pure_expr (pSs P) body = true ∧
      ((∃ GT σ Γ Δ ps b, LamIn P GT σ Γ body Δ ps b) → declared_types (pSs P) (erase_all pts) = true)

/-- The fields of the constructors of `P`, the results of its functions, and the results that `S`
declares of the uninterpreted functions are of declared types. So are the types that the type check
gives pure expressions (`type_of_declared`), which the lambdas of closures capture. -/
def TysDeclared (P : Program) (S : USig) : Prop :=
  (∀ c s fl, Constructor.Constructor c s fl ∈ pCs P → declared_params (pSs P) fl = true) ∧
    (∀ nm tparams ids pts r body, FunDef.FunDef nm tparams ids pts r body ∈ progFuns P →
      declared_type (pSs P) r = true) ∧
    ∀ f, declared_type (pSs P) (erase (S f).2.2) = true

/-- The bodies of the functions of `P` whose evaluation comes to lambdas type check generically,
where `S` declares the types of uninterpreted functions, which their interpretations have, and these
lambdas only capture variables of declared types: no closure of one that captures a proposition is
admitted. Where the body of such a lambda comes to lambdas itself, the functions that it calls have results,
and the fields that it selects types, that mention only their own type parameters: the type bindings of a
closure are any, so they may bind an uninterpreted sort, which the variables that hold the results of
functions don't follow, and the lambdas inside may capture these. The program declares its types (`TysDeclared`). -/
def GenericWith (P : Program) (S : USig) : Prop :=
  SigsOk P S ∧ (∀ g nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      (∃ GT σ Γ Δ ps b, LamIn P GT σ Γ body Δ ps b) → Generic P S (ids.zip (erase_all pts)) body) ∧
    (∀ t ∈ listedLams P S, declared_params (pSs P) (lamFrees t.1 t.2.1 t.2.2) = true ∧
      ((∃ GT σ Γ Δ ps b, LamIn P GT σ Γ t.2.2 Δ ps b) → opsE (fnFits P) (sigFits S) (selFits P) t.2.2 = true)) ∧
    TysDeclared P S

/-- The bodies of the functions of `P` whose evaluation comes to lambdas type check generically, for
some types of its uninterpreted functions, which their interpretations have. -/
def GenericBodies (P : Program) : Prop := ∃ S, GenericWith P S

/-- The types of the uninterpreted functions of `P`, by which the bodies of its functions type check
generically if any do. -/
noncomputable def genSig (P : Program) : USig :=
  if h : GenericBodies P then h.choose else fun _ => ([], [], .UnitType)

theorem genSig_spec {P : Program} (h : GenericBodies P) : GenericWith P (genSig P) := by
  unfold genSig
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The lambdas that `Oracle.listing` lists: those that evaluating the bodies of the functions of `P`
that type check generically comes to, directly or in the bodies of others (`listedLams`). -/
noncomputable def progLams (P : Program) : List (List (Id × Ty) × List Param × Expr) :=
  listedLams P (genSig P)

/-- The lambdas of `progLams P` only capture variables of declared types. -/
theorem progLams_declared {P : Program} {S : USig} (hG : GenericWith P S)
    {t : List (Id × Ty) × List Param × Expr} (h : t ∈ listedLams P S) :
    declared_params (pSs P) (lamFrees t.1 t.2.1 t.2.2) = true :=
  (hG.2.2.1 t h).1

/-- The bodies of the lambdas of `progLams P` that come to lambdas themselves call functions, and select
fields, of types that mention only their own type parameters. -/
theorem progLams_ops {P : Program} {S : USig} (hG : GenericWith P S)
    {t : List (Id × Ty) × List Param × Expr} (h : t ∈ listedLams P S)
    (hx : ∃ GT σ Γ Δ ps b, LamIn P GT σ Γ t.2.2 Δ ps b) :
    opsE (fnFits P) (sigFits S) (selFits P) t.2.2 = true :=
  (hG.2.2.1 t h).2 hx

/-- The program declares its types. -/
theorem tysDeclared {P : Program} {S : USig} (hG : GenericWith P S) : TysDeclared P S :=
  hG.2.2.2

theorem progLams_fn {P : Program} {S : USig} (hG : GenericWith P S)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSig P S GT)
    {g nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hg : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body))
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] (ids.zip (erase_all pts)) body Δ ps b) : (Δ, ps, b) ∈ listedLams P S :=
  List.mem_flatMap.2 ⟨_, lookup_fun_mem hg,
    mem_genLams.2 ⟨hG.2.1 _ _ _ _ _ _ _ hg ⟨_, _, _, _, _, _, h⟩, lamsOf_of_lamIn hGT h (Nat.lt_succ_self _)⟩⟩

theorem progLams_interp {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {S : USig}
    (hGT : GTSig P S GT) {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hf : Interpretation.Interpretation f us qs pts r body ∈ pIs P) {T : Ty}
    (hT : tcE (pCs P) (pSs P) GT [] (qs.zip (erase_all pts)) body = some T)
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] (qs.zip (erase_all pts)) body Δ ps b) : (Δ, ps, b) ∈ progLamsWith P S :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hf,
    mem_genLams.2 ⟨⟨GT, T, hGT, hT⟩, lamsOf_of_lamIn hGT h (Nat.lt_succ_self _)⟩⟩)

/-- Evaluating the body of a lambda of `progLams P`, in the context of its free variables, comes to
lambdas of `progLams P` alone. -/
theorem progLams_closed {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {S : USig}
    (hGT : GTSig P S GT) {Δ0 Δ : List (Id × Ty)} {ps0 ps : List Param} {b0 b : Expr}
    (h0 : (Δ0, ps0, b0) ∈ progLamsWith P S)
    (h : LamIn P GT [] (lamCtx ps0 (ctxL (lamFrees Δ0 ps0 b0))) b0 Δ ps b) :
    (Δ, ps, b) ∈ progLamsWith P S := by
  obtain ⟨Γ, e, hg, hm, hs⟩ := mem_progLamsWith h0
  obtain ⟨_, h1, h2⟩ := lamsOf_body (Nat.lt_succ_self _) hm
  exact hs (mem_genLams.2 ⟨hg, h2 (lamsOf_of_lamIn hGT h h1)⟩)

/-- `progLams_closed` for the lambdas that an oracle lists. -/
theorem listedLams_closed {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {S : USig}
    (hGT : GTSig P S GT) {Δ0 Δ : List (Id × Ty)} {ps0 ps : List Param} {b0 b : Expr}
    (h0 : (Δ0, ps0, b0) ∈ listedLams P S)
    (h : LamIn P GT [] (lamCtx ps0 (ctxL (lamFrees Δ0 ps0 b0))) b0 Δ ps b) :
    (Δ, ps, b) ∈ listedLams P S := by
  obtain ⟨Γ, e, hg, hm, hs⟩ := mem_listedLams h0
  obtain ⟨_, h1, h2⟩ := lamsOf_body (Nat.lt_succ_self _) hm
  exact hs (mem_genLams.2 ⟨hg, h2 (lamsOf_of_lamIn hGT h h1)⟩)

/-- The entries of the lambdas that a program comes to. -/
noncomputable def lamEntries (P : Program) : List LambdaEntry := (progLams P).map lamEntry

theorem mem_lambda_iff {ps : List Param} {b : Expr} {ctx : List Param} : ∀ {L : List LambdaEntry},
    mem_lambda ps b ctx L = true ↔ LambdaEntry.LambdaEntry ps b ctx ∈ L
  | [] => by simp [mem_lambda]
  | .LambdaEntry qs c d :: L => by
    simp only [mem_lambda, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
      LambdaEntry.LambdaEntry.injEq, mem_lambda_iff (L := L), and_assoc]

theorem mem_lamEntries {P : Program} {ps : List Param} {b : Expr} {ctx : List Param} :
    mem_lambda ps b ctx (lamEntries P) = true ↔
      ∃ Δ, ctx = lamFrees Δ ps b ∧ (Δ, ps, b) ∈ progLams P := by
  rw [mem_lambda_iff]
  constructor
  · intro h
    obtain ⟨⟨Δ, qs, c⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    exact ⟨Δ, rfl, hm⟩
  · rintro ⟨Δ, rfl, h⟩
    exact List.mem_map.2 ⟨_, h, rfl⟩

/-- The oracle that the theorems about answers are of: it answers as the semantics defines, and admits
the closures of the lambdas that evaluating the bodies of the functions of a program comes to
(`listedLams`), besides those of pure lambdas. It doesn't list the lambdas of the interpretations:
the closures that they make are admitted as closures of pure lambdas only, so the theorems are about
interpretations with pure bodies (`InterpsPure`), without quantifiers. -/
noncomputable def _root_.Inox.Semantics.Oracle.listing : Oracle :=
  admitting (fun _ _ _ => true) lamEntries

section Listing
open Oracle

theorem equivClosed_all : EquivClosed fun _ _ _ => true := fun _ _ _ _ _ => rfl

theorem _root_.Inox.Semantics.Oracle.listing_sound : listing.Sound := admitting_sound equivClosed_all

theorem _root_.Inox.Semantics.Oracle.listing_respects : listing.Respects :=
  admitting_respects equivClosed_all

theorem _root_.Inox.Semantics.Oracle.listing_extCoherent : listing.ExtCoherent :=
  admitting_extCoherent equivClosed_all

theorem _root_.Inox.Semantics.Oracle.listing_typingWF (P : Program) : listing.TypingWF P :=
  admitting_typingWF equivClosed_all fun _ _ => rfl

end Listing

end Inox.Joined
