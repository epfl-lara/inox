/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedEval
public import Inox.Joined.LamsGeneric
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation agrees across programs that differ only in their interpretations

Two programs that have the same functions, constructors, sorts, equality and totality, and differ
only in the interpretations of their uninterpreted functions (`AlikeBut`), evaluate a type-checked
expression, in an environment of values of type-checked closures (`CtxVA`), to the same values
(`eval_interps_iff`), if:

- their interpretations, at arguments of the types that the instances of `GT` give them, have the
  same values (`InterpsAgree`), maybe with more fuel in one of them;
- their oracles answer the questions that evaluation asks alike at such values (`OpsAgree`): the
  comparisons of values (`value_eq`, `set_contains`, `subset`, `bag_get`, `map_get`) and whether the
  propositions that evaluation assumes hold (`assumption_holds`).

Only the first program `P` types the values: the values that evaluation in the second gives are
those that it gives in `P`, so that they are typed there too (`tcva_eval_at`).

The proof is one statement for both directions (`evAgree`): evaluation in `P₁` with the oracle
`O₁` gives values that evaluation in `P₂` with `O₂` eventually gives too (`EvOk`), given that
what both give is typed in `P` (`TypedBy`). It goes by induction on the fuel of `P₁` and on the
size of the expression, as `tcva_step_s` does.
-/

namespace Inox.Joined
open Inox.Semantics

/-- `g` is `r` from some fuel on. -/
def EvIs {α : Type} (g : Int → Result α) (r : Result α) : Prop := ∃ N, ∀ m, N ≤ m → g m = r

theorem EvIs.exists {α : Type} {g : Int → Result α} {r : Result α} (h : EvIs g r) : ∃ m, g m = r :=
  let ⟨N, hN⟩ := h; ⟨N, hN N (Int.le_refl _)⟩

/-- A result that doesn't run out of fuel is eventually what it is, where more fuel never changes a
result but running out of fuel (`Le`). -/
theorem EvIs.of_mono {α : Type} {g : Int → Result α}
    (hg : ∀ n m, n ≤ m → Inox.Bridge.Le (g n) (g m)) {n : Int} (h : g n ≠ .OutOfFuel) :
    EvIs g (g n) :=
  ⟨n, fun m hm => by rcases hg n m hm with h' | h' <;> [exact absurd h' h; exact h']⟩

/-- The program with the interpretations `is`. -/
def withInterps : Program → List Interpretation → Program
  | .Program fs cs ss _ eq ft, is => .Program fs cs ss is eq ft

/-- `Q` has the functions, constructors, sorts, equality and totality of `P`: it differs from `P`
only in its interpretations. -/
def AlikeBut (P Q : Program) : Prop := Q = withInterps P (pIs Q)

theorem AlikeBut.refl (P : Program) : AlikeBut P P := by
  cases P; unfold AlikeBut; rfl

/-- The predicates of the assumptions that the evaluation of `e` may come to, also in the bodies of
its lambdas, are of `Q`. -/
def AsmsOk (Q : Expr → Prop) : Expr → Prop
  | .PropAssume p b => Q p ∧ AsmsOk Q b
  | .Let _ v b => AsmsOk Q v ∧ AsmsOk Q b
  | .Lambda _ b => AsmsOk Q b
  | e => ∀ a, (h : a ∈ valKids e) → AsmsOk Q a
termination_by e => sizeOf e
decreasing_by all_goals first | exact sizeOf_valKid (by assumption) | decreasing_tactic

theorem asmsOk_kid {Q : Expr → Prop} {e a : Expr} (h : AsmsOk Q e) (ha : a ∈ valKids e) :
    AsmsOk Q a := by
  cases e
  case PropAssume p b =>
    simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
    unfold AsmsOk at h; exact h.2
  case Let => simp [valKids] at ha
  case Lambda => simp [valKids] at ha
  all_goals (unfold AsmsOk at h; exact h a ha)

theorem asmsOk_true : ∀ e : Expr, AsmsOk (fun _ => True) e
  | .PropAssume p b => by unfold AsmsOk; exact ⟨trivial, asmsOk_true b⟩
  | .Let _ v b => by unfold AsmsOk; exact ⟨asmsOk_true v, asmsOk_true b⟩
  | .Lambda _ b => by unfold AsmsOk; exact asmsOk_true b
  | e => by
    unfold AsmsOk
    split
    · exact ⟨trivial, asmsOk_true _⟩
    · exact ⟨asmsOk_true _, asmsOk_true _⟩
    · exact asmsOk_true _
    · exact fun a ha => asmsOk_true a
termination_by e => sizeOf e
decreasing_by all_goals first | exact sizeOf_valKid (by assumption) | decreasing_tactic

/-- What an expression of `AsmsOk Q` assumes is of `Q`. -/
theorem AsmsOk.assumed {Q : Expr → Prop} {p e : Expr} (ha : Assumed p e) : AsmsOk Q e → Q p := by
  induction ha with
  | here => intro h; unfold AsmsOk at h; exact h.1
  | kid hk _ ih => exact fun h => ih (asmsOk_kid h hk)
  | letA _ ih => intro h; unfold AsmsOk at h; exact ih h.1
  | letB _ ih => intro h; unfold AsmsOk at h; exact ih h.2
  | lam _ ih => intro h; unfold AsmsOk at h; exact ih h

theorem kid_occ_exprs {x : Id} : ∀ {es : List Expr} {a : Expr}, a ∈ es →
    occurs_free x a = true → occurs_free_exprs x es = true
  | e :: es, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [occurs_free_exprs, h]
    · simp [occurs_free_exprs, kid_occ_exprs ha h]

theorem kid_occ_entries {x : Id} : ∀ {es : List ExprPair} {a : Expr},
    a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) → occurs_free x a = true →
      occurs_free_entries x es = true
  | .ExprPair c d :: es, a, ha, h => by
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · simp [occurs_free_entries, h]
    · simp [occurs_free_entries, h]
    · simp [occurs_free_entries, kid_occ_entries ha h]

/-- The free variables of the subexpressions that evaluation comes to are free in the expression. -/
theorem kid_occurs {x : Id} {e a : Expr} (ha : a ∈ valKids e) (h : occurs_free x a = true) :
    occurs_free x e = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [occurs_free, Bool.or_eq_true] <;>
    first
    | exact .inr (kid_occ_exprs ha h)
    | exact .inl (kid_occ_exprs ha h)
    | exact .inl (kid_occ_entries ha h)
    | exact kid_occ_exprs ha h
    | (rcases ha with rfl | ha
       · simp [h]
       · first
         | simp [kid_occ_exprs ha h]
         | simp [kid_occ_entries ha h])
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp [h])

/-- The interpretations of `P₂`, with the oracle `O₂`, eventually have the results that those of
`P₁` have with `O₁`, but running out of fuel, at arguments of the types of the instances of `GT`
whose bodies type check in `P`. -/
def InterpsAgree (A : Ask) (P : Program) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle) (P₂ : Program) :
    Prop :=
  ∀ GT, GTOk P GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) → ∀ tps0 tenv xs,
    erase_all (O₁.resolve_all tenv tps0) = tps → TCVLA A P (erase_all Ts) xs →
    ∀ n, callInterp O₁ P₁ true n f tps0 tenv xs ≠ .OutOfFuel →
      EvIs (fun m => callInterp O₂ P₂ true m f tps0 tenv xs) (callInterp O₁ P₁ true n f tps0 tenv xs)

/-- `InterpsAgree` at the calls with the fuel `n`. -/
def InterpsAgreeAt (A : Ask) (P : Program) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle)
    (P₂ : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) → ∀ tps0 tenv xs,
    erase_all (O₁.resolve_all tenv tps0) = tps → TCVLA A P (erase_all Ts) xs →
    callInterp O₁ P₁ true n f tps0 tenv xs ≠ .OutOfFuel →
      EvIs (fun m => callInterp O₂ P₂ true m f tps0 tenv xs) (callInterp O₁ P₁ true n f tps0 tenv xs)

theorem InterpsAgree.at {A : Ask} {P P₁ P₂ : Program} {O₁ O₂ : Oracle}
    (h : InterpsAgree A P O₁ P₁ O₂ P₂) (n : Int) : InterpsAgreeAt A P O₁ P₁ O₂ P₂ n :=
  fun GT hGT f tps Ts U hf tps0 tenv xs ht hx => h GT hGT f tps Ts U hf tps0 tenv xs ht hx n

theorem interpsAgree_of_at {A : Ask} {P P₁ P₂ : Program} {O₁ O₂ : Oracle}
    (h : ∀ n, InterpsAgreeAt A P O₁ P₁ O₂ P₂ n) : InterpsAgree A P O₁ P₁ O₂ P₂ :=
  fun GT hGT f tps Ts U hf tps0 tenv xs ht hx n => h n GT hGT f tps Ts U hf tps0 tenv xs ht hx

/-- The oracle `O₂` with the program `P₂` eventually answers the questions that evaluation asks as
`O₁` does with `P₁`, at values of `TCVA A P`, but where `O₁` runs out of fuel: it compares them
alike, and assumes the propositions of `Q` that `O₁` assumes. -/
structure OpsAgree (A : Ask) (P : Program) (Q : Expr → Prop) (O₁ : Oracle) (P₁ : Program)
    (O₂ : Oracle) (P₂ : Program) : Prop where
  resolve : O₁.resolve = O₂.resolve
  resolve_all : O₁.resolve_all = O₂.resolve_all
  value_eq : ∀ T a b, TCVA A P T a → TCVA A P T b → ∀ n, O₁.value_eq P₁ n a b ≠ .OutOfFuel →
    EvIs (fun m => O₂.value_eq P₂ m a b) (O₁.value_eq P₁ n a b)
  set_contains : ∀ T xs a, (∀ x ∈ xs, TCVA A P T x) → TCVA A P T a →
    ∀ n, O₁.set_contains P₁ n xs a ≠ .OutOfFuel →
      EvIs (fun m => O₂.set_contains P₂ m xs a) (O₁.set_contains P₁ n xs a)
  subset : ∀ T xs ys, (∀ x ∈ xs, TCVA A P T x) → (∀ y ∈ ys, TCVA A P T y) →
    ∀ n, O₁.subset P₁ n xs ys ≠ .OutOfFuel →
      EvIs (fun m => O₂.subset P₂ m xs ys) (O₁.subset P₁ n xs ys)
  bag_get : ∀ T xs a, (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) → TCVA A P T a →
    ∀ n, O₁.bag_get P₁ n xs a ≠ .OutOfFuel →
      EvIs (fun m => O₂.bag_get P₂ m xs a) (O₁.bag_get P₁ n xs a)
  map_get : ∀ K V xs k d, (∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) →
    TCVA A P K k → TCVA A P V d → ∀ n, O₁.map_get P₁ n xs k d ≠ .OutOfFuel →
      EvIs (fun m => O₂.map_get P₂ m xs k d) (O₁.map_get P₁ n xs k d)
  assumption_holds : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
    O₁.assumption_holds P₁ env e = true → O₂.assumption_holds P₂ env e = true
  assumption_fails : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
    O₁.assumption_holds P₁ env e = false → O₁.assumption_fails P₁ env e = true →
      O₂.assumption_holds P₂ env e = false ∧ O₂.assumption_fails P₂ env e = true

/-- `OpsAgree` at the questions with the fuel `n`. -/
structure OpsAgreeAt (A : Ask) (P : Program) (Q : Expr → Prop) (O₁ : Oracle) (P₁ : Program)
    (O₂ : Oracle) (P₂ : Program) (n : Int) : Prop where
  resolve : O₁.resolve = O₂.resolve
  resolve_all : O₁.resolve_all = O₂.resolve_all
  value_eq : ∀ T a b, TCVA A P T a → TCVA A P T b → O₁.value_eq P₁ n a b ≠ .OutOfFuel →
    EvIs (fun m => O₂.value_eq P₂ m a b) (O₁.value_eq P₁ n a b)
  set_contains : ∀ T xs a, (∀ x ∈ xs, TCVA A P T x) → TCVA A P T a →
    O₁.set_contains P₁ n xs a ≠ .OutOfFuel →
      EvIs (fun m => O₂.set_contains P₂ m xs a) (O₁.set_contains P₁ n xs a)
  subset : ∀ T xs ys, (∀ x ∈ xs, TCVA A P T x) → (∀ y ∈ ys, TCVA A P T y) →
    O₁.subset P₁ n xs ys ≠ .OutOfFuel →
      EvIs (fun m => O₂.subset P₂ m xs ys) (O₁.subset P₁ n xs ys)
  bag_get : ∀ T xs a, (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) → TCVA A P T a →
    O₁.bag_get P₁ n xs a ≠ .OutOfFuel →
      EvIs (fun m => O₂.bag_get P₂ m xs a) (O₁.bag_get P₁ n xs a)
  map_get : ∀ K V xs k d, (∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) →
    TCVA A P K k → TCVA A P V d → O₁.map_get P₁ n xs k d ≠ .OutOfFuel →
      EvIs (fun m => O₂.map_get P₂ m xs k d) (O₁.map_get P₁ n xs k d)
  assumption_holds : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
    O₁.assumption_holds P₁ env e = true → O₂.assumption_holds P₂ env e = true
  assumption_fails : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
    O₁.assumption_holds P₁ env e = false → O₁.assumption_fails P₁ env e = true →
      O₂.assumption_holds P₂ env e = false ∧ O₂.assumption_fails P₂ env e = true

theorem OpsAgree.at {A : Ask} {P P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle}
    (h : OpsAgree A P Q O₁ P₁ O₂ P₂) (n : Int) : OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n where
  resolve := h.resolve
  resolve_all := h.resolve_all
  value_eq T a b ha hb := h.value_eq T a b ha hb n
  set_contains T xs a hx ha := h.set_contains T xs a hx ha n
  subset T xs ys hx hy := h.subset T xs ys hx hy n
  bag_get T xs a hx ha := h.bag_get T xs a hx ha n
  map_get K V xs k d hx hk hd := h.map_get K V xs k d hx hk hd n
  assumption_holds := h.assumption_holds
  assumption_fails := h.assumption_fails

/-- The oracles by which every assumption holds answer the questions on values alike where the
oracles do, and assume alike everything. -/
theorem OpsAgreeAt.unguarded {A : Ask} {P P₁ P₂ : Program} {Q Q' : Expr → Prop} {O₁ O₂ : Oracle}
    {n : Int} (h : OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n) :
    OpsAgreeAt A P Q' O₁.unguarded P₁ O₂.unguarded P₂ n where
  resolve := h.resolve
  resolve_all := h.resolve_all
  value_eq := h.value_eq
  set_contains := h.set_contains
  subset := h.subset
  bag_get := h.bag_get
  map_get := h.map_get
  assumption_holds _ _ _ _ _ := rfl
  assumption_fails _ _ _ _ h1 := by simp [Oracle.unguarded] at h1

/-- The assumptions that evaluation may come to in the program `P` and in the closures that `A`
asks for at types of functions (`CloAsk`) are of `Q`. -/
structure AsmsIn (A : Ask) (P : Program) (Q : Expr → Prop) : Prop where
  fn : ∀ g nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) → AsmsOk Q body
  clo : ∀ Ts U ps b env, CloAsk A Ts U (.ClosureV ps b env) → AsmsOk Q b

/-- What evaluation in `P₁` gives, where evaluation in `P₂` eventually gives it too, is typed in
`P`. -/
def TypedBy (A : Ask) (P : Program) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle) (P₂ : Program) :
    Prop :=
  ∀ n GT, GTOk P GT → ∀ σ Γ e T tys vs Γ0 vs0, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys →
    ∀ v, eval O₁ P₁ true n (.Env tys vs) e = .Ok v →
      EvIs (fun m => eval O₂ P₂ true m (.Env tys vs) e) (.Ok v) → TCVA A P (erase T) v

/-- Evaluation with the fuel `n` in `P₁` gives type-checked expressions, in environments of values
of type-checked closures, results that evaluation in `P₂` eventually gives too, but where it runs
out of fuel. -/
def EvAgree (A : Ask) (P : Program) (Q : Expr → Prop) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle)
    (P₂ : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs Γ0 vs0, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys → AsmsOk Q e →
    eval O₁ P₁ true n (.Env tys vs) e ≠ .OutOfFuel →
      EvIs (fun m => eval O₂ P₂ true m (.Env tys vs) e) (eval O₁ P₁ true n (.Env tys vs) e)

/-! ## The operations on collections, which compare values with the oracle -/

section
variable {A : Ask} {P P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle}
  {n : Int} (hops : OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n)
include hops

theorem ev_set_insert {T : Ty} {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, TCVA A P T x)
    (hv : TCVA A P T v) (h : set_insert O₁ P₁ n xs v ≠ .OutOfFuel) :
    EvIs (fun m => set_insert O₂ P₂ m xs v) (set_insert O₁ P₁ n xs v) := by
  by_cases hc : contains_function v = true
  · exact ⟨0, fun m _ => by simp only [set_insert, hc, dite_true]⟩
  · have h1 : O₁.set_contains P₁ n (without_functions xs) v ≠ .OutOfFuel := fun e =>
      h (by simp [set_insert, hc, e])
    obtain ⟨N, hN⟩ := hops.set_contains T _ v (fun x hm => hx x (mem_without_functions.mp hm).1)
      hv h1
    exact ⟨N, fun m hm => by simp only [set_insert, hc, hN m hm]⟩

theorem ev_set_insert_all {T : Ty} : ∀ {vs xs : List Value}, (∀ x ∈ xs, TCVA A P T x) →
    (∀ v ∈ vs, TCVA A P T v) → set_insert_all O₁ P₁ n xs vs ≠ .OutOfFuel →
    EvIs (fun m => set_insert_all O₂ P₂ m xs vs) (set_insert_all O₁ P₁ n xs vs)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [set_insert_all]⟩
  | v :: vs, xs, hx, hv, h => by
    have h1 : set_insert O₁ P₁ n xs v ≠ .OutOfFuel := fun e => h (by simp [set_insert_all, e])
    obtain ⟨N1, hN1⟩ := ev_set_insert hops hx (hv v (.head _)) h1
    cases hz : set_insert O₁ P₁ n xs v with
    | Ok zs =>
      have h2 : set_insert_all O₁ P₁ n zs vs ≠ .OutOfFuel := fun e =>
        h (by simp [set_insert_all, hz, e])
      obtain ⟨N2, hN2⟩ := ev_set_insert_all (all_set_insert hz hx (hv v (.head _)))
        (fun w hw => hv w (.tail _ hw)) h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [set_insert_all, hN1 m (by omega), hz, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [set_insert_all, hN1 m hm, hz]⟩
    | OutOfFuel => exact absurd hz h1

theorem ev_set_filter {T : Ty} {ws : List Value} {keep : Bool} (hw : ∀ w ∈ ws, TCVA A P T w) :
    ∀ {xs : List Value}, (∀ x ∈ xs, TCVA A P T x) → set_filter O₁ P₁ n xs ws keep ≠ .OutOfFuel →
    EvIs (fun m => set_filter O₂ P₂ m xs ws keep) (set_filter O₁ P₁ n xs ws keep)
  | [], _, _ => ⟨0, fun m _ => by simp only [set_filter]⟩
  | x :: xs, hx, h => by
    have h1 : O₁.set_contains P₁ n ws x ≠ .OutOfFuel := fun e => h (by simp [set_filter, e])
    obtain ⟨N1, hN1⟩ := hops.set_contains T ws x hw (hx x (.head _)) h1
    cases hb : O₁.set_contains P₁ n ws x with
    | Ok b =>
      have h2 : set_filter O₁ P₁ n xs ws keep ≠ .OutOfFuel := fun e =>
        h (by simp [set_filter, hb, e])
      obtain ⟨N2, hN2⟩ := ev_set_filter hw (fun y hy => hx y (.tail _ hy)) h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [set_filter, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [set_filter, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_bag_remove {T : Ty} {v : Value} (hv : TCVA A P T v) :
    ∀ {xs : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) →
    bag_remove O₁ P₁ n xs v ≠ .OutOfFuel →
    EvIs (fun m => bag_remove O₂ P₂ m xs v) (bag_remove O₁ P₁ n xs v)
  | [], _, _ => ⟨0, fun m _ => by simp only [bag_remove]⟩
  | .BagEntry x k :: xs, hx, h => by
    have h1 : O₁.value_eq P₁ n x v ≠ .OutOfFuel := fun e => h (by simp [bag_remove, e])
    obtain ⟨N1, hN1⟩ := hops.value_eq T x v (hx x k (.head _)) hv h1
    have hx' : ∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x := fun x k hm => hx x k (.tail _ hm)
    cases hb : O₁.value_eq P₁ n x v with
    | Ok b =>
      have h2 : bag_remove O₁ P₁ n xs v ≠ .OutOfFuel := fun e => h (by
        cases b <;> simp [bag_remove, hb, e])
      obtain ⟨N2, hN2⟩ := ev_bag_remove hv hx' h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [bag_remove, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [bag_remove, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_bag_set {T : Ty} {v : Value} {k : Int} {xs : List BagEntry} (hv : TCVA A P T v)
    (hx : ∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) (h : bag_set O₁ P₁ n xs v k ≠ .OutOfFuel) :
    EvIs (fun m => bag_set O₂ P₂ m xs v k) (bag_set O₁ P₁ n xs v k) := by
  have h1 : bag_remove O₁ P₁ n xs v ≠ .OutOfFuel := fun e => h (by simp [bag_set, e])
  obtain ⟨N, hN⟩ := ev_bag_remove hops hv hx h1
  exact ⟨N, fun m hm => by simp only [bag_set, hN m hm]⟩

theorem ev_bag_merge {T : Ty} {op : BagOp} {ws : List BagEntry}
    (hw : ∀ x k, BagEntry.BagEntry x k ∈ ws → TCVA A P T x) :
    ∀ {xs acc : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ acc → TCVA A P T x) →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) →
    bag_merge O₁ P₁ n op acc xs ws ≠ .OutOfFuel →
    EvIs (fun m => bag_merge O₂ P₂ m op acc xs ws) (bag_merge O₁ P₁ n op acc xs ws)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [bag_merge]⟩
  | .BagEntry x k :: xs, acc, ha, hx, h => by
    have h1 : O₁.bag_get P₁ n ws x ≠ .OutOfFuel := fun e => h (by simp [bag_merge, e])
    obtain ⟨N1, hN1⟩ := hops.bag_get T ws x hw (hx x k (.head _)) h1
    cases hj : O₁.bag_get P₁ n ws x with
    | Ok j =>
      have h2 : bag_set O₁ P₁ n acc x (bag_combine op k j) ≠ .OutOfFuel := fun e =>
        h (by simp [bag_merge, hj, e])
      obtain ⟨N2, hN2⟩ := ev_bag_set hops (hx x k (.head _)) ha h2
      cases hz : bag_set O₁ P₁ n acc x (bag_combine op k j) with
      | Ok zs =>
        have h3 : bag_merge O₁ P₁ n op zs xs ws ≠ .OutOfFuel := fun e =>
          h (by simp [bag_merge, hj, hz, e])
        obtain ⟨N3, hN3⟩ := ev_bag_merge hw (all_bag_set_elems hz ha (hx x k (.head _)))
          (fun v j hm => hx v j (.tail _ hm)) h3
        exact ⟨max N1 (max N2 N3), fun m hm => by
          simp only [bag_merge, hN1 m (by omega), hj, hN2 m (by omega), hz, hN3 m (by omega)]⟩
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [bag_merge, hN1 m (by omega), hj, hN2 m (by omega), hz]⟩
      | OutOfFuel => exact absurd hz h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [bag_merge, hN1 m hm, hj]⟩
    | OutOfFuel => exact absurd hj h1

theorem ev_bag_add_all {T : Ty} :
    ∀ {xs acc : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ acc → TCVA A P T x) →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) → bag_add_all O₁ P₁ n acc xs ≠ .OutOfFuel →
    EvIs (fun m => bag_add_all O₂ P₂ m acc xs) (bag_add_all O₁ P₁ n acc xs)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [bag_add_all]⟩
  | .BagEntry x k :: xs, acc, ha, hx, h => by
    have h1 : O₁.bag_get P₁ n acc x ≠ .OutOfFuel := fun e => h (by simp [bag_add_all, e])
    obtain ⟨N1, hN1⟩ := hops.bag_get T acc x ha (hx x k (.head _)) h1
    cases hj : O₁.bag_get P₁ n acc x with
    | Ok j =>
      have h2 : bag_set O₁ P₁ n acc x (j + k) ≠ .OutOfFuel := fun e =>
        h (by simp [bag_add_all, hj, e])
      obtain ⟨N2, hN2⟩ := ev_bag_set hops (hx x k (.head _)) ha h2
      cases hz : bag_set O₁ P₁ n acc x (j + k) with
      | Ok zs =>
        have h3 : bag_add_all O₁ P₁ n zs xs ≠ .OutOfFuel := fun e =>
          h (by simp [bag_add_all, hj, hz, e])
        obtain ⟨N3, hN3⟩ := ev_bag_add_all (all_bag_set_elems hz ha (hx x k (.head _)))
          (fun v j hm => hx v j (.tail _ hm)) h3
        exact ⟨max N1 (max N2 N3), fun m hm => by
          simp only [bag_add_all, hN1 m (by omega), hj, hN2 m (by omega), hz, hN3 m (by omega)]⟩
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [bag_add_all, hN1 m (by omega), hj, hN2 m (by omega), hz]⟩
      | OutOfFuel => exact absurd hz h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [bag_add_all, hN1 m hm, hj]⟩
    | OutOfFuel => exact absurd hj h1

theorem ev_map_remove {K : Ty} {k : Value} (hk : TCVA A P K k) :
    ∀ {xs : List MapEntry}, (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x) →
    map_remove O₁ P₁ n xs k ≠ .OutOfFuel →
    EvIs (fun m => map_remove O₂ P₂ m xs k) (map_remove O₁ P₁ n xs k)
  | [], _, _ => ⟨0, fun m _ => by simp only [map_remove]⟩
  | .MapEntry x w :: xs, hx, h => by
    have h1 : O₁.value_eq P₁ n x k ≠ .OutOfFuel := fun e => h (by simp [map_remove, e])
    obtain ⟨N1, hN1⟩ := hops.value_eq K x k (hx x w (.head _)) hk h1
    have hx' : ∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x := fun x w hm => hx x w (.tail _ hm)
    cases hb : O₁.value_eq P₁ n x k with
    | Ok b =>
      have h2 : map_remove O₁ P₁ n xs k ≠ .OutOfFuel := fun e => h (by
        cases b <;> simp [map_remove, hb, e])
      obtain ⟨N2, hN2⟩ := ev_map_remove hk hx' h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [map_remove, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [map_remove, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_map_put {K : Ty} {k v : Value} {xs : List MapEntry} (hk : TCVA A P K k)
    (hx : ∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x) (h : map_put O₁ P₁ n xs k v ≠ .OutOfFuel) :
    EvIs (fun m => map_put O₂ P₂ m xs k v) (map_put O₁ P₁ n xs k v) := by
  have h1 : map_remove O₁ P₁ n xs k ≠ .OutOfFuel := fun e => h (by simp [map_put, e])
  obtain ⟨N, hN⟩ := ev_map_remove hops hk hx h1
  exact ⟨N, fun m hm => by simp only [map_put, hN m hm]⟩

theorem ev_map_without {K : Ty} {ks : List Value} (hks : ∀ k ∈ ks, TCVA A P K k) :
    ∀ {xs : List MapEntry}, (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x) →
    map_without O₁ P₁ n xs ks ≠ .OutOfFuel →
    EvIs (fun m => map_without O₂ P₂ m xs ks) (map_without O₁ P₁ n xs ks)
  | [], _, _ => ⟨0, fun m _ => by simp only [map_without]⟩
  | .MapEntry x w :: xs, hx, h => by
    have h1 : O₁.set_contains P₁ n ks x ≠ .OutOfFuel := fun e => h (by simp [map_without, e])
    obtain ⟨N1, hN1⟩ := hops.set_contains K ks x hks (hx x w (.head _)) h1
    cases hb : O₁.set_contains P₁ n ks x with
    | Ok b =>
      have h2 : map_without O₁ P₁ n xs ks ≠ .OutOfFuel := fun e =>
        h (by simp [map_without, hb, e])
      obtain ⟨N2, hN2⟩ := ev_map_without hks (fun x w hm => hx x w (.tail _ hm)) h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [map_without, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [map_without, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_map_take (hO₁ : O₁.SoundRest) {K V : Ty} {d : Value} (hd : TCVA A P V d)
    {xs : List MapEntry} (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, TCVA A P K k) →
    (∀ k w, MapEntry.MapEntry k w ∈ acc → TCVA A P K k ∧ TCVA A P V w) →
    map_take O₁ P₁ n acc ks xs d ≠ .OutOfFuel →
    EvIs (fun m => map_take O₂ P₂ m acc ks xs d) (map_take O₁ P₁ n acc ks xs d)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [map_take]⟩
  | k :: ks, acc, hk, ha, h => by
    have h1 : O₁.map_get P₁ n xs k d ≠ .OutOfFuel := fun e => h (by simp [map_take, e])
    obtain ⟨N1, hN1⟩ := hops.map_get K V xs k d hx (hk k (.head _)) hd h1
    cases hv : O₁.map_get P₁ n xs k d with
    | Ok v =>
      have h2 : map_put O₁ P₁ n acc k v ≠ .OutOfFuel := fun e => h (by simp [map_take, hv, e])
      obtain ⟨N2, hN2⟩ := ev_map_put hops (hk k (.head _)) (fun x w hm => (ha x w hm).1) h2
      cases hz : map_put O₁ P₁ n acc k v with
      | Ok zs =>
        have h3 : map_take O₁ P₁ n zs ks xs d ≠ .OutOfFuel := fun e =>
          h (by simp [map_take, hv, hz, e])
        have hv' : TCVA A P V v := all_map_get hO₁ hd hv fun k w hm => (hx k w hm).2
        obtain ⟨N3, hN3⟩ := ev_map_take hO₁ hd hx (fun j hj => hk j (.tail _ hj))
          (all_map_put_kv (p := fun k w => TCVA A P K k ∧ TCVA A P V w) hz ha ⟨hk k (.head _), hv'⟩) h3
        exact ⟨max N1 (max N2 N3), fun m hm => by
          simp only [map_take, hN1 m (by omega), hv, hN2 m (by omega), hz, hN3 m (by omega)]⟩
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [map_take, hN1 m (by omega), hv, hN2 m (by omega), hz]⟩
      | OutOfFuel => exact absurd hz h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [map_take, hN1 m hm, hv]⟩
    | OutOfFuel => exact absurd hv h1

end

/-! ## Evaluation, a subexpression at a time -/

section
variable {O₁ O₂ : Oracle} {P₁ P₂ : Program} {n : Int} {env : Env}

/-- What the evaluation of `a` in `P₂` eventually gives, where it is that in `P₁`. -/
abbrev EvPairAt (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle) (P₂ : Program) (n : Int) (env : Env)
    (a : Expr) : Prop :=
  eval O₁ P₁ true n env a ≠ .OutOfFuel →
    EvIs (fun m => eval O₂ P₂ true m env a) (eval O₁ P₁ true n env a)

theorem ev_int {a : Expr} (H : EvPairAt O₁ P₁ O₂ P₂ n env a)
    (h : eval_int O₁ P₁ true n env a ≠ .OutOfFuel) :
    EvIs (fun m => eval_int O₂ P₂ true m env a) (eval_int O₁ P₁ true n env a) := by
  obtain ⟨N, hN⟩ := H fun e => h (by rw [eval_int, e])
  exact ⟨N, fun m hm => by simp only [eval_int, hN m hm]⟩

theorem ev_bool {a : Expr} (H : EvPairAt O₁ P₁ O₂ P₂ n env a)
    (h : eval_bool O₁ P₁ true n env a ≠ .OutOfFuel) :
    EvIs (fun m => eval_bool O₂ P₂ true m env a) (eval_bool O₁ P₁ true n env a) := by
  obtain ⟨N, hN⟩ := H fun e => h (by rw [eval_bool, e])
  exact ⟨N, fun m hm => by simp only [eval_bool, hN m hm]⟩

theorem ev_set {a : Expr} (H : EvPairAt O₁ P₁ O₂ P₂ n env a)
    (h : eval_set O₁ P₁ true n env a ≠ .OutOfFuel) :
    EvIs (fun m => eval_set O₂ P₂ true m env a) (eval_set O₁ P₁ true n env a) := by
  obtain ⟨N, hN⟩ := H fun e => h (by rw [eval_set, e])
  exact ⟨N, fun m hm => by simp only [eval_set, hN m hm]⟩

theorem ev_bag {a : Expr} (H : EvPairAt O₁ P₁ O₂ P₂ n env a)
    (h : eval_bag O₁ P₁ true n env a ≠ .OutOfFuel) :
    EvIs (fun m => eval_bag O₂ P₂ true m env a) (eval_bag O₁ P₁ true n env a) := by
  obtain ⟨N, hN⟩ := H fun e => h (by rw [eval_bag, e])
  exact ⟨N, fun m hm => by simp only [eval_bag, hN m hm]⟩

theorem ev_rm {a : Expr} (H : EvPairAt O₁ P₁ O₂ P₂ n env a)
    (h : eval_rm O₁ P₁ true n env a ≠ .OutOfFuel) :
    EvIs (fun m => eval_rm O₂ P₂ true m env a) (eval_rm O₁ P₁ true n env a) := by
  obtain ⟨N, hN⟩ := H fun e => h (by rw [eval_rm, e])
  exact ⟨N, fun m hm => by simp only [eval_rm, hN m hm]⟩

theorem ev_string {a : Expr} (H : EvPairAt O₁ P₁ O₂ P₂ n env a)
    (h : eval_string O₁ P₁ true n env a ≠ .OutOfFuel) :
    EvIs (fun m => eval_string O₂ P₂ true m env a) (eval_string O₁ P₁ true n env a) := by
  obtain ⟨N, hN⟩ := H fun e => h (by rw [eval_string, e])
  exact ⟨N, fun m hm => by simp only [eval_string, hN m hm]⟩

theorem ev_list : ∀ {es : List Expr}, (∀ a ∈ es, EvPairAt O₁ P₁ O₂ P₂ n env a) →
    eval_list O₁ P₁ true n env es ≠ .OutOfFuel →
    EvIs (fun m => eval_list O₂ P₂ true m env es) (eval_list O₁ P₁ true n env es)
  | [], _, _ => ⟨0, fun m _ => by simp only [eval_list]⟩
  | a :: es, H, h => by
    have h1 : eval O₁ P₁ true n env a ≠ .OutOfFuel := fun e => h (by simp [eval_list, e])
    obtain ⟨N1, hN1⟩ := H a (.head _) h1
    cases hw : eval O₁ P₁ true n env a with
    | Ok w =>
      have h2 : eval_list O₁ P₁ true n env es ≠ .OutOfFuel := fun e => h (by simp [eval_list, hw, e])
      obtain ⟨N2, hN2⟩ := ev_list (fun b hb => H b (.tail _ hb)) h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [eval_list, hN1 m (by omega), hw, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [eval_list, hN1 m hm, hw]⟩
    | OutOfFuel => exact absurd hw h1

theorem ev_and : ∀ {es : List Expr}, (∀ a ∈ es, EvPairAt O₁ P₁ O₂ P₂ n env a) →
    eval_and O₁ P₁ true n env es ≠ .OutOfFuel →
    EvIs (fun m => eval_and O₂ P₂ true m env es) (eval_and O₁ P₁ true n env es)
  | [], _, _ => ⟨0, fun m _ => by simp only [eval_and]⟩
  | a :: es, H, h => by
    have h1 : eval_bool O₁ P₁ true n env a ≠ .OutOfFuel := fun e => h (by simp [eval_and, e])
    obtain ⟨N1, hN1⟩ := ev_bool (H a (.head _)) h1
    cases hw : eval_bool O₁ P₁ true n env a with
    | Ok w =>
      by_cases hb : w = true
      · subst hb
        have h2 : eval_and O₁ P₁ true n env es ≠ .OutOfFuel := fun e => h (by simp [eval_and, hw, e])
        obtain ⟨N2, hN2⟩ := ev_and (fun b hb => H b (.tail _ hb)) h2
        exact ⟨max N1 N2, fun m hm => by
          simp only [eval_and, hN1 m (by omega), hw, hN2 m (by omega)]⟩
      · exact ⟨N1, fun m hm => by simp [eval_and, hN1 m hm, hw, hb]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [eval_and, hN1 m hm, hw]⟩
    | OutOfFuel => exact absurd hw h1

theorem ev_or : ∀ {es : List Expr}, (∀ a ∈ es, EvPairAt O₁ P₁ O₂ P₂ n env a) →
    eval_or O₁ P₁ true n env es ≠ .OutOfFuel →
    EvIs (fun m => eval_or O₂ P₂ true m env es) (eval_or O₁ P₁ true n env es)
  | [], _, _ => ⟨0, fun m _ => by simp only [eval_or]⟩
  | a :: es, H, h => by
    have h1 : eval_bool O₁ P₁ true n env a ≠ .OutOfFuel := fun e => h (by simp [eval_or, e])
    obtain ⟨N1, hN1⟩ := ev_bool (H a (.head _)) h1
    cases hw : eval_bool O₁ P₁ true n env a with
    | Ok w =>
      by_cases hb : w = true
      · subst hb
        exact ⟨N1, fun m hm => by simp [eval_or, hN1 m hm, hw]⟩
      · have h2 : eval_or O₁ P₁ true n env es ≠ .OutOfFuel := fun e =>
          h (by simp [eval_or, hw, hb, e])
        obtain ⟨N2, hN2⟩ := ev_or (fun b hb => H b (.tail _ hb)) h2
        exact ⟨max N1 N2, fun m hm => by
          simp only [eval_or, hN1 m (by omega), hw, hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [eval_or, hN1 m hm, hw]⟩
    | OutOfFuel => exact absurd hw h1

theorem ev_bag_entries {A : Ask} {P : Program} {Q : Expr → Prop} (hops : OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n)
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {T : Ty} :
    ∀ {es : List ExprPair} {acc : List BagEntry},
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], EvPairAt O₁ P₁ O₂ P₂ n env a) →
    tcP (pCs P) (pSs P) GT σ Γ T .IntegerType es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O₁ P₁ true n env a = .Ok v →
        TCVA A P (erase U) v) →
    (∀ x j, BagEntry.BagEntry x j ∈ acc → TCVA A P (erase T) x) →
    eval_bag_entries O₁ P₁ true n env acc es ≠ .OutOfFuel →
    EvIs (fun m => eval_bag_entries O₂ P₂ true m env acc es) (eval_bag_entries O₁ P₁ true n env acc es)
  | [], _, _, _, _, _, _ => ⟨0, fun m _ => by simp only [eval_bag_entries]⟩
  | .ExprPair k c :: es, acc, H, hP, hT, ha, h => by
    obtain ⟨hk, -, hr⟩ := tcP_cons hP
    have h1 : eval O₁ P₁ true n env k ≠ .OutOfFuel := fun e => h (by simp [eval_bag_entries, e])
    obtain ⟨N1, hN1⟩ := H k c (.head _) k (.head _) h1
    cases hv : eval O₁ P₁ true n env k with
    | Ok v =>
      have h2 : eval_int O₁ P₁ true n env c ≠ .OutOfFuel := fun e =>
        h (by simp [eval_bag_entries, hv, e])
      obtain ⟨N2, hN2⟩ := ev_int (H k c (.head _) c (.tail _ (.head _))) h2
      cases hc : eval_int O₁ P₁ true n env c with
      | Ok j =>
        have hvT := hT k c (.head _) k (.head _) _ hk v hv
        have h3 : bag_set O₁ P₁ n acc v j ≠ .OutOfFuel := fun e =>
          h (by simp [eval_bag_entries, hv, hc, e])
        obtain ⟨N3, hN3⟩ := ev_bag_set hops hvT ha h3
        cases hs : bag_set O₁ P₁ n acc v j with
        | Ok acc2 =>
          have h4 : eval_bag_entries O₁ P₁ true n env acc2 es ≠ .OutOfFuel := fun e =>
            h (by simp [eval_bag_entries, hv, hc, hs, e])
          obtain ⟨N4, hN4⟩ := ev_bag_entries hops (fun k c hm => H k c (.tail _ hm)) hr
            (fun k c hm => hT k c (.tail _ hm)) (all_bag_set_elems hs ha hvT) h4
          exact ⟨max (max N1 N2) (max N3 N4), fun m hm => by
            simp only [eval_bag_entries, hN1 m (by omega), hv, hN2 m (by omega), hc, hN3 m (by omega),
              hs, hN4 m (by omega)]⟩
        | Stuck => exact ⟨max (max N1 N2) N3, fun m hm => by
            simp only [eval_bag_entries, hN1 m (by omega), hv, hN2 m (by omega), hc, hN3 m (by omega),
              hs]⟩
        | OutOfFuel => exact absurd hs h3
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [eval_bag_entries, hN1 m (by omega), hv, hN2 m (by omega), hc]⟩
      | OutOfFuel => exact absurd hc h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [eval_bag_entries, hN1 m hm, hv]⟩
    | OutOfFuel => exact absurd hv h1

theorem ev_map_entries {A : Ask} {P : Program} {Q : Expr → Prop} (hops : OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n)
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {K V : Ty} :
    ∀ {es : List ExprPair} {acc : List MapEntry},
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], EvPairAt O₁ P₁ O₂ P₂ n env a) →
    tcP (pCs P) (pSs P) GT σ Γ K V es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O₁ P₁ true n env a = .Ok v →
        TCVA A P (erase U) v) →
    (∀ x w, MapEntry.MapEntry x w ∈ acc → TCVA A P (erase K) x) →
    eval_map_entries O₁ P₁ true n env acc es ≠ .OutOfFuel →
    EvIs (fun m => eval_map_entries O₂ P₂ true m env acc es) (eval_map_entries O₁ P₁ true n env acc es)
  | [], _, _, _, _, _, _ => ⟨0, fun m _ => by simp only [eval_map_entries]⟩
  | .ExprPair k c :: es, acc, H, hP, hT, ha, h => by
    obtain ⟨hk, -, hr⟩ := tcP_cons hP
    have h1 : eval O₁ P₁ true n env k ≠ .OutOfFuel := fun e => h (by simp [eval_map_entries, e])
    obtain ⟨N1, hN1⟩ := H k c (.head _) k (.head _) h1
    cases hv : eval O₁ P₁ true n env k with
    | Ok v =>
      have h2 : eval O₁ P₁ true n env c ≠ .OutOfFuel := fun e =>
        h (by simp [eval_map_entries, hv, e])
      obtain ⟨N2, hN2⟩ := H k c (.head _) c (.tail _ (.head _)) h2
      cases hc : eval O₁ P₁ true n env c with
      | Ok w =>
        have hvT := hT k c (.head _) k (.head _) _ hk v hv
        have h3 : map_put O₁ P₁ n acc v w ≠ .OutOfFuel := fun e =>
          h (by simp [eval_map_entries, hv, hc, e])
        obtain ⟨N3, hN3⟩ := ev_map_put hops hvT ha h3
        cases hs : map_put O₁ P₁ n acc v w with
        | Ok acc2 =>
          have h4 : eval_map_entries O₁ P₁ true n env acc2 es ≠ .OutOfFuel := fun e =>
            h (by simp [eval_map_entries, hv, hc, hs, e])
          obtain ⟨N4, hN4⟩ := ev_map_entries hops (fun k c hm => H k c (.tail _ hm)) hr
            (fun k c hm => hT k c (.tail _ hm))
            (all_map_put_kv (p := fun k _ => TCVA A P (erase K) k) hs ha hvT) h4
          exact ⟨max (max N1 N2) (max N3 N4), fun m hm => by
            simp only [eval_map_entries, hN1 m (by omega), hv, hN2 m (by omega), hc, hN3 m (by omega),
              hs, hN4 m (by omega)]⟩
        | Stuck => exact ⟨max (max N1 N2) N3, fun m hm => by
            simp only [eval_map_entries, hN1 m (by omega), hv, hN2 m (by omega), hc, hN3 m (by omega),
              hs]⟩
        | OutOfFuel => exact absurd hs h3
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [eval_map_entries, hN1 m (by omega), hv, hN2 m (by omega), hc]⟩
      | OutOfFuel => exact absurd hc h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [eval_map_entries, hN1 m hm, hv]⟩
    | OutOfFuel => exact absurd hv h1

end

set_option hygiene false in
open Lean Meta Elab Tactic in
/-- In a case of the step of the induction, with `KE` the induction hypothesis at the
subexpressions: each hypothesis `F O₁ P₁ true n env a = r`, for `F` one of the evaluation
functions, becomes `F O₂ P₂ true m env a = F O₁ P₁ true n env a` from some fuel on, and the goal
`EvIs (fun m => eval O₂ P₂ true m env e) r` is closed from the largest of these fuels on, by
rewriting the evaluation of each subexpression in `P₂` into its result in `P₁`. -/
elab "ev_kids" : tactic => withMainContext do
  let fam : List (Name × String) := [(``eval, "e"), (``eval_int, "int"), (``eval_bool, "bool"),
    (``eval_set, "set"), (``eval_bag, "bag"), (``eval_rm, "rm"), (``eval_string, "string"),
    (``eval_list, "list"), (``eval_and, "and"), (``eval_or, "or")]
  let mut found : Array (FVarId × String × Lean.Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``EvIs && d.userName.toString.startsWith "ex" then
      found := found.push (d.fvarId, "ex", ty)
      continue
    if d.userName.toString.startsWith "el" then
      found := found.push (d.fvarId, "el", ty)
      continue
    let some (_, lhs, _) := ty.eq? | continue
    let some c := lhs.getAppFn.constName? | continue
    let some (_, k) := fam.find? (·.1 == c) | continue
    unless lhs.getAppNumArgs == 6 do continue
    let o := lhs.getArg! 0
    unless o.isFVar do continue
    unless (← o.fvarId!.getUserName) == `O₁ do continue
    if d.userName == `hr0 then continue
    found := found.push (d.fvarId, k, lhs.getArg! 5)
  let KE := mkIdent `KE
  let m := mkIdent `m
  let hm := mkIdent `hm
  let mut i := 0
  let mut Ns : Array Ident := #[]
  let mut steps : Array (TSyntax `tactic) := #[]
  for (fv, k, a) in found do
    let d0 ← withMainContext fv.getUserName
    let ek := mkIdent (.mkSimple s!"ek{i}")
    let N := mkIdent (.mkSimple s!"N{i}")
    let H := mkIdent (.mkSimple s!"H{i}")
    if k != "el" then
      let g ← (← getMainGoal).rename fv ek.getId
      replaceMainGoal [g]
    let aS ← withMainContext (Term.exprToSyntax a)
    let ne ← `(by rw [$ek:ident]; first | exact hv | simp)
    if k == "el" then
      steps := steps.push (← `(tactic| try simp only [$(mkIdent d0):ident]))
      continue
    if k == "ex" then
      evalTactic (← `(tactic| obtain ⟨$N, $H⟩ := $ek:ident))
      Ns := Ns.push N
      steps := steps.push (← `(tactic| try simp only [$H:ident $m (by omega)]))
      i := i + 1
      continue
    let kid ← match k with
      | "e" => `($KE $aS (by simp [valKids]) $ne)
      | "int" => `(ev_int ($KE $aS (by simp [valKids])) $ne)
      | "bool" => `(ev_bool ($KE $aS (by simp [valKids])) $ne)
      | "set" => `(ev_set ($KE $aS (by simp [valKids])) $ne)
      | "bag" => `(ev_bag ($KE $aS (by simp [valKids])) $ne)
      | "rm" => `(ev_rm ($KE $aS (by simp [valKids])) $ne)
      | "string" => `(ev_string ($KE $aS (by simp [valKids])) $ne)
      | "list" => `(ev_list (es := $aS) (fun a ha => $KE a (by simp [valKids, ha])) $ne)
      | "and" => `(ev_and (es := $aS) (fun a ha => $KE a (by simp [valKids, ha])) $ne)
      | _ => `(ev_or (es := $aS) (fun a ha => $KE a (by simp [valKids, ha])) $ne)
    evalTactic (← `(tactic| obtain ⟨$N, $H⟩ := $kid))
    Ns := Ns.push N
    steps := steps.push (← `(tactic| try simp only [$H:ident $m (by omega), $ek:ident]))
    i := i + 1
  let Nmax ← Ns.foldrM (fun N acc => `(max $N $acc)) (← `((0 : Int)))
  evalTactic (← `(tactic| refine ⟨$Nmax, fun $m $hm => ?_⟩))
  evalTactic (← `(tactic| dsimp only))
  evalTactic (← `(tactic| rw [← hr0, eval, eval]))
  for t in steps do evalTactic t
  evalTactic (← `(tactic| try rw [hops.resolve]))
  evalTactic (← `(tactic| try rw [hops.resolve_all]))
  evalTactic (← `(tactic| first | rfl | (split <;> simp_all) | simp_all | skip))

set_option hygiene false in
/-- A branch of the step where the result runs out of fuel contradicts `hv`; any other is closed by
`ev_kids`. -/
macro "ev_rest" : tactic => `(tactic| first | (rw [← hr] at hv; exact absurd rfl hv) | ev_kids)

theorem ctxVars_of_eqVars {cs : List Constructor} {ss : List ADTSort} {Γ : List (Id × Ty)} {e : Expr}
    (h : eqVars cs ss Γ e = true) : ctxVars Γ e = true := by
  simp only [eqVars, ctxVars, List.all_eq_true] at h ⊢
  intro z hz
  have := h z hz
  split at this <;> simp_all

theorem ctxVars_of_asm {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {e : Expr} (h : (eqVars cs ss Γ e || assumedAt GT σ Γ e) = true) : ctxVars Γ e = true := by
  rcases (Bool.or_eq_true ..).mp h with h | h
  · exact ctxVars_of_eqVars h
  · obtain ⟨⟨k, _, _, _⟩, -, hk⟩ := List.any_eq_true.1 h
    dsimp only at hk
    split at hk
    · simp only [Bool.and_eq_true] at hk
      refine List.all_eq_true.2 fun z hz => ?_
      have := List.all_eq_true.1 hk.2 z hz
      split at this <;> simp_all
    · cases hk

theorem alikeBut_cases {P Q : Program} (h : AlikeBut P Q) :
    ∃ fs cs ss is is' eq ft, P = .Program fs cs ss is eq ft ∧ Q = .Program fs cs ss is' eq ft := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  obtain ⟨fs', cs', ss', is', eq', ft'⟩ := Q
  simp only [AlikeBut, withInterps, pIs, Program.Program.injEq] at h
  obtain ⟨rfl, rfl, rfl, -, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩

/-- `tcv_list`, with the values of another program. -/
theorem tcvl_of_list {A : Ask} {P P₁ : Program} {O₁ : Oracle} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {env : Env} {n : Int} : ∀ {es : List Expr} {Ts : List Ty},
    tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T → ∀ v, eval O₁ P₁ true n env a = .Ok v →
      TCVA A P (erase T) v) →
    ∀ {vs : List Value}, eval_list O₁ P₁ true n env es = .Ok vs → TCVLA A P (erase_all Ts) vs
  | [], Ts, h, _, v, hv => by
    rw [tcL] at h; cases h
    rw [eval_list] at hv; cases hv
    exact .nil
  | a :: rest, Ts, h, IH, v, hv => by
    rw [tcL] at h
    split at h
    · rename_i T Us hT hUs
      cases h
      rw [eval_list] at hv
      split at hv
      · rename_i w hw
        split at hv
        · rename_i ws hws
          cases hv
          exact .cons (IH a (.head _) T hT w hw) (tcvl_of_list hUs (fun b hb => IH b (.tail _ hb)) hws)
        all_goals cases hv
      all_goals cases hv
    · cases h

/-! ## The step of the induction -/

section
variable {A : Ask} {P P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle} [EvalAdmits A P] [DataFree A]
  (hO₁ : O₁.SoundRest) (h₁ : AlikeBut P P₁) (h₂ : AlikeBut P P₂) {n : Int}
  (hops : OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n) (hI : InterpsAgreeAt A P O₁ P₁ O₂ P₂ n)
  (hQ : AsmsIn A P Q) (hT : TypedBy A P O₁ P₁ O₂ P₂)
  (hpred : 0 < n → EvAgree A P Q O₁ P₁ O₂ P₂ (n - 1))
  {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hO₁ h₁ h₂ hops hI hQ hT hpred hGT

omit [DataFree A] hO₁ h₁ h₂ hops hI hT hGT in
/-- A closure of a type-checked body, applied to values of the types of its parameters, has in `P₂`
the results it has in `P₁`. -/
theorem ev_apply {Ts : List Ty} {U : Ty} {f : Value} (hf : TCVA A P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVLA A P Ts xs) (h : apply O₁ P₁ true n f xs ≠ .OutOfFuel) :
    EvIs (fun m => apply O₂ P₂ true m f xs) (apply O₁ P₁ true n f xs) := by
  cases hf with
  | base h => simp [baseV] at h
  | clo GT' hGT' σ Γ hb hbd hval hag =>
    rename_i ps b tys vs _ hA
    have hA' := hA.out
    have h0 : ¬n ≤ 0 := fun h0 => h (by rw [apply]; simp [h0])
    cases hbs : bind_all (param_ids ps) xs with
    | Ok bs =>
      have hne : eval O₁ P₁ true (n - 1) (.Env tys (append_env bs vs)) b ≠ .OutOfFuel := fun e =>
        h (by rw [apply]; simp [h0, hbs, e])
      obtain ⟨N, hN⟩ := hpred (by omega) GT' hGT' σ _ b _ tys (append_env bs vs) _ _ hb
        (EvalLams.apply hGT' hb hbd hval hag hA')
        (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ (by simp [erase_all_len, Inox.Typing.param_ids_length',
            Inox.QEquiv.param_types_length]) hbs)
        (ctxV_bind (Ts := erase_all _) hval (by rwa [erase_all_erase_all]) hbs)
        (.bind (by simp [erase_all_len, Inox.Typing.param_ids_length',
            Inox.QEquiv.param_types_length]) hbs fun x hx hxb =>
          hbd x (by simp [occurs_free, hx, hxb])) hag (hQ.clo _ _ _ _ _ hA') hne
      exact ⟨max N 0 + 1, fun m hm => by
        dsimp only
        rw [apply, apply]
        simp only [show ¬m ≤ 0 by omega, h0, dite_false]
        simp only [hbs]
        exact hN (m - 1) (by omega)⟩
    | Stuck => exact ⟨1, fun m hm => by
        dsimp only; rw [apply, apply]; simp [h0, hbs, show ¬m ≤ 0 by omega]⟩
    | OutOfFuel => exact absurd (by rw [apply]; simp [h0, hbs]) h

omit [DataFree A] hO₁ hops hI hT in
/-- A call of an instance of `GT` on values of its types has in `P₂` the results it has in
`P₁`. -/
theorem ev_call {g : Id} {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs : List Value}
    (hx : TCVLA A P (erase_all Ts) xs)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv))
    (htd : erase_all (Intended.resolveA tenv tps0) = tps)
    (h : call O₁ P₁ true n g tps0 tenv xs ≠ .OutOfFuel) :
    EvIs (fun m => call O₂ P₂ true m g tps0 tenv xs) (call O₁ P₁ true n g tps0 tenv xs) := by
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  obtain ⟨nm, tparams, ids, pts, r, body, hl, hlen, ⟨-, -, hd, hlt⟩, hok⟩ := hGT.fn hmem hq1
  have hL := EvalLams.call (A := A) hGT q hmem _ hq1 _ _ _ _ _ _ hl
  have hQb := hQ.fn _ _ _ _ _ _ _ hl
  rw [hqe] at hok hlen hL
  obtain ⟨fs, cs, ss, is, is₁, eq, ft, rfl, rfl⟩ := alikeBut_cases h₁
  obtain ⟨fs', cs', ss', is', is₂, eq', ft', hPP, rfl⟩ := alikeBut_cases h₂
  simp only [Program.Program.injEq] at hPP
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hPP
  simp only [progFuns] at hl
  have h0 : ¬n ≤ 0 := fun h0 => h (by rw [call]; simp [h0])
  cases hbs : bind_all ids xs with
  | Ok bs =>
    have hne : eval O₁ (.Program fs cs ss is₁ eq ft) true (n - 1) (.Env (bind_types tparams tps0 tenv) bs)
        body ≠ .OutOfFuel := fun e => h (by rw [call]; simp [h0, hl, hbs, e])
    have hE := ctxV_bind (ctxV_nil (vs := [])) hx hbs
    have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
      fun x _ _ => by simp [ibVarTy, lookup_var]
    simp only [append_env_nil, List.append_nil] at hE hB
    obtain ⟨N, hN⟩ := hpred (by omega) GT hGT _ _ _ (erase U) _ _ [] _ hok
      (hL.root (.inr (tysOk_bind hlt (by rw [hq2]; exact htd) hd))) rooted_self hE hB
      (tyAgree_zip_erase (by rw [hq2]; exact hag tparams)) hQb hne
    exact ⟨max N 0 + 1, fun m hm => by
      dsimp only
      rw [call, call, dite_eq_right_iff.mpr (fun h' => absurd h' (show ¬m ≤ 0 by omega)), dite_eq_right_iff.mpr (fun h' => absurd h' h0)]
      simp only [hl, hbs]
      exact hN (m - 1) (by omega)⟩
  | Stuck => exact ⟨1, fun m hm => by
      dsimp only; rw [call, call]; simp [h0, hl, hbs, show ¬m ≤ 0 by omega]⟩
  | OutOfFuel => exact absurd (by rw [call]; simp [h0, hl, hbs]) h

omit [DataFree A] hO₁ hops hI in
/-- A call of an instance of `GT` on values of its types has a result of its type, where it has
one. -/
theorem ev_call_tcv {g : Id} {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs : List Value}
    (hx : TCVLA A P (erase_all Ts) xs)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv))
    (htd : erase_all (Intended.resolveA tenv tps0) = tps) {r : Value}
    (h : call O₁ P₁ true n g tps0 tenv xs = .Ok r) : TCVA A P (erase U) r := by
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  obtain ⟨nm, tparams, ids, pts, rt, body, hl, hlen, ⟨-, -, hd, hlt⟩, hok⟩ := hGT.fn hmem hq1
  have hL := EvalLams.call (A := A) hGT q hmem _ hq1 _ _ _ _ _ _ hl
  have hQb := hQ.fn _ _ _ _ _ _ _ hl
  rw [hqe] at hok hlen hL
  obtain ⟨fs, cs, ss, is, is₁, eq, ft, rfl, rfl⟩ := alikeBut_cases h₁
  obtain ⟨fs', cs', ss', is', is₂, eq', ft', hPP, rfl⟩ := alikeBut_cases h₂
  simp only [Program.Program.injEq] at hPP
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hPP
  simp only [progFuns] at hl
  have h0 : ¬n ≤ 0 := fun h0 => by rw [call] at h; simp [h0] at h
  cases hbs : bind_all ids xs with
  | Ok bs =>
    have he1 : eval O₁ (.Program fs cs ss is₁ eq ft) true (n - 1) (.Env (bind_types tparams tps0 tenv) bs)
        body = .Ok r := by
      rw [call] at h; simpa [h0, hl, hbs] using h
    have hne : eval O₁ (.Program fs cs ss is₁ eq ft) true (n - 1) (.Env (bind_types tparams tps0 tenv) bs)
        body ≠ .OutOfFuel := by rw [he1]; simp
    have hE := ctxV_bind (ctxV_nil (vs := [])) hx hbs
    have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
      fun x _ _ => by simp [ibVarTy, lookup_var]
    simp only [append_env_nil, List.append_nil] at hE hB
    obtain ⟨N, hN⟩ := hpred (by omega) GT hGT _ _ _ (erase U) _ _ [] _ hok
      (hL.root (.inr (tysOk_bind hlt (by rw [hq2]; exact htd) hd))) rooted_self hE hB
      (tyAgree_zip_erase (by rw [hq2]; exact hag tparams)) hQb hne
    have := hT (n - 1) GT hGT _ _ _ (erase U) _ _ [] _ hok
      (hL.root (.inr (tysOk_bind hlt (by rw [hq2]; exact htd) hd))) rooted_self hE hB
      (tyAgree_zip_erase (by rw [hq2]; exact hag tparams)) r he1
      ⟨N, fun m hm => (hN m hm).trans he1⟩
    rwa [erase_erase] at this
  | Stuck => rw [call] at h; simp [h0, hl, hbs] at h
  | OutOfFuel => rw [call] at h; simp [h0, hl, hbs] at h

set_option maxHeartbeats 100000000 in
theorem ev_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ σ Γ T tys vs Γ0 vs0,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs →
    CtxVA A P Γ vs → CtxBound Γ vs e → TyAgree σ tys → AsmsOk Q e →
    EvPairAt O₁ P₁ O₂ P₂ n (.Env tys vs) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs σ Γ T tys vs Γ0 vs0 hok hL hR hE hB hag hA hv
    have KE : ∀ a, a ∈ valKids e → EvPairAt O₁ P₁ O₂ P₂ n (.Env tys vs) a := fun a ha ha' => by
      cases hea : isError a
      · obtain ⟨U, hU⟩ := tcE_kid hok ha hea
        exact ih a (by have := sizeOf_valKid ha; omega) σ Γ U tys vs Γ0 vs0 hU (hL.kid ha) hR hE
          (fun x hx => hB x (kid_occurs ha hx)) hag (asmsOk_kid hA ha) ha'
      · cases a <;> simp [isError] at hea
        exact ⟨0, fun m _ => by dsimp only; rw [eval, eval]⟩
    have KT : ∀ a U, a ∈ valKids e → tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ w,
        eval O₁ P₁ true n (.Env tys vs) a = .Ok w → TCVA A P (erase U) w := fun a U ha hU w hw =>
      hT n GT hGT σ Γ a U tys vs Γ0 vs0 hU (hL.kid ha) hR hE (fun x hx => hB x (kid_occurs ha hx))
        hag w hw (by have h := KE a ha (by rw [hw]; simp); rwa [hw] at h)
    generalize hr : eval O₁ P₁ true n (.Env tys vs) e = r at hv ⊢
    cases e <;> (simp at hs) <;> simp only [tcE] at hok
    all_goals have hr0 := hr
    all_goals try (rw [eval] at hr; repeat' split at hr
                   all_goals (try (rw [← hr] at hv; exact absurd rfl hv))
                   all_goals ev_kids
                   done)
    case Let y a b =>
      rw [AsmsOk] at hA
      split at hok
      · rename_i U hU
        have IA := ih a (by omega) σ Γ U tys vs Γ0 vs0 hU hL.letA hR hE
          (fun x hx => hB x (by simp [occurs_free, hx])) hag hA.1
        rw [eval] at hr
        split at hr
        · rename_i w hw
          simp only [env_bind] at hr
          have hw' := hT n GT hGT σ Γ a U tys vs Γ0 vs0 hU hL.letA hR hE
            (fun x hx => hB x (by simp [occurs_free, hx])) hag w hw
            (by have h := IA (by rw [hw]; simp); rwa [hw] at h)
          obtain ⟨N1, H1⟩ := IA (by rw [hw]; simp)
          obtain ⟨N2, H2⟩ := ih b (by omega) σ _ T tys _ Γ0 vs0 hok
            (hL.letV hU) (hR.cons y U w) (ctxV_cons hE y hw')
            (.cons (fun x hxy hx => hB x (by simp [occurs_free, hxy, hx])) U w) hag hA.2
            (by rw [hr]; exact hv)
          exact ⟨max N1 N2, fun m hm => by
            dsimp only; rw [← hr0, eval, eval]; simp only [H1 m (by omega), hw, env_bind]
            exact H2 m (by omega)⟩
        · rename_i hw
          obtain ⟨N1, H1⟩ := IA (by rw [hw]; simp)
          exact ⟨N1, fun m hm => by dsimp only; rw [← hr0, eval, eval]; simp only [H1 m hm, hw]⟩
        · rw [← hr] at hv; exact absurd rfl hv
      · cases hok
    case PropAssume p b =>
      rw [AsmsOk] at hA
      split at hok
      · rename_i hp
        have IB := KE b (by simp [valKids])
        have hP := tcv_prop hE (fun x hx => hB x (by simp [occurs_free, hx]))
          (ctxVars_of_asm hp) tys
        rw [eval] at hr
        simp only [dite_true] at hr
        split at hr
        · rename_i hh
          have hh2 := hops.assumption_holds _ _ hA.1 hP hh
          obtain ⟨N, H⟩ := IB (by rw [hr]; exact hv)
          exact ⟨N, fun m hm => by
            dsimp only; rw [← hr0, eval, eval]; simp only [dite_true, hh, hh2]; exact H m hm⟩
        · rename_i hh
          split at hr
          · rename_i hf
            obtain ⟨hh2, hf2⟩ := hops.assumption_fails _ _ hA.1 hP (by simpa using hh) hf
            exact ⟨0, fun m _ => by dsimp only; rw [← hr0, eval, eval]; simp [hh, hf, hh2, hf2]⟩
          · rw [← hr] at hv; exact absurd rfl hv
      · cases hok
    case Application f args =>
      split at hok
      · rename_i Ts U As hf hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [eval] at hr
          split at hr
          · rename_i fv hfv
            split at hr
            · rename_i xs hxs
              have ex1 := ev_apply hQ hpred
                (KT f _ (by simp [valKids]) hf fv hfv)
                (tcvl_of_list hAs (fun b hb U hU w hw => KT b U (by simp [valKids, hb]) hU w hw) hxs)
                (by rw [hr]; exact hv)
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case FunctionInvocation g tps args =>
      split at hok
      · rename_i Ts U As hg hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [eval] at hr
          split at hr
          · rename_i xs hxs
            have hx := tcvl_of_list hAs (fun b hb U hU w hw => KT b U (by simp [valKids, hb]) hU w hw) hxs
            rw [erase_all_erase_all] at hx
            have ex1 := ev_call h₁ h₂ hQ hpred hGT hg tps (env_types (.Env tys vs)) hx
              (fun tparams => tyAgree_bind hag tparams tps) (tyAgree_map hag tps) (by rw [hr]; exact hv)
            ev_kids
          all_goals ev_rest
        · cases hok
      · cases hok
    case UninterpretedCall f tps args =>
      split at hok
      · rename_i Ts U As hg hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [eval_uninterpreted] at hr
          split at hr
          · rename_i xs hxs
            simp only [env_types] at hr
            have hx := tcvl_of_list hAs (fun b hb U hU w hw => KT b U (by simp [valKids, hb]) hU w hw) hxs
            rw [erase_all_erase_all] at hx
            obtain ⟨N1, H1⟩ := ev_list (es := args) (fun a ha => KE a (by simp [valKids, ha]))
              (by rw [hxs]; simp)
            obtain ⟨N2, H2⟩ := hI GT hGT f _ Ts U hg tps tys xs
              (by rw [construct_tags hO₁ hag, erase_all_erase_all]) hx (by rw [hr]; exact hv)
            exact ⟨max N1 N2, fun m hm => by
              dsimp only; rw [← hr0, eval_uninterpreted, eval_uninterpreted]
              simp only [H1 m (by omega), hxs, env_types]; exact H2 m (by omega)⟩
          · rename_i hxs
            obtain ⟨N1, H1⟩ := ev_list (es := args) (fun a ha => KE a (by simp [valKids, ha]))
              (by rw [hxs]; simp)
            exact ⟨N1, fun m hm => by
              dsimp only; rw [← hr0, eval_uninterpreted, eval_uninterpreted]; simp only [H1 m hm, hxs]⟩
          · rw [← hr] at hv; exact absurd rfl hv
        · cases hok
      · cases hok
    case Equals a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i va hva
            split at hr
            · rename_i vb hvb
              have ex1 := hops.value_eq _ va vb (KT a _ (by simp [valKids]) ha va hva)
                (KT b _ (by simp [valKids]) hb vb hvb) (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case ElementOfSet a b =>
      split at hok
      · rename_i U T ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i va hva
            split at hr
            · rename_i u hu
              obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set (KT b _ (by simp [valKids]) hb u (eval_set_ok hu))
              have ex1 := hops.set_contains _ (set_elems (.SetV t xs)) va hx
                (KT a _ (by simp [valKids]) ha va hva) (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case SubsetOf a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set (KT a _ (by simp [valKids]) ha u (eval_set_ok hu))
            split at hr
            · rename_i u' hu'
              obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set (KT b _ (by simp [valKids]) hb u' (eval_set_ok hu'))
              have ex1 := hops.subset _ (set_elems (.SetV t xs)) (set_elems (.SetV t' ys)) hx hy
                (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case SetIntersection a b | SetDifference a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set (KT a _ (by simp [valKids]) ha u (eval_set_ok hu))
            split at hr
            · rename_i u' hu'
              obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set (KT b _ (by simp [valKids]) hb u' (eval_set_ok hu'))
              have ex1 := ev_set_filter hops (ws := set_elems (.SetV t' ys)) hy
                (xs := set_elems (.SetV t xs)) hx (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case SetUnion a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          have := ebeq_sound hc; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set (KT a _ (by simp [valKids]) ha u (eval_set_ok hu))
            split at hr
            · rename_i u' hu'
              obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set (KT b _ (by simp [valKids]) hb u' (eval_set_ok hu'))
              have ex1 := ev_set_insert_all hops (vs := set_elems (.SetV t' ys))
                (xs := set_elems (.SetV t xs)) hx hy (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case SetAdd a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          have := ebeq_sound hc; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set (KT a _ (by simp [valKids]) ha u (eval_set_ok hu))
            split at hr
            · rename_i w hw
              have ex1 := ev_set_insert hops (xs := set_elems (.SetV t xs)) hx
                (KT b _ (by simp [valKids]) hb w hw) (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case FiniteSet es base =>
      split at hok
      · rename_i As hAs
        split at hok
        · rename_i hall
          rw [eval] at hr
          split at hr
          · rename_i ws hws
            have hx := tcvl_all (tcvl_of_list hAs
              (fun b hb U hU w hw => KT b U (by simp [valKids, hb]) hU w hw) hws) hall
            have ex1 := ev_set_insert_all hops (xs := []) (vs := ws) (fun _ h => by cases h) hx
              (fun e => hv (by rw [← hr, e]))
            ev_kids
          all_goals ev_rest
        · cases hok
      · cases hok
    case FiniteBag es base =>
      split at hok
      · rename_i hP
        simp only [Bool.and_eq_true] at hP
        rw [eval] at hr
        have ex1 := ev_bag_entries hops (acc := [])
          (fun k c hm a ha => KE a (by simp only [valKids]; exact mem_pairs hm ha)) hP.2
          (fun k c hm a ha U hU w hw => KT a U (by simp only [valKids]; exact mem_pairs hm ha) hU w hw)
          (fun _ _ h => by cases h) (fun e => hv (by rw [← hr, e]))
        split at hr <;> ev_rest
      · cases hok
    case BagAdd a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, -⟩ := tcva_bag (KT a _ (by simp [valKids]) ha u (eval_bag_ok hu))
            split at hr
            · rename_i w hw
              have hwT := KT b _ (by simp [valKids]) hb w hw
              have ex1 := hops.bag_get _ (bag_entries (.BagV t xs)) w hx hwT
                (fun e => hv (by rw [← hr, e]))
              split at hr
              · rename_i j el1
                have ex2 := ev_bag_set (xs := bag_entries (.BagV t xs)) hops hwT hx
                  (fun e => hv (by rw [← hr, e]))
                ev_kids
              · rename_i el1
                ev_kids
              · rw [← hr] at hv; exact absurd rfl hv
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case MultiplicityInBag a b =>
      split at hok
      · rename_i U T ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i w hw
            split at hr
            · rename_i u hu
              obtain ⟨t, xs, rfl, hx, -⟩ := tcva_bag (KT b _ (by simp [valKids]) hb u (eval_bag_ok hu))
              have ex1 := hops.bag_get _ (bag_entries (.BagV t xs)) w hx
                (KT a _ (by simp [valKids]) ha w hw) (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case BagUnion a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, -⟩ := tcva_bag (KT a _ (by simp [valKids]) ha u (eval_bag_ok hu))
            split at hr
            · rename_i u' hu'
              obtain ⟨t', ys, rfl, hy, -⟩ := tcva_bag (KT b _ (by simp [valKids]) hb u' (eval_bag_ok hu'))
              have ex1 := ev_bag_add_all hops (acc := bag_entries (.BagV t xs))
                (xs := bag_entries (.BagV t' ys)) hx hy (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case BagIntersection a b | BagDifference a b =>
      split at hok
      · rename_i T U ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, -⟩ := tcva_bag (KT a _ (by simp [valKids]) ha u (eval_bag_ok hu))
            split at hr
            · rename_i u' hu'
              obtain ⟨t', ys, rfl, hy, -⟩ := tcva_bag (KT b _ (by simp [valKids]) hb u' (eval_bag_ok hu'))
              have ex1 := ev_bag_merge hops (ws := bag_entries (.BagV t' ys)) hy
                (xs := bag_entries (.BagV t xs)) (acc := []) (fun _ _ h => by cases h) hx
                (fun e => hv (by rw [← hr, e]))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case FiniteMap es d kt vt =>
      split at hok
      · rename_i V' hd
        split at hok
        · rename_i hP
          simp only [Bool.and_eq_true] at hP
          rw [eval] at hr
          have ex1 := ev_map_entries hops (acc := [])
            (fun k c hm a ha => KE a (by simp only [valKids]; exact .tail _ (mem_pairs hm ha))) hP.1.1
            (fun k c hm a ha U hU w hw =>
              KT a U (by simp only [valKids]; exact .tail _ (mem_pairs hm ha)) hU w hw)
            (fun _ _ h => by cases h) (fun e => hv (by rw [← hr, e]))
          split at hr
          · split at hr <;> ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case MapApply a b =>
      split at hok
      · rename_i K V K' ha hb
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have := ebeq_sound hc.1; subst this
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨kt, t, xs, d, rfl, hx, hd, -⟩ := tcv_map (KT a _ (by simp [valKids]) ha u hu)
            split at hr
            · rename_i k hk
              have ex1 := hops.map_get _ _ xs k d hx (KT b _ (by simp [valKids]) hb k hk) hd
                (fun e => hv (by rw [← hr]; exact e))
              ev_kids
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case MapUpdated a b c =>
      split at hok
      · rename_i K V K' V' ha hb hc
        split at hok
        · rename_i hKV
          simp only [Bool.and_eq_true] at hKV
          have h1 := ebeq_sound hKV.1.1; subst h1
          have h2 := ebeq_sound hKV.1.2; subst h2
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨kt, t, xs, d, rfl, hx, hd, -⟩ := tcv_map (KT a _ (by simp [valKids]) ha u hu)
            split at hr
            · rename_i k hk
              split at hr
              · rename_i w hw
                dsimp only at hr
                have ex1 := ev_map_put hops (xs := xs) (v := w) (KT b _ (by simp [valKids]) hb k hk)
                  (fun x w hm => (hx x w hm).1) (fun e => hv (by rw [← hr, e]))
                ev_kids
              all_goals ev_rest
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case MapMerge a b c =>
      split at hok
      · rename_i K0 K V K2 V2 ha hb hc
        split at hok
        · rename_i hKV
          simp only [Bool.and_eq_true] at hKV
          obtain ⟨⟨⟨hK0, hK2⟩, hV2⟩, -⟩ := hKV
          have h1 := ebeq_sound hK0; subst h1
          have h2 := ebeq_sound hK2; subst h2
          have h3 := ebeq_sound hV2; subst h3
          rw [eval] at hr
          split at hr
          · rename_i u hu
            obtain ⟨t, ks, rfl, hks, -⟩ := tcv_set (KT a _ (by simp [valKids]) ha u (eval_set_ok hu))
            split at hr
            · rename_i m1 hm1
              obtain ⟨_, _, xs, d1, rfl, hx, hd1, -⟩ := tcv_map (KT b _ (by simp [valKids]) hb m1 hm1)
              split at hr
              · rename_i m2 hm2
                obtain ⟨_, _, ys, d2, rfl, hy, -, -⟩ := tcv_map (KT c _ (by simp [valKids]) hc m2 hm2)
                dsimp only at hr
                have ex1 := ev_map_without hops (ks := set_elems (.SetV t ks)) hks (xs := ys)
                  (fun x w hm => (hy x w hm).1) (fun e => hv (by rw [← hr, e]))
                split at hr
                · rename_i rest el1
                  have ex2 := ev_map_take hops hO₁ hd1 hx (ks := set_elems (.SetV t ks)) (acc := rest) hks
                    (all_map_without_kv (p := fun k w => TCVA A P _ k ∧ TCVA A P _ w) el1 hy)
                    (fun e => hv (by rw [← hr, e]))
                  ev_kids
                · rename_i el1
                  ev_kids
                · rw [← hr] at hv; exact absurd rfl hv
              all_goals ev_rest
            all_goals ev_rest
          all_goals ev_rest
        · cases hok
      · cases hok
    case ADTSelector a sel =>
      obtain ⟨fs, cs, ss, is, is₁, eq, ft, rfl, rfl⟩ := alikeBut_cases h₁
      obtain ⟨fs', cs', ss', is', is₂, eq', ft', hPP, rfl⟩ := alikeBut_cases h₂
      simp only [Program.Program.injEq] at hPP
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hPP
      rw [eval] at hr; repeat' split at hr
      all_goals (try (rw [← hr] at hv; exact absurd rfl hv))
      all_goals ev_kids
    case ADT c tps args =>
      split at hok
      · rename_i s0 hs0
        split at hok
        · rename_i Fs As hF hAs
          split at hok
          · rename_i hc
            cases hok
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
            obtain ⟨⟨⟨hni, heqOk⟩, hsame⟩, hce⟩ := hc
            have hAF := ebeqs_sound hsame
            subst hAF
            rw [eval] at hr
            split at hr
            · rename_i xs hxs
              have hx := tcvl_of_list hAs
                (fun b hb U hU w hw => KT b U (by simp [valKids, hb]) hU w hw) hxs
              rw [erase_all_erase_all] at hx
              have hval : TCVA A P (.ADTType s0 (erase_all (tps.map (esubst fun x => σ.lookup x))))
                  (.ADTV c (erase_all (O₁.resolve_all tys tps)) xs) :=
                .adt (hA := ⟨DataFree.data _ _ _⟩) hF hx
                  (fun hse => ⟨hce.resolve_left (by simp [hse]), GT, hGT, heqOk⟩)
                  (by rw [construct_tags hO₁ hag tps, erase_all_erase_all])
              have ex1 : EvIs (fun m => construct O₂ P₂ true m (.Env tys vs) c tps xs)
                  (construct O₁ P₁ true n (.Env tys vs) c tps xs) := by
                have hne : construct O₁ P₁ true n (.Env tys vs) c tps xs ≠ .OutOfFuel := by
                  rw [hr]; exact hv
                have ht2 := hops.resolve_all
                obtain ⟨fs, cs, ss, is, is₁, eq, ft, rfl, rfl⟩ := alikeBut_cases h₁
                obtain ⟨fs', cs', ss', is', is₂, eq', ft', hPP, rfl⟩ := alikeBut_cases h₂
                simp only [Program.Program.injEq] at hPP
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hPP
                simp only [ctorSortP, pCs] at hs0
                simp only [invOk, pSs] at hni
                cases hk : lookup_ctor cs c with
                | Ok k =>
                  obtain ⟨a', s', fl⟩ := k
                  rw [hk] at hs0
                  simp only [Option.some.injEq] at hs0
                  subst hs0
                  cases hsrt : lookup_sort ss s' with
                  | Ok srt =>
                    obtain ⟨nm, tparams, inv, eqf⟩ := srt
                    rw [hsrt] at hni
                    cases inv with
                    | none => exact ⟨0, fun m _ => by
                        simp only [construct, hk, hsrt, env_types]; rw [ht2]⟩
                    | some inv =>
                      dsimp only at hni
                      split at hni
                      · rename_i Ts B hfi
                        simp only [Bool.and_eq_true] at hni
                        have hTs := ebeqs_sound hni.2
                        have hc1 : call O₁ (.Program fs cs ss is₁ eq ft) true n inv tps tys
                            [.ADTV c (erase_all (O₁.resolve_all tys tps)) xs] ≠ .OutOfFuel := fun e =>
                          hne (by simp only [construct, hk, hsrt, env_types, e])
                        obtain ⟨N, hN⟩ := ev_call h₁ h₂ hQ hpred hGT hfi tps tys
                          (by rw [hTs]; exact .cons hval .nil)
                          (fun tparams => tyAgree_bind hag tparams tps) (tyAgree_map hag tps) hc1
                        have hbool : ∀ r, call O₁ (.Program fs cs ss is₁ eq ft) true n inv tps tys
                            [.ADTV c (erase_all (O₁.resolve_all tys tps)) xs] = .Ok r → ∃ b, r = .BoolV b :=
                          fun r hr => by
                            have hr' := ev_call_tcv h₁ h₂ hQ hT hpred hGT hfi tps tys
                              (by rw [hTs]; exact .cons hval .nil)
                              (fun tparams => tyAgree_bind hag tparams tps) (tyAgree_map hag tps) hr
                            rw [ebeq_sound hni.1] at hr'
                            cases hr' with
                            | base h => cases r <;> simp [baseV] at h; exact ⟨_, rfl⟩
                        exact ⟨N, fun m hm => by
                          simp only [construct, hk, hsrt, env_types]; rw [← ht2]
                          simp only [hN m hm]
                          cases hcr : call O₁ (.Program fs cs ss is₁ eq ft) true n inv tps tys
                              [.ADTV c (erase_all (O₁.resolve_all tys tps)) xs] with
                          | Ok r =>
                            obtain ⟨b, rfl⟩ := hbool r hcr
                            cases b <;> rfl
                          | _ => rfl⟩
                      · simp at hni
                  | Stuck => exact ⟨0, fun m _ => by simp only [construct, hk, hsrt]⟩
                  | OutOfFuel => exact ⟨0, fun m _ => by simp only [construct, hk, hsrt]⟩
                | Stuck => exact ⟨0, fun m _ => by simp only [construct, hk]⟩
                | OutOfFuel => exact ⟨0, fun m _ => by simp only [construct, hk]⟩
              ev_kids
            all_goals ev_rest
          · cases hok
        · cases hok
      · cases hok
end

section
variable {A : Ask} {P Pu P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle}

/-- The step of the induction: agreement at the fuel `n`, from agreement below. -/
theorem evAgree_step [EvalAdmits A P] [DataFree A] (hO₁ : O₁.SoundRest) (h₁ : AlikeBut P P₁)
    (h₂ : AlikeBut P P₂) {n : Int} (hops : OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n)
    (hI : InterpsAgreeAt A P O₁ P₁ O₂ P₂ n) (hQ : AsmsIn A P Q) (hT : TypedBy A P O₁ P₁ O₂ P₂)
    (hpred : 0 < n → EvAgree A P Q O₁ P₁ O₂ P₂ (n - 1)) : EvAgree A P Q O₁ P₁ O₂ P₂ n :=
  fun _ hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag hA =>
    ev_step_s hO₁ h₁ h₂ hops hI hQ hT hpred hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs Γ0 vs0 hok hL
      hR hE hB hag hA

theorem evAgree_k [EvalAdmits A P] [DataFree A] (hO₁ : O₁.SoundRest) (h₁ : AlikeBut P P₁)
    (h₂ : AlikeBut P P₂) (hops : OpsAgree A P Q O₁ P₁ O₂ P₂) (hI : InterpsAgree A P O₁ P₁ O₂ P₂)
    (hQ : AsmsIn A P Q) (hT : TypedBy A P O₁ P₁ O₂ P₂) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → EvAgree A P Q O₁ P₁ O₂ P₂ n
  | 0, n, _ => evAgree_step hO₁ h₁ h₂ (hops.at n) (hI.at n) hQ hT (fun h => absurd h (by omega))
  | k + 1, n, _ => evAgree_step hO₁ h₁ h₂ (hops.at n) (hI.at n) hQ hT
      (fun _ => evAgree_k hO₁ h₁ h₂ hops hI hQ hT k (n - 1) (by omega))

/-- Evaluation in `P₁` gives results that evaluation in `P₂` eventually gives, at every fuel. -/
theorem evAgree [EvalAdmits A P] [DataFree A] (hO₁ : O₁.SoundRest) (h₁ : AlikeBut P P₁)
    (h₂ : AlikeBut P P₂) (hops : OpsAgree A P Q O₁ P₁ O₂ P₂) (hI : InterpsAgree A P O₁ P₁ O₂ P₂)
    (hQ : AsmsIn A P Q) (hT : TypedBy A P O₁ P₁ O₂ P₂) (n : Int) : EvAgree A P Q O₁ P₁ O₂ P₂ n :=
  evAgree_k hO₁ h₁ h₂ hops hI hQ hT _ n (Nat.le_refl _)

theorem evAgree_upTo_k [EvalAdmits A P] [DataFree A] (hO₁ : O₁.SoundRest) (h₁ : AlikeBut P P₁)
    (h₂ : AlikeBut P P₂) (hops : OpsAgree A P Q O₁ P₁ O₂ P₂) (hQ : AsmsIn A P Q)
    (hT : TypedBy A P O₁ P₁ O₂ P₂) (n : Int) (hI : ∀ m, m ≤ n → InterpsAgreeAt A P O₁ P₁ O₂ P₂ m) :
    ∀ (k : Nat) (m : Int), m.toNat ≤ k → m ≤ n → EvAgree A P Q O₁ P₁ O₂ P₂ m
  | 0, m, _, hm => evAgree_step hO₁ h₁ h₂ (hops.at m) (hI m hm) hQ hT (fun h => absurd h (by omega))
  | k + 1, m, _, hm => evAgree_step hO₁ h₁ h₂ (hops.at m) (hI m hm) hQ hT
      (fun _ => evAgree_upTo_k hO₁ h₁ h₂ hops hQ hT n hI k (m - 1) (by omega) (by omega))

/-- Evaluation agrees at the fuel `n` where the interpretations agree up to `n`. -/
theorem evAgree_upTo [EvalAdmits A P] [DataFree A] (hO₁ : O₁.SoundRest) (h₁ : AlikeBut P P₁)
    (h₂ : AlikeBut P P₂) (hops : OpsAgree A P Q O₁ P₁ O₂ P₂) (hQ : AsmsIn A P Q)
    (hT : TypedBy A P O₁ P₁ O₂ P₂) (n : Int) (hI : ∀ m, m ≤ n → InterpsAgreeAt A P O₁ P₁ O₂ P₂ m) :
    EvAgree A P Q O₁ P₁ O₂ P₂ n :=
  evAgree_upTo_k hO₁ h₁ h₂ hops hQ hT n hI _ n (Nat.le_refl _) (Int.le_refl _)

/-- Nothing is assumed of the assumptions. -/
theorem asmsIn_true (A : Ask) (P : Program) : AsmsIn A P (fun _ => True) :=
  ⟨fun _ _ _ _ _ _ _ _ => asmsOk_true _, fun _ _ _ _ _ _ => asmsOk_true _⟩

/-- Agreement below the fuel `n`, of `O₁` against `O₂` with values typed in `P`, and of the
oracles by which every assumption holds, which evaluate as the unguarded calls of the questions
do, with values typed in `Pu`. -/
def EvAgreeBelow (A : Ask) (P Pu : Program) (Q : Expr → Prop) (O₁ : Oracle) (P₁ : Program)
    (O₂ : Oracle) (P₂ : Program) (n : Int) : Prop :=
  0 < n → EvAgree A P Q O₁ P₁ O₂ P₂ (n - 1) ∧
    EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ (n - 1)

/-- The hypotheses of the agreement of evaluation where the questions and the interpretations
agree at each fuel given agreement below it. The questions compare values with the equalities of
sorts, which call functions without the guard: they agree from the unguarded agreement below,
with values typed in a program `Pu`, and assuming nothing, as those oracles assume everything; `Pu` may be `P` or, for instance, `P` without its
interpretations, so that the unguarded interpretations need not agree. -/
structure AgreeSteps (A : Ask) (P Pu : Program) (Q : Expr → Prop) (O₁ : Oracle) (P₁ : Program)
    (O₂ : Oracle) (P₂ : Program) : Prop where
  ops : ∀ n, (0 < n → EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ (n - 1)) →
    OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n
  opsU : ∀ n, (0 < n → EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ (n - 1)) →
    OpsAgreeAt A Pu (fun _ => False) O₁ P₁ O₂ P₂ n
  interps : ∀ n, EvAgreeBelow A P Pu Q O₁ P₁ O₂ P₂ n → InterpsAgreeAt A P O₁ P₁ O₂ P₂ n
  interpsU : ∀ n, EvAgreeBelow A P Pu Q O₁ P₁ O₂ P₂ n →
    InterpsAgreeAt A Pu O₁.unguarded P₁ O₂.unguarded P₂ n

theorem evAgree_steps_k [EvalAdmits A P] [EvalAdmits A Pu] [DataFree A] (hO₁ : O₁.SoundRest)
    (h₁ : AlikeBut P P₁) (h₂ : AlikeBut P P₂) (hu₁ : AlikeBut Pu P₁) (hu₂ : AlikeBut Pu P₂)
    (H : AgreeSteps A P Pu Q O₁ P₁ O₂ P₂) (hQ : AsmsIn A P Q)
    (hT : TypedBy A P O₁ P₁ O₂ P₂) (hTU : TypedBy A Pu O₁.unguarded P₁ O₂.unguarded P₂) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → EvAgree A P Q O₁ P₁ O₂ P₂ n ∧
      EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ n
  | k, n, hk => by
    have hb : EvAgreeBelow A P Pu Q O₁ P₁ O₂ P₂ n := fun h => by
      cases k with
      | zero => omega
      | succ k => exact evAgree_steps_k hO₁ h₁ h₂ hu₁ hu₂ H hQ hT hTU k (n - 1) (by omega)
    exact ⟨evAgree_step hO₁ h₁ h₂ (H.ops n fun h => (hb h).2) (H.interps n hb) hQ hT
        (fun h => (hb h).1),
      evAgree_step hO₁.unguarded hu₁ hu₂ (H.opsU n fun h => (hb h).2).unguarded (H.interpsU n hb)
        (asmsIn_true A Pu) hTU (fun h => (hb h).2)⟩

/-- **Evaluation agrees where the questions and the interpretations agree from agreement below
them**, at every fuel: in particular, the comparisons of values may call functions, whose
results agree by the induction, with the oracles by which every assumption holds. -/
theorem evAgree_steps [EvalAdmits A P] [EvalAdmits A Pu] [DataFree A] (hO₁ : O₁.SoundRest)
    (h₁ : AlikeBut P P₁) (h₂ : AlikeBut P P₂) (hu₁ : AlikeBut Pu P₁) (hu₂ : AlikeBut Pu P₂)
    (H : AgreeSteps A P Pu Q O₁ P₁ O₂ P₂) (hQ : AsmsIn A P Q)
    (hT : TypedBy A P O₁ P₁ O₂ P₂) (hTU : TypedBy A Pu O₁.unguarded P₁ O₂.unguarded P₂) (n : Int) :
    EvAgree A P Q O₁ P₁ O₂ P₂ n ∧
      EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ n :=
  evAgree_steps_k hO₁ h₁ h₂ hu₁ hu₂ H hQ hT hTU _ n (Nat.le_refl _)

/-- The steps where the questions agree at every fuel and the interpretations up to each fuel. -/
theorem AgreeSteps.of_upTo {A : Ask} {P Pu P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle}
    (hops : OpsAgree A P Q O₁ P₁ O₂ P₂) (hopsU : OpsAgree A Pu (fun _ => False) O₁ P₁ O₂ P₂)
    (hI : ∀ n, InterpsAgreeAt A P O₁ P₁ O₂ P₂ n)
    (hIU : ∀ n, InterpsAgreeAt A Pu O₁.unguarded P₁ O₂.unguarded P₂ n) :
    AgreeSteps A P Pu Q O₁ P₁ O₂ P₂ :=
  ⟨fun n _ => hops.at n, fun n _ => hopsU.at n, fun n _ => hI n, fun n _ => hIU n⟩

end

section
variable {A : Ask} {Q : Expr → Prop} {O O' : Oracle} {P P' : Program}

/-- **Evaluation agrees across interpretations.** Where `P'` differs from `P` only in its
interpretations, which have the same results as those of `P` at arguments of their types, and the
oracles answer alike at values of `TCVA A P`, a type-checked expression, in an environment of
such values, has the same results in both programs but running out of fuel, maybe with
different fuels: the same values, and it gets stuck in one where it gets stuck in the other. -/
theorem eval_interps_iff [EvalAdmits A P] [DataFree A] [CollsOk A O P] (hO : O.SoundRest)
    (hO' : O'.SoundRest) (hM : CallMono O P) (hP : AlikeBut P P') (hops : OpsAgree A P Q O P O' P')
    (hops' : OpsAgree A P Q O' P' O P) (hI : InterpsAgree A P O P O' P')
    (hI' : InterpsAgree A P O' P' O P) (hQ : AsmsIn A P Q)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} {tys : List TypeBinding} {vs vs0 : List Binding} {Γ0 : List (Id × Ty)}
    (hok : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hL : LamsAt A P GT σ Γ0 tys vs0 Γ e)
    (hR : Rooted Γ0 vs0 Γ vs) (hE : CtxVA A P Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) (he : AsmsOk Q e) (r : Result Value) (hr : r ≠ .OutOfFuel) :
    (∃ n, eval O P true n (.Env tys vs) e = r) ↔ ∃ n, eval O' P' true n (.Env tys vs) e = r := by
  have hT : TypedBy A P O P O' P' := fun n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv _ =>
    tcva_eval_at hO hM n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv
  have hT' : TypedBy A P O' P' O P := fun _ GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v _ hv =>
    let ⟨N, hN⟩ := hv
    tcva_eval_at hO hM N GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v (hN N (Int.le_refl _))
  constructor
  · rintro ⟨n, rfl⟩
    exact (evAgree hO (AlikeBut.refl P) hP hops hI hQ hT n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE
      hB hag he hr).exists
  · rintro ⟨n, rfl⟩
    exact (evAgree hO' hP (AlikeBut.refl P) hops' hI' hQ hT' n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR
      hE hB hag he hr).exists

/-- Termination agrees across interpretations. -/
theorem eval_interps_terminates [EvalAdmits A P] [DataFree A] [CollsOk A O P] (hO : O.SoundRest)
    (hO' : O'.SoundRest) (hM : CallMono O P) (hP : AlikeBut P P') (hops : OpsAgree A P Q O P O' P')
    (hops' : OpsAgree A P Q O' P' O P) (hI : InterpsAgree A P O P O' P')
    (hI' : InterpsAgree A P O' P' O P) (hQ : AsmsIn A P Q)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} {tys : List TypeBinding} {vs vs0 : List Binding} {Γ0 : List (Id × Ty)}
    (hok : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hL : LamsAt A P GT σ Γ0 tys vs0 Γ e)
    (hR : Rooted Γ0 vs0 Γ vs) (hE : CtxVA A P Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) (he : AsmsOk Q e) :
    (∃ n, eval O P true n (.Env tys vs) e ≠ .OutOfFuel) ↔
      ∃ n, eval O' P' true n (.Env tys vs) e ≠ .OutOfFuel := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (eval_interps_iff hO hO' hM hP hops hops' hI hI' hQ hGT hok hL hR hE hB hag he
      _ hn).1 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (eval_interps_iff hO hO' hM hP hops hops' hI hI' hQ hGT hok hL hR hE hB hag he
      _ hn).2 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩

end

end Inox.Joined
