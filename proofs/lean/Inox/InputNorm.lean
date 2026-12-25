/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.FMono
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Values up to a rewriting of the expressions that they hold

A closure holds the body of its lambda, and a proposition in value position its term. Where an
expression is rewritten into another of the same meaning, as the reader of the input reads the
body of a lambda back in another form, the values that the two give differ in the expressions
that they hold. `normV f` rewrites by `f` every expression that a value holds, through the data and
the captured environments, and `normP f` every body of a program. The evaluation of a rewritten
expression is compared with that of the expression up to `normV`.

This module gives the rewriting of values and its first facts: it keeps the scalars, it commutes
with the lookup of variables and with the binding of parameters.
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable (f : Expr → Expr)

mutual
/-- The value `v`, with each expression that it holds rewritten by `f`. -/
def normV : Value → Value
  | .TupleV xs => .TupleV (normVs xs)
  | .ClosureV ps b env => .ClosureV ps (f b) (normEnv env)
  | .SetV t xs => .SetV t (normVs xs)
  | .BagV t es => .BagV t (normBag es)
  | .MapV k w es d => .MapV k w (normMap es) (normV d)
  | .ADTV c tps xs => .ADTV c tps (normVs xs)
  | .PropV t env => .PropV (f t) (normEnv env)
  | v => v

def normVs : List Value → List Value
  | [] => []
  | v :: vs => normV v :: normVs vs

def normBag : List BagEntry → List BagEntry
  | [] => []
  | .BagEntry v n :: es => .BagEntry (normV v) n :: normBag es

def normMap : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es => .MapEntry (normV k) (normV v) :: normMap es

def normEnv : Env → Env
  | .Env tys bs => .Env tys (normBinds bs)

def normBinds : List Binding → List Binding
  | [] => []
  | .Binding x v :: bs => .Binding x (normV v) :: normBinds bs
end

/-- The function `fd`, with its body rewritten by `f`. -/
def normFD : FunDef → FunDef
  | .FunDef g tps xs ts r b => .FunDef g tps xs ts r (f b)

/-- The interpretation `i`, with its body rewritten by `f`. -/
def normI : Interpretation → Interpretation
  | .Interpretation u tps xs ts r b => .Interpretation u tps xs ts r (f b)

/-- The program `P`, with the bodies of its functions and interpretations rewritten by `f`. -/
def normP : Program → Program
  | .Program fs cs ss is eq ft => .Program (fs.map (normFD f)) cs ss (is.map (normI f)) eq ft

theorem normVs_eq : ∀ (vs : List Value), normVs f vs = vs.map (normV f)
  | [] => rfl
  | v :: vs => by simp only [normVs, List.map_cons, normVs_eq vs]

/-- The lookup of a variable in rewritten bindings is the rewriting of its lookup. -/
theorem lookup_normBinds (x : Id) : ∀ (bs : List Binding),
    lookup_var (normBinds f bs) x = match lookup_var bs x with
      | .Ok v => .Ok (normV f v) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
  | [] => rfl
  | .Binding y v :: bs => by
    simp only [normBinds, lookup_var]
    split
    · rfl
    · exact lookup_normBinds x bs

theorem normBinds_append : ∀ (bs cs : List Binding),
    normBinds f (append_env bs cs) = append_env (normBinds f bs) (normBinds f cs)
  | [], _ => rfl
  | .Binding _ _ :: bs, cs => by simp only [append_env, normBinds, normBinds_append bs cs]

/-- The binding of parameters to rewritten values is the rewriting of the binding. -/
theorem bind_all_norm : ∀ (ids : List Id) (vs : List Value),
    bind_all ids (normVs f vs) = match bind_all ids vs with
      | .Ok bs => .Ok (normBinds f bs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, v :: vs => by
    simp only [normVs, bind_all, bind_all_norm xs vs]
    cases bind_all xs vs <;> rfl

theorem trim_normBinds {e e' : Expr} (he : ∀ x, occurs_free x e' = occurs_free x e) :
    ∀ (seen : List Id) (bs : List Binding),
      trim_vars e' seen (normBinds f bs) = normBinds f (trim_vars e seen bs)
  | _, [] => rfl
  | seen, .Binding y v :: bs => by
    simp only [normBinds, trim_vars, he y]
    split
    · simp only [normBinds, trim_normBinds he (y :: seen) bs]
    · exact trim_normBinds he (y :: seen) bs

theorem insert_normBinds (x : Id) (v : Value) : ∀ (bs : List Binding),
    insert_binding (.Binding x (normV f v)) (normBinds f bs) =
      normBinds f (insert_binding (.Binding x v) bs)
  | [] => rfl
  | .Binding y w :: bs => by
    simp only [normBinds, insert_binding]
    split
    · rfl
    · simp only [normBinds, insert_normBinds x v bs]

theorem sort_normBinds : ∀ (bs : List Binding),
    sort_bindings (normBinds f bs) = normBinds f (sort_bindings bs)
  | [] => rfl
  | .Binding x v :: bs => by
    simp only [normBinds, sort_bindings, sort_normBinds bs, insert_normBinds]

/-- What a lambda captures of a rewritten environment is the rewriting of what it captures, where
the rewriting keeps the free variables of the lambda. -/
theorem capture_norm {e e' : Expr} (he : ∀ x, occurs_free x e' = occurs_free x e) (env : Env) :
    capture (normEnv f env) e' = normEnv f (capture env e) := by
  cases env
  simp only [normEnv, capture, trim_normBinds f he, sort_normBinds]

end

/-! ## Values whose expressions are good

The simulation holds of the expressions that meet a condition `Good`, as the read-back of the
input holds of the expressions that meet `EvalOk`. A value is good where every expression that it
holds is. -/

section
variable (Good : Expr → Prop)

mutual
/-- Every expression that `v` holds is good. -/
def WFV : Value → Prop
  | .TupleV xs => WFVs xs
  | .ClosureV _ b env => Good b ∧ WFEnv env
  | .SetV _ xs => WFVs xs
  | .BagV _ es => WFBag es
  | .MapV _ _ es d => WFMap es ∧ WFV d
  | .ADTV _ _ xs => WFVs xs
  | .PropV t env => Good t ∧ WFEnv env
  | _ => True

def WFVs : List Value → Prop
  | [] => True
  | v :: vs => WFV v ∧ WFVs vs

def WFBag : List BagEntry → Prop
  | [] => True
  | .BagEntry v _ :: es => WFV v ∧ WFBag es

def WFMap : List MapEntry → Prop
  | [] => True
  | .MapEntry k v :: es => WFV k ∧ WFV v ∧ WFMap es

def WFEnv : Env → Prop
  | .Env _ bs => WFBinds bs

def WFBinds : List Binding → Prop
  | [] => True
  | .Binding _ v :: bs => WFV v ∧ WFBinds bs
end

theorem wf_lookup {x : Id} : ∀ {bs : List Binding} {v : Value}, WFBinds Good bs →
    lookup_var bs x = .Ok v → WFV Good v
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: bs, v, hw, h => by
    simp only [lookup_var] at h
    simp only [WFBinds] at hw
    split at h
    · cases h; exact hw.1
    · exact wf_lookup hw.2 h

theorem wf_trim {e : Expr} : ∀ {seen : List Id} {bs : List Binding}, WFBinds Good bs →
    WFBinds Good (trim_vars e seen bs)
  | _, [], _ => trivial
  | seen, .Binding y v :: bs, h => by
    simp only [WFBinds] at h
    simp only [trim_vars]
    split
    · exact ⟨h.1, wf_trim h.2⟩
    · exact wf_trim h.2

theorem wf_insert {x : Id} {v : Value} (hv : WFV Good v) : ∀ {bs : List Binding}, WFBinds Good bs →
    WFBinds Good (insert_binding (.Binding x v) bs)
  | [], _ => ⟨hv, trivial⟩
  | .Binding y w :: bs, h => by
    simp only [WFBinds] at h
    simp only [insert_binding]
    split
    · exact ⟨hv, h.1, h.2⟩
    · exact ⟨h.1, wf_insert hv h.2⟩

theorem wf_sort : ∀ {bs : List Binding}, WFBinds Good bs → WFBinds Good (sort_bindings bs)
  | [], _ => trivial
  | .Binding _ _ :: _, h => by
    simp only [WFBinds] at h
    simp only [sort_bindings]
    exact wf_insert Good h.1 (wf_sort h.2)

theorem wf_capture {env : Env} (e : Expr) (h : WFEnv Good env) : WFEnv Good (capture env e) := by
  cases env
  simp only [WFEnv, capture] at h ⊢
  exact wf_sort Good (wf_trim Good h)

end

/-! ## The simulation at a fuel -/

section
variable (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)

/-- At the fuel `fuel`, wherever `a` has a value (with the assumptions `As`) in a good environment, the value is good, and `a'`
has its rewriting in the rewritten environment and program (with the assumptions `As'`). -/
def SimAt (fuel : Int) (a a' : Expr) : Prop :=
  ∀ env v, WFEnv Good env → fevalA As noGraph O P fuel env a = .Ok v →
    WFV Good v ∧ fevalA As' noGraph O (normP f P) fuel (normEnv f env) a' = .Ok (normV f v)

/-- The same of lists of expressions, element by element. -/
def SimsAt (fuel : Int) (as as' : List Expr) : Prop :=
  ∀ env vs, WFEnv Good env → feval_listA As noGraph O P fuel env as = .Ok vs →
    WFVs Good vs ∧ feval_listA As' noGraph O (normP f P) fuel (normEnv f env) as' = .Ok (normVs f vs)

/-- At the fuel `fuel`, the application of a good value to good arguments is simulated. -/
def AppAt (fuel : Int) : Prop :=
  ∀ g vs r, WFV Good g → WFVs Good vs → fapplyA As noGraph O P fuel g vs = .Ok r →
    WFV Good r ∧ fapplyA As' noGraph O (normP f P) fuel (normV f g) (normVs f vs) = .Ok (normV f r)

variable {f Good As As' O P} {fuel : Int}

theorem sims_nil : SimsAt f Good As As' O P fuel [] [] := fun _ _ _ h => by
  simp only [feval_listA] at h ⊢; cases h; exact ⟨trivial, rfl⟩

theorem sims_cons {a a' : Expr} {as as' : List Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hs : SimsAt f Good As As' O P fuel as as') : SimsAt f Good As As' O P fuel (a :: as) (a' :: as') := by
  intro env vs he h
  rw [feval_listA] at h ⊢
  rcases hv : fevalA As noGraph O P fuel env a with v | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    cases h
  obtain ⟨w1, e1⟩ := ha env v he hv
  obtain ⟨w2, e2⟩ := hs env ws he hw
  refine ⟨⟨w1, w2⟩, ?_⟩
  simp only [e1, e2, normVs]

theorem scong_Variable (x : Id) : SimAt f Good As As' O P fuel (.Variable x) (.Variable x) := by
  intro env v he h
  cases env with
  | Env tys bs =>
    simp only [fevalA, env_vars] at h
    simp only [WFEnv] at he
    refine ⟨wf_lookup Good he h, ?_⟩
    simp only [normEnv, fevalA, env_vars, lookup_normBinds, h]

theorem scong_Let (x : Id) {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.Let x a b) (.Let x a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv] at h <;>
    try cases h
  obtain ⟨w1, e1⟩ := ha env w he hv
  have he' : WFEnv Good (env_bind env x w) := by
    cases env; simp only [env_bind, WFEnv, WFBinds] at he ⊢; exact ⟨w1, he⟩
  obtain ⟨w2, e2⟩ := hb _ v he' h
  refine ⟨w2, ?_⟩
  rw [fevalA, e1]
  have : env_bind (normEnv f env) x (normV f w) = normEnv f (env_bind env x w) := by
    cases env; rfl
  simp only [this, e2]

theorem scong_Lambda (ps : List Param) {b : Expr} (hb : Good b)
    (hfv : ∀ x, occurs_free x (.Lambda ps (f b)) = occurs_free x (.Lambda ps b)) :
    SimAt f Good As As' O P fuel (.Lambda ps b) (.Lambda ps (f b)) := by
  intro env v he h
  simp only [fevalA, Result.Ok.injEq] at h
  subst h
  refine ⟨⟨hb, wf_capture Good _ he⟩, ?_⟩
  simp only [fevalA, normV, capture_norm f hfv]

theorem scong_Application {g g' : Expr} {as as' : List Expr} (hg : SimAt f Good As As' O P fuel g g')
    (hs : SimsAt f Good As As' O P fuel as as') (happ : AppAt f Good As As' O P fuel) :
    SimAt f Good As As' O P fuel (.Application g as) (.Application g' as') := by
  intro env v he h
  rw [fevalA] at h
  rcases hv : fevalA As noGraph O P fuel env g with w | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    try cases h
  obtain ⟨w1, e1⟩ := hg env w he hv
  obtain ⟨w2, e2⟩ := hs env ws he hw
  obtain ⟨w3, e3⟩ := happ w ws v w1 w2 h
  refine ⟨w3, ?_⟩
  rw [fevalA, e1]
  simp only [e2, e3]

end

/-- The oracle answers the questions about rewritten values, in the rewritten program `normP f P`,
as it answers them about the values in the program `P`: where it gives an answer about the latter, it gives
the same answer, or the rewritten value, about the former. Where `f` rewrites each expression into
one of the same meaning, a sound oracle, whose answers follow the meaning of the values, does. -/
structure NormResp (f : Expr → Expr) (O : Oracle) (P : Program) : Prop where
  value_eq : ∀ fuel a b r, O.value_eq P fuel a b = .Ok r →
    O.value_eq (normP f P) fuel (normV f a) (normV f b) = .Ok r
  set_contains : ∀ fuel xs a r, O.set_contains P fuel xs a = .Ok r →
    O.set_contains (normP f P) fuel (normVs f xs) (normV f a) = .Ok r
  subset : ∀ fuel xs ys r, O.subset P fuel xs ys = .Ok r →
    O.subset (normP f P) fuel (normVs f xs) (normVs f ys) = .Ok r
  bag_get : ∀ fuel es a r, O.bag_get P fuel es a = .Ok r →
    O.bag_get (normP f P) fuel (normBag f es) (normV f a) = .Ok r
  map_get : ∀ fuel es k d r, O.map_get P fuel es k d = .Ok r →
    O.map_get (normP f P) fuel (normMap f es) (normV f k) (normV f d) = .Ok (normV f r)

end Inox.InputNorm
