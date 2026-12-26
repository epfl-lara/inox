/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.Quotient.Equal
public import Inox.Quotient.Scalar
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Expressions that satisfy a law

An encoder that inlines the members of a quotient leaves expressions that read the parts of a
representation, as `x.frac.num * y.frac.denom < x.frac.denom * y.frac.num` for the order of the
rationals. No rule on the parts of the expression accepts them, as the parts tell the members of a
class apart, and only the whole doesn't. Such an expression is declared as a template (`Tm`): an
expression with holes, that stand for any expressions that don't read the variables that the
template binds. `Inst` says that an expression is an instance of a template, for expressions in the
holes, up to the names of the bound variables.

`Tm.den` is the value of a template for values of its holes, without fuel, environments or graphs.
An evaluation of an instance gives the value of the template for those of its holes (`inst_up`), and
an instance has the value of its template (`inst_down`), so a law of the template is one of all its
instances. A hole may have no value, where its instance isn't evaluated.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono Inox.Local

/-- The operators on one value of templates. -/
inductive TOp1 | not | neg
  deriving DecidableEq

/-- The operators on two values of templates. -/
inductive TOp2 | plus | minus | times | div | rem | mod | lt | gt | le | ge
  deriving DecidableEq

/-- An expression with holes and bound variables: `bound i` is the variable that the `i`-th
enclosing `bind` binds. -/
inductive Tm : Type where
  | hole (i : Nat)
  | bound (i : Nat)
  | int (k : Int)
  | bool (b : Bool)
  | op1 (o : TOp1) (a : Tm)
  | op2 (o : TOp2) (a b : Tm)
  | eq (a b : Tm)
  | ite (c a b : Tm)
  | assume (p a : Tm)
  | bind (a b : Tm)
  | sel (a : Tm) (s : Id)
  | adt (c : Id) (θ : List Ty) (as : List Tm)

def TOp1.expr : TOp1 → Expr → Expr
  | .not => .Not
  | .neg => .UMinus

def TOp2.expr : TOp2 → Expr → Expr → Expr
  | .plus => .Plus
  | .minus => .Minus
  | .times => .Times
  | .div => .Division
  | .rem => .Remainder
  | .mod => .Modulo
  | .lt => .LessThan
  | .gt => .GreaterThan
  | .le => .LessEquals
  | .ge => .GreaterEquals

/-- The value of a result that has one. -/
def okOf {α : Type} : Result α → Option α
  | .Ok v => some v
  | _ => none

theorem okOf_iff {α : Type} {r : Result α} {v : α} : okOf r = some v ↔ r = .Ok v := by
  cases r <;> simp [okOf]

def TOp1.sem : TOp1 → Value → Option Value
  | .not, .BoolV b => some (.BoolV (!b))
  | .not, _ => none
  | .neg, v => okOf (arith_neg v)

def TOp2.sem : TOp2 → Value → Value → Option Value
  | .plus, x, y => okOf (arith_plus x y)
  | .minus, x, y => okOf (arith_minus x y)
  | .times, x, y => okOf (arith_times x y)
  | .div, x, y => okOf (arith_div x y)
  | .rem, x, y => okOf (arith_rem x y)
  | .mod, x, y => okOf (arith_mod x y)
  | .lt, x, y => (okOf (arith_lt x y)).map .BoolV
  | .gt, x, y => (okOf (arith_lt y x)).map .BoolV
  | .le, x, y => (okOf (arith_le x y)).map .BoolV
  | .ge, x, y => (okOf (arith_le y x)).map .BoolV

/-- The field `s` of a value. -/
def selV (P : Program) (s : Id) : Value → Option Value
  | .ADTV c _ vs => match lookup_ctor (ctors P) c with
    | .Ok (.Constructor _ _ fs) => okOf (select_field fs vs s)
    | _ => none
  | _ => none

/-- What the values of templates read of a program: the invariants of the values that they build,
and the equality of values. -/
structure Sem where
  inv : Id → List Ty → List Value → Prop
  eq : Value → Value → Option Value

section
variable (P : Program) (S : Sem) (h : Nat → Option Value)

open Classical in
mutual
/-- The value of a template, for values of its holes and of its bound variables. -/
noncomputable def Tm.den (ρ : List Value) : Tm → Option Value
  | .hole i => h i
  | .bound i => ρ[i]?
  | .int k => some (.IntV k)
  | .bool b => some (.BoolV b)
  | .op1 o a => (Tm.den ρ a).bind o.sem
  | .op2 o a b => (Tm.den ρ a).bind fun x => (Tm.den ρ b).bind (o.sem x)
  | .eq a b => (Tm.den ρ a).bind fun x => (Tm.den ρ b).bind (S.eq x)
  | .ite c a b => match Tm.den ρ c with
    | some (.BoolV true) => Tm.den ρ a
    | some (.BoolV false) => Tm.den ρ b
    | _ => none
  | .assume p a => match Tm.den ρ p with
    | some (.BoolV true) => Tm.den ρ a
    | _ => none
  | .bind a b => match Tm.den ρ a with
    | some v => Tm.den (v :: ρ) b
    | none => none
  | .sel a s => (Tm.den ρ a).bind (selV P s)
  | .adt c θ as => (Tm.dens ρ as).bind fun xs => if S.inv c θ xs then some (.ADTV c θ xs) else none
noncomputable def Tm.dens (ρ : List Value) : List Tm → Option (List Value)
  | [] => some []
  | a :: as => (Tm.den ρ a).bind fun x => (Tm.dens ρ as).map (x :: ·)
end
end

mutual
/-- The template `t` selects the field `s` somewhere. -/
def Tm.HasSel (s : Id) : Tm → Prop
  | .op1 _ a => a.HasSel s
  | .op2 _ a b | .eq a b | .assume a b | .bind a b => a.HasSel s ∨ b.HasSel s
  | .ite c a b => c.HasSel s ∨ a.HasSel s ∨ b.HasSel s
  | .sel a s' => s' = s ∨ a.HasSel s
  | .adt _ _ as => Tm.HasSelL s as
  | _ => False
/-- One of the templates `as` selects the field `s`. -/
def Tm.HasSelL (s : Id) : List Tm → Prop
  | [] => False
  | a :: as => a.HasSel s ∨ Tm.HasSelL s as
end

theorem Tm.hasSelL_of_mem {s : Id} {a : Tm} : ∀ {as : List Tm}, a ∈ as → a.HasSel s →
    Tm.HasSelL s as
  | _ :: _, .head _, h => .inl h
  | _ :: _, .tail _ m, h => .inr (Tm.hasSelL_of_mem m h)

/-- `e` is an instance of a template, for the expressions `es` in its holes, where the variables
`ρ` are bound. The constructors that it builds values with satisfy `C`, at their type arguments. -/
inductive Inst (O : Oracle) (C : Id → List Ty → Prop) (tys : List TypeBinding) (es : List Expr) :
    List Id → Tm → Expr → Prop where
  | hole {ρ i e} : es[i]? = some e → (∀ y ∈ ρ, occurs_free y e = false) →
      Inst O C tys es ρ (.hole i) e
  | bound {ρ i x} : ρ[i]? = some x → (∀ j, j < i → ρ[j]? ≠ some x) →
      Inst O C tys es ρ (.bound i) (.Variable x)
  | int {ρ k} : Inst O C tys es ρ (.int k) (.IntegerLiteral k)
  | bool {ρ b} : Inst O C tys es ρ (.bool b) (.BooleanLiteral b)
  | op1 {ρ o a e} : Inst O C tys es ρ a e → Inst O C tys es ρ (.op1 o a) (o.expr e)
  | op2 {ρ o a b e f} : Inst O C tys es ρ a e → Inst O C tys es ρ b f →
      Inst O C tys es ρ (.op2 o a b) (o.expr e f)
  | eq {ρ a b e f} : Inst O C tys es ρ a e → Inst O C tys es ρ b f →
      Inst O C tys es ρ (.eq a b) (.Equals e f)
  | ite {ρ c a b d e f} : Inst O C tys es ρ c d → Inst O C tys es ρ a e → Inst O C tys es ρ b f →
      Inst O C tys es ρ (.ite c a b) (.IfExpr d e f)
  | assume {ρ p a d e} : Inst O C tys es ρ p d → Inst O C tys es ρ a e →
      Inst O C tys es ρ (.assume p a) (.Assume d e)
  | bind {ρ a b x e f} : Inst O C tys es ρ a e → Inst O C tys es (x :: ρ) b f →
      Inst O C tys es ρ (.bind a b) (.Let x e f)
  | sel {ρ a s e} : Inst O C tys es ρ a e → Inst O C tys es ρ (.sel a s) (.ADTSelector e s)
  | adt {ρ c as tps fs} : C c (tag O tys tps) → as.length = fs.length →
      (∀ p ∈ as.zip fs, Inst O C tys es ρ p.1 p.2) →
      Inst O C tys es ρ (.adt c (tag O tys tps) as) (.ADT c tps fs)

/-- The template isn't a hole or a bound variable. -/
def Tm.proper : Tm → Bool
  | .hole _ | .bound _ => false
  | _ => true

/-- The instances of a proper template hold or fail as their values do. -/
theorem Inst.propForm {O : Oracle} {C : Id → List Ty → Prop} {tys : List TypeBinding} {es : List Expr}
    {ρ : List Id} {t : Tm} {e : Expr} (h : Inst O C tys es ρ t e) (ht : t.proper = true) :
    propForm e = false := by
  cases h <;> first
    | rfl
    | (cases ‹TOp1› <;> rfl)
    | (cases ‹TOp2› <;> rfl)
    | cases ht

theorem Inst.not_lambda {O : Oracle} {C : Id → List Ty → Prop} {tys : List TypeBinding}
    {es : List Expr} {ρ : List Id} {t : Tm} {ps : List Param} {b : Expr}
    (h : Inst O C tys es ρ t (.Lambda ps b)) : t.proper = false := by
  generalize he : Expr.Lambda ps b = e at h
  cases h <;> first
    | rfl
    | cases he
    | (cases ‹TOp1› <;> cases he)
    | (cases ‹TOp2› <;> cases he)

/-! ## The operators -/

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

theorem op1_iff {o : TOp1} {a : Expr} {v : Value} : fevalA A G O P n env (o.expr a) = .Ok v ↔
    ∃ x, fevalA A G O P n env a = .Ok x ∧ o.sem x = some v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    cases o <;> simp only [TOp1.expr, fevalA, feval_boolA, hx, TOp1.sem, okOf_iff,
      Result.Ok.injEq, exists_eq_left']
    cases x <;> simp
  | _ => cases o <;> simp [TOp1.expr, fevalA, feval_boolA, hx]

theorem op2_iff {o : TOp2} {a b : Expr} {v : Value} : fevalA A G O P n env (o.expr a b) = .Ok v ↔
    ∃ x y, fevalA A G O P n env a = .Ok x ∧ fevalA A G O P n env b = .Ok y ∧ o.sem x y = some v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    cases hy : fevalA A G O P n env b with
    | Ok y =>
      cases o <;> simp only [TOp2.expr, fevalA, hx, hy, TOp2.sem, okOf_iff, Option.map_eq_some_iff,
        Result.Ok.injEq, exists_eq_left', exists_and_left] <;>
        (split <;> simp_all)
    | _ => cases o <;> simp [TOp2.expr, fevalA, hx, hy]
  | _ => cases o <;> simp [TOp2.expr, fevalA, hx]

theorem sel_iff {a : Expr} {s : Id} {v : Value} (hs : G.sel s = none) :
    fevalA A G O P n env (.ADTSelector a s) = .Ok v ↔
      ∃ x, fevalA A G O P n env a = .Ok x ∧ selV P s x = some v := by
  cases P with | Program fs cs ss is eqm ft =>
  rw [fevalA]
  cases fevalA A G O (.Program fs cs ss is eqm ft) n env a with
  | Ok x =>
    simp only [Result.Ok.injEq, exists_eq_left', hs]
    cases x <;> simp only [selV, ctors, reduceCtorEq]
    split <;> simp_all [okOf_iff]
  | _ => simp

end

/-! ## Instances -/

/-- The bindings of the bound variables, in front of an environment. -/
def bnds (β : List (Id × Value)) (vs : List Binding) : List Binding :=
  β.map (fun p => .Binding p.1 p.2) ++ vs

theorem lookup_bnds_free {x : Id} {vs : List Binding} : ∀ {β : List (Id × Value)},
    x ∉ β.map Prod.fst → lookup_var (bnds β vs) x = lookup_var vs x
  | [], _ => rfl
  | (y, v) :: β, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [bnds, List.map_cons, List.cons_append, lookup_var, h.1, dite_false]
    exact lookup_bnds_free h.2

theorem lookup_bnds {x : Id} {vs : List Binding} : ∀ {β : List (Id × Value)} {i : Nat},
    (β.map Prod.fst)[i]? = some x → (∀ j, j < i → (β.map Prod.fst)[j]? ≠ some x) →
      ∃ v, (β.map Prod.snd)[i]? = some v ∧ lookup_var (bnds β vs) x = .Ok v
  | [], _, h, _ => by simp at h
  | (y, v) :: β, 0, h, _ => by
    simp at h; subst h
    exact ⟨v, rfl, by simp [bnds, lookup_var]⟩
  | (y, v) :: β, i + 1, h, hj => by
    have hy : x ≠ y := fun e => hj 0 (by omega) (by simp [e])
    obtain ⟨w, h1, h2⟩ := lookup_bnds (vs := vs) (β := β) (i := i) (by simpa using h)
      fun j hj' => by simpa using hj (j + 1) (by omega)
    refine ⟨w, by simpa using h1, ?_⟩
    simp only [bnds, List.map_cons, List.cons_append, lookup_var, hy, dite_false]
    exact h2

/-- An expression that doesn't read the bound variables has the same value under them. -/
theorem feval_bnds {A : Asm} (hA : FLocal.ALocal A) {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {tys : List TypeBinding} {β : List (Id × Value)} {vs : List Binding} {e : Expr}
    (h : ∀ y ∈ β.map Prod.fst, occurs_free y e = false) :
    fevalA A G O P n (.Env tys (bnds β vs)) e = fevalA A G O P n (.Env tys vs) e :=
  (FLocal.flocal_all hA _).1 e (Nat.lt_succ_self _) n tys _ _ fun z hz =>
    lookup_bnds_free fun hm => by rw [h z hm] at hz; cases hz

section
variable {O : Oracle} {P : Program} {C : Id → List Ty → Prop} {tys : List TypeBinding}
  {es : List Expr} {vs : List Binding} {S : Sem} {h : Nat → Option Value}

/-- The value of an instance is that of the template for the values of its holes. -/
theorem inst_up {A : Asm} (hA : FLocal.ALocal A) {G : Graph} {n : Int}
    (hh : ∀ i e v, es[i]? = some e → fevalA A G O P n (.Env tys vs) e = .Ok v → h i = some v)
    (hq : ∀ x y b, O.value_eq P n x y = .Ok b → S.eq x y = some (.BoolV b))
    (hc : ∀ {c tps vars xs v}, C c (tag O tys tps) →
      fconstructA A G O P n (.Env tys vars) c tps xs = .Ok v →
        v = .ADTV c (tag O tys tps) xs ∧ S.inv c (tag O tys tps) xs)
    {ρ : List Id} {t : Tm} {e : Expr} (hi : Inst O C tys es ρ t e) :
    (∀ s, t.HasSel s → G.sel s = none) → ∀ {β : List (Id × Value)} {v : Value}, β.map Prod.fst = ρ →
      fevalA A G O P n (.Env tys (bnds β vs)) e = .Ok v →
        t.den P S h (β.map Prod.snd) = some v := by
  induction hi with
  | hole h1 h2 =>
    intro hG β v hβ hv
    rw [feval_bnds hA (hβ ▸ h2)] at hv
    rw [Tm.den]; exact hh _ _ _ h1 hv
  | bound h1 h2 =>
    intro hG β v hβ hv
    subst hβ
    rw [fevalA] at hv
    obtain ⟨w, h3, h4⟩ := lookup_bnds (vs := vs) h1 h2
    simp only [env_vars, h4, Result.Ok.injEq] at hv
    rw [Tm.den, h3, hv]
  | int => intro hG β v _ hv; rw [fevalA] at hv; cases hv; rw [Tm.den]
  | bool => intro hG β v _ hv; rw [fevalA] at hv; cases hv; rw [Tm.den]
  | op1 _ ih =>
    intro hG β v hβ hv
    obtain ⟨x, h1, h2⟩ := op1_iff.1 hv
    rw [Tm.den, ih (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h1]; exact h2
  | op2 _ _ iha ihb =>
    intro hG β v hβ hv
    obtain ⟨x, y, h1, h2, h3⟩ := op2_iff.1 hv
    rw [Tm.den, iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h1, ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h2]; exact h3
  | eq _ _ iha ihb =>
    intro hG β v hβ hv
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next x hx =>
    split at hv <;> try cases hv
    next y hy =>
    split at hv <;> cases hv
    next b hb =>
    rw [Tm.den, iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hx, ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hy]; exact hq _ _ _ hb
  | ite _ _ _ ihc iha ihb =>
    intro hG β v hβ hv
    rw [fevalA, feval_boolA] at hv
    split at hv <;> try cases hv
    next b hb =>
    split at hb <;> try cases hb
    next x hx =>
    split at hb <;> cases hb
    rw [Tm.den, ihc (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hx]
    cases b
    · exact ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ (by simpa using hv)
    · exact iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ (by simpa using hv)
  | assume _ _ ihp iha =>
    intro hG β v hβ hv
    rw [fevalA, feval_boolA] at hv
    split at hv <;> try cases hv
    next b hb =>
    split at hb <;> try cases hb
    next x hx =>
    split at hb <;> cases hb
    rw [Tm.den, ihp (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hx]
    cases b
    · simp at hv
    · exact iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ (by simpa using hv)
  | @bind ρ a b x e f _ _ iha ihb =>
    intro hG β v hβ hv
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next u hu =>
    rw [Tm.den, iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hu]
    exact ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) (β := (x, u) :: β) (by simp [hβ]) hv
  | sel _ ih =>
    intro hG β v hβ hv
    obtain ⟨x, h1, h2⟩ := sel_iff (hG _ (.inl rfl)) |>.1 hv
    rw [Tm.den, ih (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h1]; exact h2
  | @adt ρ c as tps fs hC hl _ ih =>
    intro hG β v hβ hv
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next xs hxs =>
    obtain ⟨rfl, h2⟩ := hc hC hv
    have key : ∀ {as : List Tm} {fs : List Expr} {xs : List Value}, as.length = fs.length →
        (∀ p ∈ as.zip fs, ∀ {β : List (Id × Value)} {v : Value}, β.map Prod.fst = ρ →
          fevalA A G O P n (.Env tys (bnds β vs)) p.2 = .Ok v →
            p.1.den P S h (β.map Prod.snd) = some v) →
        feval_listA A G O P n (.Env tys (bnds β vs)) fs = .Ok xs →
          Tm.dens P S h (β.map Prod.snd) as = some xs := by
      intro as
      induction as with
      | nil =>
        intro fs xs hl _ hx
        cases fs with | cons => cases hl | nil =>
        rw [feval_listA] at hx; cases hx; rw [Tm.dens]
      | cons a as iha =>
        intro fs xs hl H hx
        cases fs with | nil => cases hl | cons f fs =>
        rw [feval_listA] at hx
        split at hx <;> try cases hx
        next y hy =>
        split at hx <;> cases hx
        next ys hys =>
        rw [Tm.dens, H (a, f) List.mem_cons_self hβ hy,
          iha (by simpa using hl) (fun p m => H p (List.mem_cons_of_mem _ m)) hys]
        rfl
    rw [Tm.den, key hl (fun p m => ih p m (fun s h => hG s (by simp only [Tm.HasSel]; exact Tm.hasSelL_of_mem (List.of_mem_zip m).1 h))) hxs]
    simp [h2]

/-- An instance has the value of its template for values of its holes. -/
theorem inst_down {G : Graph}
    (hh : ∀ i v, h i = some v → ∃ e, es[i]? = some e ∧ Ev (fun m => feval G O P m (.Env tys vs) e) v)
    (hq : ∀ x y v, S.eq x y = some v → ∃ b, v = .BoolV b ∧ Veq O P x y b)
    (hc : ∀ {c tps vars xs}, C c (tag O tys tps) → S.inv c (tag O tys tps) xs →
      Ev (fun m => fconstruct G O P m (.Env tys vars) c tps xs) (.ADTV c (tag O tys tps) xs))
    {ρ : List Id} {t : Tm} {e : Expr} (hi : Inst O C tys es ρ t e) :
    (∀ s, t.HasSel s → G.sel s = none) → ∀ {β : List (Id × Value)} {v : Value}, β.map Prod.fst = ρ →
      t.den P S h (β.map Prod.snd) = some v →
        Ev (fun m => feval G O P m (.Env tys (bnds β vs)) e) v := by
  induction hi with
  | hole h1 h2 =>
    intro hG β v hβ hv
    rw [Tm.den] at hv
    obtain ⟨e', h3, h4⟩ := hh _ _ hv
    rw [h1] at h3; cases h3
    simpa only [feval_bnds FLocal.asmC_local (hβ ▸ h2)] using h4
  | bound h1 h2 =>
    intro hG β v hβ hv
    subst hβ
    obtain ⟨w, h3, h4⟩ := lookup_bnds (vs := vs) h1 h2
    rw [Tm.den, h3] at hv; cases hv
    exact ev_const fun m => by rw [fevalA]; exact h4
  | int => intro hG β v _ hv; rw [Tm.den] at hv; cases hv; exact ev_const fun m => by rw [fevalA]
  | bool => intro hG β v _ hv; rw [Tm.den] at hv; cases hv; exact ev_const fun m => by rw [fevalA]
  | op1 _ ih =>
    intro hG β v hβ hv
    rw [Tm.den, Option.bind_eq_some_iff] at hv
    obtain ⟨x, h1, h2⟩ := hv
    exact (ih (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h1).step1 fun m e => op1_iff.2 ⟨x, e, h2⟩
  | op2 _ _ iha ihb =>
    intro hG β v hβ hv
    simp only [Tm.den, Option.bind_eq_some_iff] at hv
    obtain ⟨x, h1, y, h2, h3⟩ := hv
    exact (iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h1).step2 (ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h2) fun m e e' => op2_iff.2 ⟨x, y, e, e', h3⟩
  | eq _ _ iha ihb =>
    intro hG β v hβ hv
    simp only [Tm.den, Option.bind_eq_some_iff] at hv
    obtain ⟨x, h1, y, h2, h3⟩ := hv
    obtain ⟨b, rfl, h4⟩ := hq _ _ _ h3
    exact (iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h1).step3 (ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h2) h4 fun m e1 e2 e3 => by
      rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only; rw [e3]
  | ite _ _ _ ihc iha ihb =>
    intro hG β v hβ hv
    rw [Tm.den] at hv
    split at hv
    · next hd =>
      refine (ihc (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hd).step2 (iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hv) fun m e1 e2 => ?_
      rw [fevalA, feval_boolA, e1]; simpa using e2
    · next hd =>
      refine (ihc (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hd).step2 (ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hv) fun m e1 e2 => ?_
      rw [fevalA, feval_boolA, e1]; simpa using e2
    · cases hv
  | assume _ _ ihp iha =>
    intro hG β v hβ hv
    rw [Tm.den] at hv
    split at hv
    · next hd =>
      refine (ihp (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hd).step2 (iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hv) fun m e1 e2 => ?_
      rw [fevalA, feval_boolA, e1]; simpa using e2
    · cases hv
  | @bind ρ a b x e f _ _ iha ihb =>
    intro hG β v hβ hv
    rw [Tm.den] at hv
    split at hv
    · next u hu =>
      exact (iha (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ hu).step2 (ihb (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) (β := (x, u) :: β) (by simp [hβ]) hv) fun m e1 e2 => by
        rw [fevalA, e1]; exact e2
    · cases hv
  | sel _ ih =>
    intro hG β v hβ hv
    rw [Tm.den, Option.bind_eq_some_iff] at hv
    obtain ⟨x, h1, h2⟩ := hv
    exact (ih (fun s h => hG s (by simp only [Tm.HasSel]; tauto)) hβ h1).step1 fun m e => (sel_iff (hG _ (.inl rfl))).2 ⟨x, e, h2⟩
  | @adt ρ c as tps fs hC hl _ ih =>
    intro hG β v hβ hv
    rw [Tm.den, Option.bind_eq_some_iff] at hv
    obtain ⟨xs, h1, h2⟩ := hv
    split at h2 <;> cases h2
    next h2 =>
    have key : ∀ {as : List Tm} {fs : List Expr} {xs : List Value}, as.length = fs.length →
        (∀ p ∈ as.zip fs, ∀ {β : List (Id × Value)} {v : Value}, β.map Prod.fst = ρ →
          p.1.den P S h (β.map Prod.snd) = some v →
            Ev (fun m => feval G O P m (.Env tys (bnds β vs)) p.2) v) →
        Tm.dens P S h (β.map Prod.snd) as = some xs →
          Ev (fun m => feval_list G O P m (.Env tys (bnds β vs)) fs) xs := by
      intro as
      induction as with
      | nil =>
        intro fs xs hl _ hx
        cases fs with | cons => cases hl | nil =>
        rw [Tm.dens] at hx; cases hx
        exact ev_const fun m => by rw [feval_listA]
      | cons a as iha =>
        intro fs xs hl H hx
        cases fs with | nil => cases hl | cons f fs =>
        simp only [Tm.dens, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
        obtain ⟨y, hy, ys, hys, rfl⟩ := hx
        exact (H (a, f) List.mem_cons_self hβ hy).step2
          (iha (by simpa using hl) (fun p m => H p (List.mem_cons_of_mem _ m)) hys)
          fun m e1 e2 => by rw [feval_listA, e1]; dsimp only; rw [e2]
    exact (key hl (fun p m => ih p m (fun s h => hG s (by simp only [Tm.HasSel]; exact Tm.hasSelL_of_mem (List.of_mem_zip m).1 h))) h1).step2 (hc hC h2) fun m e1 e2 => by rw [fevalA, e1]; exact e2

end

/-- Instances where types resolve alike. -/
theorem Inst.tag {O O' : Oracle} {C : Id → List Ty → Prop} {tys tys' : List TypeBinding}
    (ht : Quotient.tag O tys = Quotient.tag O' tys') {es : List Expr} {ρ : List Id} {t : Tm} {e : Expr}
    (h : Inst O C tys es ρ t e) : Inst O' C tys' es ρ t e := by
  induction h with
  | hole h1 h2 => exact .hole h1 h2
  | bound h1 h2 => exact .bound h1 h2
  | int => exact .int
  | bool => exact .bool
  | op1 _ i1 => exact .op1 i1
  | op2 _ _ i1 i2 => exact .op2 i1 i2
  | eq _ _ i1 i2 => exact .eq i1 i2
  | ite _ _ _ i1 i2 i3 => exact .ite i1 i2 i3
  | assume _ _ i1 i2 => exact .assume i1 i2
  | bind _ _ i1 i2 => exact .bind i1 i2
  | sel _ i1 => exact .sel i1
  | adt h1 h2 _ i1 => rw [ht] at h1 ⊢; exact .adt h1 h2 i1

/-! ## What templates read of a program -/

section
variable (O : Oracle) (P : Program)

/-- The constructor `c` is one of the program, and the invariant of its sort, if it has one, holds
of the value that holds `xs`, whatever type arguments of the types `θ` it is called at. -/
def InvAll (c : Id) (θ : List Ty) (xs : List Value) : Prop :=
  ∃ k s fs n tparams inv eq, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) ∧
    lookup_sort (sorts P) s = .Ok (.Sort n tparams inv eq) ∧ ∀ i, inv = some i →
      ∀ tps tys, Quotient.tag O tys tps = θ → ∃ m r,
        fcall noGraph O P m i tps tys [.ADTV c θ xs] = .Ok r ∧ (r = .BoolV true ∨ ∃ t e, r = .PropV t e)

open Classical in
/-- The equality of values, where it has an answer. -/
noncomputable def eqV (x y : Value) : Option Value :=
  if ∃ b, Veq O P x y b then some (.BoolV (eqB O P x y)) else none

variable {O P} in
theorem eqV_of {x y : Value} {b : Bool} (h : Veq O P x y b) : eqV O P x y = some (.BoolV b) := by
  rw [eqV, ite_eq_left ⟨b, h⟩, eqB_of_veq h]

/-- Where the invariants are those that an evaluation found to hold. -/
noncomputable def semHolds : Sem := ⟨InvHolds O P, eqV O P⟩

/-- Where the invariants are those that every evaluation finds to hold. -/
noncomputable def semAll : Sem := ⟨InvAll O P, eqV O P⟩

end

end Inox.Quotient
