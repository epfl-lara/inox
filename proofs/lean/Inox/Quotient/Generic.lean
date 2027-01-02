/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Admits
public import Inox.Quotient.Decide
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Unordered pairs of any type satisfy the solver's assumption

The program has the unordered pairs of values of a type `T`, a quotient of ordered pairs by an
equivalence that compares their components with `==`. It has two members, whether a pair holds a
value and whether it holds the same value twice, and a function outside the quotient that calls the
first. The constraints are on a pair of integers, a set of these pairs, a pair of these pairs and all
pairs of integers, under a quantifier, so that the equivalence at one type calls itself, through `==`, at another. The equivalence has no
result on pairs of functions, whose comparison is stuck, so that the laws can only be asked at types
whose values are compared.

The laws are proved for all these types at once, on the pairs of values of the shape of the type
(`Rep`), from the laws on smaller pairs (`laws_of_small`): these make `==` an equivalence on the
components. Not all of these pairs have a type, as a set of `T` may carry another type than `T`, but
all typed ones are among them (`typed_rep`). The rest is decided by the check of the program
(`checks`), which rejects a function that gives a component of a representation (`rejects`).
-/

namespace Inox.Quotient.Generic
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-- The type of the unordered pairs of `t`. -/
abbrev Q (t : Ty) : Ty := .ADTType "Q" [t]
/-- The type of the ordered pairs of `t`, their representations. -/
abbrev R (t : Ty) : Ty := .ADTType "R" [t]
abbrev T : Ty := .TypeParameter "T"
/-- The type of the unordered pairs of integers. -/
abbrev QI : Ty := Q .IntegerType

/-- The components of a variable. -/
def fst (x : Id) : Expr := .ADTSelector (.Variable x) "a"
def snd (x : Id) : Expr := .ADTSelector (.Variable x) "b"

/-- The ordered pairs are the same up to their order. -/
def eqvBody : Expr :=
  .Or [.And [.Equals (fst "x") (fst "y"), .Equals (snd "x") (snd "y")],
    .And [.Equals (fst "x") (snd "y"), .Equals (snd "x") (fst "y")]]

def hasBody : Expr := .Or [.Equals (.Variable "x") (fst "p"), .Equals (.Variable "x") (snd "p")]
def sameBody : Expr := .Equals (fst "p") (snd "p")
def containsBody : Expr :=
  .FunctionInvocation "has" [T] [.FunctionInvocation "rep" [T] [.Variable "q"], .Variable "x"]

def prog : Program := .Program
  [.FunDef "eqv" ["T"] ["x", "y"] [R T, R T] .BooleanType eqvBody,
    .FunDef "rep" ["T"] ["q"] [Q T] (R T) (.ADTSelector (.Variable "q") "rep"),
    .FunDef "has" ["T"] ["p", "x"] [R T, T] .BooleanType hasBody,
    .FunDef "same" ["T"] ["p"] [R T] .BooleanType sameBody,
    .FunDef "contains" ["T"] ["q", "x"] [Q T, T] .BooleanType containsBody]
  [.Constructor "abs" "Q" [.Param "rep" (R T)],
    .Constructor "pair" "R" [.Param "a" T, .Param "b" T]]
  [.Sort "Q" ["T"] none (some "eqv"), .Sort "R" ["T"] none none] [] .NoFunctionEquality .TotalFunctions

/-- The variables of the constraints: a pair of integers, a set of such pairs and a pair of them. -/
def vars : List (Id × Ty) := [("p", QI), ("s", .SetType QI), ("u", Q QI)]

/-- The constraints `contains(p, 1)`, `same(u)`, `p ∈ s` `u == {p, {1, 2}}` and
`∀ x: Int, r: {Int}. contains(p, x) && p == r ==> contains(r, x)`. -/
def constraints : List Expr := [
  .FunctionInvocation "contains" [.IntegerType] [.Variable "p", .IntegerLiteral 1],
  .FunctionInvocation "same" [QI] [.FunctionInvocation "rep" [QI] [.Variable "u"]],
  .ElementOfSet (.Variable "p") (.Variable "s"),
  .Equals (.Variable "u") (.ADT "abs" [QI] [.ADT "pair" [QI] [.Variable "p",
    .ADT "abs" [.IntegerType] [.ADT "pair" [.IntegerType]
      [.IntegerLiteral 1, .IntegerLiteral 2]]]]),
  .Forall [.Param "x" .IntegerType, .Param "r" QI] (.Implies
    (.And [.FunctionInvocation "contains" [.IntegerType] [.Variable "p", .Variable "x"],
      .Equals (.Variable "p") (.Variable "r")])
    (.FunctionInvocation "contains" [.IntegerType] [.Variable "r", .Variable "x"]))]

/-- The sorts whose values are compared, at type arguments whose values are. -/
def E (_ : Bool) (s : Id) : Bool := s == "Q" || s == "R"

/-- The types of the values of `Q t`, of `R t` and of the representations of the first. -/
abbrev shQ (t : Ty) : ST := .sh (.adt "Q" [t])
abbrev shR (t : Ty) : ST := .sh (.adt "R" [t])
abbrev rep (t : Ty) : ST := .rep "eqv" [t]

/-- What is declared of the program: the types of the members on representations, which they have by
their laws, those of the bodies, and the pairs that are built as representations. -/
def decls : Decls where
  cmp := ["Q", "R"]
  cmpS := ["Q", "R"]
  sigs := [⟨"has", [.IntegerType], [rep .IntegerType, .int], .bool, true⟩,
    ⟨"same", [QI], [rep QI], .bool, true⟩,
    ⟨"has", [.IntegerType], [shR .IntegerType, .int], .bool, false⟩,
    ⟨"same", [QI], [shR QI], .bool, false⟩,
    ⟨"contains", [.IntegerType], [shQ .IntegerType, .int], .bool, false⟩]
  claws := [("pair", [.IntegerType], "eqv", [.int, .int]),
    ("pair", [QI], "eqv", [shQ .IntegerType, shQ .IntegerType])]
  cons := []
  ints := []
  reps := []
  data := []
  ans := [("has", [.IntegerType]), ("same", [QI]), ("contains", [.IntegerType])]
  det := [("Q", [.IntegerType]), ("R", [.IntegerType])]

set_option maxRecDepth 10000 in
/-- The program and the constraints pass the check. -/
theorem checks : decls.check prog vars constraints = true := by decide +kernel

/-- `e` has the type `U` in the context of a pair of integers `q`. -/
def has (e : Expr) (U : ST) : Bool :=
  decls.has prog [.Param "T" .IntegerType] [("q", shQ .IntegerType)] e U

/-- The representation of `q`. -/
def repQ : Expr := .FunctionInvocation "rep" [T] [.Variable "q"]
/-- Whether a representation holds `x`. -/
def hasX (p : Expr) : Expr := .FunctionInvocation "has" [T] [p, .Variable "x"]

/-- A closure that captures a pair and passes its representation to a member, and a read that is
bound to a variable and is then passed to one, pass the check. -/
theorem accepts : has (.Lambda [.Param "x" T] (hasX repQ)) (.fn [.int] .bool) = true ∧
    has (.Let "p" repQ (.Let "x" (.IntegerLiteral 1) (hasX (.Variable "p")))) .bool = true := by
  decide +kernel

/-- Quantifiers over the elements of a quotient and over functions, whose bodies pass
representations to members, pass the check, but not those over functions that compare them. -/
theorem quantified : has (.Forall [.Param "r" (Q T), .Param "x" T]
      (.Implies (.Equals (.Variable "q") (.Variable "r"))
        (hasX (.FunctionInvocation "rep" [T] [.Variable "r"])))) .prop = true ∧
    has (.Forall [.Param "f" (.FunctionType [Q T] .BooleanType)]
      (.Application (.Variable "f") [.Variable "q"])) .prop = true ∧
    has (.Forall [.Param "f" (.FunctionType [Q T] .BooleanType)]
      (.Equals (.Variable "f") (.Variable "f"))) .prop = false := by
  decide +kernel

/-- The first component of the representation, which depends on the one that is held, doesn't pass
it, nor do a closure that gives the representation as a value of its type, the comparison of two
representations and a closure that captures one. -/
theorem rejects : has (.ADTSelector repQ "a") .int = false ∧
    has (.Lambda [.Param "y" (Q T)] (.FunctionInvocation "rep" [T] [.Variable "y"]))
      (.fn [shQ .IntegerType] (shR .IntegerType)) = false ∧
    has (.Equals repQ repQ) .bool = false ∧
    has (.Let "p" repQ (.Lambda [.Param "x" T] (hasX (.Variable "p")))) (.fn [.int] .bool) =
      false := by
  decide +kernel

theorem decls_E : decls.E = E := by
  funext b s; cases b <;> simp [Decls.E, decls, E, Bool.beq_eq_decide_eq]

/-- The types of the members, on representations. -/
inductive Law : Id → List ST → ST → Prop where
  | has : Law "has" [rep .IntegerType, .int] .bool
  | same : Law "same" [rep QI] .bool

theorem law_of {O : Oracle} {f : Id} {tys : List TypeBinding} {Ts : List ST} {U : ST}
    (h : (decls.rules prog O).Law f tys Ts U) : Law f Ts U := by
  obtain ⟨s, hs, rfl, rfl, rfl, hl, -⟩ := h
  simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact Law.has
  · exact Law.same
  all_goals cases hl

/-- The type that `T` has at type arguments. -/
def arg (θ : List Ty) : Ty := erase (resolveT (bind_types ["T"] θ []) T)

/-- An ordered pair of values of `t`. -/
def pair (t : Ty) (a b : Value) : Value := .ADTV "pair" [t] [a, b]

/-- The ordered pairs of values of the shape of a type: the components of the representations of
the pairs at type arguments, whose sort holds them at the type that these give to `T`. -/
inductive Rep (O : Oracle) : Id → List Ty → Value → Prop where
  | pair {θ : List Ty} {a b : Value} :
      HasS O prog (fieldShapes prog) (Rep O) (shapeT (arg [arg θ])) a →
      HasS O prog (fieldShapes prog) (Rep O) (shapeT (arg [arg θ])) b →
      Rep O "eqv" θ (pair (arg θ) a b)

/-! ## The definitions of the program -/

theorem eq_abs {c f : Id} (h : sort_equality prog c = some f) : c = "abs" ∧ f = "eqv" := by
  by_cases e : c = "abs"
  · subst e; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h; exact ⟨rfl, h.symm⟩
  · by_cases e' : c = "pair"
    · subst e'; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h
    · simp [sort_equality, prog, lookup_ctor, e, e'] at h

theorem abs_eq : sort_equality prog "abs" = some "eqv" := by
  simp [sort_equality, prog, lookup_ctor, lookup_sort]
theorem abs_sort : ctorSort prog "abs" = some "Q" := by simp [ctorSort, prog, lookup_ctor]
theorem pair_eq : sort_equality prog "pair" = none := by
  simp [sort_equality, prog, lookup_ctor, lookup_sort]
theorem pair_sort : ctorSort prog "pair" = some "R" := by simp [ctorSort, prog, lookup_ctor]

theorem of_sort {c s : Id} (h : ctorSort prog c = some s) :
    (c = "abs" ∧ s = "Q") ∨ (c = "pair" ∧ s = "R") := by
  by_cases e : c = "abs"
  · subst e; rw [abs_sort] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · by_cases e' : c = "pair"
    · subst e'; rw [pair_sort] at h; cases h; exact .inr ⟨rfl, rfl⟩
    · simp [ctorSort, prog, lookup_ctor, e, e'] at h

theorem fields_abs (θ : List Ty) : fieldTys prog "abs" θ = some [R (arg θ)] := by
  have e : ∀ tys, resolveT tys (R T) = R (resolveT tys T) := fun tys => by
    generalize e : resolveT tys T = u
    rw [resolveT]; simp only [resolveA, e]
  simp only [fieldTys, prog, lookup_ctor, lookup_sort, param_types, arg, dite_true, resolveA, e,
    erase_all, erase]
theorem fields_pair (θ : List Ty) : fieldTys prog "pair" θ = some [arg θ, arg θ] := by
  simp [fieldTys, prog, lookup_ctor, lookup_sort, param_types, resolveA, erase_all, arg]

theorem arg_int : arg [.IntegerType] = .IntegerType := by
  simp [arg, bind_types, resolveT, lookup_type]
theorem arg_QI : arg [QI] = QI := by
  simp [arg, bind_types, resolveT, resolveA, lookup_type, erase, erase_all]

theorem sortsCmp : SortsCmp E prog where
  weak _ h := h
  fields b c s tps ts hs _ ht _ hf := by
    have h : ∀ b, cmpT E b (arg tps) = true := fun b => by
      have := cmpT_bind (E := E) (fun _ h => h) ["T"] ht (t := T) (b := b) rfl
      exact this
    rcases of_sort hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [fields_abs] at hf; cases hf; simp [cmpA, cmpT, h, E]
    · rw [fields_pair] at hf; cases hf; simp [cmpA, h]
  one c f tps ts h hf := by
    cases (eq_abs h).1; rw [fields_abs] at hf; cases hf; rfl

/-! ## Evaluation -/

section
variable {O : Oracle} (hO : O.Sound)
include hO

section
variable {Rep' : Id → List Ty → Value → Prop} (hL : Laws O prog Rep') {S : Shape}
include hL

local notation "e≈" => eqB O prog
local notation "Sh" => HasS O prog (fieldShapes prog) Rep' S

/-- What the equivalence gives on pairs of comparable components, from some fuel on. -/
theorem eqv_call (tps : List Ty) {t t' : Ty} {a b c d : Value} (ha : Sh a) (hb : Sh b) (hc : Sh c)
    (hd : Sh d) : Ev (fun n => call O prog false n "eqv" tps [] [pair t a b, pair t' c d])
      (.BoolV (e≈ a c && e≈ b d || e≈ a d && e≈ b c)) := by
  have ev := (cmp_shape hO hL (F := fieldShapes prog) S).ev
  obtain ⟨N, h1⟩ := (ev _ _ ha hc).and (ev _ _ hb hd)
  obtain ⟨M, h2⟩ := (ev _ _ ha hd).and (ev _ _ hb hc)
  refine ⟨max 1 (max N M + 1), fun n hn => ?_⟩
  have h1 := h1 (n - 1) (by omega)
  have h2 := h2 (n - 1) (by omega)
  dsimp only at h1 h2 ⊢
  rw [prog] at h1 h2 ⊢
  simp only [eqvBody, fst, snd] at h1 h2
  rw [call]
  simp only [show ¬ n ≤ 0 by omega, dite_false, lookup_fun, bind_all, dite_true]
  cases e1 : eqB O (.Program _ _ _ _ _ _) a c <;> cases e2 : eqB O (.Program _ _ _ _ _ _) b d <;>
    cases e3 : eqB O (.Program _ _ _ _ _ _) a d <;> cases e4 : eqB O (.Program _ _ _ _ _ _) b c <;>
    simp only [eqvBody, fst, snd] at e1 e2 e3 e4 <;>
    rw [e1, e2] at h1 <;> rw [e3, e4] at h2 <;>
    simp [eqvBody, fst, snd, pair, eval, eval_bool, eval_or, eval_and, lookup_var, env_vars,
      lookup_ctor, select_field, h1, h2]

/-- The equivalence holds of two pairs where their components are equal in one of the two orders. -/
theorem eqv_iff {tps : List Ty} {t t' : Ty} {a b c d : Value} (ha : Sh a) (hb : Sh b) (hc : Sh c)
    (hd : Sh d) : (∃ n, call O prog false n "eqv" tps [] [pair t a b, pair t' c d] =
      .Ok (.BoolV true)) ↔ (e≈ a c && e≈ b d || e≈ a d && e≈ b c) = true := by
  have h := eqv_call hO hL tps (t := t) (t' := t') ha hb hc hd
  constructor
  · rintro ⟨n, hn⟩
    have := h.det (n := n) (fun m hm => call_mono_all hO hm _ _ _ _) hn
    simpa using this.symm
  · intro e; rw [e] at h; exact h.at

end

/-! ## The laws of the equivalence -/

/-- The laws hold on the pairs of values of the shape of a type. -/
theorem laws : Laws O prog (Rep O) := by
  refine laws_of_small fun k hL => ?_
  have sh : ∀ {f tps x}, SmallRep (Rep O) (k + 1) f tps x → ∃ a b, x = pair (arg tps) a b ∧
      HasS O prog (fieldShapes prog) (SmallRep (Rep O) k) (shapeT (arg [arg tps])) a ∧
      HasS O prog (fieldShapes prog) (SmallRep (Rep O) k) (shapeT (arg [arg tps])) b := by
    rintro f tps x ⟨⟨ha, hb⟩, hk⟩
    rename_i a b
    have h1 : sizeOf a < sizeOf (pair (arg tps) a b) := size_adt (by simp)
    have h2 : sizeOf b < sizeOf (pair (arg tps) a b) := size_adt (by simp)
    exact ⟨a, b, rfl, hasS_small ha (by omega), hasS_small hb (by omega)⟩
  have eq := fun S => (cmp_shape hO hL (F := fieldShapes prog) S).equiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c f tps x y h hx hy
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    obtain ⟨c, d, rfl, hc, hd⟩ := sh hy
    obtain ⟨n, hn⟩ := (eqv_call hO hL tps ha hb hc hd).at
    exact ⟨n, _, hn⟩
  · intro c f tps x h hx
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    exact (eqv_iff hO hL ha hb ha hb).2 (by simp [(eq _).refl a ha, (eq _).refl b hb])
  · intro c f tps x y n h hx hy hn
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    obtain ⟨c, d, rfl, hc, hd⟩ := sh hy
    have := (eqv_iff hO hL ha hb hc hd).1 ⟨n, hn⟩
    refine (eqv_iff hO hL hc hd ha hb).2 ?_
    rw [(eq _).symm a c ha hc, (eq _).symm b d hb hd, (eq _).symm a d ha hd,
      (eq _).symm b c hb hc] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
    exact this.imp id And.symm
  · intro c f tps x y z n m h hx hy hz hn hm
    obtain ⟨-, rfl⟩ := eq_abs h
    obtain ⟨a, b, rfl, ha, hb⟩ := sh hx
    obtain ⟨c, d, rfl, hc, hd⟩ := sh hy
    obtain ⟨a', b', rfl, ha', hb'⟩ := sh hz
    have h1 := (eqv_iff hO hL ha hb hc hd).1 ⟨n, hn⟩
    have h2 := (eqv_iff hO hL hc hd ha' hb').1 ⟨m, hm⟩
    refine (eqv_iff hO hL ha hb ha' hb').2 ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 h2 ⊢
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [(eq _).eucl a c _ ha hc ha' e1, (eq _).eucl a c _ ha hc hb' e1,
        (eq _).eucl b d _ hb hd ha' e2, (eq _).eucl b d _ hb hd hb' e2]
      exact h2
    · rw [(eq _).eucl a d _ ha hd ha' e1, (eq _).eucl a d _ ha hd hb' e1,
        (eq _).eucl b c _ hb hc ha' e2, (eq _).eucl b c _ hb hc hb' e2]
      exact h2.symm.imp And.symm And.symm

variable {P0 : Program} (hT : O.TypingWF P0)

include hT in
/-- The representations of the values of the quotient's types are pairs of values of the shape. -/
theorem typed_rep {f : Id} {tps : List Ty} {x : Value} (h : TypedRep (CmpArgs E) O prog f tps x) :
    Rep O f tps x := by
  have key : ∀ k f tps x, sizeOf x < k → TypedRep (CmpArgs E) O prog f tps x → Rep O f tps x := by
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      rintro f tps x hk ⟨hc, c, env, s, args, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := eq_abs h1
      have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
      rw [resolveT, erase] at h3
      generalize erase_all (resolveA (env_types env) args) = θ at h3
      cases h3 with
      | prim h => simp [prim_has_type] at h
      | adt _ hf _ he _ =>
        rw [fields_abs] at hf; cases hf
        have h4 := he (x, R (arg tps)) (by simp)
        have c1 : cmpA E true [R (arg tps)] = true :=
          sortsCmp.fields true _ _ _ _ abs_sort rfl hc (.inl rfl) (fields_abs tps)
        have c2 : cmpA E true [arg tps] = true := by
          simpa [cmpA, cmpT, E] using c1
        have c3 := sortsCmp.fields true _ _ _ _ pair_sort rfl c2 (.inl rfl) (fields_pair [arg tps])
        cases h4 with
        | prim h => simp [prim_has_type] at h
        | @adt _ c _ ts vs hs hf hl he _ =>
          rcases of_sort hs with ⟨-, e⟩ | ⟨rfl, -⟩
          · simp at e
          rw [fields_pair] at hf; cases hf
          match vs, hl with
          | [a, b], _ =>
            have ha : sizeOf a < sizeOf (pair (arg tps) a b) := size_adt (by simp)
            have hb : sizeOf b < sizeOf (pair (arg tps) a b) := size_adt (by simp)
            have hk : sizeOf (pair (arg tps) a b) < k + 1 := hk
            have hv : ∀ v, sizeOf v < k → HasE O prog (arg [arg tps]) v →
                HasS O prog (fieldShapes prog) (Rep O) (shapeT (arg [arg tps])) v :=
              fun v hs hv => hasS_of_reps sortsCmp hO (laws hO)
                (fun f tps x h h' => ih f tps x h' h) hv (Nat.le_of_lt hs)
                (cmpT_weak sortsCmp.weak (cmpA_mem c3 _ (by simp)) _)
            exact .pair (hv a (by omega) (he (a, arg [arg tps]) (by simp)))
              (hv b (by omega) (he (b, arg [arg tps]) (by simp)))
  exact key _ _ _ _ (Nat.lt_succ_self _) h

/-- The equivalence holds of equal representations. -/
theorem equal {c f : Id} {tps : List Ty} {x y : Value} (h : sort_equality prog c = some f)
    (hx : Rep O f tps x) (hy : Rep O f tps y) (e : Veq O prog x y true) :
    ∃ n, call O prog false n f tps [] [x, y] = .Ok (.BoolV true) := by
  obtain ⟨-, rfl⟩ := eq_abs h
  cases hx with | @pair _ a b ha hb =>
  cases hy with | @pair _ c d hc hd =>
  refine (eqv_iff hO (laws hO) ha hb hc hd).2 ?_
  have ev := (cmp_shape hO (laws hO) (F := fieldShapes prog) (shapeT (arg [arg tps]))).ev
  obtain ⟨N, hN⟩ := (ev _ _ ha hc).and (ev _ _ hb hd)
  obtain ⟨M, hM⟩ := e
  have h1 := hN (max N M) (by omega)
  have h2 := hM (max N M) (by omega)
  dsimp only at h1 h2
  rw [pair, pair, ve_adt_none hO.toSoundRest pair_eq] at h2
  cases e1 : eqB O prog a c <;> cases e2 : eqB O prog b d <;> rw [e1, e2] at h1 <;>
    simp [hO.values_eq, h1] at h2 ⊢

/-! ## The laws of the members -/

local notation "Rl" => Inox.Quotient.R (decls.rules prog O) O prog (Rep O) (SameTys O)
local notation "RLl" => Inox.Quotient.RL (decls.rules prog O) O prog (Rep O) (SameTys O)

/-- Two representations of one unordered pair. -/
theorem repR_pair {t : Ty} {x y : Value} (ht : arg [t] = t) (h : RepR O prog (Rep O) "eqv" [t] x y) :
    ∃ a b c d, x = pair t a b ∧ y = pair t c d ∧ (∀ v ∈ [a, b, c, d],
      HasS O prog (fieldShapes prog) (Rep O) (shapeT t) v) ∧
      (eqB O prog a c && eqB O prog b d || eqB O prog a d && eqB O prog b c) = true := by
  obtain ⟨hx, hy, h⟩ := h
  cases hx with | @pair _ a b ha hb =>
  cases hy with | @pair _ c d hc hd =>
  have h := (eqv_iff hO (laws hO) ha hb hc hd).1 h
  rw [ht, ht] at ha hb hc hd
  exact ⟨a, b, c, d, by rw [ht], by rw [ht], by simp [ha, hb, hc, hd], h⟩

/-- What `has` gives on a pair, from some fuel on. -/
theorem has_call {t : Ty} {S : Shape} (tps : List Ty) (tys : List TypeBinding) {a b x : Value}
    (ha : HasS O prog (fieldShapes prog) (Rep O) S a)
    (hb : HasS O prog (fieldShapes prog) (Rep O) S b)
    (hx : HasS O prog (fieldShapes prog) (Rep O) S x) :
    Ev (fun n => fcall noGraph O prog n "has" tps tys [pair t a b, x])
      (.BoolV (eqB O prog x a || eqB O prog x b)) := by
  have ev := (cmp_shape hO (laws hO) (F := fieldShapes prog) S).ev
  obtain ⟨N, h1⟩ := (ev _ _ hx ha).and (ev _ _ hx hb)
  refine ⟨max 1 (N + 1), fun n hn => ?_⟩
  have h1 := h1 (n - 1) (by omega)
  dsimp only at h1 ⊢
  rw [prog] at h1 ⊢
  simp only [hasBody, fst, snd] at h1
  rw [fcallA]
  cases e1 : eqB O (.Program _ _ _ _ _ _) x a <;> cases e2 : eqB O (.Program _ _ _ _ _ _) x b <;>
    simp only [hasBody, fst, snd] at e1 e2 <;> rw [e1, e2] at h1 <;>
    simp [show ¬ n ≤ 0 by omega, lookup_fun, bind_all, hasBody, fst, snd, pair, fevalA,
      feval_boolA, feval_orA, lookup_var, env_vars, lookup_ctor, select_field, h1]

/-- What `same` gives on a pair, from some fuel on. -/
theorem same_call {t : Ty} {S : Shape} (tps : List Ty) (tys : List TypeBinding) {a b : Value}
    (ha : HasS O prog (fieldShapes prog) (Rep O) S a)
    (hb : HasS O prog (fieldShapes prog) (Rep O) S b) :
    Ev (fun n => fcall noGraph O prog n "same" tps tys [pair t a b]) (.BoolV (eqB O prog a b)) := by
  obtain ⟨N, h1⟩ := (cmp_shape hO (laws hO) (F := fieldShapes prog) S).ev _ _ ha hb
  refine ⟨max 1 (N + 1), fun n hn => ?_⟩
  have h1 := h1 (n - 1) (by omega)
  dsimp only at h1 ⊢
  rw [prog] at h1 ⊢
  simp only [sameBody, fst, snd] at h1
  rw [fcallA]
  simp [show ¬ n ≤ 0 by omega, lookup_fun, bind_all, sameBody, fst, snd, pair, fevalA,
    lookup_var, env_vars, lookup_ctor, select_field, h1]

/-- What the members give on related arguments, which they have one on whatever the pair. -/
theorem member {f : Id} {Ts : List ST} {U : ST} {n : Int} {tps tps' : List Ty}
    {tys tys' : List TypeBinding} {vs vs' : List Value} {v : Value} (hL : Law f Ts U)
    (hr : RLl Ts vs vs') (h : fcall noGraph O prog n f tps tys vs = .Ok v) :
    ∃ w, Ev (fun m => fcall noGraph O prog m f tps' tys' vs') w ∧ Rl U v w := by
  have eq := fun S => (cmp_shape hO (laws hO) (F := fieldShapes prog) S).equiv
  have mono : ∀ f tps tys vs m, n ≤ m → Le (fcall noGraph O prog n f tps tys vs)
      (fcall noGraph O prog m f tps tys vs) := fun _ _ _ _ _ h => FMono.fcall_mono_all hO h _ _ _ _
  cases hL with
  | has =>
    cases hr with | cons h1 hr =>
    cases hr with | cons h2 hr =>
    cases hr
    obtain ⟨a, b, c, d, rfl, rfl, hs, e⟩ := repR_pair hO arg_int (r_rep.1 h1)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
    obtain ⟨ha, hb, hc, hd⟩ := hs
    obtain ⟨⟨hy, -⟩, -, -⟩ := r_sh.1 h2
    obtain ⟨-, -, rfl⟩ := (r_base hO).1 h2
    rename_i y
    cases (has_call hO tps tys ha hb hy).det (mono _ _ _ _) h
    refine ⟨_, has_call hO tps' tys' hc hd hy, ?_⟩
    have : ∀ u w, HasS O prog (fieldShapes prog) (Rep O) (shapeT .IntegerType) u →
        HasS O prog (fieldShapes prog) (Rep O) (shapeT .IntegerType) w → eqB O prog u w = true →
          eqB O prog y u = eqB O prog y w := fun u w hu hw e => by
      rw [(eq _).symm _ _ hy hu, (eq _).symm _ _ hy hw]; exact (eq _).eucl _ _ _ hu hw hy e
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [this a c ha hc e1, this b d hb hd e2]; exact r_boolV hO _
    · rw [this a d ha hd e1, this b c hb hc e2, Bool.or_comm]; exact r_boolV hO _
  | same =>
    cases hr with | cons h1 hr =>
    cases hr
    obtain ⟨a, b, c, d, rfl, rfl, hs, e⟩ := repR_pair hO arg_QI (r_rep.1 h1)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
    obtain ⟨ha, hb, hc, hd⟩ := hs
    cases (same_call hO tps tys ha hb).det (mono _ _ _ _) h
    refine ⟨_, same_call hO tps' tys' hc hd, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [(eq _).eucl a c b ha hc hb e1, (eq _).symm c b hc hb, (eq _).eucl b d c hb hd hc e2,
        (eq _).symm d c hd hc]
      exact r_boolV hO _
    · rw [(eq _).eucl a d b ha hd hb e1, (eq _).symm d b hd hb, (eq _).eucl b c d hb hc hd e2]
      exact r_boolV hO _

/-! ## The assumption -/

omit hO in
theorem noHolds {c : Id} {θ : List Ty} {xs : List Value} : InvHolds O prog c θ xs := by
  intro k s fs n tparams inv eq _ hs
  simp only [sorts, prog, lookup_sort] at hs
  split at hs
  · cases hs
  · split at hs <;> cases hs

/-- The laws that are declared hold. -/
theorem declared : decls.Laws prog O (Rep O) where
  funs := by
    intro f n m tps tys tps' tys' Ts U vs vs' v w g tparams params ptypes r body _ hL _ hr hv hw
    obtain ⟨w', h, r⟩ := member hO (tps' := tps') (tys' := tys') (law_of hL) hr hv
    cases h.det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hw; exact r
  funsDef := by
    intro f n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body _ hL _ hr hv
    obtain ⟨w', h, _⟩ := member hO (tps' := tps') (tys' := tys') (law_of hL) hr hv
    obtain ⟨m, hm⟩ := h.at
    exact ⟨m, w', hm⟩
  ctors := by
    intro c θ g Ts xs ys hc hr _ _
    obtain ⟨t, ht, rfl, rfl, rfl, rfl⟩ : ∃ t, arg [t] = t ∧ c = "pair" ∧ θ = [t] ∧ g = "eqv" ∧
        Ts = [.sh (shapeT t), .sh (shapeT t)] := by
      simp only [Decls.rules, decls, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨_, arg_int, rfl, rfl, rfl, rfl⟩
      · exact ⟨_, arg_QI, rfl, rfl, rfl, rfl⟩
    cases hr with | cons h1 hr =>
    cases hr with | cons h2 hr =>
    cases hr
    obtain ⟨⟨a1, -⟩, ⟨a2, -⟩, e1⟩ := r_sh.1 h1
    obtain ⟨⟨b1, -⟩, ⟨b2, -⟩, e2⟩ := r_sh.1 h2
    have mk : ∀ {a b}, HasS O prog (fieldShapes prog) (Rep O) (shapeT t) a →
        HasS O prog (fieldShapes prog) (Rep O) (shapeT t) b → Rep O "eqv" [t] (pair t a b) :=
      fun {a b} ha hb => by
        have := Rep.pair (O := O) (θ := [t]) (a := a) (b := b) (by rwa [ht, ht]) (by rwa [ht, ht])
        rwa [ht] at this
    refine ⟨mk a1 b1, mk a2 b2, (eqv_iff hO (laws hO) a1 b1 a2 b2).2 ?_⟩
    rw [eqB_of_veq e1, eqB_of_veq e2]; simp
  ctorsDef _ _ _ := noHolds
  exps h := nomatch h
  reps h := by cases h
  sort h := by cases h; exact ⟨"abs", by simp [sort_equality, prog, lookup_ctor, lookup_sort]⟩
  mayRep _ _ _ h := by cases h; rfl

/-- What the solver assumes holds of the program and the constraints, for an oracle that admits
no closures in the program but those of literals. -/
theorem assumption_of {P0 : Program} (hT : O.TypingWF P0)
    (ha : ∀ t v, O.admits prog t v = false) :
    QuotientAssumption (Rep O) O prog (fieldShapes prog) decls.A vars constraints :=
  assumption_of_check checks hO hT (laws hO)
    (fun _ _ _ h => typed_rep hO hT (by rwa [decls_E] at h)) (fun c f tps x y => equal hO)
    (declared hO) (discipline_of_admits .refl fun _ T v ts u _ _ h => by rw [ha] at h; cases h)

end

open Classical in
/-- An oracle that admits no closures in the program but those of literals. -/
noncomputable def oracle : Oracle := admitting fun P _ _ => decide (P ≠ prog)

open Classical in
/-- What `quotientAssumption_of` asks can be satisfied by a program with a generic quotient. -/
theorem assumption : QuotientAssumption (Rep oracle) oracle prog (fieldShapes prog) decls.A vars
    constraints := by
  have h0 : ∀ (t : Ty) (v : Value), (fun (P : Program) (_ : Ty) (_ : Value) => decide (P ≠ prog))
      (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) t v = true := by simp [prog]
  exact assumption_of (admitting_sound fun _ _ _ _ _ => rfl)
    (admitting_typingWF (fun _ _ _ _ _ => rfl) h0).toTypingWF fun _ _ => by
      simp [oracle, admitting_admits]

end Inox.Quotient.Generic
