/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SetUnfold
public import Inox.Joined.Typings
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The refinements of the parts of the variables of the query

The typing that the query assumes of a variable of the type of a datatype at refined type arguments,
such as `Bag[{y: Int | 0 < y}]`, states the refinements of the fields of its constructors at their
selections from the variable, such as `0 < y.tree.key` where the tree is an `Elem`. The type of the input
at a part of a variable (`inTyAt`) is found along the selections, from the type of the variable of the input
that the variable of the query stands for, with the type arguments of each datatype in place of the type
parameters in the types of its fields. `refAtom` accepts the predicate of a refinement there, of
`Inox.Typing.PureExpr`, at the part, and `refAtoms_of` proves it where the predicate holds of the values
of the parts.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Typing (PureExpr scalarOut)

/-- `p` is of `PureExpr z`. -/
def pureB (z : Id) : Expr → Bool
  | .Variable x => x == z
  | .IntegerLiteral _ => true
  | .BooleanLiteral _ => true
  | .Plus a b => pureB z a && pureB z b
  | .Minus a b => pureB z a && pureB z b
  | .LessThan a b => pureB z a && pureB z b
  | .GreaterThan a b => pureB z a && pureB z b
  | .LessEquals a b => pureB z a && pureB z b
  | .GreaterEquals a b => pureB z a && pureB z b
  | .Not a => pureB z a
  | .Times a b => pureB z a && pureB z b
  | .Implies a b => pureB z a && pureB z b
  | .Equals a b => pureB z a && pureB z b && (scalarOut a || scalarOut b)
  | .Assume a b => pureB z a && pureB z b
  | _ => false

theorem pureB_spec {z : Id} {p : Expr} (h : pureB z p = true) : PureExpr z p := by
  cases p with
  | Variable x =>
    simp only [pureB, beq_iff_eq] at h
    subst h
    exact .var
  | IntegerLiteral n => exact .int n
  | BooleanLiteral b => exact .bool b
  | Plus a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .plus (pureB_spec h.1) (pureB_spec h.2)
  | Minus a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .minus (pureB_spec h.1) (pureB_spec h.2)
  | LessThan a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .lt (pureB_spec h.1) (pureB_spec h.2)
  | GreaterThan a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .gt (pureB_spec h.1) (pureB_spec h.2)
  | LessEquals a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .le (pureB_spec h.1) (pureB_spec h.2)
  | GreaterEquals a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .ge (pureB_spec h.1) (pureB_spec h.2)
  | Not a =>
    simp only [pureB] at h; exact .not (pureB_spec h)
  | Times a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .times (pureB_spec h.1) (pureB_spec h.2)
  | Implies a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .implies (pureB_spec h.1) (pureB_spec h.2)
  | Equals a b =>
    simp only [pureB, Bool.and_eq_true, Bool.or_eq_true] at h
    exact .eq (pureB_spec h.1.1) (pureB_spec h.1.2) h.2
  | Assume a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .assume (pureB_spec h.1) (pureB_spec h.2)
  | _ => simp [pureB] at h

/-- The first part of a variable in `c`, through the operations of `PureExpr`. -/
def firstPart : Expr → Option Expr
  | .Variable y => some (.Variable y)
  | .ADTSelector a x => some (.ADTSelector a x)
  | .TupleSelect a i => some (.TupleSelect a i)
  | .Plus a b => (firstPart a).or (firstPart b)
  | .Minus a b => (firstPart a).or (firstPart b)
  | .LessThan a b => (firstPart a).or (firstPart b)
  | .GreaterThan a b => (firstPart a).or (firstPart b)
  | .LessEquals a b => (firstPart a).or (firstPart b)
  | .GreaterEquals a b => (firstPart a).or (firstPart b)
  | .Not a => firstPart a
  | .Times a b => (firstPart a).or (firstPart b)
  | .Implies a b => (firstPart a).or (firstPart b)
  | .Equals a b => (firstPart a).or (firstPart b)
  | .Assume a b => (firstPart a).or (firstPart b)
  | _ => none

/-- A type without its refinements at the top. -/
def unRef : Ty → Ty
  | .RefinementType _ T _ => unRef T
  | T => T

/-- The constructor of the input that `κ` matches with the constructor `c'` of the query, where it
matches it with no other. -/
def ctorOfQ (κ : List ((Id × Id) × Id)) (c' : Id) : Option Id :=
  match κ.find? (·.2 == c') with
  | some ((c, _), _) => if (κ.filter (·.2 == c')).all (·.1.1 == c) then some c else none
  | none => none

/-- The type of the input of the part `e` of a variable of the type `T` of the input, along the
selections of `e`: the field of a selector of a constructor of the query `D`, from a type of `ok`, is that of
the constructor of the input that `κ` matches with it, at the position of the selector, at the type arguments of
the datatype (`fieldTyAt`, over the plain sorts `pk`). -/
def inTyAt (cs : List Constructor) (ss : List ADTSort) (κ : List ((Id × Id) × Id)) (ok : Ty → Bool)
    (pk : Id → Bool) (D : List Data) (T : Ty) : Expr → Option Ty
  | .Variable _ => some T
  | .ADTSelector a x => match inTyAt cs ss κ ok pk D T a, findSel D x with
    | some U, some (d, i, j, _) => if !ok (unRef U) then none else match unRef U, d.ctors[i]? with
      | .ADTType s tps, some (c', _) => match ctorOfQ κ c' with
        | some c => match lookup_ctor cs c, lookup_sort ss s with
          | .Ok (.Constructor _ s' fs), .Ok (.Sort _ ps _ _) =>
            if s' == s && ps.length == tps.length then
              (fs[j]?).bind fun | .Param _ F => fieldTyAt pk (ps.zip tps) F
            else none
          | _, _ => none
        | none => none
      | _, _ => none
    | _, _ => none
  | .TupleSelect a i => match inTyAt cs ss κ ok pk D T a with
    | some U => match unRef U with
      | .TupleType Ts => if 1 ≤ i then Ts[(i - 1).toNat]? else none
      | _ => none
    | none => none
  | _ => none

/-- The types of the refinements whose predicates `refAtom` accepts: integers and Booleans, whose values the
lowering keeps. -/
def refBase : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The value of `e`, a part of a variable, where the variables have the values `lk` (`partV`), selecting the
fields of a constructor only from its values. -/
def partVc (D : List Data) (lk : Id → Result Value) : Expr → Result Value
  | .Variable y => lk y
  | .ADTSelector a x => match partVc D lk a, findSel D x with
    | .Ok (.ADTV c _ vs), some (d, i, j, _) =>
      if (d.ctors[i]?).any (·.1 == c) then (vs[j]?).elim .Stuck .Ok else .Stuck
    | _, _ => .Stuck
  | .TupleSelect a i => match partVc D lk a with
    | .Ok (.TupleV vs) => (vs[(i - 1).toNat]?).elim .Stuck .Ok
    | _ => .Stuck
  | _ => .Stuck

theorem partVc_congr {D : List Data} {lk lk' : Id → Result Value} : ∀ {e : Expr},
    (∀ y, partRoot e = some y → lk y = lk' y) → partVc D lk e = partVc D lk' e := by
  intro e
  fun_induction partRoot e with
  | case1 y => exact fun h => h y rfl
  | case2 a x ih => intro h; rw [partVc, partVc, ih h]
  | case3 a i ih => intro h; rw [partVc, partVc, ih h]
  | case4 e h1 h2 h3 =>
    intro _
    cases e <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _)

/-- `a0`, an expression of the input, selects from the variable `x` the components of tuples that `a`, a part
of a variable of the query, selects from that variable. -/
def selPart (x : Id) : Expr → Expr → Bool
  | .Variable x', .Variable _ => x' == x
  | .TupleSelect b i, .TupleSelect a j => i == j && selPart x b a
  | _, _ => false

/-- The predicates on `z` that the constraints `qs` of the input state, as conjunctions under a `let` of `z`, of
the part of the variable `x` that `a`, a part of a variable of the query, selects (`selPart`): the input reads the
refinements of the components of tuples and of variables so. -/
def consPreds (qs : List Expr) (x : Id) (a : Expr) : List (Id × Expr) :=
  qs.flatMap fun
    | .Let z a0 (.And ps) => if selPart x a0 a then ps.map (z, ·) else []
    | _ => []

/-- The atom `c` is the predicate of the refinement `U` at the part `a`, of integers or Booleans. -/
def refPredB (U : Ty) (a c : Expr) : Bool :=
  match U with
  | .RefinementType z B p => refBase B && pureB z p && Inox.Lowered.exprEq 0 (substVar z a p) c
  | _ => false

/-- The atom `c` of a typing, where `K` holds, is the predicate of the refinement of the type of the input
at a part of a variable of `Γ`, at the part, where `ity` gives the type of the input of the variable, of
integers or Booleans (`refBase`), or, where the type there is one of integers or Booleans, one of the
predicates that `cp` gives at the part (the constraints of the input that state refinements of it). -/
def refAtom (cs : List Constructor) (ss : List ADTSort) (κ : List ((Id × Id) × Id)) (ok : Ty → Bool)
    (pk : Id → Bool) (D : List Data) (cp : Id → Expr → List (Id × Expr))
    (Γ : List (Id × Ty)) (ity : Id → Option Ty) (K : List (Expr × Id)) (c : Expr) : Bool :=
  match firstPart c with
  | some a => (varPart D Γ K a).isSome && match partRoot a with
    | some y => match ity y with
      | some T => match inTyAt cs ss κ ok pk D T a with
        | some U => refPredB U a c || refBase (unRef U) && (cp y a).any fun q =>
            pureB q.1 q.2 && Inox.Lowered.exprEq 0 (substVar q.1 a q.2) c
        | none => false
      | none => false
    | none => false
  | none => false

section
variable [FunTyping] {G : Graph} {O : Oracle} {P Q : Program} {D : List Data}

/-- The parts of variables of `varPart` select the fields of constructors from their values: `partVc` and
`partV` give them the same values. -/
theorem varPart_partVc [G.Reads] (hD : DataOk D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {K : List (Expr × Id)} (hK : KnownCtors G O P (.Env [] bs) K) :
    ∀ (e : Expr) {T : Ty}, varPart D Γ K e = some T →
      partVc D (lookup_var bs) e = partV D (lookup_var bs) e := by
  intro e
  fun_induction varPart D Γ K e with
  | case1 y => intro _ _; rfl
  | case2 a x d i j T s ha hx hc ih =>
    intro T' hT
    cases hT
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true, Option.any_eq_true] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨v, he, hv, hpv, -⟩ := varPart_eval hD hPD hvs hbs hK a ha
    obtain ⟨c', ws, d', i', fs', rfl, hc', hname, -⟩ := hasV_data hv
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain ⟨hd, c, fs, hi, -⟩ := findSel_spec hx
    obtain rfl : d' = d := data_eq_of_name hD.nodup hd' hd hname
    obtain rfl : i' = i := by
      rcases hc with hc | ⟨p, hp, hpa, q, hq, hqi⟩
      · have h1 := (List.getElem?_eq_some_iff.mp hi).1
        have h2 := (List.getElem?_eq_some_iff.mp hi').1
        omega
      · obtain ⟨us, hus⟩ := hK p hp
        have hus := hus 0
        rw [Inox.Lowered.exprEq_eq _ _ _ hpa, he] at hus
        cases hus
        rw [hc'] at hq
        cases hq
        exact hqi
    have hpc := (ih ha).trans hpv
    simp only [partVc, partV, hpc, hpv, hx, hi', Option.any_some, beq_self_eq_true, ite_true]
  | case5 a i Ts ha hi ih =>
    intro T' _
    rw [partVc, partV, ih ha]
    rfl
  | _ => exact fun h => nomatch h

/-- A conjunction has a Boolean value, and where it holds, so do its conjuncts. -/
theorem feval_andA_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ {ps : List Expr} {v : Value}, feval_andA A G O P f env ps = .Ok v →
      ∃ c, v = .BoolV c ∧ (c = true → ∀ p ∈ ps, fevalA A G O P f env p = .Ok (.BoolV true))
  | [], v, h => by rw [feval_andA] at h; cases h; exact ⟨true, rfl, by simp⟩
  | p :: ps, v, h => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        obtain ⟨c, rfl, hc⟩ := feval_andA_ok h
        refine ⟨c, rfl, fun hc' p' hp' => ?_⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact feval_boolA_true hb
        · exact hc hc' p' hp'
      · cases h; exact ⟨false, rfl, by simp⟩
    · cases h
    · cases h

/-- The conjuncts of a conjunction that holds hold. -/
theorem ftruth_and_conjs {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {ps : List Expr} (h : ftruthA A G O P f env (.And ps) = .Ok true) :
    ∀ p ∈ ps, fevalA A G O P f env p = .Ok (.BoolV true) := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at h
  cases ha : feval_andA A G O P f env ps with
  | Ok v =>
    obtain ⟨c, rfl, hc⟩ := feval_andA_ok ha
    rw [ha] at h
    simp only [Inox.FMono.leafT, Result.Ok.injEq] at h
    exact hc h
  | Stuck => rw [ha] at h; simp [Inox.FMono.leafT] at h
  | OutOfFuel => rw [ha] at h; simp [Inox.FMono.leafT] at h

/-- **The refinements that `refAtom` accepts hold** where their predicates hold of the values of the parts
of the variables. -/
theorem refAtoms_of [G.Reads] (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {cs : List Constructor} {ss : List ADTSort} {κ : List ((Id × Id) × Id)} {ok : Ty → Bool}
    {pk : Id → Bool} {ity : Id → Option Ty}
    (H : ∀ a y T z B p w, partRoot a = some y → ity y = some T →
      inTyAt cs ss κ ok pk D T a = some (.RefinementType z B p) → refBase B = true → pureB z p = true →
      partVc D (lookup_var bs) a = .Ok w →
      ∃ M : Int, ∀ m, M ≤ m → eval O Q true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true))
    {cp : Id → Expr → List (Id × Expr)}
    (Hc : ∀ a y T U z p w, partRoot a = some y → ity y = some T →
      inTyAt cs ss κ ok pk D T a = some U → refBase (unRef U) = true → (z, p) ∈ cp y a → pureB z p = true →
      partVc D (lookup_var bs) a = .Ok w →
      ∃ M : Int, ∀ m, M ≤ m → eval O Q true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true)) :
    RefAtoms G O P D (.Env [] bs) (fun K _ => refAtom cs ss κ ok pk D cp Γ ity K) := by
  intro K _ c h hK _
  beta_reduce at h
  unfold refAtom at h
  split at h
  · next a ha =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨U0, hU⟩, h⟩ := h
    split at h
    · next y hy =>
      split at h
      · next T hT =>
        split at h
        · next U hTU =>
          obtain ⟨w, hx, -, hw, -⟩ := varPart_eval hD hPD hvs hbs hK a hU
          have hw' := (varPart_partVc hD hPD hvs hbs hK a hU).trans hw
          obtain ⟨z, p, hpu, rfl, M, hM⟩ : ∃ z p, pureB z p = true ∧ substVar z a p = c ∧
              ∃ M : Int, ∀ m, M ≤ m → eval O Q true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true) := by
            rcases Bool.or_eq_true_iff.mp h with h | h
            · obtain ⟨z, B, p, rfl⟩ : ∃ z B p, U = .RefinementType z B p := by
                cases U <;> simp_all [refPredB]
              simp only [refPredB, Bool.and_eq_true] at h
              obtain ⟨⟨hB, hpu⟩, he⟩ := h
              exact ⟨z, p, hpu, Inox.Lowered.exprEq_eq _ _ _ he, H a y T z B p w hy hT hTU hB hpu hw'⟩
            · simp only [Bool.and_eq_true, List.any_eq_true] at h
              obtain ⟨hB, ⟨z, p⟩, hq, hpu, he⟩ := h
              exact ⟨z, p, hpu, Inox.Lowered.exprEq_eq _ _ _ he, Hc a y T U z p w hy hT hTU hB hq hpu hw'⟩
          refine ⟨M, fun m hm => ?_⟩
          rw [feval_boolA, feval_substVar hO (Q' := Q) (hx m) (pureB_spec hpu) [] [], hM m hm]
        · cases h
      · cases h
    · cases h
  · cases h

end
end Inox.Joined
