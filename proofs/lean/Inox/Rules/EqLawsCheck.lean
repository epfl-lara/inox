/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Equality
import Inox.Rules.Theorem
import Inox.Reached.Total

/-!
# Computable equality-laws checker (`eqLawsCheck`) and `trV` injectivity

Defines a 100% computable Boolean checker `eqLawsCheck D S eqs eqIds` recognizing custom
equality functions in `eqs` whose bodies define equivalence relations up to `trV D` (per
`EqLaws G O P D S eqIds`), covering:

- direct built-in equality `.Equals (.Variable x) (.Variable y)` (or swapped) on equality types
  (`eqTyCheck D T`, including all first-order types where `trV D` is injective via `trV_inj_fo`:
  `IntegerType`, `BooleanType`, `RealType`, `BVType`, `StringType`, `TupleType`, and first-order
  `ADTType`s without closures);
- acyclic wrapper delegations `.FunctionInvocation g [] [.Variable x, .Variable y]`;
- structural constructor-tester `IfExpr` / `Or` / `And` ADT equality definitions covering all
  constructor pairs `(cx, cy)` and all fields `(fname, fT)` via `.Equals` or checked equality calls
  (including recursive and mutually recursive ADT field calls on strict `ADTSelector` subfields).

Proves `trV_inj_fo`, `eqLaws_nil`, `eqLaws_append`, `eqLaws_of_check`, and
`no_agreeing_model_of_rulesEqChecked` composing directly with `no_agreeing_model_of_rulesEq`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics
open Inox.FMono

section EqLawsCombinators

/-- The empty list of equality identifiers trivially satisfies `EqLaws`. -/
theorem eqLaws_nil {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} :
    EqLaws G O P D S [] where
  params _ _ h := by cases h
  refl _ _ h := by cases h
  symm _ _ h := by cases h
  trans _ _ h := by cases h

/-- Concatenation preserves `EqLaws`. -/
theorem eqLaws_append {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {eqs1 eqs2 : List Id} (h1 : EqLaws G O P D S eqs1) (h2 : EqLaws G O P D S eqs2) :
    EqLaws G O P D S (eqs1 ++ eqs2) where
  params s hs h := by
    rcases List.mem_append.mp h with hm | hm
    · exact h1.params s hs hm
    · exact h2.params s hs hm
  refl s hs h T a b hT ha hb hab := by
    rcases List.mem_append.mp h with hm | hm
    · exact h1.refl s hs hm T a b hT ha hb hab
    · exact h2.refl s hs hm T a b hT ha hb hab
  symm s hs h T n a b v hT ha hb hsres := by
    rcases List.mem_append.mp h with hm | hm
    · exact h1.symm s hs hm T n a b v hT ha hb hsres
    · exact h2.symm s hs hm T n a b v hT ha hb hsres
  trans s hs h T a b b' c hT ha hb hb' hc hbb' hab hbc := by
    rcases List.mem_append.mp h with hm | hm
    · exact h1.trans s hs hm T a b b' c hT ha hb hb' hc hbb' hab hbc
    · exact h2.trans s hs hm T a b b' c hT ha hb hb' hc hbb' hab hbc

end EqLawsCombinators

section TrVInjectivity

mutual
/-- First-order types without closures/sets/maps whose values inject into `SmtValue` via `trV`,
relative to a closed list `S` of injective ADT sort names. -/
def foInjTy (S : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ | .StringType => true
  | .ADTType s [] => S.contains s
  | .TupleType Ts => foInjTys S Ts
  | _ => false

/-- `foInjTy` for each tuple component type. -/
def foInjTys (S : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => foInjTy S T && foInjTys S Ts
end

theorem foInjTys_iff {S : List Id} :
    ∀ {Ts : List Ty}, foInjTys S Ts = true ↔ ∀ T ∈ Ts, foInjTy S T = true
  | [] => by simp [foInjTys]
  | T :: Ts => by simp [foInjTys, foInjTys_iff (Ts := Ts)]

/-- One ADT `s` has all fields in `foInjTy S`. -/
def foInjData (D : List Data) (S : List Id) (s : Id) : Bool :=
  match findData D s with
  | some d => d.ctors.all fun c => c.2.all fun f => foInjTy S f.2
  | none => false

/-- Greatest fixed-point iteration for `foInjData`. -/
def foInjDataOf (D : List Data) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter (foInjData D S)
    if S'.length == S.length then S else foInjDataOf D n S'

/-- All first-order injective ADT names of `D`. -/
def foInjDatas (D : List Data) : List Id :=
  foInjDataOf D (D.length + 1) (D.map (·.name))

private theorem all_of_filter_length_eq {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length = xs.length → xs.all p = true
  | [], _ => rfl
  | x :: xs, h => by
    cases hx : p x
    · simp only [List.filter, hx, List.length_cons] at h
      have := List.length_filter_le p xs
      omega
    · simp only [List.filter, hx, List.length_cons, Nat.succ_inj] at h
      simp [hx, all_of_filter_length_eq p xs h]

private theorem foInjDataOf_fixed (D : List Data) :
    ∀ (k : Nat) (S : List Id), S.length ≤ k →
      (foInjDataOf D k S).all (foInjData D (foInjDataOf D k S)) = true
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, S, h => by
    unfold foInjDataOf
    dsimp only
    split
    · next heq =>
      simp only [beq_iff_eq] at heq
      exact all_of_filter_length_eq (foInjData D S) S heq
    · next hne =>
      simp only [beq_iff_eq] at hne
      have hle := List.length_filter_le (foInjData D S) S
      exact foInjDataOf_fixed D k (S.filter (foInjData D S)) (by omega)

theorem foInjDatas_fixed (D : List Data) :
    (foInjDatas D).all (foInjData D (foInjDatas D)) = true := by
  unfold foInjDatas
  exact foInjDataOf_fixed D (D.length + 1) (D.map (·.name)) (by simp)

private theorem hasV_str_inv {D : List Data} {v : Value} (h : HasV D v .StringType) :
    ∃ cs, v = .StringV cs ∧ ∀ c ∈ cs, 0 ≤ c ∧ c < 196608 := by
  cases v <;> first | exact ⟨_, rfl, h⟩ | (simp [HasV] at h)

private theorem trV_inj_fo_aux {D : List Data} (hD : DataOk D) :
    ∀ (n : Nat) (v v' : Value) (T : Ty),
      sizeOf v ≤ n → foInjTy (foInjDatas D) T = true →
      HasV D v T → HasV D v' T → trV D v = trV D v' → v = v' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v v' T hsz hT hv hv' heq
    cases T with
    | IntegerType =>
      obtain ⟨i, rfl⟩ := hasV_int hv
      obtain ⟨j, rfl⟩ := hasV_int hv'
      simpa [trV] using heq
    | BooleanType =>
      obtain ⟨b, rfl⟩ := hasV_bool hv
      obtain ⟨b', rfl⟩ := hasV_bool hv'
      simpa [trV] using heq
    | RealType =>
      obtain ⟨q, rfl⟩ := hasV_real hv
      obtain ⟨q', rfl⟩ := hasV_real hv'
      simp only [trV, ratOf_num_den, SmtValue.Real.injEq] at heq
      have hqq : q = q' := by simpa [SmtEval.native_rat_to_real] using heq
      rw [hqq]
    | BVType s w =>
      obtain ⟨x, rfl, _⟩ := hasV_bv hv
      obtain ⟨y, rfl, _⟩ := hasV_bv hv'
      simp only [trV, SmtValue.Binary.injEq] at heq
      rw [heq.2]
    | StringType =>
      obtain ⟨cs, rfl, hcs⟩ := hasV_str_inv hv
      obtain ⟨cs', rfl, hcs'⟩ := hasV_str_inv hv'
      simp only [trV, SmtValue.Seq.injEq] at heq
      rw [str_inj cs cs' hcs hcs' heq]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [foInjTy] at hT
      | nil =>
        obtain ⟨c, vs, d, i, fs, rfl, hc, hdn, hvs⟩ := hasV_data hv
        obtain ⟨c', vs', d', i', fs', rfl, hc', hdn', hvs'⟩ := hasV_data hv'
        have hl1 : vs.length = fs.length := by simpa using hvs.length_eq
        have hl2 : vs'.length = fs'.length := by simpa using hvs'.length_eq
        obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc hc' hl1 hl2).mp heq
        rw [hc] at hc'
        cases hc'
        simp only [foInjTy, List.contains_iff_mem] at hT
        have hfp := List.all_eq_true.mp (foInjDatas_fixed D) s hT
        simp only [foInjData] at hfp
        split at hfp
        · next d0 hd0 =>
          obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
          have hd_eq := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hdn.trans hd0n.symm)
          subst hd_eq
          have hcm := List.mem_of_getElem? (findCtor_spec hc).2
          have hfs := List.all_eq_true.mp (List.all_eq_true.mp hfp _ hcm)
          have hvs_eq : ∀ (xs ys : List Value) (Ts : List Ty),
              (∀ x ∈ xs, sizeOf x < sizeOf (Value.ADTV c [] vs)) →
              (∀ U ∈ Ts, foInjTy (foInjDatas D) U = true) →
              List.Forall₂ (HasV D) xs Ts → List.Forall₂ (HasV D) ys Ts →
              xs.map (trV D) = ys.map (trV D) → xs = ys := by
            intro xs ys Ts hxs hTs h1 h2 hmap
            induction h1 generalizing ys with
            | nil => cases h2; rfl
            | cons hx hxs' ihx =>
              rename_i x U xs Ts
              cases ys with
              | nil => cases h2
              | cons y ys' =>
                cases h2 with
                | cons hy hys' =>
                  simp only [List.map_cons, List.cons.injEq] at hmap
                  have hxy := ih (sizeOf x)
                    (by have := hxs x (by simp); omega)
                    x y U (Nat.le_refl _) (hTs U (by simp)) hx hy hmap.1
                  rw [hxy, ihx ys' (fun z hz => hxs z (by simp [hz]))
                    (fun V hV => hTs V (by simp [hV])) hys' hmap.2]
          congr 1
          exact hvs_eq vs vs' (fs.map Prod.snd)
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp; omega)
            (fun U hU => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU; exact hfs f hf)
            hvs hvs' hm
        · cases hfp
    | TupleType Ts =>
      cases v <;> try no_hasV hv
      cases v' <;> try no_hasV hv'
      rename_i vs vs'
      simp only [HasV] at hv hv'
      obtain ⟨⟨-, hd⟩, hvs⟩ := hv
      obtain ⟨-, hvs'⟩ := hv'
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
      have hf := hasVs_iff.mp hvs
      have hf' := hasVs_iff.mp hvs'
      rw [trV_tuple hD hd hf, trV_tuple hD hd hf'] at heq
      have hm := (applyVs_inj _ _ _ _ (by simp [hf.length_eq, hf'.length_eq]) heq).2
      simp only [foInjTy] at hT
      have hTs := foInjTys_iff.mp hT
      have hvs_eq : ∀ (xs ys : List Value) (Us : List Ty),
          (∀ x ∈ xs, sizeOf x < sizeOf (Value.TupleV vs)) →
          (∀ U ∈ Us, foInjTy (foInjDatas D) U = true) →
          List.Forall₂ (HasV D) xs Us → List.Forall₂ (HasV D) ys Us →
          xs.map (trV D) = ys.map (trV D) → xs = ys := by
        intro xs ys Us hxs hUs h1 h2 hmap
        induction h1 generalizing ys with
        | nil => cases h2; rfl
        | cons hx hxs' ihx =>
          rename_i x U xs Us
          cases ys with
          | nil => cases h2
          | cons y ys' =>
            cases h2 with
            | cons hy hys' =>
              simp only [List.map_cons, List.cons.injEq] at hmap
              have hxy := ih (sizeOf x)
                (by have := hxs x (by simp); omega)
                x y U (Nat.le_refl _) (hUs U (by simp)) hx hy hmap.1
              rw [hxy, ihx ys' (fun z hz => hxs z (by simp [hz]))
                (fun V hV => hUs V (by simp [hV])) hys' hmap.2]
      congr 1
      exact hvs_eq vs vs' Ts
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp; omega)
        hTs hf hf' hm
    | _ => simp [foInjTy] at hT

/-- `trV D` is injective on values of any first-order injective type `foInjTy (foInjDatas D) T`
when `DataOk D`. Covers `Int`, `Bool`, `Real`, `BV`, `String`, tuples, and closure-free ADTs. -/
theorem trV_inj_fo {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty}
    (hT : foInjTy (foInjDatas D) T = true) (hv : HasV D v T) (hv' : HasV D v' T)
    (heq : trV D v = trV D v') : v = v' :=
  trV_inj_fo_aux hD (sizeOf v) v v' T (Nat.le_refl _) hT hv hv' heq

end TrVInjectivity

section Checker

mutual
/-- Flat first-order equality types (`Fo T ∧ Flat T`). -/
def flatEqTyB : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ | .StringType => true
  | .TupleType Ts => flatEqTysB Ts
  | .SetType A => flatEqTyB A
  | .MapType A B => flatEqTyB A && flatEqTyB B
  | _ => false

/-- `flatEqTyB` for each component type. -/
def flatEqTysB : List Ty → Bool
  | [] => true
  | T :: Ts => flatEqTyB T && flatEqTysB Ts
end

/-- Computes `FoData D` from `foNames D`. -/
def foDataCheck (D : List Data) : Bool :=
  (foNames D).all fun n =>
    match findData D n with
    | some d => d.ctors.all fun c => c.2.all fun f => foInB (foNames D) f.2
    | none => true

/-- Computable equality-type check ensuring `EqTy D T`. -/
def eqTyCheck (D : List Data) (T : Ty) : Bool :=
  flatEqTyB T || (foDataCheck D && foInB (foNames D) T)

/-- Checks whether `(a, b)` is `{.Variable x, .Variable y}` with `x ≠ y`. -/
def varPairOk (x y : Id) : Expr → Expr → Bool
  | .Variable u, .Variable v => x != y && ((u == x && v == y) || (u == y && v == x))
  | _, _ => false

/-- Checks whether `(a, b)` is `{.ADTSelector (.Variable x) fname, .ADTSelector (.Variable y) fname}`
with `x ≠ y`. -/
def selPairOk (x y fname : Id) : Expr → Expr → Bool
  | .ADTSelector (.Variable u) f1, .ADTSelector (.Variable v) f2 =>
    x != y && f1 == fname && f2 == fname && ((u == x && v == y) || (u == y && v == x))
  | _, _ => false

mutual
/-- Abstractly evaluates pure constructor-test guards when `x` has constructor `cx` and `y` has
constructor `cy`. -/
def evalCtorCond (x y cx cy : Id) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .IsConstructor (.Variable v) c =>
    if v == x then some (c == cx)
    else if v == y then some (c == cy)
    else none
  | .Not e => (evalCtorCond x y cx cy e).map (! ·)
  | .And es => evalCtorCondAnd x y cx cy es
  | .Or es => evalCtorCondOr x y cx cy es
  | .Implies a b =>
    match evalCtorCond x y cx cy a with
    | some false => some true
    | some true => evalCtorCond x y cx cy b
    | none => none
  | _ => none

/-- Short-circuiting `And` for `evalCtorCond`. -/
def evalCtorCondAnd (x y cx cy : Id) : List Expr → Option Bool
  | [] => some true
  | e :: es =>
    match evalCtorCond x y cx cy e with
    | some false => some false
    | some true => evalCtorCondAnd x y cx cy es
    | none => none

/-- Short-circuiting `Or` for `evalCtorCond`. -/
def evalCtorCondOr (x y cx cy : Id) : List Expr → Option Bool
  | [] => some false
  | e :: es =>
    match evalCtorCond x y cx cy e with
    | some true => some true
    | some false => evalCtorCondOr x y cx cy es
    | none => none
end

mutual
/-- Checks that `e` evaluates deterministically to `false` when `x` has constructor `cx` and `y`
has constructor `cy`. -/
def adtFalseCheck (x y cx cy : Id) (e : Expr) : Bool :=
  match evalCtorCond x y cx cy e with
  | some b => !b
  | none =>
    match e with
    | .IfExpr c t f =>
      match evalCtorCond x y cx cy c with
      | some true => adtFalseCheck x y cx cy t
      | some false => adtFalseCheck x y cx cy f
      | none => false
    | .And es => adtFalseAnd x y cx cy es
    | .Or es => adtFalseOr x y cx cy es
    | _ => false

/-- Short-circuiting conjunction guaranteed to return `false` on `(cx, cy)`. -/
def adtFalseAnd (x y cx cy : Id) : List Expr → Bool
  | [] => false
  | e :: es =>
    if adtFalseCheck x y cx cy e then true
    else if evalCtorCond x y cx cy e == some true then adtFalseAnd x y cx cy es
    else false

/-- Disjunction of expressions each guaranteed to return `false` on `(cx, cy)`. -/
def adtFalseOr (x y cx cy : Id) : List Expr → Bool
  | [] => true
  | e :: es => adtFalseCheck x y cx cy e && adtFalseOr x y cx cy es
end

mutual
/-- On matching constructors `cx = cy` with fields `fs`, checks that `e` reduces to a conjunction
of field equalities covering `some fieldNames`, using `.Equals` (on `eqTyCheck` fields) or
`valid` equality calls (including recursive/mutually recursive calls on ADT fields). -/
def adtEqCollect (D : List Data) (eqs : List Equation) (valid : List Id)
    (x y cx : Id) (fs : List (Id × Ty)) (e : Expr) : Option (List Id) :=
  match evalCtorCond x y cx cx e with
  | some true => some []
  | some false => none
  | none =>
    match e with
    | .IfExpr c t f =>
      match evalCtorCond x y cx cx c with
      | some true => adtEqCollect D eqs valid x y cx fs t
      | some false => adtEqCollect D eqs valid x y cx fs f
      | none => none
    | .Or es => adtEqCollectOr D eqs valid x y cx fs es
    | .And es => adtEqCollectAnd D eqs valid x y cx fs es
    | .Equals a b =>
      match fs.find? fun p => selPairOk x y p.1 a b with
      | some (fname, fT) => if eqTyCheck D fT then some [fname] else none
      | none => none
    | .FunctionInvocation g [] [a, b] =>
      match fs.find? fun p => selPairOk x y p.1 a b with
      | some (fname, fT) =>
        if valid.contains g &&
            match eqs.find? fun e' => (sigOf e').name == g with
            | some e' => tysBeq ((sigOf e').params.map Prod.snd) [fT, fT]
            | none => false
        then some [fname]
        else none
      | none => none
    | _ => none

/-- Disjunction on `(cx, cx)`: skip `adtFalseCheck` branches, check single active branch. -/
def adtEqCollectOr (D : List Data) (eqs : List Equation) (valid : List Id)
    (x y cx : Id) (fs : List (Id × Ty)) : List Expr → Option (List Id)
  | [] => none
  | e :: es =>
    if adtFalseCheck x y cx cx e then
      adtEqCollectOr D eqs valid x y cx fs es
    else if es.all (adtFalseCheck x y cx cx) then
      adtEqCollect D eqs valid x y cx fs e
    else
      none

/-- Conjunction on `(cx, cx)`: every conjunct contributes checked field names. -/
def adtEqCollectAnd (D : List Data) (eqs : List Equation) (valid : List Id)
    (x y cx : Id) (fs : List (Id × Ty)) : List Expr → Option (List Id)
  | [] => some []
  | e :: es =>
    match adtEqCollect D eqs valid x y cx fs e, adtEqCollectAnd D eqs valid x y cx fs es with
    | some c1, some c2 => some (c1 ++ c2)
    | _, _ => none
end

/-- Checks structural ADT equality bodies on `ADTType dName []`. -/
def checkAdtEqBody (D : List Data) (eqs : List Equation) (valid : List Id)
    (x y dName : Id) (body : Expr) : Bool :=
  match findData D dName with
  | some d =>
    d.ctors.all fun (cx, fsx) =>
      d.ctors.all fun (cy, _) =>
        if cx == cy then
          match adtEqCollect D eqs valid x y cx fsx body with
          | some covered => fsx.all fun f => covered.contains f.1
          | none => false
        else
          adtFalseCheck x y cx cy body
  | none => false

mutual
/-- Checks equality function body for parameters `(x, T), (y, T)`. -/
def checkEqBody (D : List Data) (S : List Sig) (eqs : List Equation) (valid : List Id)
    (fuel : Nat) (x y : Id) (T : Ty) (body : Expr) : Bool :=
  match body with
  | .Equals lhs rhs => varPairOk x y lhs rhs && eqTyCheck D T
  | .FunctionInvocation g [] [arg1, arg2] =>
    varPairOk x y arg1 arg2 && valid.contains g &&
    match eqs.find? fun e' => (sigOf e').name == g with
    | some e' => tysBeq ((sigOf e').params.map Prod.snd) [T, T] &&
      checkEqOne D S eqs valid fuel g
    | none => false
  | _ =>
    match T with
    | .ADTType dName [] => checkAdtEqBody D eqs valid x y dName body
    | _ => false
termination_by (fuel + 1, 0)

/-- Checks one custom equality identifier `id` with wrapper-delegation depth `fuel`. -/
def checkEqOne (D : List Data) (S : List Sig) (eqs : List Equation) (valid : List Id) :
    Nat → Id → Bool
  | 0, _ => false
  | fuel + 1, id =>
    match eqs.find? fun e => (sigOf e).name == id with
    | none => false
    | some e =>
      let s := sigOf e
      !s.prop && !s.app && tyBeq s.ret .BooleanType &&
      (match findSig S id with
       | some s' => paramsTyBeq s'.params s.params && tyBeq s'.ret s.ret &&
         s'.prop == s.prop && s'.app == s.app
       | none => false) &&
      match s.params with
      | [(x, T), (y, U)] =>
        x != y && tyBeq T U && checkEqBody D S eqs valid fuel x y T (bodyOf e)
      | _ => false
termination_by fuel _ => (fuel, 1)
end

/-- Computable checker recognizing custom equality functions `eqIds` defined in `eqs` whose
bodies are provably equivalence relations on `HasV D _ T` up to `trV D`. -/
def eqLawsCheck (D : List Data) (S : List Sig) (eqs : List Equation) (eqIds : List Id) : Bool :=
  eqIds.all (checkEqOne D S eqs eqIds eqIds.length)

end Checker

section Soundness

variable [FunTyping] [FunCodes]

mutual
private theorem flatEqTyB_spec : ∀ {T : Ty}, flatEqTyB T = true → Fo T ∧ Flat T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _ =>
    ⟨trivial, trivial⟩
  | .TupleType Ts, h => by
    have := flatEqTysB_spec (Ts := Ts) (by simpa [flatEqTyB] using h)
    exact ⟨this.1, this.2⟩
  | .SetType A, h => flatEqTyB_spec (T := A) (by simpa [flatEqTyB] using h)
  | .MapType A B, h => by
    simp only [flatEqTyB, Bool.and_eq_true] at h
    have ha := flatEqTyB_spec h.1
    have hb := flatEqTyB_spec h.2
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .SigmaType _ _, h => by
    simp [flatEqTyB] at h
  | .PiType _ _, h => by simp [flatEqTyB] at h

private theorem flatEqTysB_spec : ∀ {Ts : List Ty}, flatEqTysB Ts = true → Fos Ts ∧ Flats Ts
  | [], _ => ⟨trivial, trivial⟩
  | T :: Ts, h => by
    simp only [flatEqTysB, Bool.and_eq_true] at h
    have h1 := flatEqTyB_spec h.1
    have h2 := flatEqTysB_spec h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
end

private theorem foData_of_foDataCheck {D : List Data} (hD : DataOk D)
    (h : foDataCheck D = true) : FoData D := by
  intro d hd hn c hc f hf
  have hm := List.all_eq_true.mp h d.name hn
  rw [findData_of_mem hD.nodup hd] at hm
  exact foInB_spec (List.all_eq_true.mp (List.all_eq_true.mp hm c hc) f hf)

private theorem eqTy_of_check {D : List Data} (hD : DataOk D) {T : Ty}
    (h : eqTyCheck D T = true) : EqTy D T := by
  simp only [eqTyCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hf | ⟨hfc, hfi⟩
  · obtain ⟨h1, h2⟩ := flatEqTyB_spec hf
    exact ⟨h1, .inl h2⟩
  · obtain ⟨h1, h2⟩ := foInB_spec hfi
    exact ⟨h1, .inr ⟨foData_of_foDataCheck hD hfc, h2⟩⟩

private theorem varPairOk_cases {x y : Id} {a b : Expr}
    (h : varPairOk x y a b = true) :
    x ≠ y ∧ ((a = .Variable x ∧ b = .Variable y) ∨ (a = .Variable y ∧ b = .Variable x)) := by
  unfold varPairOk at h
  split at h
  · next u v =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · simp at h

private theorem selPairOk_cases {x y fname : Id} {a b : Expr}
    (h : selPairOk x y fname a b = true) :
    x ≠ y ∧
      ((a = .ADTSelector (.Variable x) fname ∧ b = .ADTSelector (.Variable y) fname) ∨
       (a = .ADTSelector (.Variable y) fname ∧ b = .ADTSelector (.Variable x) fname)) := by
  unfold selPairOk at h
  split at h
  · next u f1 v f2 =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨hxy, rfl⟩, rfl⟩, hpair⟩ := h
    refine ⟨hxy, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · cases h

private theorem feval_not_eq {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {e : Expr} :
    fevalA A G O P n env (.Not e) =
      match feval_boolA A G O P n env e with
      | .Ok b => .Ok (.BoolV (!b))
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  simp only [fevalA]
  cases feval_boolA A G O P n env e <;> rfl

private theorem feval_implies_eq {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {a b : Expr} :
    fevalA A G O P n env (.Implies a b) =
      match feval_boolA A G O P n env a with
      | .Ok true =>
        match feval_boolA A G O P n env b with
        | .Ok c => .Ok (.BoolV c)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Ok false => .Ok (.BoolV true)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  simp only [fevalA]
  cases feval_boolA A G O P n env a with
  | Ok b' => cases b' <;> cases feval_boolA A G O P n env b <;> rfl
  | Stuck => rfl
  | OutOfFuel => rfl

private theorem feval_ite_eq {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {c t f : Expr} :
    fevalA A G O P n env (.IfExpr c t f) =
      match feval_boolA A G O P n env c with
      | .Ok true => fevalA A G O P n env t
      | .Ok false => fevalA A G O P n env f
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  simp only [fevalA]
  cases feval_boolA A G O P n env c with
  | Ok b' => cases b' <;> rfl
  | Stuck => rfl
  | OutOfFuel => rfl

private theorem feval_boolA_of_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {e : Expr} {b : Bool} (h : fevalA A G O P n env e = .Ok (.BoolV b)) :
    feval_boolA A G O P n env e = .Ok b := by
  rw [feval_boolA, h]

private theorem feval_of_boolA {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {e : Expr} {b : Bool} (h : feval_boolA A G O P n env e = .Ok b) :
    fevalA A G O P n env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  cases hr : fevalA A G O P n env e with
  | Ok v =>
    rw [hr] at h
    cases v <;> simp at h
    subst h
    rfl
  | Stuck => rw [hr] at h; cases h
  | OutOfFuel => rw [hr] at h; cases h

private theorem adtv_isCons {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {v c : Id} {vs : List Value} {c' : Id} {tps : List Ty}
    (hv : lookup_var (env_vars env) v = .Ok (.ADTV c tps vs)) :
    fevalA A G O P n env (.IsConstructor (.Variable v) c') = .Ok (.BoolV (decide (c' = c))) := by
  simp [fevalA, hv]

private theorem beq_eq_decide (a b : Id) : (a == b) = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])

mutual
private theorem evalCtorCond_eval {G : Graph} {O : Oracle} {P : Program} {x y cx cy : Id}
    {env : Env} {tps1 tps2 : List Ty} {vs ws : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx tps1 vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cy tps2 ws)) :
    ∀ (e : Expr) {b : Bool}, evalCtorCond x y cx cy e = some b →
      ∀ (n : Int), feval G O P n env e = .Ok (.BoolV b) := by
  intro e b h n
  cases e with
  | BooleanLiteral b0 =>
    simp only [evalCtorCond, Option.some.injEq] at h
    subst h; simp [fevalA]
  | IsConstructor adt c =>
    cases adt with
    | Variable v =>
      simp only [evalCtorCond] at h
      by_cases hvx : v == x
      · simp only [hvx, ↓reduceIte, Option.some.injEq] at h
        have hvx' : v = x := beq_iff_eq.mp hvx
        subst hvx'; rw [← h, beq_eq_decide]
        exact adtv_isCons (A := asmC G O P) hx
      · simp only [hvx, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hvy : v == y
        · simp only [hvy, ↓reduceIte, Option.some.injEq] at h
          have hvy' : v = y := beq_iff_eq.mp hvy
          subst hvy'; rw [← h, beq_eq_decide]
          exact adtv_isCons (A := asmC G O P) hy
        · simp [hvy] at h
    | _ => simp [evalCtorCond] at h
  | Not e =>
    simp only [evalCtorCond, Option.map_eq_some_iff] at h
    obtain ⟨b0, hb0, rfl⟩ := h
    rw [feval_not_eq, feval_boolA_of_bool (evalCtorCond_eval hx hy e hb0 n)]
  | And es =>
    simp only [evalCtorCond] at h
    rw [fevalA]
    exact evalCtorCondAnd_eval hx hy es h n
  | Or es =>
    simp only [evalCtorCond] at h
    rw [fevalA]
    exact evalCtorCondOr_eval hx hy es h n
  | Implies a c =>
    simp only [evalCtorCond] at h
    rw [feval_implies_eq]
    cases ha : evalCtorCond x y cx cy a with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h
      rw [feval_boolA_of_bool (evalCtorCond_eval hx hy a ha n)]
      cases ba
      · simp only [Option.some.injEq] at h; subst h; rfl
      · rw [feval_boolA_of_bool (evalCtorCond_eval hx hy c h n)]
  | _ => simp [evalCtorCond] at h

private theorem evalCtorCondAnd_eval {G : Graph} {O : Oracle} {P : Program} {x y cx cy : Id}
    {env : Env} {tps1 tps2 : List Ty} {vs ws : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx tps1 vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cy tps2 ws)) :
    ∀ (es : List Expr) {b : Bool}, evalCtorCondAnd x y cx cy es = some b →
      ∀ (n : Int), feval_andA (asmC G O P) G O P n env es = .Ok (.BoolV b)
  | [], b, h, n => by
    simp only [evalCtorCondAnd, Option.some.injEq] at h
    subst h; simp [feval_andA]
  | e :: es, b, h, n => by
    simp only [evalCtorCondAnd] at h
    cases he : evalCtorCond x y cx cy e with
    | none => rw [he] at h; cases h
    | some be =>
      rw [he] at h
      rw [feval_andA, feval_boolA_of_bool (evalCtorCond_eval hx hy e he n)]
      cases be
      · simp only [Option.some.injEq] at h; subst h; simp
      · exact evalCtorCondAnd_eval hx hy es h n

private theorem evalCtorCondOr_eval {G : Graph} {O : Oracle} {P : Program} {x y cx cy : Id}
    {env : Env} {tps1 tps2 : List Ty} {vs ws : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx tps1 vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cy tps2 ws)) :
    ∀ (es : List Expr) {b : Bool}, evalCtorCondOr x y cx cy es = some b →
      ∀ (n : Int), feval_orA (asmC G O P) G O P n env es = .Ok (.BoolV b)
  | [], b, h, n => by
    simp only [evalCtorCondOr, Option.some.injEq] at h
    subst h; simp [feval_orA]
  | e :: es, b, h, n => by
    simp only [evalCtorCondOr] at h
    cases he : evalCtorCond x y cx cy e with
    | none => rw [he] at h; cases h
    | some be =>
      rw [he] at h
      rw [feval_orA, feval_boolA_of_bool (evalCtorCond_eval hx hy e he n)]
      cases be
      · simp only [Bool.false_eq_true, ↓reduceDIte]; exact evalCtorCondOr_eval hx hy es h n
      · simp only [Option.some.injEq] at h; subst h; simp
end

mutual
private theorem adtFalseCheck_eval {G : Graph} {O : Oracle} {P : Program} {x y cx cy : Id}
    {env : Env} {tps1 tps2 : List Ty} {vs ws : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx tps1 vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cy tps2 ws)) :
    ∀ (e : Expr), adtFalseCheck x y cx cy e = true →
      ∀ (n : Int), feval G O P n env e = .Ok (.BoolV false)
  | e, h, n => by
    unfold adtFalseCheck at h
    cases hc : evalCtorCond x y cx cy e with
    | some b =>
      rw [hc] at h
      cases b
      · exact evalCtorCond_eval hx hy e hc n
      · simp at h
    | none =>
      rw [hc] at h
      cases e with
      | IfExpr c t f =>
        dsimp only at h
        cases hcc : evalCtorCond x y cx cy c with
        | none => rw [hcc] at h; cases h
        | some bc =>
          rw [hcc] at h
          rw [feval_ite_eq, feval_boolA_of_bool (evalCtorCond_eval hx hy c hcc n)]
          cases bc
          · exact adtFalseCheck_eval hx hy f h n
          · exact adtFalseCheck_eval hx hy t h n
      | And es =>
        dsimp only at h
        rw [fevalA]
        exact adtFalseAnd_eval hx hy es h n
      | Or es =>
        dsimp only at h
        rw [fevalA]
        exact adtFalseOr_eval hx hy es h n
      | _ => simp at h

private theorem adtFalseAnd_eval {G : Graph} {O : Oracle} {P : Program} {x y cx cy : Id}
    {env : Env} {tps1 tps2 : List Ty} {vs ws : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx tps1 vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cy tps2 ws)) :
    ∀ (es : List Expr), adtFalseAnd x y cx cy es = true →
      ∀ (n : Int), feval_andA (asmC G O P) G O P n env es = .Ok (.BoolV false)
  | [], h, _ => by simp [adtFalseAnd] at h
  | e :: es, h, n => by
    simp only [adtFalseAnd] at h
    split at h
    · next hf =>
      rw [feval_andA, feval_boolA_of_bool (adtFalseCheck_eval hx hy e hf n)]
      simp
    · split at h
      · next htrue =>
        simp only [beq_iff_eq] at htrue
        rw [feval_andA, feval_boolA_of_bool (evalCtorCond_eval hx hy e htrue n)]
        exact adtFalseAnd_eval hx hy es h n
      · cases h

private theorem adtFalseOr_eval {G : Graph} {O : Oracle} {P : Program} {x y cx cy : Id}
    {env : Env} {tps1 tps2 : List Ty} {vs ws : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx tps1 vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cy tps2 ws)) :
    ∀ (es : List Expr), adtFalseOr x y cx cy es = true →
      ∀ (n : Int), feval_orA (asmC G O P) G O P n env es = .Ok (.BoolV false)
  | [], _, _ => by rw [feval_orA]
  | e :: es, h, n => by
    simp only [adtFalseOr, Bool.and_eq_true] at h
    rw [feval_orA, feval_boolA_of_bool (adtFalseCheck_eval hx hy e h.1 n)]
    exact adtFalseOr_eval hx hy es h.2 n
end

private theorem adtFalseAll_eval {G : Graph} {O : Oracle} {P : Program} {x y cx cy : Id}
    {env : Env} {tps1 tps2 : List Ty} {vs ws : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx tps1 vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cy tps2 ws)) :
    ∀ (es : List Expr), es.all (adtFalseCheck x y cx cy) = true →
      ∀ (n : Int), feval_orA (asmC G O P) G O P n env es = .Ok (.BoolV false)
  | [], _, _ => by rw [feval_orA]
  | e :: es, h, n => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [feval_orA, feval_boolA_of_bool (adtFalseCheck_eval hx hy e h.1 n)]
    exact adtFalseAll_eval hx hy es h.2 n

private theorem sres_fcall {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {body : Expr} (hb : HasBody G P s body)
    {n : Int} {vs : List Value} {v : Value} (hres : SRes G O P n s vs v) :
    fcall G O P n s.name [] [] vs = .Ok v := by
  rcases sres_cases hP hs hres with ⟨-, -, h⟩ | ⟨ha, -⟩
  · exact h
  · cases P with
    | Program fs _ _ _ _ _ => exact absurd hb.2 (ha.2.2.1 _)

private theorem nodup_getElem_eq {α β : Type _} :
    ∀ {xs : List (α × β)} {j1 j2 : Nat} {a : α} {b1 b2 : β},
      (xs.map Prod.fst).Nodup → xs[j1]? = some (a, b1) → xs[j2]? = some (a, b2) →
      j1 = j2 ∧ b1 = b2
  | [], _, _, _, _, _, _, h1, _ => by simp at h1
  | (_, _) :: _, 0, 0, _, _, _, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1 h2
    exact ⟨rfl, h1.2.symm.trans h2.2⟩
  | (_, _) :: xs, 0, j2 + 1, a, _, b2, hnd, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
    simp only [List.getElem?_cons_succ] at h2
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hm : a ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(a, b2), List.mem_of_getElem? h2, rfl⟩
    exact absurd (h1.1 ▸ hm) hnd.1
  | (_, _) :: xs, j1 + 1, 0, a, b1, _, hnd, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hm : a ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(a, b1), List.mem_of_getElem? h1, rfl⟩
    exact absurd (h2.1 ▸ hm) hnd.1
  | (_, _) :: xs, j1 + 1, j2 + 1, a, b1, b2, hnd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at h1 h2
    have := nodup_getElem_eq hnd.2 h1 h2
    exact ⟨congrArg Nat.succ this.1, this.2⟩

private theorem select_field_param_eq {fname : Id} :
    ∀ {ps : List Param} {fs : List (Id × Ty)} {vs : List Value},
      List.Forall₂ FieldParam ps fs →
      select_field ps vs fname = select_field (fs.map fun f => Param.Param f.1 f.2) vs fname
  | [], [], vs, _ => by cases vs <;> rfl
  | p :: ps, f :: fs, vs, .cons hp hfp => by
    cases p; cases f
    cases vs with
    | nil => rfl
    | cons _ vs' =>
      simp only [FieldParam] at hp
      simp only [List.map_cons, select_field, hp.1]
      split
      · rfl
      · exact select_field_param_eq hfp

private theorem sel_eval_getElem {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hS : SigOk D S) (hPD : ProgData D P) {x : Id} {env : Env} {c : Id} {vs : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c [] vs))
    {d : Data} {i j : Nat} {fs : List (Id × Ty)} {fname : Id} {fT : Ty}
    (hc : findCtor D c = some (d, i, fs))
    (hvs : List.Forall₂ (HasV D) vs (fs.map Prod.snd))
    (hj : fs[j]? = some (fname, fT)) :
    ∃ w, vs[j]? = some w ∧ HasV D w fT ∧ sizeOf w < sizeOf (Value.ADTV c [] vs) ∧
      (∀ (G : Graph) n, feval G O P n env (.ADTSelector (.Variable x) fname) = .Ok w) := by
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  have hfs := findSel_of hS.data hd hi hj
  have hlen : fs.length = vs.length := by simpa using hvs.length_eq.symm
  have hjl : j < fs.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjv : j < vs.length := hlen ▸ hjl
  let w := vs[j]'hjv
  have hw : vs[j]? = some w := List.getElem?_eq_getElem hjv
  have hwT : HasV D w fT := by
    have h1 := List.forall₂_iff_get.mp hvs
    have := h1.2 j hjv (by simpa [hlen] using hjv)
    simp only [List.get_eq_getElem, List.getElem_map] at this
    have hfj : fs[j] = (fname, fT) := by simpa [List.getElem?_eq_getElem hjl] using hj
    simpa [hfj] using this
  have hnd : (fs.map Prod.fst).Nodup :=
    (List.nodup_flatMap.mp (sels_nodup hS.data hd)).1 _ (List.mem_of_getElem? hi)
  have hsel : selOfCtor D c fname = true := by
    simp [selOfCtor, hc, hfs]
  obtain ⟨_, _, hfe, _⟩ := sel_eval (O := O) (P := P) hS hPD hx rfl
    (hasV_adt hc hvs) hsel hfs
  have heq : select_field (fs.map fun f => Param.Param f.1 f.2) vs fname = .Ok w :=
    select_field_get fs vs j fname fT w hnd hlen hj hw
  have hfe' : ∀ (G : Graph) n, feval G O P n env (.ADTSelector (.Variable x) fname) = .Ok w := by
    intro G n
    have h1 := hfe G n
    simp only [fevalA, hx] at h1 ⊢
    cases P with
    | Program _ cs _ _ _ _ =>
      obtain ⟨ps, hct, hfp⟩ := (hPD.1 c d i fs hc).1
      simp only [hct]
      rw [select_field_param_eq hfp, heq]
  exact ⟨w, hw, hwT, sizeOf_field rfl (List.mem_of_getElem? hw), hfe'⟩

/-- Two field lists of a constructor agree on all fields whose names appear in `covered`. -/
private def FieldsAgree (D : List Data) (fs : List (Id × Ty)) (vs ws : List Value)
    (covered : List Id) : Prop :=
  ∀ (j : Nat) (f : Id × Ty) (w1 w2 : Value), fs[j]? = some f → f.1 ∈ covered →
    vs[j]? = some w1 → ws[j]? = some w2 → trV D w1 = trV D w2

private theorem fieldsAgree_nil (D : List Data) (fs : List (Id × Ty)) (vs ws : List Value) :
    FieldsAgree D fs vs ws [] := by
  intro _ _ _ _ _ hm; cases hm

private theorem fieldsAgree_append (D : List Data) (fs : List (Id × Ty)) (vs ws : List Value)
    (c1 c2 : List Id) :
    FieldsAgree D fs vs ws (c1 ++ c2) ↔ FieldsAgree D fs vs ws c1 ∧ FieldsAgree D fs vs ws c2 := by
  constructor
  · intro h
    exact ⟨fun j f w1 w2 h1 h2 h3 h4 => h j f w1 w2 h1 (List.mem_append.mpr (.inl h2)) h3 h4,
           fun j f w1 w2 h1 h2 h3 h4 => h j f w1 w2 h1 (List.mem_append.mpr (.inr h2)) h3 h4⟩
  · rintro ⟨h1, h2⟩ j f w1 w2 hfj hm hw1 hw2
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact h1 j f w1 w2 hfj hm1 hw1 hw2
    · exact h2 j f w1 w2 hfj hm2 hw1 hw2

private theorem fieldsAgree_singleton_iff {D : List Data} {fs : List (Id × Ty)}
    {vs ws : List Value} {j : Nat} {fname : Id} {fT : Ty} {w1 w2 : Value}
    (hnd : (fs.map Prod.fst).Nodup) (hj : fs[j]? = some (fname, fT))
    (hw1 : vs[j]? = some w1) (hw2 : ws[j]? = some w2) :
    FieldsAgree D fs vs ws [fname] ↔ trV D w1 = trV D w2 := by
  constructor
  · intro h
    exact h j (fname, fT) w1 w2 hj (by simp) hw1 hw2
  · intro heq j' f' u1 u2 hj' hm hu1 hu2
    simp only [List.mem_singleton] at hm
    rcases f' with ⟨fn', fT'⟩
    dsimp only at hm
    subst hm
    obtain ⟨rfl, rfl⟩ := nodup_getElem_eq hnd hj hj'
    rw [hw1] at hu1; rw [hw2] at hu2
    cases hu1; cases hu2
    exact heq

private theorem fieldsAgree_trV_iff {D : List Data} (hD : DataOk D) {c : Id}
    {d : Data} {i : Nat} {fs : List (Id × Ty)} {vs ws : List Value}
    (hc : findCtor D c = some (d, i, fs))
    (hvs : List.Forall₂ (HasV D) vs (fs.map Prod.snd))
    (hws : List.Forall₂ (HasV D) ws (fs.map Prod.snd))
    {covered : List Id} (hcov : ∀ f ∈ fs, f.1 ∈ covered) :
    FieldsAgree D fs vs ws covered ↔ trV D (.ADTV c [] vs) = trV D (.ADTV c [] ws) := by
  have hl1 : vs.length = fs.length := by simpa using hvs.length_eq
  have hl2 : ws.length = fs.length := by simpa using hws.length_eq
  rw [trV_adt_eq hD hc hc hl1 hl2]
  simp only [true_and, FieldsAgree]
  constructor
  · intro hfa
    have haux : ∀ (us1 us2 : List Value) (gs : List (Id × Ty)),
        us1.length = gs.length → us2.length = gs.length →
        (∀ (j : Nat) (f : Id × Ty) (w1 w2 : Value),
          gs[j]? = some f → us1[j]? = some w1 → us2[j]? = some w2 →
          trV D w1 = trV D w2) →
        us1.map (trV D) = us2.map (trV D) := by
      intro us1
      induction us1 with
      | nil =>
        intro us2 gs hl1' hl2' _
        cases us2 with
        | nil => rfl
        | cons _ _ => simp at hl1' hl2'; omega
      | cons u1 us1 ih =>
        intro us2 gs hl1' hl2' hg
        cases us2 with
        | nil => simp at hl1' hl2'; omega
        | cons u2 us2 =>
          cases gs with
          | nil => simp at hl1'
          | cons g gs =>
            have h0 := hg 0 g u1 u2 rfl rfl rfl
            simp only [List.map_cons, List.cons.injEq]
            exact ⟨h0, ih us2 gs (by simpa using hl1') (by simpa using hl2')
              fun j f w1 w2 hgf hw1 hw2 => hg (j + 1) f w1 w2 hgf hw1 hw2⟩
    exact haux vs ws fs hl1 hl2 fun j f w1 w2 hfj hw1 hw2 =>
      hfa j f w1 w2 hfj (hcov f (List.mem_of_getElem? hfj)) hw1 hw2
  · intro hm j f w1 w2 hfj _ hw1 hw2
    have hmap : (vs.map (trV D))[j]? = (ws.map (trV D))[j]? := by rw [hm]
    simp only [List.getElem?_map, hw1, hw2, Option.map_some, Option.some.injEq] at hmap
    exact hmap

mutual
private theorem adtEqCollect_spec {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} {valid : List Id} {x y cx : Id}
    {d : Data} {i : Nat} {fs : List (Id × Ty)} {vs ws : List Value} {env : Env}
    (hxy : x ≠ y)
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx [] vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cx [] ws))
    (hc : findCtor D cx = some (d, i, fs))
    (hvs : List.Forall₂ (HasV D) vs (fs.map Prod.snd))
    (hws : List.Forall₂ (HasV D) ws (fs.map Prod.snd))
    (hCall : ∀ g ∈ valid, ∀ fT w1 w2,
      sizeOf w1 + sizeOf w2 < sizeOf (Value.ADTV cx [] vs) + sizeOf (Value.ADTV cx [] ws) →
      (match eqs.find? fun e' => (sigOf e').name == g with
       | some e' => tysBeq ((sigOf e').params.map Prod.snd) [fT, fT]
       | none => false) = true →
      HasV D w1 fT → HasV D w2 fT →
      (∀ n v, fcall G O P n g [] (env_types env) [w1, w2] = .Ok v →
        v = .BoolV (decide (trV D w1 = trV D w2))) ∧
      (∃ m, fcall G O P m g [] (env_types env) [w1, w2] =
        .Ok (.BoolV (decide (trV D w1 = trV D w2))))) :
    ∀ (e : Expr) {covered : List Id},
      adtEqCollect D eqs valid x y cx fs e = some covered →
      (∀ n v, feval G O P n env e = .Ok v →
        ∃ b : Bool, v = .BoolV b ∧ (b = true ↔ FieldsAgree D fs vs ws covered)) ∧
      (∃ m b, (b = true ↔ FieldsAgree D fs vs ws covered) ∧
        feval G O P m env e = .Ok (.BoolV b)) := by
  intro e covered h
  unfold adtEqCollect at h
  cases hcc : evalCtorCond x y cx cx e with
  | some bc =>
    rw [hcc] at h
    cases bc
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      constructor
      · intro n v hev
        rw [evalCtorCond_eval hx hy e hcc n] at hev
        cases hev
        exact ⟨true, rfl, by simp [fieldsAgree_nil]⟩
      · exact ⟨0, true, by simp [fieldsAgree_nil], evalCtorCond_eval hx hy e hcc 0⟩
  | none =>
    rw [hcc] at h
    cases e with
    | IfExpr c t f =>
      dsimp only at h
      cases hcond : evalCtorCond x y cx cx c with
      | none => rw [hcond] at h; cases h
      | some bc =>
        rw [hcond] at h
        cases bc
        · obtain ⟨hP1, hP2⟩ := adtEqCollect_spec hO hS hP hxy hx hy hc hvs hws hCall f h
          constructor
          · intro n v hev
            rw [feval_ite_eq, feval_boolA_of_bool (evalCtorCond_eval hx hy c hcond n)] at hev
            exact hP1 n v hev
          · obtain ⟨m, b, hb, hfm⟩ := hP2
            exact ⟨m, b, hb, by
              rw [feval_ite_eq, feval_boolA_of_bool (evalCtorCond_eval hx hy c hcond m)]; exact hfm⟩
        · obtain ⟨hP1, hP2⟩ := adtEqCollect_spec hO hS hP hxy hx hy hc hvs hws hCall t h
          constructor
          · intro n v hev
            rw [feval_ite_eq, feval_boolA_of_bool (evalCtorCond_eval hx hy c hcond n)] at hev
            exact hP1 n v hev
          · obtain ⟨m, b, hb, htm⟩ := hP2
            exact ⟨m, b, hb, by
              rw [feval_ite_eq, feval_boolA_of_bool (evalCtorCond_eval hx hy c hcond m)]; exact htm⟩
    | Or es =>
      dsimp only at h
      simpa [fevalA] using adtEqCollectOr_spec hO hS hP hxy hx hy hc hvs hws hCall es h
    | And es =>
      dsimp only at h
      simpa [fevalA] using adtEqCollectAnd_spec hO hS hP hxy hx hy hc hvs hws hCall es h
    | Equals a1 b1 =>
      dsimp only at h
      cases hfp : fs.find? fun (p : Id × Ty) => selPairOk x y p.1 a1 b1 with
      | none => simp [hfp] at h
      | some p =>
        rw [hfp] at h
        rcases p with ⟨fname, fT⟩
        dsimp only at h
        cases heqT : eqTyCheck D fT with
        | false => simp [heqT] at h
        | true =>
          simp only [heqT, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hmem : (fname, fT) ∈ fs := List.mem_of_find?_eq_some hfp
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
          have hsOk : selPairOk x y fname a1 b1 = true := by
            simpa using List.find?_some hfp
          obtain ⟨_, hcases⟩ := selPairOk_cases hsOk
          obtain ⟨w1, hw1, hw1T, _, hfe1⟩ := sel_eval_getElem hS hP.data hx hc hvs hj
          obtain ⟨w2, hw2, hw2T, _, hfe2⟩ := sel_eval_getElem hS hP.data hy hc hws hj
          have hnd : (fs.map Prod.fst).Nodup :=
            (List.nodup_flatMap.mp (sels_nodup hS.data (findCtor_spec hc).1)).1 _
              (List.mem_of_getElem? (findCtor_spec hc).2)
          have hiff := fieldsAgree_singleton_iff (D := D) hnd hj hw1 hw2
          have hEq : EqTy D fT := eqTy_of_check hS.data heqT
          have hev_eq : ∀ n, feval G O P n env (.Equals a1 b1) =
              .Ok (.BoolV (decide (trV D w1 = trV D w2))) := by
            intro n
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [fevalA, hfe1 G n, hfe2 G n]
              dsimp only
              rw [value_eq_hasV hS.data hO P hP.data hEq hw1T hw2T]
            · rw [fevalA, hfe2 G n, hfe1 G n]
              dsimp only
              rw [value_eq_hasV hS.data hO P hP.data hEq hw2T hw1T]
              simp [eq_comm]
          constructor
          · intro n v hev
            rw [hev_eq n] at hev
            cases hev
            exact ⟨decide (trV D w1 = trV D w2), rfl, by simp [hiff]⟩
          · exact ⟨0, decide (trV D w1 = trV D w2), by simp [hiff], hev_eq 0⟩
    | FunctionInvocation g tps args =>
      cases tps with
      | cons _ _ => dsimp only at h; cases h
      | nil =>
        cases args with
        | nil => dsimp only at h; cases h
        | cons a1 rest1 =>
          cases rest1 with
          | nil => dsimp only at h; cases h
          | cons a2 rest2 =>
            cases rest2 with
            | cons _ _ => dsimp only at h; cases h
            | nil =>
              dsimp only at h
              cases hfp : fs.find? fun (p : Id × Ty) => selPairOk x y p.1 a1 a2 with
              | none => simp [hfp] at h
              | some p =>
                rw [hfp] at h
                rcases p with ⟨fname, fT⟩
                dsimp only at h
                by_cases hcond : (valid.contains g &&
                    match eqs.find? fun e' => (sigOf e').name == g with
                    | some e' => tysBeq ((sigOf e').params.map Prod.snd) [fT, fT]
                    | none => false) = true
                · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
                  obtain ⟨hgmem, hmt⟩ := hcond
                  have hmem : (fname, fT) ∈ fs := List.mem_of_find?_eq_some hfp
                  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
                  have hsOk : selPairOk x y fname a1 a2 = true := by
                    simpa using List.find?_some hfp
                  obtain ⟨_, hcases⟩ := selPairOk_cases hsOk
                  obtain ⟨w1, hw1, hw1T, hsz1, hfe1⟩ := sel_eval_getElem hS hP.data hx hc hvs hj
                  obtain ⟨w2, hw2, hw2T, hsz2, hfe2⟩ := sel_eval_getElem hS hP.data hy hc hws hj
                  have hnd : (fs.map Prod.fst).Nodup :=
                    (List.nodup_flatMap.mp (sels_nodup hS.data (findCtor_spec hc).1)).1 _
                      (List.mem_of_getElem? (findCtor_spec hc).2)
                  have hiff := fieldsAgree_singleton_iff (D := D) hnd hj hw1 hw2
                  have hfn : ∀ (k : Int) (u1 u2 : Value),
                      feval G O P k env a1 = .Ok u1 → feval G O P k env a2 = .Ok u2 →
                      feval G O P k env (.FunctionInvocation g [] [a1, a2]) =
                        fcall G O P k g [] (env_types env) [u1, u2] := by
                    intro k u1 u2 ha1 ha2
                    simp [fevalA, feval_listA, ha1, ha2]
                  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · obtain ⟨hC1, hC2⟩ := hCall g hgmem fT w1 w2 (by omega) hmt hw1T hw2T
                    constructor
                    · intro n v hev
                      rw [hfn n w1 w2 (hfe1 G n) (hfe2 G n)] at hev
                      have hv := hC1 n v hev
                      subst hv
                      exact ⟨decide (trV D w1 = trV D w2), rfl, by simp [hiff]⟩
                    · obtain ⟨m, hm⟩ := hC2
                      refine ⟨m, decide (trV D w1 = trV D w2), by simp [hiff], ?_⟩
                      rw [hfn m w1 w2 (hfe1 G m) (hfe2 G m)]
                      exact hm
                  · obtain ⟨hC1, hC2⟩ := hCall g hgmem fT w2 w1 (by omega) hmt hw2T hw1T
                    have hcm : decide (trV D w2 = trV D w1) = decide (trV D w1 = trV D w2) := by
                      simp [eq_comm]
                    constructor
                    · intro n v hev
                      rw [hfn n w2 w1 (hfe2 G n) (hfe1 G n)] at hev
                      have hv := hC1 n v hev
                      subst hv
                      rw [hcm]
                      exact ⟨decide (trV D w1 = trV D w2), rfl, by simp [hiff]⟩
                    · obtain ⟨m, hm⟩ := hC2
                      refine ⟨m, decide (trV D w1 = trV D w2), by simp [hiff], ?_⟩
                      rw [hfn m w2 w1 (hfe2 G m) (hfe1 G m), ← hcm]
                      exact hm
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
    | _ => dsimp only at h; cases h

private theorem adtEqCollectOr_spec {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} {valid : List Id} {x y cx : Id}
    {d : Data} {i : Nat} {fs : List (Id × Ty)} {vs ws : List Value} {env : Env}
    (hxy : x ≠ y)
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx [] vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cx [] ws))
    (hc : findCtor D cx = some (d, i, fs))
    (hvs : List.Forall₂ (HasV D) vs (fs.map Prod.snd))
    (hws : List.Forall₂ (HasV D) ws (fs.map Prod.snd))
    (hCall : ∀ g ∈ valid, ∀ fT w1 w2,
      sizeOf w1 + sizeOf w2 < sizeOf (Value.ADTV cx [] vs) + sizeOf (Value.ADTV cx [] ws) →
      (match eqs.find? fun e' => (sigOf e').name == g with
       | some e' => tysBeq ((sigOf e').params.map Prod.snd) [fT, fT]
       | none => false) = true →
      HasV D w1 fT → HasV D w2 fT →
      (∀ n v, fcall G O P n g [] (env_types env) [w1, w2] = .Ok v →
        v = .BoolV (decide (trV D w1 = trV D w2))) ∧
      (∃ m, fcall G O P m g [] (env_types env) [w1, w2] =
        .Ok (.BoolV (decide (trV D w1 = trV D w2))))) :
    ∀ (es : List Expr) {covered : List Id},
      adtEqCollectOr D eqs valid x y cx fs es = some covered →
      (∀ n v, feval_orA (asmC G O P) G O P n env es = .Ok v →
        ∃ b : Bool, v = .BoolV b ∧ (b = true ↔ FieldsAgree D fs vs ws covered)) ∧
      (∃ m b, (b = true ↔ FieldsAgree D fs vs ws covered) ∧
        feval_orA (asmC G O P) G O P m env es = .Ok (.BoolV b))
  | [], _, h => by simp [adtEqCollectOr] at h
  | e :: es, covered, h => by
    simp only [adtEqCollectOr] at h
    split at h
    · next hfalse =>
      obtain ⟨hP1, hP2⟩ := adtEqCollectOr_spec hO hS hP hxy hx hy hc hvs hws hCall es h
      constructor
      · intro n v hev
        rw [feval_orA, feval_boolA_of_bool (adtFalseCheck_eval hx hy e hfalse n)] at hev
        exact hP1 n v hev
      · obtain ⟨m, b, hb, hm⟩ := hP2
        exact ⟨m, b, hb, by
          rw [feval_orA, feval_boolA_of_bool (adtFalseCheck_eval hx hy e hfalse m)]; exact hm⟩
    · split at h
      · next hall =>
        obtain ⟨hP1, hP2⟩ := adtEqCollect_spec hO hS hP hxy hx hy hc hvs hws hCall e h
        constructor
        · intro n v hev
          rw [feval_orA] at hev
          cases hbe : feval_boolA (asmC G O P) G O P n env e with
          | Stuck => rw [hbe] at hev; cases hev
          | OutOfFuel => rw [hbe] at hev; cases hev
          | Ok b1 =>
            rw [hbe] at hev
            obtain ⟨b', hb', hiff⟩ := hP1 n (.BoolV b1) (feval_of_boolA hbe)
            have hb1 : b1 = b' := by cases hb'; rfl
            rw [← hb1] at hiff
            cases b1
            · simp only [Bool.false_eq_true, ↓reduceDIte] at hev
              rw [adtFalseAll_eval hx hy es hall n] at hev
              cases hev
              exact ⟨false, rfl, hiff⟩
            · simp only [↓reduceDIte] at hev
              cases hev
              exact ⟨true, rfl, hiff⟩
        · obtain ⟨m, b, hb, hm⟩ := hP2
          refine ⟨m, b, hb, ?_⟩
          rw [feval_orA, feval_boolA_of_bool hm]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceDIte]
            exact adtFalseAll_eval hx hy es hall m
          · rfl
      · cases h

private theorem adtEqCollectAnd_spec {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} {valid : List Id} {x y cx : Id}
    {d : Data} {i : Nat} {fs : List (Id × Ty)} {vs ws : List Value} {env : Env}
    (hxy : x ≠ y)
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV cx [] vs))
    (hy : lookup_var (env_vars env) y = .Ok (.ADTV cx [] ws))
    (hc : findCtor D cx = some (d, i, fs))
    (hvs : List.Forall₂ (HasV D) vs (fs.map Prod.snd))
    (hws : List.Forall₂ (HasV D) ws (fs.map Prod.snd))
    (hCall : ∀ g ∈ valid, ∀ fT w1 w2,
      sizeOf w1 + sizeOf w2 < sizeOf (Value.ADTV cx [] vs) + sizeOf (Value.ADTV cx [] ws) →
      (match eqs.find? fun e' => (sigOf e').name == g with
       | some e' => tysBeq ((sigOf e').params.map Prod.snd) [fT, fT]
       | none => false) = true →
      HasV D w1 fT → HasV D w2 fT →
      (∀ n v, fcall G O P n g [] (env_types env) [w1, w2] = .Ok v →
        v = .BoolV (decide (trV D w1 = trV D w2))) ∧
      (∃ m, fcall G O P m g [] (env_types env) [w1, w2] =
        .Ok (.BoolV (decide (trV D w1 = trV D w2))))) :
    ∀ (es : List Expr) {covered : List Id},
      adtEqCollectAnd D eqs valid x y cx fs es = some covered →
      (∀ n v, feval_andA (asmC G O P) G O P n env es = .Ok v →
        ∃ b : Bool, v = .BoolV b ∧ (b = true ↔ FieldsAgree D fs vs ws covered)) ∧
      (∃ m b, (b = true ↔ FieldsAgree D fs vs ws covered) ∧
        feval_andA (asmC G O P) G O P m env es = .Ok (.BoolV b))
  | [], covered, h => by
    simp only [adtEqCollectAnd, Option.some.injEq] at h
    subst h
    constructor
    · intro n v hev
      simp only [feval_andA] at hev
      cases hev
      exact ⟨true, rfl, by simp [fieldsAgree_nil]⟩
    · exact ⟨0, true, by simp [fieldsAgree_nil], by simp [feval_andA]⟩
  | e :: es, covered, h => by
    simp only [adtEqCollectAnd] at h
    cases h1 : adtEqCollect D eqs valid x y cx fs e with
    | none => rw [h1] at h; cases h
    | some c1 =>
      rw [h1] at h
      cases h2 : adtEqCollectAnd D eqs valid x y cx fs es with
      | none => rw [h2] at h; cases h
      | some c2 =>
        rw [h2] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hP1e, hP2e⟩ := adtEqCollect_spec hO hS hP hxy hx hy hc hvs hws hCall e h1
        obtain ⟨hP1es, hP2es⟩ :=
          adtEqCollectAnd_spec hO hS hP hxy hx hy hc hvs hws hCall es h2
        have hfa := fieldsAgree_append D fs vs ws c1 c2
        constructor
        · intro n v hev
          rw [feval_andA] at hev
          cases hbe : feval_boolA (asmC G O P) G O P n env e with
          | Stuck => rw [hbe] at hev; cases hev
          | OutOfFuel => rw [hbe] at hev; cases hev
          | Ok b1 =>
            rw [hbe] at hev
            obtain ⟨b', hb', hiff1⟩ := hP1e n (.BoolV b1) (feval_of_boolA hbe)
            have hb1 : b1 = b' := by cases hb'; rfl
            rw [← hb1] at hiff1
            cases b1
            · simp only [Bool.false_eq_true, ↓reduceDIte] at hev
              cases hev
              refine ⟨false, rfl, ?_⟩
              simp only [Bool.false_eq_true, false_iff, hfa, not_and]
              intro hc1; exact absurd (hiff1.mpr hc1) (by decide)
            · simp only [↓reduceDIte] at hev
              obtain ⟨b2, rfl, hiff2⟩ := hP1es n v hev
              refine ⟨b2, rfl, ?_⟩
              rw [hfa]
              exact ⟨fun hb => ⟨hiff1.mp rfl, hiff2.mp hb⟩, fun ⟨_, hc2⟩ => hiff2.mpr hc2⟩
        · obtain ⟨m1, b1, hb1, hm1⟩ := hP2e
          obtain ⟨m2, b2, hb2, hm2⟩ := hP2es
          let m := max m1 m2
          have hm1' : feval G O P m env e = .Ok (.BoolV b1) := ev_mono hO (le_max_left _ _) hm1
          have hm2' : feval G O P m env (.And es) = .Ok (.BoolV b2) :=
            ev_mono hO (le_max_right _ _) (by simpa [fevalA] using hm2)
          simp only [fevalA] at hm2'
          refine ⟨m, b1 && b2, ?_, ?_⟩
          · rw [Bool.and_eq_true, hb1, hb2, hfa]
          · rw [feval_andA, feval_boolA_of_bool hm1']
            cases b1 <;> simp [hm2']
end

private theorem checkEqOne_sound_core {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation}
    (hEB : ∀ e ∈ eqs, sigOf e ∈ S ∧ HasBody G P (sigOf e) (bodyOf e) ∧ (sigOf e).prop = false)
    {eqIds : List Id} (hAll : eqLawsCheck D S eqs eqIds = true) :
    ∀ (N : Nat) (fuel : Nat) (id : Id),
      checkEqOne D S eqs eqIds fuel id = true →
      ∀ {s : Sig}, s ∈ S → s.name = id →
        ∃ T, s.params.map Prod.snd = [T, T] ∧
          ∀ a b, sizeOf a + sizeOf b ≤ N → HasV D a T → HasV D b T →
            (∀ n v, SRes G O P n s [a, b] v → v = .BoolV (decide (trV D a = trV D b))) ∧
            (∃ m, SRes G O P m s [a, b] (.BoolV (decide (trV D a = trV D b)))) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | ind fuel ihF =>
      intro id hc s hs hsn
      cases fuel with
      | zero => simp [checkEqOne] at hc
      | succ fuel =>
        unfold checkEqOne at hc
        cases he : eqs.find? (fun e => (sigOf e).name == id) with
        | none => simp [he] at hc
        | some e =>
          rw [he] at hc
          dsimp only at hc
          have he_mem : e ∈ eqs := List.mem_of_find?_eq_some he
          have he_name : (sigOf e).name = id := by simpa using List.find?_some he
          obtain ⟨hseS, hbody, hsprop⟩ := hEB e he_mem
          have hs_eq : s = sigOf e :=
            sig_eq_of_name hS.nodup hs hseS (hsn.trans he_name.symm)
          subst hs_eq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨_, hc2⟩ := hc
          cases hps : (sigOf e).params with
          | nil => simp [hps] at hc2
          | cons p1 rest =>
            cases rest with
            | nil => simp [hps] at hc2
            | cons p2 rest2 =>
              cases rest2 with
              | cons _ _ => simp [hps] at hc2
              | nil =>
                rcases p1 with ⟨x, T⟩
                rcases p2 with ⟨y, U⟩
                simp only [hps, Bool.and_eq_true, bne_iff_ne] at hc2
                obtain ⟨⟨hxy, hTU⟩, hbodyCheck⟩ := hc2
                have hTU' : T = U := tyBeq_eq T U hTU
                subst hTU'
                refine ⟨T, by simp, fun a b hsz ha hb => ?_⟩
                have evalBody_call :
                    ∀ {n : Int} {v : Value}, SRes G O P n (sigOf e) [a, b] v →
                      feval G O P (n - 1) (.Env [] [.Binding x a, .Binding y b])
                        (bodyOf e) = .Ok v := by
                  intro n v hsres
                  have hfc := sres_fcall hP hs hbody hsres
                  by_cases hn : n ≤ 0
                  · rw [fcall_zero hn] at hfc; cases hfc
                  · rw [fcall_body hbody hn [] [] [a, b]] at hfc
                    simp only [hps, List.map_cons, List.map_nil, bind_all, bind_types] at hfc
                    exact hfc
                have bodyCall_sres :
                    ∀ {m : Int} {v : Value},
                      feval G O P m (.Env [] [.Binding x a, .Binding y b])
                        (bodyOf e) = .Ok v →
                      ∃ n, SRes G O P n (sigOf e) [a, b] v := by
                  intro m v hfev
                  let n : Int := max 1 (m + 1)
                  refine ⟨n, .inl ⟨hsprop, ?_⟩⟩
                  rw [fcall_body hbody (by omega) [] [] [a, b]]
                  simp only [hps, List.map_cons, List.map_nil, bind_all, bind_types]
                  exact ev_mono hO (by omega) hfev
                let env : Env := .Env [] [.Binding x a, .Binding y b]
                have hlx : lookup_var (env_vars env) x = .Ok a := by
                  simp [env, env_vars, lookup_var]
                have hly : lookup_var (env_vars env) y = .Ok b := by
                  simp [env, env_vars, lookup_var]
                  intro heq
                  exact absurd heq.symm hxy
                unfold checkEqBody at hbodyCheck
                split at hbodyCheck
                · next lhs rhs hbodyEq =>
                  simp only [Bool.and_eq_true] at hbodyCheck
                  obtain ⟨hpair, hEqT⟩ := hbodyCheck
                  obtain ⟨_, hcases⟩ := varPairOk_cases hpair
                  have hEq : EqTy D T := eqTy_of_check hS.data hEqT
                  have hev : ∀ m, feval G O P m env (bodyOf e) =
                      .Ok (.BoolV (decide (trV D a = trV D b))) := by
                    intro m
                    rw [hbodyEq]
                    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · simp only [fevalA, hlx, hly]
                      rw [value_eq_hasV hS.data hO P hP.data hEq ha hb]
                    · simp only [fevalA, hlx, hly]
                      rw [value_eq_hasV hS.data hO P hP.data hEq hb ha]
                      simp [eq_comm]
                  exact ⟨fun n v hsres => by
                    have hfe := evalBody_call hsres
                    rw [hev (n - 1)] at hfe
                    cases hfe; rfl,
                    bodyCall_sres (hev 0)⟩
                · next g arg1 arg2 hbodyCall =>
                  simp only [Bool.and_eq_true, List.contains_iff_mem] at hbodyCheck
                  obtain ⟨⟨hpair, _⟩, hge⟩ := hbodyCheck
                  cases he' : eqs.find? fun e' => (sigOf e').name == g with
                  | none => simp [he'] at hge
                  | some eg =>
                    rw [he'] at hge
                    simp only [Bool.and_eq_true] at hge
                    have heg_mem : eg ∈ eqs := List.mem_of_find?_eq_some he'
                    have heg_name : (sigOf eg).name = g := by simpa using List.find?_some he'
                    obtain ⟨hsgS, hbodyg, hpropg⟩ := hEB eg heg_mem
                    have hpar_eq : (sigOf eg).params.map Prod.snd = [T, T] :=
                      tysBeq_eq _ _ hge.1
                    obtain ⟨T', hpar', ihCall⟩ := ihF fuel (Nat.lt_succ_self _) g
                      hge.2 hsgS heg_name
                    rw [hpar_eq] at hpar'
                    cases hpar'
                    obtain ⟨_, hcases⟩ := varPairOk_cases hpair
                    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · obtain ⟨hC1, hC2⟩ := ihCall a b hsz ha hb
                      constructor
                      · intro n v hsres
                        have hfe := evalBody_call hsres
                        rw [hbodyCall] at hfe
                        simp only [fevalA, feval_listA, hlx, hly, env, env_types] at hfe
                        exact hC1 (n - 1) v (.inl ⟨hpropg, heg_name ▸ hfe⟩)
                      · obtain ⟨m, hm⟩ := hC2
                        have hfc := sres_fcall hP hsgS hbodyg hm
                        refine bodyCall_sres (m := m) ?_
                        rw [hbodyCall]
                        simp only [fevalA, feval_listA, hlx, hly, env, env_types]
                        exact heg_name ▸ hfc
                    · obtain ⟨hC1, hC2⟩ := ihCall b a (by omega) hb ha
                      have hcomm : decide (trV D b = trV D a) = decide (trV D a = trV D b) := by
                        simp [eq_comm]
                      constructor
                      · intro n v hsres
                        have hfe := evalBody_call hsres
                        rw [hbodyCall] at hfe
                        simp only [fevalA, feval_listA, hlx, hly, env, env_types] at hfe
                        have hv := hC1 (n - 1) v (.inl ⟨hpropg, heg_name ▸ hfe⟩)
                        rw [hcomm] at hv
                        exact hv
                      · obtain ⟨m, hm⟩ := hC2
                        have hfc := sres_fcall hP hsgS hbodyg hm
                        rw [hcomm] at hfc
                        refine bodyCall_sres (m := m) ?_
                        rw [hbodyCall]
                        simp only [fevalA, feval_listA, hlx, hly, env, env_types]
                        exact heg_name ▸ hfc
                · cases T with
                  | ADTType dName args =>
                    cases args with
                    | cons _ _ => simp at hbodyCheck
                    | nil =>
                      simp only [checkAdtEqBody] at hbodyCheck
                      cases hd0 : findData D dName with
                      | none => simp [hd0] at hbodyCheck
                      | some d0 =>
                        rw [hd0] at hbodyCheck
                        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
                        obtain ⟨cx, vs, dx, ix, fsx, rfl, hcx, hdnx, hvs⟩ := hasV_data ha
                        obtain ⟨cy, ws, dy, iy, fsy, rfl, hcy, hdny, hws⟩ := hasV_data hb
                        have hdx_eq : dx = d0 :=
                          data_eq_of_name hS.data.nodup (findCtor_spec hcx).1 hd0m
                            (hdnx.trans hd0n.symm)
                        have hdy_eq : dy = d0 :=
                          data_eq_of_name hS.data.nodup (findCtor_spec hcy).1 hd0m
                            (hdny.trans hd0n.symm)
                        have hcxm : (cx, fsx) ∈ d0.ctors :=
                          hdx_eq ▸ List.mem_of_getElem? (findCtor_spec hcx).2
                        have hcym : (cy, fsy) ∈ d0.ctors :=
                          hdy_eq ▸ List.mem_of_getElem? (findCtor_spec hcy).2
                        have hpairCheck := List.all_eq_true.mp
                          (List.all_eq_true.mp hbodyCheck (cx, fsx) hcxm) (cy, fsy) hcym
                        dsimp only at hpairCheck
                        by_cases hcxy : cx = cy
                        · subst hcxy
                          simp only [beq_self_eq_true, ↓reduceIte] at hpairCheck
                          rw [hcx] at hcy
                          cases hcy
                          cases hcol : adtEqCollect D eqs eqIds x y cx fsx (bodyOf e) with
                          | none => simp [hcol] at hpairCheck
                          | some covered =>
                            rw [hcol] at hpairCheck
                            dsimp only at hpairCheck
                            have hcov : ∀ f ∈ fsx, f.1 ∈ covered := by
                              intro f hf
                              exact List.contains_iff_mem.mp (List.all_eq_true.mp hpairCheck f hf)
                            have hCall : ∀ g ∈ eqIds, ∀ fT w1 w2,
                                sizeOf w1 + sizeOf w2 <
                                  sizeOf (Value.ADTV cx [] vs) + sizeOf (Value.ADTV cx [] ws) →
                                (match eqs.find? fun e' => (sigOf e').name == g with
                                 | some e' => tysBeq ((sigOf e').params.map Prod.snd) [fT, fT]
                                 | none => false) = true →
                                HasV D w1 fT → HasV D w2 fT →
                                (∀ n v, fcall G O P n g [] (env_types env) [w1, w2] = .Ok v →
                                  v = .BoolV (decide (trV D w1 = trV D w2))) ∧
                                (∃ m, fcall G O P m g [] (env_types env) [w1, w2] =
                                  .Ok (.BoolV (decide (trV D w1 = trV D w2)))) := by
                              intro g hgmem fT w1 w2 hwsz hfg hw1T hw2T
                              have hcg : checkEqOne D S eqs eqIds eqIds.length g = true :=
                                List.all_eq_true.mp hAll g hgmem
                              cases heg : eqs.find? fun e' => (sigOf e').name == g with
                              | none => simp [heg] at hfg
                              | some eg =>
                                rw [heg] at hfg
                                have heg_mem : eg ∈ eqs := List.mem_of_find?_eq_some heg
                                have heg_name : (sigOf eg).name = g := by
                                  simpa using List.find?_some heg
                                obtain ⟨hsgS, hbodyg, hpropg⟩ := hEB eg heg_mem
                                obtain ⟨T', hpar', ihSub⟩ :=
                                  ihN (sizeOf w1 + sizeOf w2) (by omega) eqIds.length g
                                    hcg hsgS heg_name
                                rw [tysBeq_eq _ _ hfg] at hpar'
                                cases hpar'
                                obtain ⟨hS1, hS2⟩ := ihSub w1 w2 (Nat.le_refl _) hw1T hw2T
                                exact ⟨fun n v hfc => hS1 n v (.inl ⟨hpropg, heg_name ▸ hfc⟩),
                                  let ⟨m, hm⟩ := hS2; ⟨m, heg_name ▸ sres_fcall hP hsgS hbodyg hm⟩⟩
                            obtain ⟨hC1, hC2⟩ := adtEqCollect_spec hO hS hP hxy hlx hly
                              hcx hvs hws hCall (bodyOf e) hcol
                            have htr := fieldsAgree_trV_iff hS.data hcx hvs hws hcov
                            constructor
                            · intro n v hsres
                              have hfe := evalBody_call hsres
                              obtain ⟨b', rfl, hiff⟩ := hC1 (n - 1) v hfe
                              rw [htr] at hiff
                              congr 1
                              exact Bool.eq_iff_iff.mpr (hiff.trans decide_eq_true_iff.symm)
                            · obtain ⟨m, b', hb', hm⟩ := hC2
                              rw [htr] at hb'
                              have hbe : b' = decide (trV D (.ADTV cx [] vs) = trV D (.ADTV cx [] ws)) :=
                                Bool.eq_iff_iff.mpr (hb'.trans decide_eq_true_iff.symm)
                              subst hbe
                              exact bodyCall_sres hm
                        · simp only [beq_iff_eq, hcxy, ↓reduceIte] at hpairCheck
                          have hne : trV D (.ADTV cx [] vs) ≠ trV D (.ADTV cy [] ws) := by
                            intro htr
                            have hl1 : vs.length = fsx.length := by simpa using hvs.length_eq
                            have hl2 : ws.length = fsy.length := by simpa using hws.length_eq
                            exact hcxy ((trV_adt_eq hS.data hcx hcy hl1 hl2).mp htr).1
                          have hdec : decide (trV D (.ADTV cx [] vs) = trV D (.ADTV cy [] ws)) =
                              false :=
                            decide_eq_false hne
                          rw [hdec]
                          constructor
                          · intro n v hsres
                            have hfe := evalBody_call hsres
                            rw [adtFalseCheck_eval hlx hly (bodyOf e) hpairCheck (n - 1)] at hfe
                            cases hfe; rfl
                          · exact bodyCall_sres (adtFalseCheck_eval hlx hly (bodyOf e) hpairCheck 0)
                  | _ => simp at hbodyCheck

/-- Core soundness theorem for `eqLawsCheck` needing only `sigOf e ∈ S`, `HasBody`, and
`(sigOf e).prop = false` for each equation in `eqs`. -/
theorem eqLaws_of_check_body (hO : O.Sound) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation}
    (hEB : ∀ e ∈ eqs, sigOf e ∈ S ∧ HasBody G P (sigOf e) (bodyOf e) ∧ (sigOf e).prop = false)
    {eqIds : List Id} (hc : eqLawsCheck D S eqs eqIds = true) :
    EqLaws G O P D S eqIds := by
  have hspec : ∀ s ∈ S, s.name ∈ eqIds →
      ∃ T, s.params.map Prod.snd = [T, T] ∧
        ∀ a b, HasV D a T → HasV D b T →
          (∀ n v, SRes G O P n s [a, b] v → v = .BoolV (decide (trV D a = trV D b))) ∧
          (∃ m, SRes G O P m s [a, b] (.BoolV (decide (trV D a = trV D b)))) := by
    intro s hs hmem
    have h1 := List.all_eq_true.mp hc s.name hmem
    obtain ⟨T, hT, _⟩ := checkEqOne_sound_core hO hS hP hEB hc 0 eqIds.length s.name h1 hs rfl
    refine ⟨T, hT, fun a b ha hb => ?_⟩
    obtain ⟨T', hT', hfg'⟩ := checkEqOne_sound_core hO hS hP hEB hc (sizeOf a + sizeOf b)
      eqIds.length s.name h1 hs rfl
    rw [hT] at hT'
    cases hT'
    exact hfg' a b (Nat.le_refl _) ha hb
  refine
    { params := fun s hs hm => let ⟨T, hT, _⟩ := hspec s hs hm; ⟨T, hT⟩
      refl := fun s hs hm T a b hT ha hb hab => by
        obtain ⟨T', hT', hfg⟩ := hspec s hs hm
        rw [hT] at hT'; cases hT'
        obtain ⟨_, m, hm'⟩ := hfg a b ha hb
        exact ⟨m, .BoolV (decide (trV D a = trV D b)), hm', by simp [hab, trV]⟩
      symm := fun s hs hm T n a b v hT ha hb hsres => by
        obtain ⟨T', hT', hfg⟩ := hspec s hs hm
        rw [hT] at hT'; cases hT'
        have hv : v = .BoolV (decide (trV D a = trV D b)) := (hfg a b ha hb).1 n v hsres
        obtain ⟨m, hm'⟩ := (hfg b a hb ha).2
        subst hv
        rw [show decide (trV D a = trV D b) = decide (trV D b = trV D a) by simp [eq_comm]]
        exact ⟨m, hm'⟩
      trans := fun s hs hm T a b b' c hT ha hb hb' hc' hbb' hab hbc => by
        obtain ⟨T', hT', hfg⟩ := hspec s hs hm
        rw [hT] at hT'; cases hT'
        obtain ⟨n1, v1, hr1, htr1⟩ := hab
        obtain ⟨n2, v2, hr2, htr2⟩ := hbc
        have hv1 := (hfg a b ha hb).1 n1 v1 hr1
        have hv2 := (hfg b' c hb' hc').1 n2 v2 hr2
        subst hv1; subst hv2
        simp only [trV, SmtValue.Boolean.injEq, decide_eq_true_eq] at htr1 htr2
        have hac : trV D a = trV D c := htr1.trans (hbb'.trans htr2)
        obtain ⟨m, hm'⟩ := (hfg a c ha hc').2
        exact ⟨m, .BoolV (decide (trV D a = trV D c)), hm', by simp [hac, trV]⟩ }

/-- Soundness theorem for `eqLawsCheck` from `EqBody` on every equation in `eqs`. -/
theorem eqLaws_of_check (hO : O.Sound) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hEB : ∀ e ∈ eqs, EqBody G P D S e)
    {eqIds : List Id} (hc : eqLawsCheck D S eqs eqIds = true) :
    EqLaws G O P D S eqIds :=
  eqLaws_of_check_body hO hS hP (fun e he =>
    let ⟨hs, hb, _, _, _, hp⟩ := hEB e he; ⟨hs, hb, hp⟩) hc

end Soundness

section RulesComposition

variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- Intended-model soundness with base rules and checked equality laws `eqIds`: composes
`eqLaws_of_check` directly with `no_agreeing_model_of_rulesEq`. -/
theorem no_agreeing_model_of_rulesEqChecked
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {eqIds : List Id} (heqCheck : eqLawsCheck D S (funEqs r) eqIds = true)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredIEq r eqIds)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesEq sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr
    hSr hbase hE hEB halls hcx hΓr hWv hpw hqs (eqLaws_of_check hO hS hP hEB heqCheck) hfacts

end RulesComposition

end Inox.Rules
