/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PathTy
public import Inox.Joined.Applications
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
# The unfolded typings that the query assumes

The solver assumes the typing of the variables of the input. That of a set is unfolded: a set is empty,
or has an element and a rest, which the query names by variables of its own, and whose typings it
assumes in turn. The typings of other types are calls of functions that nothing defines
(typing symbols).

`dropTypings` removes these assumptions from a constraint of the query, and `dropTypings_sound` says that
the constraint holds where it does without them, given values of the variables of the elements and of the
rests that are ones of the sets (`SetParts`). `setParts_exist` gives such values, from those of the
other variables of the query (`setPartsOk`), so that a model of the query without the unfolded typings
is one of the query. None of this depends on what the values of the variables come from.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-! ## Sets of values that are compared by keys -/

section
variable {O : Oracle} {P : Program} {m : Int} {β : Type} {κ : Value → β} {L : Value → Prop}

/-- The values of `L` have no function values, and the semantics compares them by their keys `κ`. -/
structure KeyEq (O : Oracle) (P : Program) (m : Int) (κ : Value → β) (L : Value → Prop) : Prop where
  noFn : ∀ a, L a → contains_function a = false
  eq : ∀ a b, L a → L b → ∃ c, O.value_eq P m a b = .Ok c ∧ (c = true ↔ κ a = κ b)

theorem KeyEq.contains (hO : O.Sound) (hK : KeyEq O P m κ L) {v : Value} (hv : L v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, L x) →
      ∃ c, O.set_contains P m xs v = .Ok c ∧ (c = true ↔ κ v ∈ xs.map κ)
  | [], _ => ⟨false, by rw [hO.set_contains], by simp⟩
  | x :: xs, h => by
    obtain ⟨c, hc, hk⟩ := hK.eq x v (h x (.head _)) hv
    rw [hO.set_contains]
    simp only [hc]
    cases c with
    | true => exact ⟨true, by simp, by simp [hk.mp rfl]⟩
    | false =>
      obtain ⟨c', hc', hk'⟩ := KeyEq.contains hO hK hv fun y hy => h y (.tail _ hy)
      have : κ v ≠ κ x := fun e => by simpa using hk.mpr e.symm
      exact ⟨c', by simpa using hc', by simp [hk', this]⟩

theorem KeyEq.insert (hO : O.Sound) (hK : KeyEq O P m κ L) {v : Value} (hv : L v) {xs : List Value}
    (h : ∀ x ∈ xs, L x) : ∃ ys, set_insert O P m xs v = .Ok ys ∧ (∀ y ∈ ys, L y) ∧
      ∀ k, k ∈ ys.map κ ↔ k = κ v ∨ k ∈ xs.map κ := by
  obtain ⟨c, hc, hk⟩ := KeyEq.contains hO hK hv h
  unfold set_insert
  simp only [hK.noFn v hv, Inox.without_functions_eq fun x hx => hK.noFn x (h x hx), hc,
    Bool.false_eq_true, dite_false]
  cases c with
  | true =>
    refine ⟨xs, by simp, h, fun k => ⟨.inr, ?_⟩⟩
    rintro (rfl | h)
    · exact hk.mp rfl
    · exact h
  | false =>
    refine ⟨v :: xs, by simp, fun y hy => ?_, fun k => by simp⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact h y hy

theorem KeyEq.insertAll (hO : O.Sound) (hK : KeyEq O P m κ L) :
    ∀ {vs xs : List Value}, (∀ x ∈ vs, L x) → (∀ x ∈ xs, L x) →
      ∃ ys, set_insert_all O P m xs vs = .Ok ys ∧ (∀ y ∈ ys, L y) ∧
        ∀ k, k ∈ ys.map κ ↔ k ∈ vs.map κ ∨ k ∈ xs.map κ
  | [], xs, _, h => ⟨xs, by rw [set_insert_all], h, by simp⟩
  | v :: vs, xs, hv, h => by
    obtain ⟨ys, h1, h2, h3⟩ := KeyEq.insert hO hK (hv v (.head _)) h
    obtain ⟨zs, g1, g2, g3⟩ := KeyEq.insertAll hO hK (fun x hx => hv x (.tail _ hx)) h2
    refine ⟨zs, by rw [set_insert_all, h1]; exact g1, g2, fun k => ?_⟩
    rw [g3, h3, List.map_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩

theorem KeyEq.subset (hO : O.Sound) (hK : KeyEq O P m κ L) {ys : List Value} (hy : ∀ y ∈ ys, L y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, L x) →
      ∃ c, O.subset P m xs ys = .Ok c ∧ (c = true ↔ ∀ k ∈ xs.map κ, k ∈ ys.map κ)
  | [], _ => ⟨true, by rw [hO.subset], by simp⟩
  | x :: xs, h => by
    obtain ⟨c, hc, hk⟩ := KeyEq.contains hO hK (h x (.head _)) hy
    rw [hO.subset]
    simp only [hc]
    cases c with
    | false => exact ⟨false, by simp, iff_of_false (by simp) fun h =>
      absurd (hk.mpr (h _ (.head _))) (by simp)⟩
    | true =>
      obtain ⟨c', hc', hk'⟩ := KeyEq.subset hO hK hy fun y hy => h y (.tail _ hy)
      refine ⟨c', by simpa using hc', ?_⟩
      rw [hk', List.map_cons, List.forall_mem_cons]
      exact ⟨fun h => ⟨hk.mp rfl, h⟩, And.right⟩

/-- Sets are equal where they have the same keys. -/
theorem KeyEq.set (hO : O.Sound) (hK : KeyEq O P m κ L) {A B : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, L x) (hy : ∀ y ∈ ys, L y) : ∃ c, O.value_eq P m (.SetV A xs) (.SetV B ys) = .Ok c ∧
      (c = true ↔ ∀ k, k ∈ xs.map κ ↔ k ∈ ys.map κ) := by
  obtain ⟨c, hc, hk⟩ := KeyEq.subset hO hK hy hx
  obtain ⟨c', hc', hk'⟩ := KeyEq.subset hO hK hx hy
  rw [hO.value_eq]
  simp only [hc, hc']
  cases c with
  | false =>
    exact ⟨false, by simp, iff_of_false (by simp) fun h => by simpa using hk.mpr fun k => (h k).mp⟩
  | true =>
    refine ⟨c', by simp, hk'.trans ⟨fun h k => ⟨hk.mp rfl k, h k⟩, fun h k => (h k).mpr⟩⟩

/-- **The unfolded typing of a set** `q` holds where the set is empty, or where its element `e` and its rest
`rest` are the first of its elements and the set of the others and what `b` states of these holds. -/
theorem setUnfold_eval {A : Asm} {G : Graph} (hO : O.Sound) (hK : KeyEq O P m κ L) {bs : List Binding}
    {q : Expr} {e rest : Id} {B0 B1 : Ty} {b : Expr} {B : Ty} {xs : List Value}
    (hq : fevalA A G O P m (.Env [] bs) q = .Ok (.SetV B xs)) (hL : ∀ x ∈ xs, L x)
    (hne : xs ≠ [] → ∃ x xs' B', xs = x :: xs' ∧ lookup_var bs e = .Ok x ∧
      lookup_var bs rest = .Ok (.SetV B' xs') ∧ fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals q (.FiniteSet [] B0))
      (.BooleanLiteral true) (.Assume (.Equals q
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true := by
  have hV : ∀ y, fevalA A G O P m (.Env [] bs) (.Variable y) = lookup_var bs y := fun y => by
    rw [fevalA]; rfl
  have hF : ∀ B, fevalA A G O P m (.Env [] bs) (.FiniteSet [] B) = .Ok (.SetV (O.resolve [] B) []) :=
    fun B => by rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hEq : ∀ l r a c, fevalA A G O P m (.Env [] bs) l = .Ok a →
      fevalA A G O P m (.Env [] bs) r = .Ok c →
      fevalA A G O P m (.Env [] bs) (.Equals l r) = (match O.value_eq P m a c with
        | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    intro l r a c hl hr
    rw [fevalA, hl, hr]
    rfl
  have hc0 := hEq _ _ _ _ hq (hF B0)
  obtain ⟨c, hc, hk⟩ := hK.set hO (A := B) (B := O.resolve [] B0) hL (ys := []) (by simp)
  rw [hc] at hc0
  cases xs with
  | nil =>
    obtain rfl : c = true := hk.mpr (by simp)
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  | cons x0 xs0 =>
    obtain ⟨x, xs, B', he0, he, hr, hb⟩ := hne (by simp)
    obtain ⟨rfl, rfl⟩ := List.cons.inj he0
    have hcf : c = false := Bool.eq_false_iff.mpr fun h => by
      have := (hk.mp h (κ x0)).mp (.head _)
      cases this
    subst hcf
    obtain ⟨ks, h1, h2, h3⟩ := hK.insert hO (hL x0 (.head _)) (xs := []) (by simp)
    obtain ⟨ks2, g1, g2, g3⟩ := hK.insertAll hO (fun y hy => hL y (.tail _ hy)) h2
    have hadd : feval_setA A G O P m (.Env [] bs) (.SetAdd (.FiniteSet [] B1) (.Variable e)) =
        .Ok (.SetV (O.resolve [] B1) ks) := by
      rw [feval_setA, fevalA, feval_setA, hF, hV, he]
      dsimp only [set_elems]
      rw [h1]
      rfl
    have hun : fevalA A G O P m (.Env [] bs)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest)) =
        .Ok (.SetV (O.resolve [] B1) ks2) := by
      rw [fevalA, hadd, feval_setA, hV, hr]
      dsimp only [set_elems]
      rw [g1]
      rfl
    have hc1 := hEq _ _ _ _ hq hun
    obtain ⟨c', hc', hk'⟩ := hK.set hO (A := B) (B := O.resolve [] B1) hL g2
    obtain rfl : c' = true := hk'.mpr fun k => by
      rw [g3, h3]
      simp only [List.map_cons, List.mem_cons, List.map_nil, List.not_mem_nil, or_false]
      exact or_comm
    rw [hc'] at hc1
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, feval_boolA, hc1]
    simp [hb]

end

/-! ## The assumptions of typings -/

/-- The unfolded typings of sets in `e`: the expression of each set, with the variables of its element and
of its rest. -/
def unfoldedSets : Nat → Expr → List (Expr × Id × Id)
  | 0, _ => []
  | n + 1, e => match e with
    | .IfExpr (.Equals q (.FiniteSet [] _)) (.BooleanLiteral true)
        (.Assume (.Equals _ (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e)) (.Variable rest))) b) =>
      (q, e, rest) :: unfoldedSets n b
    | .IfExpr _ b c => unfoldedSets n b ++ unfoldedSets n c
    | .Assume a b => unfoldedSets n a ++ unfoldedSets n b
    | .And es => es.flatMap (unfoldedSets n)
    | _ => []

/-- `t` is a part of a set that `ts` has. -/
def hasPart (ts : List (Expr × Id × Id)) (t : Expr × Id × Id) : Bool :=
  ts.any fun t' => Inox.Lowered.exprEq 0 t'.1 t.1 && t'.2 == t.2

/-- The parts of the unfolded typings of the sets of the query: the expression of each set, with the
variables of its element and of its rest. -/
def setPartsOf (qs : List Expr) : List (Expr × Id × Id) :=
  ((qs.flatMap (unfoldedSets 100)).foldl (fun ts t => if hasPart ts t then ts else t :: ts) []).reverse

/-- The value `w`, of the type `U`, is the value `v` of the type `T`, or a field of it or a component of a
tuple in it, at any depth. -/
inductive PartOf (D : List Data) (v : Value) (T : Ty) : Value → Ty → Prop
  | self : PartOf D v T v T
  | field {c : Id} {us : List Value} {d : Data} {i j : Nat} {fs : List (Id × Ty)} {w : Value} {f : Id × Ty}
      (h : PartOf D v T (.ADTV c [] us) (.ADTType d.name [])) (hc : findCtor D c = some (d, i, fs))
      (hw : us[j]? = some w) (hf : fs[j]? = some f) : PartOf D v T w f.2
  | comp {us : List Value} {Ts : List Ty} {j : Nat} {w : Value} {U : Ty}
      (h : PartOf D v T (.TupleV us) (.TupleType Ts)) (hw : us[j]? = some w) (hU : Ts[j]? = some U) :
      PartOf D v T w U

/-- The variable that `e` is, or that it selects a part of. -/
def partRoot : Expr → Option Id
  | .Variable y => some y
  | .ADTSelector a _ => partRoot a
  | .TupleSelect a _ => partRoot a
  | _ => none

/-- The value of `e`, a part of a variable, where the variables have the values `lk`. -/
def partV (D : List Data) (lk : Id → Result Value) : Expr → Result Value
  | .Variable y => lk y
  | .ADTSelector a x => match partV D lk a, findSel D x with
    | .Ok (.ADTV _ _ vs), some (_, _, j, _) => (vs[j]?).elim .Stuck .Ok
    | _, _ => .Stuck
  | .TupleSelect a i => match partV D lk a with
    | .Ok (.TupleV vs) => (vs[(i - 1).toNat]?).elim .Stuck .Ok
    | _ => .Stuck
  | _ => .Stuck

theorem partV_congr {D : List Data} {lk lk' : Id → Result Value} : ∀ {e : Expr},
    (∀ y, partRoot e = some y → lk y = lk' y) → partV D lk e = partV D lk' e := by
  intro e
  fun_induction partRoot e with
  | case1 y => exact fun h => h y rfl
  | case2 a x ih => intro h; rw [partV, partV, ih h]
  | case3 a i ih => intro h; rw [partV, partV, ih h]
  | case4 e h1 h2 h3 =>
    intro _
    cases e <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _)

/-- The type of `e`, which is one of the variables `Γ`, or a component of a tuple or a field in one: of a
constructor that is the only one of its datatype, or that `K` says that the value is of. -/
def varPart (D : List Data) (Γ : List (Id × Ty)) (K : List (Expr × Id)) : Expr → Option Ty
  | .Variable y => Γ.lookup y
  | .ADTSelector a x => match findSel D x, varPart D Γ K a with
    | some (d, i, _, T), some (.ADTType s []) =>
      if d.name == s && (d.ctors.length == 1 || K.any fun p => Inox.Lowered.exprEq 0 p.1 a &&
        ((findCtor D p.2).any fun q => q.2.1 == i)) then some T else none
    | _, _ => none
  | .TupleSelect a i => match varPart D Γ K a with
    | some (.TupleType Ts) => if 1 ≤ i then Ts[(i - 1).toNat]? else none
    | _ => none
  | _ => none

/-- `typingAtom` but for the atoms of `rf`. -/
def plainAtom (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (iv : Id → Id → Ty → Bool)
    (K : List (Expr × Id)) : Expr → Bool
  | .BooleanLiteral b => b
  | .Equals a b =>
    Inox.Lowered.exprEq 0 a b && ((varPart D Γ K a).bind (kind D)).any (·.isFoD (foNames D))
  | .FunctionInvocation g [] [a] => (varPart D Γ K a).any fun T =>
    ts.contains g || (partRoot a).any fun y => iv g y T
  | _ => false

/-- `c` states nothing of the values of the variables `Γ`, where `K` holds: it is `true`, an equality of a part
of a variable (`varPart`) with itself, or the call at such a part of a function of `ts`, which are ones that are
`true`, or of one that `iv` gives the variable and the type of the part, as the invariant of the values there, or one
that `rf` accepts where `K` holds, as the refinement of the values of a part. -/
def typingAtom (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (iv : Id → Id → Ty → Bool)
    (rf : List (Expr × Id) → Expr → Bool) (K : List (Expr × Id)) (c : Expr) : Bool :=
  rf K c || plainAtom D Γ ts iv K c

/-- `c` is a typing of the variables `Γ`, where `K` holds and within `n` unfoldings of the typings of the sets
of `sd`: a conjunction of ones of `typingAtom`, of ones of the fields of a constructor, where the value is of
it, and of unfolded ones of sets. -/
def isTyping (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (iv : Id → Id → Ty → Bool)
    (rf : List (Expr × Id) → Expr → Bool) (sd : List (Expr × Id × Id)) :
    Nat → List (Expr × Id) → Expr → Bool
  | 0, _, _ => false
  | n + 1, K, c => (conjsOf c).all fun c => typingAtom D Γ ts iv rf K c || match c with
    | .IfExpr (.Equals q (.FiniteSet [] _)) (.BooleanLiteral true)
        (.Assume (.Equals q' (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
          (.Variable rest))) b) => Inox.Lowered.exprEq 0 q' q && hasPart sd (q, e, rest) &&
            (varPart D Γ K q).isSome && isTyping D Γ ts iv rf sd n K b
    | .IfExpr (.BooleanLiteral true) a _ => isTyping D Γ ts iv rf sd n K a
    | .IfExpr (.IsConstructor a k) b b' => (varPart D Γ K a).any (fun | .ADTType _ [] => true | _ => false) &&
        isTyping D Γ ts iv rf sd n ((a, k) :: K) b && isTyping D Γ ts iv rf sd n K b'
    | _ => false

/-- The constraint `q` of the query without the typings that it assumes. -/
def dropTypings (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (iv : Id → Id → Ty → Bool)
    (rf : List (Expr × Id) → Expr → Bool) (sd : List (Expr × Id × Id)) : Expr → Expr
  | .Assume a b => if isTyping D Γ ts iv rf sd 10 [] a then dropTypings D Γ ts iv rf sd b else .Assume a b
  | q => q

/-- The variables of the element and of the rest of each set of `sd` have its first element and the set of
the others as values, where it has some, and each set is one of values of a type that is compared by
SMT values. -/
def SetParts [FunTyping] (D : List Data) (lk : Id → Result Value) (sd : List (Expr × Id × Id)) : Prop :=
  ∀ q e rest, (q, e, rest) ∈ sd → ∃ A B xs, EqTy D A ∧ partV D lk q = .Ok (.SetV B xs) ∧
    (∀ x ∈ xs, HasV D x A) ∧ (xs ≠ [] → ∃ x xs' B', xs = x :: xs' ∧ lk e = .Ok x ∧
      lk rest = .Ok (.SetV B' xs'))

section
variable [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data}

/-- The semantics compares the values of a type of `EqTy` by their SMT values. -/
theorem keyEq_hasV (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {A : Ty} (hE : EqTy D A) (m : Int) :
    KeyEq O P m (trV D) (HasV D · A) where
  noFn _ h := no_closure_hasV hE h
  eq _ _ ha hb := ⟨_, value_eq_hasV hD hO P hPD hE ha hb, by simp⟩

/-- The values of the expressions of `K` are of the constructors that it gives them. -/
def KnownCtors (G : Graph) (O : Oracle) (P : Program) (env : Env) (K : List (Expr × Id)) : Prop :=
  ∀ p ∈ K, ∃ vs, ∀ m, feval G O P m env p.1 = .Ok (.ADTV p.2 [] vs)

/-- The functions that `iv` gives the variables `Γ` hold of the parts of their values of the types that it
gives them for. -/
def InvParts (G : Graph) (O : Oracle) (P : Program) (D : List Data) (Γ : List (Id × Ty))
    (lk : Id → Result Value) (iv : Id → Id → Ty → Bool) : Prop :=
  ∀ g y T T0 v0 v, iv g y T = true → Γ.lookup y = some T0 → lk y = .Ok v0 → PartOf D v0 T0 v T →
    ∃ M : Int, ∀ m, M ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true)

/-- The atoms that `rf` accepts where `K` holds hold where the expressions of `K` are of the constructors that
it gives them. -/
def RefAtoms (G : Graph) (O : Oracle) (P : Program) (env : Env) (rf : List (Expr × Id) → Expr → Bool) : Prop :=
  ∀ K c, rf K c = true → KnownCtors G O P env K →
    ∃ M : Int, ∀ m, M ≤ m → feval_bool G O P m env c = .Ok true

omit [FunTyping] in
theorem select_field_some : ∀ {fs : List (Id × Ty)} {vs : List Value} {x : Id}, vs.length = fs.length →
    x ∈ fs.map Prod.fst → ∃ v, select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok v
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | f :: fs, v :: vs, x, hl, h => by
    rw [List.map_cons, select_field]
    split
    · exact ⟨v, rfl⟩
    · next hx =>
      refine select_field_some (by simpa using hl) ((List.mem_cons.mp h).resolve_left fun h => hx ?_)
      simp [h]

omit [FunTyping] in
theorem varPart_root {Γ : List (Id × Ty)} {K : List (Expr × Id)} : ∀ {e : Expr} {T : Ty},
    varPart D Γ K e = some T → ∃ y T0, partRoot e = some y ∧ Γ.lookup y = some T0 := by
  intro e
  fun_induction varPart D Γ K e with
  | case1 y => exact fun h => ⟨y, _, rfl, h⟩
  | case2 a x d i j T' s ha hx hc ih => exact fun _ => ih ha
  | case5 a i Ts ha hi ih => exact fun _ => ih ha
  | _ => exact fun h => nomatch h

/-- The parts of variables have values of their types, which are parts of the values of the variables. -/
theorem varPart_eval [G.Reads] (hD : DataOk D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {K : List (Expr × Id)} (hK : KnownCtors G O P (.Env [] bs) K) :
    ∀ (e : Expr) {T : Ty}, varPart D Γ K e = some T →
      ∃ v, (∀ m, feval G O P m (.Env [] bs) e = .Ok v) ∧ HasV D v T ∧ partV D (lookup_var bs) e = .Ok v ∧
        ∀ y T0 v0, partRoot e = some y → Γ.lookup y = some T0 → lookup_var bs y = .Ok v0 →
          PartOf D v0 T0 v T := by
  intro e
  fun_induction varPart D Γ K e with
  | case1 y =>
    intro T hT
    obtain ⟨v, hx, hv⟩ := bind_lookup_typed Γ vs bs hbs hvs y T hT
    refine ⟨v, fun m => by simp [fevalA, env_vars, hx], hv, hx, fun y' T0 v0 h1 h2 h3 => ?_⟩
    cases h1
    cases hT.symm.trans h2
    cases hx.symm.trans h3
    exact .self
  | case2 a x d i j T s ha hx hc ih =>
    intro T' hT
    cases hT
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true, Option.any_eq_true] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨v, he, hv, hpv, hpo⟩ := ih ha
    obtain ⟨c', ws, d', i', fs', rfl, hc', hname, hws⟩ := hasV_data hv
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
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
    simp only [hi, Option.some.injEq, Prod.mk.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have hl : ws.length = fs.length := by simpa using hws.length_eq
    obtain ⟨w, hw⟩ := select_field_some hl (List.mem_map_of_mem (List.mem_of_getElem? hj))
    obtain ⟨j', T', hj', hwj⟩ := select_field_spec fs ws hw
    have hfs := findSel_of hD hd hi hj'
    rw [hx] at hfs
    cases hfs
    refine ⟨w, fun m => ?_, Inox.Bridge.forall₂_getElem? hws hwj (by simp [hj']),
      by simp [partV, hpv, hx, hwj], fun y T0 v0 h1 h2 h3 => .field (hpo y T0 v0 h1 h2 h3) hc' hwj hj'⟩
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 _ _ _ _ hc'
    rw [fevalA, he]
    simp only [hlc, Graph.Reads.sel]
    rw [select_field_params hps]
    exact hw
  | case5 a i Ts ha hi ih =>
    intro T hT
    obtain ⟨v, he, hv, hpv, hpo⟩ := ih ha
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hv
    have hl := hws.length_eq
    have hj := (List.getElem?_eq_some_iff.mp hT).1
    have hw : ws[(i - 1).toNat]? = some ws[(i - 1).toNat] := List.getElem?_eq_getElem (by omega)
    have hn := nth_succ_of_getElem? ws _ _ hw
    rw [show (1 : Int) + ((i - 1).toNat : Int) = i by omega] at hn
    refine ⟨_, fun m => ?_, Inox.Bridge.forall₂_getElem? hws hw hT, by simp only [partV, hpv, hw, Option.elim],
      fun y T0 v0 h1 h2 h3 => .comp (hpo y T0 v0 h1 h2 h3) hw hT⟩
    rw [fevalA, he]
    exact hn
  | _ => intro T h; cases h

omit [FunTyping] in
/-- What holds of each of the elements of a list from some fuel on holds of all of them from some on. -/
theorem all_eventually {α : Type} {p : Int → α → Prop} : ∀ (l : List α),
    (∀ a ∈ l, ∃ M : Int, ∀ m, M ≤ m → p m a) → ∃ M : Int, ∀ m, M ≤ m → ∀ a ∈ l, p m a
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | a :: l, h => by
    obtain ⟨M, hM⟩ := h a (.head _)
    obtain ⟨N, hN⟩ := all_eventually l fun b hb => h b (.tail _ hb)
    refine ⟨max M N, fun m hm b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hM m (le_trans (le_max_left _ _) hm)
    · exact hN m (le_trans (le_max_right _ _) hm) b hb

theorem typingAtom_eval [G.Reads] (hO : O.Sound) (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {iv : Id → Id → Ty → Bool} (hiv : InvParts G O P D Γ (lookup_var bs) iv)
    {rf : List (Expr × Id) → Expr → Bool} (hrf : RefAtoms G O P (.Env [] bs) rf)
    {K : List (Expr × Id)} (hK : KnownCtors G O P (.Env [] bs) K)
    {c : Expr} (h : typingAtom D Γ ts iv rf K c = true) :
    ∃ M : Int, ∀ m, M ≤ m → feval_bool G O P m (.Env [] bs) c = .Ok true := by
  by_cases hr : rf K c = true
  · exact hrf K c hr hK
  replace h : plainAtom D Γ ts iv K c = true := by simpa [typingAtom, hr] using h
  clear hr
  unfold plainAtom at h
  split at h
  · subst h; exact ⟨0, fun m _ => by simp [feval_boolA, fevalA]⟩
  · next a b =>
    simp only [Bool.and_eq_true, Option.any_eq_true, Option.bind_eq_some_iff] at h
    obtain ⟨hab, k, ⟨T, hT, hk⟩, hfo⟩ := h
    obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hab
    obtain ⟨v, hx, hv, -⟩ := varPart_eval hD hPD hvs hbs hK a hT
    refine ⟨0, fun m _ => ?_⟩
    have he := feval_equals_ok (hx m) (hx m)
    rw [value_eq_hasV hD hO P hPD (eqTy_of_kind hF hk hfo) hv hv] at he
    rw [feval_boolA, he]
    simp
  · next g a =>
    simp only [Option.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
    obtain ⟨T, hT, h⟩ := h
    obtain ⟨v, hx, -, -, hp⟩ := varPart_eval hD hPD hvs hbs hK a hT
    obtain ⟨M, hM⟩ : ∃ M : Int, ∀ m, M ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true) := by
      rcases h with h | ⟨y, hy, h⟩
      · exact ⟨1, fun m hm => hts g h v m hm⟩
      · obtain ⟨y', T0, hy', hT0⟩ := varPart_root hT
        cases hy.symm.trans hy'
        obtain ⟨v0, hv0, -⟩ := bind_lookup_typed Γ vs bs hbs hvs y T0 hT0
        exact hiv g y T T0 v0 v h hT0 hv0 (hp y T0 v0 hy hT0 hv0)
    refine ⟨M, fun m hm => ?_⟩
    rw [feval_boolA, fevalA]
    simp only [feval_listA, hx, env_types]
    rw [hM m hm]
  · cases h

/-- The typings hold of the values of the parts of the sets. -/
theorem isTyping_eval [ByResults] [G.Reads] (hO : O.Sound) (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {iv : Id → Id → Ty → Bool} (hiv : InvParts G O P D Γ (lookup_var bs) iv)
    {rf : List (Expr × Id) → Expr → Bool} (hrf : RefAtoms G O P (.Env [] bs) rf)
    {sd : List (Expr × Id × Id)} (hsd : SetParts D (lookup_var bs) sd) :
    ∀ (n : Nat) {K : List (Expr × Id)} {c : Expr}, KnownCtors G O P (.Env [] bs) K →
      isTyping D Γ ts iv rf sd n K c = true →
        ∃ M : Int, ∀ m, M ≤ m → feval_bool G O P m (.Env [] bs) c = .Ok true
  | 0, _, _, _, h => by simp [isTyping] at h
  | n + 1, K, c, hK, h => by
    have ih := fun {K c} => isTyping_eval hO hD hF hPD hvs hbs hts hiv hrf hsd n (K := K) (c := c)
    simp only [isTyping, List.all_eq_true, Bool.or_eq_true] at h
    have key : ∀ c' ∈ conjsOf c, ∃ M : Int, ∀ m, M ≤ m → feval_bool G O P m (.Env [] bs) c' = .Ok true := by
      intro c' hc'
      rcases h c' hc' with h | h
      · exact typingAtom_eval hO hD hF hPD hvs hbs hts hiv hrf hK h
      · split at h
        · next q _ q' _ e rest b =>
          simp only [Bool.and_eq_true, hasPart, List.any_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
          obtain ⟨⟨⟨hq', ⟨q0, t0⟩, hm, h0, rfl⟩, T, hT⟩, hb⟩ := h
          obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hq'
          obtain rfl := Inox.Lowered.exprEq_eq _ _ _ h0
          obtain ⟨A, B, xs, hE, hq, hxs, hne⟩ := hsd _ _ _ hm
          obtain ⟨v, hv, -, hv', -⟩ := varPart_eval hD hPD hvs hbs hK _ hT
          cases hq.symm.trans hv'
          obtain ⟨M, hM⟩ := ih hK hb
          refine ⟨M, fun m hm => setUnfold_eval hO (keyEq_hasV hO hD hPD hE m) (hv m) hxs fun hn => ?_⟩
          obtain ⟨x, xs', B', h1, h2, h3⟩ := hne hn
          exact ⟨x, xs', B', h1, h2, h3, fevalA_of_boolA (hM m hm)⟩
        · next a _ _ =>
          obtain ⟨M, hM⟩ := ih hK h
          refine ⟨M, fun m hm => ?_⟩
          have h := fevalA_of_boolA (hM m hm)
          rw [feval_boolA, fevalA]
          simp [feval_boolA, fevalA, h]
        · next a k b b' =>
          simp only [Bool.and_eq_true, Option.any_eq_true] at h
          obtain ⟨⟨⟨T, hT, hT'⟩, hb⟩, hb'⟩ := h
          split at hT'
          · next s =>
            obtain ⟨v, he, hv, -⟩ := varPart_eval hD hPD hvs hbs hK a hT
            obtain ⟨c', ws, -, -, -, rfl, -⟩ := hasV_data hv
            have hi : ∀ m, feval_bool G O P m (.Env [] bs) (.IsConstructor a k) = .Ok (decide (k = c')) := by
              intro m
              simp [feval_boolA, fevalA, he]
            by_cases hk : k = c'
            · subst hk
              obtain ⟨M, hM⟩ := ih (K := (a, k) :: K) (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp
                · exact ⟨ws, he⟩
                · exact hK p hp) hb
              refine ⟨M, fun m hm => ?_⟩
              have h := fevalA_of_boolA (hM m hm)
              rw [feval_boolA, fevalA, hi]
              simp [h]
            · obtain ⟨M, hM⟩ := ih hK hb'
              refine ⟨M, fun m hm => ?_⟩
              have h := fevalA_of_boolA (hM m hm)
              rw [feval_boolA, fevalA, hi]
              simp [h, hk]
          · cases hT'
        · cases h
    obtain ⟨M, key⟩ := all_eventually _ key
    refine ⟨M, fun m hm => ?_⟩
    have key := key m hm
    by_cases hA : ∃ cs, c = .And cs
    · obtain ⟨cs, rfl⟩ := hA
      have := feval_andA_true (n := m) (env := .Env [] bs) (cs := cs) key
      rw [feval_boolA, fevalA, this]
    · exact key c (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)

/-- **A constraint of the query holds where it does without the typings that it assumes.** -/
theorem dropTypings_sound [ByResults] [G.Reads] (hO : O.Sound) (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {iv : Id → Id → Ty → Bool} (hiv : InvParts G O P D Γ (lookup_var bs) iv)
    {rf : List (Expr × Id) → Expr → Bool} (hrf : RefAtoms G O P (.Env [] bs) rf)
    {sd : List (Expr × Id × Id)} (hsd : SetParts D (lookup_var bs) sd) : ∀ {q : Expr} {B : Int},
    (∀ m, B ≤ m → feval G O P m (.Env [] bs) (dropTypings D Γ ts iv rf sd q) = .Ok (.BoolV true)) →
      ∃ M : Int, ∀ m, M ≤ m → feval G O P m (.Env [] bs) q = .Ok (.BoolV true) := by
  intro q
  fun_induction dropTypings D Γ ts iv rf sd q with
  | case1 a b h ih =>
    intro B hb
    obtain ⟨M, hM⟩ := ih hb
    obtain ⟨N, hN⟩ := isTyping_eval hO hD hF hPD hvs hbs hts hiv hrf hsd 10 (K := []) (fun p hp => by cases hp) h
    refine ⟨max M N, fun m hm => ?_⟩
    rw [fevalA, hN m (le_trans (le_max_right _ _) hm)]
    simpa using hM m (le_trans (le_max_left _ _) hm)
  | case2 => exact fun h => ⟨_, h⟩
  | case3 => exact fun h => ⟨_, h⟩

/-! ## Values of the parts of sets -/

/-- A part of a variable of a value of its type has a value of its type, which is a part of it. -/
theorem partV_spec (hD : DataOk D) {Γ : List (Id × Ty)} {lk : Id → Result Value} : ∀ (e : Expr)
    {U : Ty} {y : Id} {T : Ty} {v : Value}, varPart D Γ [] e = some U → partRoot e = some y →
      Γ.lookup y = some T → lk y = .Ok v → HasV D v T →
        ∃ w, partV D lk e = .Ok w ∧ HasV D w U ∧ PartOf D v T w U := by
  intro e
  generalize hK : ([] : List (Expr × Id)) = K
  fun_induction varPart D Γ K e with
  | case1 y =>
    intro U y' T v hU hr hT hv hw
    cases hr
    cases hU.symm.trans hT
    exact ⟨v, hv, hw, .self⟩
  | case2 a x d i j T' s ha hx hc ih =>
    intro U y T v hU hr hT hv hw
    cases hU
    subst hK
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_nil, Bool.false_eq_true, or_false] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨u, h1, h2, h3⟩ := ih ha hr hT hv hw
    obtain ⟨c', ws, d', i', fs', rfl, hc', hname, hws⟩ := hasV_data h2
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
    obtain rfl : d' = d := data_eq_of_name hD.nodup hd' hd hname
    obtain rfl : i' = i := by
      have h1 := (List.getElem?_eq_some_iff.mp hi).1
      have h2 := (List.getElem?_eq_some_iff.mp hi').1
      omega
    simp only [hi, Option.some.injEq, Prod.mk.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have hl : ws.length = fs.length := by simpa using hws.length_eq
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hwj : ws[j]? = some ws[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨ws[j], by simp only [partV, h1, hx, hwj, Option.elim],
      Inox.Bridge.forall₂_getElem? hws hwj (by simp [hj]), .field h3 hc' hwj hj⟩
  | case5 a i Ts ha hi ih =>
    intro U y T v hU hr hT hv hw
    obtain ⟨u, h1, h2, h3⟩ := ih ha hr hT hv hw
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple h2
    have hl := hws.length_eq
    have hj := (List.getElem?_eq_some_iff.mp hU).1
    have hwj : ws[(i - 1).toNat]? = some ws[(i - 1).toNat] := List.getElem?_eq_getElem (by omega)
    exact ⟨_, by simp only [partV, h1, hwj, Option.elim], Inox.Bridge.forall₂_getElem? hws hwj hU,
      .comp h3 hwj hU⟩
  | _ => intro U y T v h; cases h

/-- The variables of the parts `sd` are of the types of the elements and of the sets that they are parts
of, among `Γ`, where `ok` holds of the types of the elements, and each names a part of one set. A set is
the rest of one before it (`known`), or a part of a variable of `own`. -/
def setPartsOk (D : List Data) (Γ : List (Id × Ty)) (ok : Ty → Bool) (own : List Id) :
    List Id → List (Expr × Id × Id) → Bool
  | _, [] => true
  | known, (q, e, rest) :: sd =>
    ((partRoot q).any own.contains || (match q with | .Variable y => known.contains y | _ => false)) &&
    !own.contains e && !own.contains rest && !known.contains e && !known.contains rest && e != rest &&
    (match varPart D Γ [] q with
      | some (.SetType A) => ok A && Γ.any (·.1 == e) && Γ.any (·.1 == rest) && Γ.all fun p =>
          (p.1 != e || tysEqB [p.2] [A]) && (p.1 != rest || tysEqB [p.2] [.SetType A])
      | _ => false) &&
    setPartsOk D Γ ok own (e :: rest :: known) sd

omit [FunTyping] in
/-- The sets that `setPartsOk` accepts are parts of variables of `Γ`, and the parts of these are such
variables. -/
theorem setPartsOk_mem {Γ : List (Id × Ty)} {ok : Ty → Bool} {own : List Id} :
    ∀ {sd : List (Expr × Id × Id)} {known : List Id}, setPartsOk D Γ ok own known sd = true → ∀ t ∈ sd,
      (∃ y ∈ Γ.map Prod.fst, partRoot t.1 = some y) ∧ (∃ A, varPart D Γ [] t.1 = some (.SetType A) ∧ ok A = true) ∧
        t.2.1 ∈ Γ.map Prod.fst ∧ t.2.2 ∈ Γ.map Prod.fst
  | [], _, _, _, h => by cases h
  | (q, e, rest) :: sd, known, hok, t, ht => by
    simp only [setPartsOk, Bool.and_eq_true] at hok
    obtain ⟨⟨-, h5⟩, h6⟩ := hok
    rcases List.mem_cons.mp ht with rfl | ht
    · split at h5
      · next A hA =>
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h5
        obtain ⟨⟨⟨hA', p, hp, h1⟩, p', hp', h2⟩, -⟩ := h5
        obtain ⟨y, T0, hy, hT⟩ := varPart_root hA
        exact ⟨⟨y, List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hT), hy⟩, ⟨A, hA, hA'⟩,
          h1 ▸ List.mem_map_of_mem hp, h2 ▸ List.mem_map_of_mem hp'⟩
      · cases h5
    · exact setPartsOk_mem h6 t ht

/-- The parts of sets have values: the first elements of the sets and the others, and any where a set is
empty. `Good` holds of the values of the variables, at their types, and of the parts of the values that
it holds of. -/
theorem setParts_exist {Γ : List (Id × Ty)} {ok : Ty → Bool} {Good : Value → Ty → Prop}
    (hset : ∀ v A, ok A = true → Good v (.SetType A) → ∃ B xs, v = .SetV B xs ∧ EqTy D A ∧
      ∀ x ∈ xs, HasV D x A)
    (hcons : ∀ B x xs A, ok A = true → Good (.SetV B (x :: xs)) (.SetType A) →
      Good x A ∧ Good (.SetV B xs) (.SetType A))
    (hdflt : ∀ v A, ok A = true → Good v (.SetType A) → ∃ v, Good v A) {own : List Id} :
    ∀ (sd : List (Expr × Id × Id)) (known : List Id) (g0 : Id → Value),
      setPartsOk D Γ ok own known sd = true → (∀ y T, Γ.lookup y = some T → y ∈ known → Good (g0 y) T) →
      (∀ t ∈ sd, ∀ y A, partRoot t.1 = some y → y ∈ own → varPart D Γ [] t.1 = some (.SetType A) →
        ok A = true → ∃ w, partV D (fun y => .Ok (g0 y)) t.1 = .Ok w ∧ Good w (.SetType A)) →
      ∃ g : Id → Value, (∀ y, y ∈ own ∨ y ∈ known → g y = g0 y) ∧
        (∀ y, (∀ t ∈ sd, y ≠ t.2.1 ∧ y ≠ t.2.2) → g y = g0 y) ∧
        (∀ p ∈ Γ, (∃ t ∈ sd, p.1 = t.2.1 ∨ p.1 = t.2.2) → Good (g p.1) p.2) ∧
        SetParts D (fun y => .Ok (g y)) sd
  | [], known, g0, _, h, _ => ⟨g0, fun _ _ => rfl, fun _ _ => rfl, fun p hp hk => by simp at hk,
      fun _ _ _ h => by cases h⟩
  | (q, e, rest) :: sd, known, g0, hok, h, hown => by
    simp only [setPartsOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, o2⟩, o3⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
    have hno : ∀ {x : Id} {l : List Id}, l.contains x = false → x ∉ l := fun h h' => by
      rw [List.contains_iff_mem.mpr h'] at h; cases h
    have o2 := hno o2
    have o3 := hno o3
    have h2 := hno h2
    have h3 := hno h3
    split at h5
    · next A hA =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h5
      obtain ⟨⟨⟨hA', -⟩, -⟩, hΓ⟩ := h5
      -- the set is that of a variable that has its value already
      obtain ⟨y0, hy0, hyk, v0, hq0, hq⟩ : ∃ y0, partRoot q = some y0 ∧ (y0 ∈ own ∨ y0 ∈ known) ∧
          ∃ v, partV D (fun y => .Ok (g0 y)) q = .Ok v ∧ Good v (.SetType A) := by
        simp only [Bool.or_eq_true, Option.any_eq_true, List.contains_iff_mem] at h1
        rcases h1 with ⟨y0, hy, ho⟩ | h1
        · exact ⟨y0, hy, .inl ho, hown _ (.head _) y0 A hy ho hA hA'⟩
        · split at h1
          · next y => exact ⟨y, rfl, .inr (List.contains_iff_mem.mp h1), _, rfl,
              h _ _ hA (List.contains_iff_mem.mp h1)⟩
          · cases h1
      obtain ⟨B, xs, hv, hE, hxs⟩ := hset _ _ hA' hq
      obtain ⟨ve, vr, hve, hvr, hne⟩ : ∃ ve vr, Good ve A ∧ Good vr (.SetType A) ∧
          (xs ≠ [] → ∃ x xs' B', xs = x :: xs' ∧ ve = x ∧ vr = .SetV B' xs') := by
        cases xs with
        | nil =>
          obtain ⟨v, hv'⟩ := hdflt _ A hA' hq
          exact ⟨v, _, hv', hq, fun h => absurd rfl h⟩
        | cons x xs =>
          rw [hv] at hq
          obtain ⟨g1, g2⟩ := hcons _ _ _ _ hA' hq
          exact ⟨x, _, g1, g2, fun _ => ⟨x, xs, B, rfl, rfl, rfl⟩⟩
      let g1 : Id → Value := fun y => if y = e then ve else if y = rest then vr else g0 y
      have hge : g1 e = ve := by simp [g1]
      have hgr : g1 rest = vr := by simp [g1, Ne.symm h4]
      have hgk : ∀ y, y ∈ own ∨ y ∈ known → g1 y = g0 y := fun y hy => by
        have a1 : y ≠ e := fun h => hy.elim (fun hy => o2 (h ▸ hy)) fun hy => h2 (h ▸ hy)
        have a2 : y ≠ rest := fun h => hy.elim (fun hy => o3 (h ▸ hy)) fun hy => h3 (h ▸ hy)
        simp [g1, a1, a2]
      have hpe : ∀ p ∈ Γ, p.1 = e → Good ve p.2 := fun p hp hk => by
        have := tysEqB_eq ((hΓ p hp).1.resolve_left fun h => h hk)
        simp only [List.cons.injEq, and_true] at this
        rw [this]; exact hve
      have hpr : ∀ p ∈ Γ, p.1 = rest → Good vr p.2 := fun p hp hk => by
        have := tysEqB_eq ((hΓ p hp).2.resolve_left fun h => h hk)
        simp only [List.cons.injEq, and_true] at this
        rw [this]; exact hvr
      obtain ⟨g, i1, i0, i2, i3⟩ := setParts_exist hset hcons hdflt sd (e :: rest :: known) g1 h6
        (fun y T hT hk => by
          simp only [List.mem_cons] at hk
          rcases hk with rfl | rfl | hk
          · rw [hge]; exact hpe _ (Inox.Lowered.mem_of_lookup hT) rfl
          · rw [hgr]; exact hpr _ (Inox.Lowered.mem_of_lookup hT) rfl
          · rw [hgk _ (.inr hk)]; exact h y T hT hk)
        fun t ht y A' hr ho ht' hA' => by
          rw [partV_congr (lk' := fun y => .Ok (g0 y)) fun y' hy' => by
            cases hr.symm.trans hy'
            exact congrArg _ (hgk y (.inl ho))]
          exact hown t (.tail _ ht) y A' hr ho ht' hA'
      have hgg : ∀ y, y ∈ own ∨ y ∈ known → g y = g0 y := fun y hy =>
        (i1 y (hy.imp id fun hy => by simp [hy])).trans (hgk y hy)
      have hgq : partV D (fun y => .Ok (g y)) q = .Ok (.SetV B xs) := by
        rw [partV_congr (lk' := fun y => .Ok (g0 y)) fun y' hy' => by
          cases hy0.symm.trans hy'
          exact congrArg _ (hgg _ hyk), hq0, hv]
      refine ⟨g, hgg, fun y hy => ?_, fun p hp hk => ?_, ?_⟩
      · obtain ⟨a1, a2⟩ := hy _ (.head _)
        rw [i0 y fun t ht => hy t (.tail _ ht)]
        simp [g1, a1, a2]
      · obtain ⟨t, ht, hk⟩ := hk
        rcases List.mem_cons.mp ht with rfl | ht
        · rcases hk with hk | hk
          · rw [hk, i1 e (by simp), hge]; exact hpe p hp hk
          · rw [hk, i1 rest (by simp), hgr]; exact hpr p hp hk
        · exact i2 p hp ⟨t, ht, hk⟩
      · intro q' e' rest' hm
        rcases List.mem_cons.mp hm with he | hm
        · cases he
          refine ⟨A, B, xs, hE, hgq, hxs, fun hn => ?_⟩
          obtain ⟨x, xs', B', a1, a2, a3⟩ := hne hn
          exact ⟨x, xs', B', a1, congrArg _ ((i1 e (by simp)).trans (hge.trans a2)),
            congrArg _ ((i1 rest (by simp)).trans (hgr.trans a3))⟩
        · exact i3 _ _ _ hm
    · cases h5

/-! ## The typings of the parts of values -/

omit [FunTyping] in
/-- The fields of a value are of the types of their parameters, in environments without types. -/
theorem params_have_field (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} {Rf : List Refinement}
    {c : Id} : ∀ {E : List Binding} {vs : List Value} {fs : List (Id × Ty)} {j : Nat} {w : Value} {f : Id × Ty},
      O.params_have_types P (.Env [] E) vs (refineParams Rf c fs) = true → vs[j]? = some w → fs[j]? = some f →
        ∃ E', O.has_type P (.Env [] E') w f.2 = true
  | _, [], _, _, _, _, _, hv, _ => by cases hv
  | _, _ :: _, [], _, _, _, _, _, hf => by cases hf
  | E, u :: vs, g :: fs, j, w, f, h, hv, hf => by
    rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wf (q := .params_have_types _ _ _ _) h)] at h
    simp only [refineParams, List.map_cons, Bool.and_eq_true] at h
    cases j with
    | zero =>
      cases hv; cases hf
      have h := h.1
      unfold refineTy at h
      split at h
      · rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h), Bool.and_eq_true] at h
        exact ⟨E, h.1⟩
      · exact ⟨E, h⟩
    | succ j => exact params_have_field hO hTW h.2 hv hf

/-- The parts of a typed value are typed. -/
theorem partOf_typed (hO : O.Sound) {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} (hTW : O.TypingWF (programWithR D Rf eqs extra fe)) {v : Value} {T : Ty} {w : Value}
    {U : Ty} (hw : PartOf D v T w U) (h : O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) v T = true) :
    ∃ E, O.has_type (programWithR D Rf eqs extra fe) (.Env [] E) w U = true := by
  induction hw with
  | self => exact ⟨[], h⟩
  | field _ hc hw hf ih =>
    obtain ⟨E, h⟩ := ih
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h)] at h
    simp only [programWithR] at h
    rw [lookup_ctor_ofR Rf hc, lookup_sort_of (findCtor_spec hc).1] at h
    simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all] at h
    exact params_have_field hO hTW (by simpa [bind_types, programWithR] using h) hw hf
  | comp _ hw hU ih =>
    obtain ⟨E, h⟩ := ih
    obtain ⟨vs, e, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    cases e
    exact ⟨E, Inox.Bridge.forall₂_getElem? (R := fun v t => O.has_type (programWithR D Rf eqs extra fe) (.Env [] E) v t = true) hvs hw hU⟩

omit [FunTyping] in
/-- A value of a type that mentions no variable is of it in every environment of variables. -/
theorem has_type_vars {P' : Program} (hTW : O.TypingWF P') {v : Value} {T : Ty} {tys : List TypeBinding}
    {E E' : List Binding} (hc : Inox.Local.tyClosed T = true) (h : O.has_type P (.Env tys E) v T = true) :
    O.has_type P (.Env tys E') v T = true := by
  have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := P) (tys := tys) (v1 := E) (v2 := E') (v := v)
    (T := T) fun z hz => by rw [Inox.Local.fv_closed z hc] at hz; cases hz)
  simp only [Oracle.answer] at this
  rw [← this]; exact h

end

end Inox.Joined
