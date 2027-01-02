/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.QuotientClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The results of calls are their own classes

The link lowers each construction of a quotient of the input to the class of the construction,
`g (c x)` with `g` the class function of the quotient (`Inox/Lowered/Lower.lean`). So a value that the
lowered program computes from values whose quotient parts are their own classes has quotient parts that
are their own classes too (`Own`): the values of the datatypes of the quotients `qs` that it holds, in
the fields of other datatypes, in tuples, as elements of sets and bags, and as keys, values and
defaults of maps. `Own` doesn't look inside a value of a quotient: its representation is whatever the
class function gives.

`ownB` is a check of an expression that ensures it: a construction of a quotient is only the argument
of a class function, and the other expressions that may give a quotient part are variables,
conditionals, local values, assumptions, calls, constructions of other datatypes, selections of fields
of other datatypes, tuples and their components, sets and the operations on them, and the reads and
updates of maps. Any expression whose type `infer` finds, and which has no quotient part
(`qFree`), passes too. The check leaves out lambdas and the applications of function values, but
where their type has no quotient part: a function value is taken to hold no quotient part.

`call_own` proves, by induction on the fuel, that the calls of the functions of the signatures `S` on
own arguments give own results, but for functions `N` that the other ones only use in the arguments of class
functions (the representations of constructions), where the bodies of the functions pass the check (`ownProgB`) and the
graph answers own results (`GraphOwn`): the class functions on any argument, the other functions that
it answers on own arguments. `itemOk_of_called` gives from it what the clauses of the quotients
(`Inox/Certify/QuotientClauses.lean`) need of a call whose result is of a quotient: that it is an item,
`ItemOk G O P D q M (t, k.sel t)`, where its arguments are own. `own_of_item` gives that of an argument of
a full quotient whose SMT value is that of an item, and a value of a type without quotient part is own
(`own_of_qFree`). `classOf_answer` gives the half of `GraphOwn` about class functions from `ClassOk`
and `GraphTy`.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## Own values -/

section Own
variable (G : Graph) (O : Oracle) (P : Program) (D : List Data) (qs : List ClassSig)

/-- The quotient parts of `v` are their own classes: a construction of the constructor of a quotient of
`qs` is its own class, and the parts of the other values are own. Function values and propositions are
taken to hold no quotient part. -/
inductive Own : Value → Prop
  | adt {c : Id} {tps : List Ty} {vs : List Value} :
      (∀ q ∈ qs, q.c = c → ClassOf G O P D q (.ADTV c tps vs) (.ADTV c tps vs)) →
      ((∀ q ∈ qs, q.c ≠ c) → ∀ v ∈ vs, Own v) → Own (.ADTV c tps vs)
  | tuple {vs : List Value} : (∀ v ∈ vs, Own v) → Own (.TupleV vs)
  | set {B : Ty} {xs : List Value} : (∀ v ∈ xs, Own v) → Own (.SetV B xs)
  | bag {B : Ty} {es : List BagEntry} : (∀ x m, BagEntry.BagEntry x m ∈ es → Own x) → Own (.BagV B es)
  | map {A B : Ty} {es : List MapEntry} {d : Value} :
      (∀ k w, MapEntry.MapEntry k w ∈ es → Own k) → (∀ k w, MapEntry.MapEntry k w ∈ es → Own w) →
      Own d → Own (.MapV A B es d)
  | int {i : Int} : Own (.IntV i)
  | bool {b : Bool} : Own (.BoolV b)
  | unit : Own .UnitV
  | char {i : Int} : Own (.CharV i)
  | real {n d : Int} : Own (.RealV n d)
  | string {cs : List Int} : Own (.StringV cs)
  | bv {s : Bool} {w x : Int} : Own (.BVV s w x)
  | fp {e s x : Int} : Own (.FPV e s x)
  | rm {m : RoundingMode} : Own (.RoundingModeV m)
  | generic {x : Id} {i : Int} : Own (.GenericV x i)
  | closure {ps : List Param} {b : Expr} {env : Env} : Own (.ClosureV ps b env)
  | prop {e : Expr} {env : Env} : Own (.PropV e env)

/-- The variables of `env` have own values. -/
def EnvOwn (env : Env) : Prop :=
  ∀ x v, lookup_var (env_vars env) x = .Ok v → Own G O P D qs v

end Own

/-! ## Types without quotient parts -/

section Free
variable (D : List Data) (qs : List ClassSig)

/-- No quotient of `qs` has its constructor in the datatype `s`. -/
def notQuotData (s : Id) : Bool :=
  qs.all fun q => (findCtor D q.c).all fun r => r.1.name != s

/-- The types made of the datatypes `F` that have no quotient part: these, and the types without
datatypes, but for those of bags, which the bridge doesn't have. -/
def tyIn (F : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ | .FunctionType _ _ => true
  | .ADTType s [] => F.contains s
  | .TupleType Ts => tysIn F Ts
  | .SetType A => tyIn F A
  | .MapType A B => tyIn F A && tyIn F B
  | _ => false
where
  tysIn (F : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => tyIn F T && tysIn F Ts

/-- The datatypes `F` hold no quotient part: none is of a quotient, and their fields are of the types of
`tyIn F`. -/
def freeClosed (F : List Id) : Bool :=
  F.all fun s => notQuotData D qs s && D.all fun d => d.name != s || d.ctors.all fun c =>
    c.2.all fun f => tyIn F f.2

/-- The datatypes of `D` without quotient parts: those that aren't of a quotient, without those whose
fields aren't of the others, as many times as `D` has datatypes. -/
def freeData : List Id :=
  let step := fun (F : List Id) => F.filter fun s => D.all fun d => d.name != s || d.ctors.all fun c =>
    c.2.all fun f => tyIn F f.2
  (List.range (D.length + 1)).foldl (fun F _ => step F)
    ((D.map Data.name).filter (notQuotData D qs))

/-- The type `T` has no quotient part. -/
def qFree (T : Ty) : Bool :=
  freeClosed D qs (freeData D qs) && tyIn (freeData D qs) T

end Free

section FreeSound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {qs : List ClassSig}

theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr hrs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, h⟩ := forall₂_left hrs x h
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem tysIn_iff {F : List Id} : ∀ {Ts : List Ty}, tyIn.tysIn F Ts = true ↔ ∀ T ∈ Ts, tyIn F T = true
  | [] => by simp [tyIn.tysIn]
  | T :: Ts => by simp [tyIn.tysIn, tysIn_iff (Ts := Ts)]

/-- A constructor of a datatype of which `notQuotData` holds is of no quotient. -/
theorem ne_of_notQuot {s c : Id} {d : Data} {i : Nat} {fs : List (Id × Ty)} (h : notQuotData D qs s = true)
    (hc : findCtor D c = some (d, i, fs)) (hd : d.name = s) : ∀ q ∈ qs, q.c ≠ c := by
  intro q hq e
  subst e
  have := List.all_eq_true.mp h q hq
  rw [hc] at this
  simp [hd] at this

set_option linter.unusedTactic false in
/-- A value of a type of `tyIn F` is own, where the datatypes of `F` hold no quotient part. -/
theorem own_of_tyIn {F : List Id} (hF : freeClosed D qs F = true) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n → HasV D v T → tyIn F T = true → Own G O P D qs v
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hn, hv, hT => by
    have ih := own_of_tyIn hF n
    cases v with
    | IntV => exact .int
    | BoolV => exact .bool
    | UnitV => exact .unit
    | CharV => exact .char
    | RealV => exact .real
    | StringV => exact .string
    | BVV => exact .bv
    | FPV => exact .fp
    | RoundingModeV => exact .rm
    | GenericV => exact .generic
    | ClosureV => exact .closure
    | PropV => exact .prop
    | BagV => cases T <;> simp [HasV] at hv
    | TupleV vs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i Ts
      simp only [HasV, hasVs_iff] at hv
      simp only [tyIn, tysIn_iff] at hT
      refine .tuple fun w hw => ?_
      obtain ⟨U, hU, hwU⟩ := forall₂_left hv.2 w hw
      have := List.sizeOf_lt_of_mem hw
      exact ih w U (by simp at hn; omega) hwU (hT U hU)
    | SetV B xs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i A
      simp only [HasV, hasVall_iff] at hv
      simp only [tyIn] at hT
      refine .set fun w hw => ?_
      have := List.sizeOf_lt_of_mem hw
      exact ih w A (by simp at hn; omega) (hv.2.2 w hw) hT
    | MapV A' B' es d =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i A B
      simp only [HasV, hasEs_iff] at hv
      simp only [tyIn, Bool.and_eq_true] at hT
      obtain ⟨-, -, -, -, -, hd, hes⟩ := hv
      have hk : ∀ k w, MapEntry.MapEntry k w ∈ es → sizeOf k < n ∧ sizeOf w < n := by
        intro k w he
        have := List.sizeOf_lt_of_mem he
        simp at hn this
        omega
      refine .map (fun k w he => ?_) (fun k w he => ?_) (ih d B (by simp at hn; omega) hd hT.2)
      · exact ih k A (hk k w he).1 (hes _ he).1 hT.1
      · exact ih w B (hk k w he).2 (hes _ he).2 hT.2
    | ADTV c tps vs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i s targs
      cases targs with
      | cons _ _ => simp [HasV] at hv
      | nil =>
      obtain ⟨c', vs', d, i, fs, e, hc, hd, hvs⟩ := hasV_data hv
      cases e
      simp only [tyIn, List.contains_iff_mem] at hT
      have hfs := List.all_eq_true.mp hF s hT
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hfs
      have hne := ne_of_notQuot hfs.1 hc hd
      refine .adt (fun q hq e => absurd e (hne q hq)) fun _ w hw => ?_
      obtain ⟨U, hU, hwU⟩ := forall₂_left hvs w hw
      obtain ⟨hdD, hi⟩ := findCtor_spec hc
      have hc' := (hfs.2 d hdD).resolve_left (by simp [hd])
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
      have := List.sizeOf_lt_of_mem hw
      exact ih w f.2 (by simp at hn; omega) hwU (hc' (c, fs) (List.mem_of_getElem? hi) f hf)

/-- A value of a type without quotient part is own. -/
theorem own_of_qFree {v : Value} {T : Ty} (hT : qFree D qs T = true) (hv : HasV D v T) :
    Own G O P D qs v := by
  simp only [qFree, Bool.and_eq_true] at hT
  exact own_of_tyIn hT.1 _ v T (Nat.lt_succ_self _) hv hT.2

end FreeSound

/-! ## The check -/

section Check
variable (D : List Data) (S : List Sig) (qs : List ClassSig)

/-- The context of the body of `let x = v in b`: with the type of `v`, where `infer` finds it, and
without `x` otherwise. -/
def letCtx (Γ : List (Id × Ty)) (x : Id) (v : Expr) : List (Id × Ty) :=
  match dataCheck D, infer D S Γ v with
  | true, some k => (x, k.ty) :: Γ
  | _, _ => Γ.filter (·.1 != x)

/-- `infer` finds a type of `e` in `Γ` without quotient part. -/
def freeB (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  dataCheck D && match infer D S Γ e with
    | some k => qFree D qs k.ty
    | none => false

variable (N : List Id)

/-- The value of `e` is own where the variables of the context `Γ` are, and the results of the functions that
aren't of `N` on own arguments, with `n` the depth of the
check: `e` has a type without quotient part, or it gives values that it reads or builds, a construction
of a quotient only as the argument of a class function. A lambda, or an application of a function
value, only passes with a type without quotient part. -/
def ownB : Nat → List (Id × Ty) → Expr → Bool
  | 0, _, _ => false
  | n + 1, Γ, e => freeB D S qs Γ e || match e with
    | .Variable _ => true
    | .IfExpr _ a b => ownB n Γ a && ownB n Γ b
    | .Assume _ b => ownB n Γ b
    | .PropAssume _ b => ownB n Γ b
    | .Let x v b => ownB n Γ v && ownB n (letCtx D S Γ x v) b
    | .FunctionInvocation f _ es => qs.any (·.g == f) || !N.contains f && es.all (ownB n Γ)
    | .ADT c _ es => qs.all (·.c != c) && es.all (ownB n Γ)
    | .ADTSelector a x =>
      (match findSel D x with
        | some (d, _, _, _) => notQuotData D qs d.name
        | none => false) && ownB n Γ a
    | .TupleSelect a _ => ownB n Γ a
    | .Tuple es => es.all (ownB n Γ)
    | .FiniteSet es _ => es.all (ownB n Γ)
    | .SetAdd a b => ownB n Γ a && ownB n Γ b
    | .SetUnion a b => ownB n Γ a && ownB n Γ b
    | .SetIntersection a b => ownB n Γ a && ownB n Γ b
    | .SetDifference a b => ownB n Γ a && ownB n Γ b
    | .MapApply m _ => ownB n Γ m
    | .MapUpdated m a w => ownB n Γ m && ownB n Γ a && ownB n Γ w
    | .Lambda _ _ | .Application _ _ => false
    | _ => true

/-- The body of the function of `s` passes the check, with the depth `n`. -/
def ownFnB (n : Nat) (P : Program) (s : Sig) : Bool := match P with
  | .Program fs _ _ _ _ _ => match lookup_fun fs s.name with
    | .Ok (.FunDef _ _ _ _ _ body) => ownB D S qs N n s.params body
    | _ => true

/-- The bodies of the functions of `S` that aren't predicates, nor of `N`, pass the check, with the depth `n`. -/
def ownProgB (n : Nat) (P : Program) : Bool :=
  S.all fun s => s.prop || N.contains s.name || ownFnB D S qs N n P s

end Check

/-! ## Evaluation, inverted -/

section Inv
variable {O : Oracle} {P : Program} {n : Int}

theorem select_field_mem : ∀ {fs : List Param} {vs : List Value} {x : Id} {v : Value},
    select_field fs vs x = .Ok v → v ∈ vs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, w :: vs, x, v, h => by
    rw [select_field] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (select_field_mem h)

theorem nth_mem : ∀ {vs : List Value} {i : Int} {v : Value}, nth vs i = .Ok v → v ∈ vs
  | [], _, _, h => by simp [nth] at h
  | w :: vs, i, v, h => by
    rw [nth] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (nth_mem h)

theorem set_insert_mem' {xs ys : List Value} {v : Value} (h : set_insert O P n xs v = .Ok ys) :
    ∀ w ∈ ys, w = v ∨ w ∈ xs := by
  unfold set_insert at h
  intro w hw
  split at h
  · cases h; exact List.mem_cons.mp hw
  · split at h
    · split at h
      · cases h; exact .inr hw
      · cases h; exact List.mem_cons.mp hw
    · cases h
    · cases h

theorem set_insert_all_mem' : ∀ {vs xs ys : List Value}, set_insert_all O P n xs vs = .Ok ys →
    ∀ w ∈ ys, w ∈ vs ∨ w ∈ xs
  | [], xs, ys, h, w, hw => by rw [set_insert_all] at h; cases h; exact .inr hw
  | v :: vs, xs, ys, h, w, hw => by
    rw [set_insert_all] at h
    split at h
    · rename_i zs hz
      rcases set_insert_all_mem' h w hw with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases set_insert_mem' hz w h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
    · cases h
    · cases h

theorem set_filter_mem' {vs : List Value} {k : Bool} : ∀ {xs ys : List Value},
    set_filter O P n xs vs k = .Ok ys → ∀ w ∈ ys, w ∈ xs
  | [], ys, h, w, hw => by rw [set_filter] at h; cases h; cases hw
  | x :: xs, ys, h, w, hw => by
    rw [set_filter] at h
    split at h
    · split at h
      · rename_i zs hz
        split at h
        · cases h
          rcases List.mem_cons.mp hw with rfl | hw
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (set_filter_mem' hz w hw)
        · cases h; exact List.mem_cons_of_mem _ (set_filter_mem' hz w hw)
      · cases h
      · cases h
    · cases h
    · cases h

theorem map_remove_mem {k : Value} : ∀ {xs ys : List MapEntry}, map_remove O P n xs k = .Ok ys →
    ∀ e ∈ ys, e ∈ xs
  | [], ys, h, e, he => by rw [map_remove] at h; cases h; cases he
  | .MapEntry x w :: xs, ys, h, e, he => by
    rw [map_remove] at h
    split at h
    · split at h
      · exact List.mem_cons_of_mem _ (map_remove_mem h e he)
      · split at h
        · rename_i zs hz
          cases h
          rcases List.mem_cons.mp he with rfl | he
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (map_remove_mem hz e he)
        · cases h
        · cases h
    · cases h
    · cases h

theorem map_put_mem {xs ys : List MapEntry} {k w : Value} (h : map_put O P n xs k w = .Ok ys) :
    ∀ e ∈ ys, e = .MapEntry k w ∨ e ∈ xs := by
  unfold map_put at h
  split at h
  · rename_i zs hz
    cases h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl rfl
    · exact .inr (map_remove_mem hz e he)
  · cases h
  · cases h

theorem map_get_mem' (hO : O.Sound) {k d r : Value} :
    ∀ {xs : List MapEntry}, O.map_get P n xs k d = .Ok r → r = d ∨ ∃ x, MapEntry.MapEntry x r ∈ xs
  | [], h => by rw [hO.map_get] at h; cases h; exact .inl rfl
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · rcases map_get_mem' hO h with h | ⟨y, hy⟩
        · exact .inl h
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy⟩
    · cases h
    · cases h

theorem fconstruct_inv {A : Asm} {G : Graph} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {v : Value} (h : fconstructA A G O P n env c tps vs = .Ok v) : ∃ tps', v = .ADTV c tps' vs := by
  unfold fconstructA at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h

theorem bind_all_mem : ∀ {xs : List Id} {vs : List Value} {bs : List Binding}, bind_all xs vs = .Ok bs →
    ∀ x v, lookup_var bs x = .Ok v → v ∈ vs
  | [], [], bs, h, x, v, hv => by rw [bind_all] at h; cases h; simp [lookup_var] at hv
  | [], _ :: _, _, h, _, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _, _ => by simp [bind_all] at h
  | y :: xs, w :: vs, bs, h, x, v, hv => by
    rw [bind_all] at h
    split at h
    · rename_i rest hr
      cases h
      rw [lookup_var] at hv
      split at hv
      · cases hv; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (bind_all_mem hr x v hv)
    · cases h
    · cases h

theorem lookup_filter_ne {x y : Id} : ∀ {Γ : List (Id × Ty)},
    (Γ.filter (·.1 != x)).lookup y = if y = x then none else Γ.lookup y
  | [] => by simp
  | (z, T) :: Γ => by
    by_cases hz : z = x
    · subst hz
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [lookup_filter_ne]
      by_cases hy : y = z
      · simp [hy]
      · simp [hy, List.lookup, beq_false_of_ne hy]
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, hz, not_false_eq_true, ↓reduceIte, List.lookup]
      rw [lookup_filter_ne]
      by_cases hy : y = x
      · subst hy; simp [beq_false_of_ne (Ne.symm hz)]
      · simp [hy]

end Inv

/-! ## Evaluation gives own values -/

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {qs : List ClassSig} {N : List Id}

variable (G O P D S qs N) in
/-- The calls with `n` fuel of the functions of `S` that aren't predicates, to arguments of their types,
give own values, where the arguments are own and the function isn't of `N`, or it is a class function of `qs`. -/
def CallOwn (n : Int) : Prop :=
  ∀ s ∈ S, s.prop = false → ∀ tenv vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    (qs.any (·.g == s.name) = true ∨ N.contains s.name = false ∧ ∀ w ∈ vs, Own G O P D qs w) →
    fcall G O P n s.name [] tenv vs = .Ok v → Own G O P D qs v

variable (G O P D S qs N) in
/-- What the graph answers: own values, for the class functions of `qs` on any argument of their type,
which it answers, and for the other functions of `S`, but for those of `N`, on own arguments. -/
def GraphOwn : Prop :=
  (∀ s ∈ S, s.prop = false → ∀ g, G s.name = some g → ∀ vs v,
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    (qs.any (·.g == s.name) = true ∨ N.contains s.name = false ∧ ∀ w ∈ vs, Own G O P D qs w) → g vs = .Ok v → Own G O P D qs v) ∧
  ∀ s ∈ S, qs.any (·.g == s.name) = true → G s.name ≠ none

variable (G O P D S qs N) in
/-- The values of `e` are own, where the variables have values of their types in `Γ`, and are own. -/
def OwnEv (n : Int) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ k Δ env v, ownB D S qs N k Δ e = true → EnvTy D Γ env → EnvTy D Δ env →
    EnvOwn G O P D qs env → feval G O P n env e = .Ok v → Own G O P D qs v

theorem envTy_bind {Γ : List (Id × Ty)} {env : Env} {x : Id} {T : Ty} {w : Value} (hE : EnvTy D Γ env)
    (hw : HasV D w T) : EnvTy D ((x, T) :: Γ) (env_bind env x w) := by
  intro y U hy u hu
  rw [lookup_env_bind] at hu
  by_cases h : y = x
  · subst h
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hy
    simp only [↓reduceIte, Result.Ok.injEq] at hu
    subst hy; subst hu; exact hw
  · simp only [List.lookup, beq_false_of_ne h] at hy
    simp only [h, ↓reduceIte] at hu
    exact hE y U hy u hu

theorem envOwn_bind {env : Env} {x : Id} {w : Value} (hE : EnvOwn G O P D qs env)
    (hw : Own G O P D qs w) : EnvOwn G O P D qs (env_bind env x w) := by
  intro y u hu
  rw [lookup_env_bind] at hu
  split at hu
  · cases hu; exact hw
  · exact hE y u hu

theorem envTy_filter {Γ : List (Id × Ty)} {env : Env} {x : Id} {w : Value} (hE : EnvTy D Γ env) :
    EnvTy D (Γ.filter (·.1 != x)) (env_bind env x w) := by
  intro y U hy u hu
  rw [lookup_filter_ne] at hy
  split at hy
  · cases hy
  · next h =>
    rw [lookup_env_bind] at hu
    simp only [h, ↓reduceIte] at hu
    exact hE y U hy u hu

theorem mem_zip_of_mem {α β : Type} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, h => by cases h
  | _ :: _, [], hl, _, _ => by simp at hl
  | a :: xs, b :: ys, hl, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b, List.mem_cons_self⟩
    · obtain ⟨y, hy⟩ := mem_zip_of_mem (by simpa using hl) x h
      exact ⟨y, List.mem_cons_of_mem _ hy⟩

section Eval
variable [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P) {n : Int}
  (hct : CallTy G O P D S n)
include hO hty hS hPD hct

theorem own_freeB {Δ : List (Id × Ty)} {e : Expr} {env : Env} {v : Value} (hc : freeB D S qs Δ e = true)
    (hΔ : EnvTy D Δ env) (he : feval G O P n env e = .Ok v) : Own G O P D qs v := by
  simp only [freeB, Bool.and_eq_true] at hc
  obtain ⟨hD, hc⟩ := hc
  split at hc
  · next k hk =>
    have ht := infer_sound (dataOk_of_check hD) (foData_of_check hD) S Δ e k hk
    exact own_of_qFree hc (ev hO hty hS hPD hct ht env v hΔ he).1
  · cases hc

theorem envTy_letCtx {Δ : List (Id × Ty)} {env : Env} {x : Id} {a : Expr} {w : Value}
    (hΔ : EnvTy D Δ env) (ha : feval G O P n env a = .Ok w) :
    EnvTy D (letCtx D S Δ x a) (env_bind env x w) := by
  unfold letCtx
  split
  · next k hD hk =>
    have ht := infer_sound (dataOk_of_check hD) (foData_of_check hD) S Δ a k hk
    exact envTy_bind hΔ (ev hO hty hS hPD hct ht env w hΔ ha).1
  · exact envTy_filter hΔ

/-- A value of a type without datatypes is own. -/
theorem own_sub {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T)
    (ih : tyIn [] T = false → OwnEv G O P D S qs N n Γ e) : OwnEv G O P D S qs N n Γ e := by
  cases hT : tyIn [] T
  · exact ih hT
  · intro k Δ env v _ hE _ _ he
    exact own_of_tyIn (F := []) (by simp [freeClosed]) _ v T (Nat.lt_succ_self _)
      (ev hO hty hS hPD hct h env v hE he).1 hT

omit hO hty hS hPD hct in
theorem own_list {Γ Δ : List (Id × Ty)} {k : Nat} {env : Env} (hE : EnvTy D Γ env) (hΔ : EnvTy D Δ env)
    (hEo : EnvOwn G O P D qs env) :
    ∀ {args : List Expr}, (∀ a ∈ args, OwnEv G O P D S qs N n Γ a) → args.all (ownB D S qs N k Δ) = true →
      ∀ {vs : List Value}, feval_list G O P n env args = .Ok vs → ∀ w ∈ vs, Own G O P D qs w
  | [], _, _, vs, h, w, hw => by rw [feval_listA] at h; cases h; cases hw
  | a :: args, hall, hc, vs, h, w, hw => by
    rw [feval_listA] at h
    ok_split h
    rename_i u hu
    ok_split h
    rename_i us hus
    cases h
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hall _ List.mem_cons_self k Δ env _ hc.1 hE hΔ hEo hu
    · exact own_list hE hΔ hEo (fun a ha => hall a (List.mem_cons_of_mem _ ha)) hc.2 hus w hw

set_option maxHeartbeats 1000000 in
/-- The own values of an expression that passes the check, by induction on its typing, given the calls. -/
theorem own_core (hco : CallOwn G O P D S qs N n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : tyIn [] T = false → OwnEv G O P D S qs N n Γ e := by
  induction h with
  | var hx _ =>
    intro _ k Δ env v _ _ _ hEo he
    rw [fevalA] at he
    exact hEo _ _ he
  | ite _ ha hb _ iha ihb =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hca, hcb⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    split at he
    · exact iha hT k Δ env v hca hE hΔ hEo he
    · exact ihb hT k Δ env v hcb hE hΔ hEo he
  | @invoke Γ s args hs hl hargs hp ih =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    have hmem := (findSig_spec hs).1
    have hvsT := (ev_list hE _ _ vs (by simpa using hl)
      (fun p hp => ev hO hty hS hPD hct (hargs p hp)) hvs).1
    refine hco _ hmem hp _ vs v hvsT ?_ he
    rcases hc with hc | hc
    · exact .inl hc
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hcN, hc⟩ := hc
      refine .inr ⟨hcN, own_list hE hΔ hEo (fun a ha => ?_) hc hvs⟩
      obtain ⟨U, hU⟩ := mem_zip_of_mem (ys := s.params.map Prod.snd) (by simpa using hl) a ha
      exact own_sub hO hty hS hPD hct (hargs (a, U) hU) (ih (a, U) hU)
  | app =>
    intro _ k Δ env v hc _ hΔ _ he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_false] at hc
    exact own_freeB hO hty hS hPD hct hc hΔ he
  | assume _ hb _ ihb =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    split at he
    · exact ihb hT k Δ env v hc hE hΔ hEo he
    · cases he
  | letIn _ _ hv hb ihv ihb =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hcv, hcb⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i w hw
    have hwT := (ev hO hty hS hPD hct hv env w hE hw).1
    have hwo := own_sub hO hty hS hPD hct hv ihv k Δ env w hcv hE hΔ hEo hw
    exact ihb hT k _ _ v hcb (envTy_bind hE hwT) (envTy_letCtx hO hty hS hPD hct hΔ hw)
      (envOwn_bind hEo hwo) he
  | @adt Γ c d i fs args hc' hl hargs ih =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hnq, hall⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    obtain ⟨tps', rfl⟩ := fconstruct_inv he
    refine .adt (fun q hq e => ?_) (fun _ w hw => own_list hE hΔ hEo (fun a ha => ?_) hall hvs w hw)
    · have := List.all_eq_true.mp hnq q hq
      simp [e] at this
    · obtain ⟨U, hU⟩ := mem_zip_of_mem (ys := fs.map Prod.snd) (by simpa using hl) a ha
      exact own_sub hO hty hS hPD hct (hargs (a, U) hU) (ih (a, U) hU)
  | @sel Γ a x d i j T' hx ha iha =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true, hx] at hc
    rcases hc with hc | ⟨hd, hca⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i w hw
    have hwo := iha (by simp [tyIn]) k Δ env w hca hE hΔ hEo hw
    obtain ⟨c', vs', d', i', fs', rfl, hc', hd', -⟩ := hasV_data (ev hO hty hS hPD hct ha env w hE hw).1
    simp only [Graph.Reads.sel] at he
    ok_split he
    have hv := select_field_mem he
    cases hwo with
    | adt _ h2 => exact h2 (ne_of_notQuot hd hc' hd') v hv
  | tupSel ha _ _ iha =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i w hw
    have hwo := own_sub hO hty hS hPD hct ha iha k Δ env w hc hE hΔ hEo hw
    split at he
    · cases hwo with
      | tuple h => exact h v (nth_mem he)
    · cases he
  | tuple _ hl hes ih =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    cases he
    refine .tuple (own_list hE hΔ hEo (fun a ha => ?_) hc hvs)
    obtain ⟨U, hU⟩ := mem_zip_of_mem (by simpa using hl) a ha
    exact own_sub hO hty hS hPD hct (hes _ hU) (ih _ hU)
  | setEmpty _ =>
    intro hT k Δ env v hc hE hΔ hEo he
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    ok_split he
    rename_i xs hxs
    cases he
    rw [feval_listA] at hvs
    cases hvs
    exact .set fun w hw => by
      rcases set_insert_all_mem' hxs w hw with h | h <;> cases h
  | setOne ha _ iha =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    ok_split he
    rename_i xs hxs
    cases he
    have hvo := own_list hE hΔ hEo (fun a' ha' => by
      cases List.mem_singleton.mp ha'
      exact own_sub hO hty hS hPD hct ha iha) hc hvs
    exact .set fun w hw => by
      rcases set_insert_all_mem' hxs w hw with h | h
      · exact hvo w h
      · cases h
  | setAdd hs ha _ ihs iha =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hcs, hca⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i w hw
    ok_split he
    rename_i ys hys
    cases he
    have hs'' := eval_set_ok hs'
    have hso := own_sub hO hty hS hPD hct hs ihs k Δ env sv hcs hE hΔ hEo hs''
    have hwo := own_sub hO hty hS hPD hct ha iha k Δ env w hca hE hΔ hEo hw
    obtain ⟨B, xs, rfl, -⟩ := hasV_set (ev hO hty hS hPD hct hs env sv hE hs'').1
    cases hso with
    | set h =>
    exact .set fun u hu => (set_insert_mem' hys u hu).elim (fun e => e ▸ hwo) (h u)
  | setUnion hs hu _ ihs ihu =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hcs, hcu⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i ys hys
    cases he
    have hs'' := eval_set_ok hs'
    have hu'' := eval_set_ok hu'
    have hso := own_sub hO hty hS hPD hct hs ihs k Δ env sv hcs hE hΔ hEo hs''
    have huo := own_sub hO hty hS hPD hct hu ihu k Δ env uv hcu hE hΔ hEo hu''
    obtain ⟨B, xs, rfl, -⟩ := hasV_set (ev hO hty hS hPD hct hs env sv hE hs'').1
    obtain ⟨B', xs', rfl, -⟩ := hasV_set (ev hO hty hS hPD hct hu env uv hE hu'').1
    cases hso with
    | set h =>
    cases huo with
    | set h' =>
    exact .set fun z hz => (set_insert_all_mem' hys z hz).elim (h' z) (h z)
  | setInter hs hu _ ihs ihu =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hcs, -⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i ys hys
    cases he
    have hs'' := eval_set_ok hs'
    have hso := own_sub hO hty hS hPD hct hs ihs k Δ env sv hcs hE hΔ hEo hs''
    obtain ⟨B, xs, rfl, -⟩ := hasV_set (ev hO hty hS hPD hct hs env sv hE hs'').1
    cases hso with
    | set h =>
    exact .set fun z hz => h z (set_filter_mem' hys z hz)
  | setDiff hs hu _ ihs ihu =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hcs, -⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i ys hys
    cases he
    have hs'' := eval_set_ok hs'
    have hso := own_sub hO hty hS hPD hct hs ihs k Δ env sv hcs hE hΔ hEo hs''
    obtain ⟨B, xs, rfl, -⟩ := hasV_set (ev hO hty hS hPD hct hs env sv hE hs'').1
    cases hso with
    | set h =>
    exact .set fun z hz => h z (set_filter_mem' hys z hz)
  | mapApply hm hk ihm ihk =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i mv hm'
    ok_split he
    rename_i kv hk'
    have hmo := own_sub hO hty hS hPD hct hm ihm k Δ env mv hc hE hΔ hEo hm'
    split at he
    · cases hmo with
      | map _ hvs hd =>
      rcases map_get_mem' hO he with rfl | ⟨x, hx⟩
      · exact hd
      · exact hvs x v hx
    · cases he
  | mapUpdated hm hk hw ihm ihk ihw =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨⟨hcm, hck⟩, hcw⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i mv hm'
    ok_split he
    rename_i kv hk'
    ok_split he
    rename_i wv hw'
    have hmo := own_sub hO hty hS hPD hct hm ihm k Δ env mv hcm hE hΔ hEo hm'
    have hko := own_sub hO hty hS hPD hct hk ihk k Δ env kv hck hE hΔ hEo hk'
    have hwo := own_sub hO hty hS hPD hct hw ihw k Δ env wv hcw hE hΔ hEo hw'
    obtain ⟨A', B', es, d, rfl, -⟩ := hasV_map (ev hO hty hS hPD hct hm env mv hE hm').1
    dsimp only at he
    ok_split he
    rename_i ys hys
    cases he
    cases hmo with
    | map hks hvs hd =>
    refine .map (fun a b hab => ?_) (fun a b hab => ?_) hd
    · rcases map_put_mem hys _ hab with e | e
      · cases e; exact hko
      · exact hks a b e
    · rcases map_put_mem hys _ hab with e | e
      · cases e; exact hwo
      · exact hvs a b e
  | assumeAll _ _ _ hb _ ihb =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    split at he
    · exact ihb hT k Δ env v hc hE hΔ hEo he
    · cases he
    · cases he
  | assumeAlls _ _ _ _ _ hb _ ihb =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    split at he
    · exact ihb hT k Δ env v hc hE hΔ hEo he
    · cases he
    · cases he
  | assumeP _ hb ihb =>
    intro hT k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    split at he
    · exact ihb hT k Δ env v hc hE hΔ hEo he
    · cases he
    · cases he
  | _ => intro hT; simp [tyIn] at hT

/-- The own values of an expression that passes the check, given the calls. -/
theorem own_ev (hco : CallOwn G O P D S qs N n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : OwnEv G O P D S qs N n Γ e :=
  own_sub hO hty hS hPD hct h (own_core hO hty hS hPD hct hco h)

/-- The checks of the refinements of the result of a body keep its own values. -/
theorem own_wrap {Γ : List (Id × Ty)} : ∀ (ws : List (Id × Expr)) {b : Expr},
    OwnEv G O P D S qs N n Γ b → OwnEv G O P D S qs N n Γ (wrapRefs ws b)
  | [], _, h => h
  | (y, p) :: ws, b, h => by
    refine own_wrap ws (b := .Let y b (refCheck p (.Variable y))) ?_
    intro k Δ env v hc hE hΔ hEo he
    cases k with
    | zero => simp [ownB] at hc
    | succ k =>
    simp only [ownB, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hcb, -⟩
    · exact own_freeB hO hty hS hPD hct hc hΔ he
    rw [fevalA] at he
    ok_split he
    rename_i w hw
    have hwo := h k Δ env w hcb hE hΔ hEo hw
    have hy : feval G O P n (env_bind env y w) (.Variable y) = .Ok w := by
      rw [fevalA, lookup_env_bind]; simp
    unfold refCheck at he
    split at he
    · rw [fevalA] at he
      split at he
      · rw [hy] at he; cases he; exact hwo
      · cases he
      · cases he
    · rw [fevalA] at he
      ok_split he
      split at he
      · rw [hy] at he; cases he; exact hwo
      · cases he

end Eval

/-- **The calls on own arguments give own values**, with any fuel, where the bodies of the functions
pass the check and the graph answers own values. -/
theorem call_own [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {K : Nat}
    (hB : ownProgB D S qs N K P = true) (hG : GraphOwn G O P D S qs N) :
    ∀ (k : Nat) (n : Int), n.toNat = k → CallOwn G O P D S qs N n
  | 0, n, hn => by
    intro s _ _ tenv vs v _ _ hc
    rw [fcall_zero (by omega)] at hc
    cases hc
  | k + 1, n, hn => by
    have ih := call_own hO hty hS hP hB hG k (n - 1) (by omega)
    have hct := call_ty' hO hty hS hP (n - 1)
    intro s hs hp tenv vs v hvs hown hc
    have hn' : ¬n ≤ 0 := by omega
    rcases hP.np hs hp with ⟨-, ⟨ws, body, hbody, hbty⟩ | ⟨g, hg, -⟩ | hfl⟩ | ha
    · have hcls : N.contains s.name = false ∧ ∀ w ∈ vs, Own G O P D qs w := hown.resolve_left fun h => hG.2 s hs h hbody.1
      have hck : ownB D S qs N K s.params (wrapRefs ws body) = true := by
        have h1 := List.all_eq_true.mp hB s hs
        simp only [hp, hcls.1, Bool.false_or, ownFnB] at h1
        obtain ⟨-, hl⟩ := hbody
        cases P with
        | Program fs _ _ _ _ _ =>
        simp only at hl h1
        rw [hl] at h1
        exact h1
      rw [fcall_bodyW hbody hn'] at hc
      ok_split hc
      rename_i bs hbs
      have hE : EnvTy D s.params (Env.Env (bind_types [] [] tenv) bs) := by
        intro x T hx w hw
        obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
        rw [lookup_var_det hw hu]; exact huT
      have hEo : EnvOwn G O P D qs (Env.Env (bind_types [] [] tenv) bs) := fun x w hw =>
        hcls.2 w (bind_all_mem hbs x w hw)
      exact own_wrap hO hty hS hP.data hct ws (own_ev hO hty hS hP.data hct ih hbty) K _ _ v hck hE hE
        hEo hc
    · rw [fcall_graph hg hn'] at hc
      exact hG.1 s hs hp g hg vs v hvs hown hc
    · exact absurd hc (hfl.no_call _ _ _ _)
    · exact absurd hc (ha.no_call _ _ _ _)

/-! ## Calls whose results are of a quotient -/

/-- An own value of the datatype of a quotient is its own class. -/
theorem classOf_of_own {q : ClassSig} (hq : q ∈ qs) (hok : ClassOk G O P D q) {v : Value}
    (hv : HasV D v (.ADTType q.d [])) (ho : Own G O P D qs v) : ClassOf G O P D q v v := by
  obtain ⟨x, rfl⟩ := hok.shape v hv
  cases ho with
  | adt h1 _ => exact h1 q hq rfl

/-- A value of the datatype of a quotient that is its own class is own, where no other quotient of `qs`
has its constructor. -/
theorem own_of_classOf {q : ClassSig} (hq : q ∈ qs) (hcoh : ∀ q' ∈ qs, q'.c = q.c → q' = q)
    (hok : ClassOk G O P D q) {v : Value} (hv : HasV D v (.ADTType q.d []))
    (hcl : ClassOf G O P D q v v) : Own G O P D qs v := by
  obtain ⟨x, rfl⟩ := hok.shape v hv
  exact .adt (fun q' hq' e => by rw [hcoh q' hq' e]; exact hcl) fun h => absurd rfl (h q hq)

/-- The class function of a full quotient, which the graph answers, gives classes that are their own:
the graph answers the same SMT value on arguments that are (`GraphTy`). -/
theorem classOf_answer {q : ClassSig} (hok : ClassOk G O P D q) (hfull : q.full = true) {s : Sig}
    (hsn : s.name = q.g) {g : List Value → Result Value} (hg : G s.name = some g) (hgT : GraphTy G D s)
    (hps : s.params.map Prod.snd = [.ADTType q.d []]) (hret : s.ret = .ADTType q.d []) {v w : Value}
    (hv : HasV D v (.ADTType q.d [])) (h : g [v] = .Ok w) :
    ClassOf G O P D q w w ∧ HasV D w (.ADTType q.d []) := by
  obtain ⟨g', hg', hgt⟩ := hgT
  rw [hg] at hg'
  cases hg'
  have hpv : ∀ {u}, HasV D u (.ADTType q.d []) → List.Forall₂ (HasV D) [u] (s.params.map Prod.snd) := by
    intro u hu; rw [hps]; exact .cons hu .nil
  have hwT : HasV D w (.ADTType q.d []) := hret ▸ (hgt [v] w (hpv hv) h).1
  have fcall_eq : ∀ m u r, fcall G O P m q.g [] [] [u] = .Ok r → g [u] = .Ok r := by
    intro m u r hr
    by_cases h0 : m ≤ 0
    · rw [fcall_zero h0] at hr; cases hr
    · rw [← hsn, fcall_graph hg h0] at hr; exact hr
  obtain ⟨w0, ⟨n1, a, ha, -, ea⟩, hw0T, ⟨n2, b, hb, -, eb⟩⟩ := hok.total hfull v hv
  have ha' := fcall_eq _ _ _ ha
  rw [h] at ha'
  cases ha'
  obtain ⟨-, ⟨n3, c, hc, hcT, -⟩, -, -⟩ := hok.total hfull w hwT
  have hcong := (hgt [w] c (hpv hwT) (fcall_eq _ _ _ hc)).2 [w0] b (hpv hw0T) (by simp [ea])
    (fcall_eq _ _ _ hb)
  exact ⟨⟨n3, c, hc, hcT, by rw [hcong, eb, ea]⟩, hwT⟩

/-- An argument of the datatype of a full quotient whose SMT value is that of an item is own. -/
theorem own_of_item {q : ClassSig} {k : ClassShape} (hq : q ∈ qs) (hcoh : ∀ q' ∈ qs, q'.c = q.c → q' = q)
    (hk : classShape D S q = some k) (hok : ClassOk G O P D q) (hfull : q.full = true) {M : SmtModel}
    (hC : ∀ m, CallsOk G O P D S m M) {u x : SmtTerm} (hit : ItemOk G O P D q M (u, x)) {w : Value}
    (hw : HasV D w (.ADTType q.d [])) (hu : __smtx_model_eval M u = trV D w) : Own G O P D qs w := by
  obtain ⟨-, -, -, hg, hgn, hgp, hgs, -⟩ := classShape_spec hk
  obtain ⟨-, w0, -, -, hw0, ⟨n0, w2, hn0, -, e2⟩, he0, -⟩ := hit
  obtain ⟨-, ⟨n1, w1, hn1, hw1, -⟩, -, -⟩ := hok.total hfull w hw
  have a1 := (hC n1).1 k.sg hg hgp [] [w] w1 (by rw [hgs]; exact .cons hw .nil) (by rw [hgn]; exact hn1)
  have a2 := (hC n0).1 k.sg hg hgp [] [w0] w2 (by rw [hgs]; exact .cons hw0 .nil)
    (by rw [hgn]; exact hn0)
  simp only [List.map_cons, List.map_nil] at a1 a2
  have htr : trV D w = trV D w0 := by rw [← hu]; exact he0
  rw [htr, a2] at a1
  exact own_of_classOf hq hcoh hok hw ⟨n1, w1, hn1, hw1, by rw [← a1, e2, htr]⟩

/-- **A call of a function whose result is of a quotient is an item**: its value, at own arguments, is its
own class, and the selection of its field is the representation of the construction. -/
theorem itemOk_of_called [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {K : Nat} (hB : ownProgB D S qs N K P = true) (hG : GraphOwn G O P D S qs N) {q : ClassSig}
    {k : ClassShape} (hq : q ∈ qs) (hk : classShape D S q = some k) (hok : ClassOk G O P D q)
    {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) {t : SmtTerm} (ht : Called G O P D S M t)
    (hsig : ∀ s ∈ S, ∀ us vs, t = spine (.UConst (nm s.name) (s.toDef D).ty) us →
      us.map (__smtx_model_eval M) = vs.map (trV D) → List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      s.ret = .ADTType q.d [] ∧ s.app = false ∧ N.contains s.name = false ∧ ∀ w ∈ vs, Own G O P D qs w) :
    ItemOk G O P D q M (t, k.sel t) := by
  obtain ⟨s, hs, us, vs, rfl, hus, hvs, n, v, hres⟩ := ht
  obtain ⟨hret, happ, hN, hown⟩ := hsig s hs us vs rfl hus hvs
  rcases hres with ⟨hp, hcall⟩ | ⟨ha, -⟩
  swap
  · rw [happ] at ha; cases ha
  have hvT : HasV D v (.ADTType q.d []) := hret ▸ (call_ty' hO hty hS hP n).1 s hs hp [] vs v hvs hcall
  have hvo := call_own hO hty hS hP hB hG _ n rfl s hs hp [] vs v hvs (.inr ⟨hN, hown⟩) hcall
  have hcl := classOf_of_own hq hok hvT hvo
  have hM : __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef D).ty) us) = trV D v := by
    rw [eval_spine M _ _ rfl, hus]
    exact (hC n).1 s hs hp [] vs v hvs hcall
  obtain ⟨fx, hc, -, -, -, -, -, -, -, -, hD, -, -⟩ := classShape_spec hk
  obtain ⟨x, rfl⟩ := hok.shape v hvT
  exact ⟨x, _, hvT, hcl, hvT, hcl, hM, eval_sel1 (dataOk_of_check hD) hc hM⟩

end Sound

end Inox.Certify
