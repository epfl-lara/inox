/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Encoded
import Inox.FMono

/-!
# What the lowering to SMT-LIB makes of an expression

The query of `Inox/Reached.lean` is read back from the terms of Logos (`back`), which aren't
the expressions of the input: their symbols have other names, their constructors and their
fields too, an error is an assumption that fails, and a sum or a product of two integers has
a trailing `+ 0` or `* 1`, as Logos reads the sums and the products of SMT-LIB. An expression
of the input relates to what it is lowered to (`Lowers`) up to these, and where an expression
of the input evaluates to a value, the expression that it is lowered to evaluates with as much
fuel or more to the same value up to the names of its constructors (`lowers_eval`), in a program
whose functions are what those of the input are lowered to (`Funs`) and whose constructors are
those of the input (`Ctors`). The lowered program is evaluated with a graph (`feval G`) that
answers no call of these functions.

The relation is of first-order expressions over integers, other primitive values and values
of datatypes, with calls of functions, whose type parameters it ignores, as those that they are
lowered to have none, lets, which the lowering inlines or drops, and universal quantifiers over
the integers or the Booleans, whose instances the fuel of `lowers_eval` evaluates whatever the
value of the parameter: no lambdas yet. A
construction of a sort with an invariant is lowered to the assumption of the invariant of its
arguments (`instInv`), where its body doesn't depend on the fuel or the types. A signed
bit-vector may be lowered to the signed view of an unsigned one, as Logos reads bit-vectors,
whose unsigned view is then the unsigned one (`toUnsigned`), and an operation on signed
bit-vectors to the signed view of the operation on their unsigned views (`bvArm`). A
bit-vector of a width, whose bits are below `2 ^ w`, is the operation on it and the neutral
element that Logos puts last in `bvadd`, `bvmul`, `bvand`, `bvor` and `bvxor` (`bvWArm`). It follows the kinds of the
values, so that a field of a value of a datatype is known to be an integer where the field is
of the integers and the value is a construction of fields of their kinds (`Has`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

section Calls
variable {G : Graph} {O : Oracle}

theorem fcall_inv {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (hc : fcall G O Q fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      feval G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  have h : lookup_fun fns f = .Ok (.FunDef f tparams params body) := h
  rw [fcall] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf), hG] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

theorem fcall_fun {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel)
    (tps : List Ty) (tenv : List TypeBinding) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    fcall G O Q fuel f tps tenv vs =
      feval G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  have h : lookup_fun fns f = .Ok (.FunDef f tparams params body) := h
  rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hG]
  simp only [h, hbs]

theorem eval_tuple_inv {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : feval G O Q fuel env (.Tuple es) = .Ok (.TupleV vs)) :
    feval_list G O Q fuel env es = .Ok vs := by
  simp only [feval] at h
  split at h
  · next ws hws => cases h; exact hws
  · cases h
  · cases h

theorem eval_bool_ok {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_bool G O Q fuel env e = .Ok b) : feval G O Q fuel env e = .Ok (.BoolV b) := by
  rw [feval_bool] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem feval_and_bool {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {v : Value}, feval_and G O Q fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], _, h => by rw [feval_and] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, _, h => by
    rw [feval_and] at h
    split at h
    · split at h
      · exact feval_and_bool es h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem feval_or_bool {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {v : Value}, feval_or G O Q fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], _, h => by rw [feval_or] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, _, h => by
    rw [feval_or] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact feval_or_bool es h
    · cases h
    · cases h

/-- Expressions whose values are Booleans, by their heads: conjunctions, disjunctions, negations
and Boolean literals. -/
def boolHead : Expr → Bool
  | .And _ | .Or _ | .Not _ | .BooleanLiteral _ => true
  | _ => false

theorem boolHead_bool {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hh : boolHead e = true) (h : feval G O Q fuel env e = .Ok v) : ∃ b, v = .BoolV b := by
  cases e with
  | And es => simp only [feval] at h; exact feval_and_bool _ h
  | Or es => simp only [feval] at h; exact feval_or_bool _ h
  | Not a => obtain ⟨b, -, rfl⟩ := not_ok' h; exact ⟨_, rfl⟩
  | BooleanLiteral b => simp only [feval] at h; cases h; exact ⟨_, rfl⟩
  | _ => simp [boolHead] at hh
where
  not_ok' {e : Expr} {v : Value} (h : feval G O Q fuel env (.Not e) = .Ok v) :
      ∃ b, feval G O Q fuel env e = .Ok (.BoolV b) ∧ v = .BoolV (!b) := by
    simp only [feval] at h
    split at h
    · next b hb => cases h; exact ⟨b, eval_bool_ok hb, rfl⟩
    · cases h
    · cases h

theorem fapply_closure {Q : Program} {fuel : Int} {w : Value} {vs : List Value} {v : Value}
    (h : fapply G O Q fuel w vs = .Ok v) :
    0 < fuel ∧ ∃ ps b e, w = .ClosureV ps b e := by
  cases w with
  | ClosureV ps b e =>
    cases e with
    | Env tys vars =>
    refine ⟨?_, ps, b, _, rfl⟩
    rw [fapply] at h
    split at h
    · cases h
    · omega
  | _ => simp [fapply] at h

theorem zip_lookup_eval {Q : Program} {fuel : Int} {env : Env} :
    ∀ (ps : List Id) (es : List Expr) {vs : List Value} {bs : List Binding},
      feval_list G O Q fuel env es = .Ok vs → bind_all ps vs = .Ok bs → ∀ p e,
        (ps.zip es).lookup p = some e → ∃ w, lookup_var bs p = .Ok w ∧
          feval G O Q fuel env e = .Ok w
  | [], _, _, _, _, _, p, e, h => by simp at h
  | _ :: _, [], _, _, _, _, p, e, h => by simp at h
  | q :: ps, a :: es, vs, bs, hl, hb, p, e, h => by
    rw [feval_list] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [bind_all] at hb
        split at hb
        · next rest hrest =>
          cases hb
          by_cases hpq : p = q
          · subst hpq
            simp at h
            subst h
            exact ⟨w, by simp [lookup_var], hw⟩
          · rw [List.zip_cons_cons, List.lookup, beq_false_of_ne hpq] at h
            obtain ⟨w', h1, h2⟩ := zip_lookup_eval ps es hws hrest p e h
            exact ⟨w', by simp [lookup_var, hpq, h1], h2⟩
        all_goals cases hb
      all_goals cases hl
    all_goals cases hl

/-- The expression at the position `i` of `es`, from 1, as `nth` finds a value. -/
def nthE : List Expr → Int → Option Expr
  | [], _ => none
  | e :: es, i => if i = 1 then some e else nthE es (i - 1)

theorem nth_eval {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {vs : List Value} {i : Int} {e : Expr} {v : Value},
      feval_list G O Q fuel env es = .Ok vs → nthE es i = some e → nth vs i = .Ok v →
        feval G O Q fuel env e = .Ok v
  | [], _, _, _, _, _, he, _ => by simp [nthE] at he
  | a :: es, vs, i, e, v, hl, he, hn => by
    rw [feval_list] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [nthE] at he
        rw [nth] at hn
        by_cases hi : i = 1
        · simp only [hi, ↓reduceIte, Option.some.injEq, ↓reduceDIte, Result.Ok.injEq] at he hn
          subst he; subst hn; exact hw
        · simp only [hi, ↓reduceIte, ↓reduceDIte] at he hn
          exact nth_eval es hws he hn
      all_goals cases hl
    all_goals cases hl

end Calls

mutual
/-- A type without type parameters, which resolves to itself in any environment. -/
def closedTy : Ty → Bool
  | .TypeParameter _ => false
  | .TupleType ts => closedTys ts
  | .SetType u | .BagType u => closedTy u
  | .MapType u w => closedTy u && closedTy w
  | .FunctionType ts u => closedTys ts && closedTy u
  | .ADTType _ ts => closedTys ts
  | .RefinementType _ u _ => closedTy u
  | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
/-- `closedTy` of each type. -/
def closedTys : List Ty → Bool
  | [] => true
  | t :: ts => closedTy t && closedTys ts
end

mutual
theorem resolve_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {t : Ty}, closedTy t = true → O.resolve tenv t = t
  | .TypeParameter _, h => by simp [closedTy] at h
  | .TupleType ts, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_all_closed hO tenv h]
  | .SetType u, h => by rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .BagType u, h => by rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .MapType u w, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy, Bool.and_eq_true] at h
    rw [resolve_closed hO tenv h.1, resolve_closed hO tenv h.2]
  | .FunctionType ts u, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy, Bool.and_eq_true] at h
    rw [resolve_all_closed hO tenv h.1, resolve_closed hO tenv h.2]
  | .ADTType _ ts, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_all_closed hO tenv h]
  | .RefinementType _ u _, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .PiType _ _, h => by simp [closedTy] at h
  | .SigmaType _ _, h => by simp [closedTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]
theorem resolve_all_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {ts : List Ty}, closedTys ts = true → O.resolve_all tenv ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]; dsimp only; rw [resolve_closed hO tenv h.1, resolve_all_closed hO tenv h.2]
end

/-- The kinds of the elements of sets and of the keys and the values of maps: primitive values,
values of an uninterpreted sort of the input, which are integers lowered to the
construction of the constructor `c` of a datatype that wraps them, or values of the datatype
`s`, lowered as values of datatypes are. The equality of the semantics compares those of a kind
as it compares what they are lowered to (`vh_eq`), where the equality of the datatype is kept
(`EK.ok`). -/
inductive EK where
  | prim
  | wrap (c : Id)
  | data (s : Id)
deriving DecidableEq

/-- The kinds of elements whose equality the lowering keeps: those of a datatype are of `E`. -/
def EK.ok (E : Id → Bool) : EK → Bool
  | .data s => E s
  | _ => true

/-- The kinds of elements that are lowered to keys of the merges of maps: primitive values and
wrapped integers. -/
def EK.key : EK → Bool
  | .data _ => false
  | _ => true

theorem EK.ok_of_key {E : Id → Bool} {e : EK} (h : e.key = true) : e.ok E = true := by
  cases e <;> simp_all [EK.key, EK.ok]

/-- The lists `xs` and `xs'` are related by `R`, position by position. -/
def Pw (R : Value → Value → Prop) : List Value → List Value → Prop
  | [], [] => True
  | x :: xs, x' :: xs' => R x x' ∧ Pw R xs xs'
  | _, _ => False

/-- The entries `xs` and `xs'` of maps are related position by position, their keys by `Rk` and
their values by `Rw`. -/
def PwE (Rk Rw : Value → Value → Prop) : List MapEntry → List MapEntry → Prop
  | [], [] => True
  | .MapEntry a b :: xs, .MapEntry a' b' :: xs' => Rk a a' ∧ Rw b b' ∧ PwE Rk Rw xs xs'
  | _, _ => False

/-- The kinds of values that the relation follows: integers, which a trailing `+ 0` keeps,
primitive values, whose equality is that of the values whatever the program, any value,
tuples, of the arguments of calls, values of the datatype `s`, whose fields are of their
kinds, codes of the function values whose applications call `g`, values of an
uninterpreted sort of the input, which are integers lowered to the construction of the
constructor `c` of a datatype that wraps them, and sets and maps of elements of the kinds of
`EK`. -/
inductive LK where
  | int
  | prim
  | any
  | tuple (ks : List LK)
  | data (s : Id)
  | code (g : Id)
  | wrap (c : Id)
  /-- the Booleans -/
  | bool
  /-- sets of elements of the kind `e` -/
  | set (e : EK)
  /-- maps of keys of the kind `k` to values of the kind `w` -/
  | map (k w : EK)
  /-- sets of elements of the kind `e`, related to what they are lowered to by their members
  and not by the positions of their elements -/
  | mset (e : EK)
  /-- bit-vectors of the signedness `s` and of the width `w`, whose bits are below `2 ^ w` -/
  | bv (s : Bool) (w : Int)
  /-- characters, lowered to the unsigned bit-vectors of 16 bits of their codes -/
  | char
  /-- the value of the unit type, lowered to the empty tuple -/
  | unit

mutual
/-- The equality of kinds. -/
def LK.eqB : LK → LK → Bool
  | .int, .int | .prim, .prim | .any, .any | .bool, .bool | .char, .char | .unit, .unit => true
  | .tuple ks, .tuple ks' => LK.eqBs ks ks'
  | .data s, .data s' | .code s, .code s' | .wrap s, .wrap s' => s == s'
  | .set e, .set e' | .mset e, .mset e' => decide (e = e')
  | .map k w, .map k' w' => decide (k = k') && decide (w = w')
  | .bv s w, .bv s' w' => s == s' && w == w'
  | _, _ => false
/-- The equality of lists of kinds. -/
def LK.eqBs : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => LK.eqB k k' && LK.eqBs ks ks'
  | _, _ => false
end

mutual
theorem LK.eqB_eq : ∀ (a b : LK), LK.eqB a b = true → a = b
  | .int, b, h | .prim, b, h | .any, b, h | .bool, b, h | .data _, b, h | .code _, b, h
  | .wrap _, b, h | .set _, b, h | .map _ _, b, h | .mset _, b, h | .bv _ _, b, h
  | .char, b, h | .unit, b, h => by
    cases b <;> simp_all [LK.eqB]
  | .tuple ks, b, h => by
    cases b with
    | tuple ks' => rw [LK.eqBs_eq ks ks' (by simpa [LK.eqB] using h)]
    | _ => simp [LK.eqB] at h
theorem LK.eqBs_eq : ∀ (ks ks' : List LK), LK.eqBs ks ks' = true → ks = ks'
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [LK.eqBs, Bool.and_eq_true] at h
    rw [LK.eqB_eq k k' h.1, LK.eqBs_eq ks ks' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [LK.eqBs] at h
end

/-- The kind of the values of the kind `e` of elements. -/
def EK.lk : EK → LK
  | .prim => .prim
  | .wrap c => .wrap c
  | .data s => .data s

/-- The kind at the position `i` of `ks`, from 1, as `nth` finds a value. -/
def nthK : List LK → Int → Option LK
  | [], _ => none
  | k :: ks, i => if i = 1 then some k else nthK ks (i - 1)

/-- The value `v` is of the kind `k`, where the constructors of `T` construct values of their
datatypes from fields of their kinds. -/
inductive Has (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) :
    LK → Value → Prop where
  | int (n : Int) : Has T Cd .int (.IntV n)
  | prim {v : Value} (h : IsPrim v = true) : Has T Cd .prim v
  | any (v : Value) : Has T Cd .any v
  | tupleNil : Has T Cd (.tuple []) (.TupleV [])
  | tupleCons {k : LK} {ks : List LK} {v : Value} {vs : List Value} (h : Has T Cd k v)
      (hr : Has T Cd (.tuple ks) (.TupleV vs)) : Has T Cd (.tuple (k :: ks)) (.TupleV (v :: vs))
  | data {s c : Id} {tps : List Ty} {ks : List LK} {vs : List Value} (hc : T c = some (s, tps, ks))
      (h : Has T Cd (.tuple ks) (.TupleV vs)) : Has T Cd (.data s) (.ADTV c tps vs)
  | code {g : Id} {v : Value} (h : Cd g v) : Has T Cd (.code g) v
  | wrap {c : Id} (i : Int) : Has T Cd (.wrap c) (.IntV i)
  | bool (b : Bool) : Has T Cd .bool (.BoolV b)
  | set {e : EK} {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, Has T Cd e.lk x) :
      Has T Cd (.set e) (.SetV A xs)
  | map {k w : EK} {A B : Ty} {xs : List MapEntry} {d : Value}
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd w.lk b)
      (hd : Has T Cd w.lk d) : Has T Cd (.map k w) (.MapV A B xs d)
  | mset {e : EK} {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, Has T Cd e.lk x) :
      Has T Cd (.mset e) (.SetV A xs)
  | bv {s : Bool} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      Has T Cd (.bv s w) (.BVV s w x)
  | char {c : Int} (h : 0 ≤ c ∧ c < 65536) : Has T Cd .char (.CharV c)
  | unit : Has T Cd .unit .UnitV

/-- The kinds that `VK` takes as `VR`: other than tuples and uninterpreted sorts. -/
def LK.plain : LK → Bool
  | .tuple _ | .wrap _ | .set _ | .map _ _ | .mset _ | .char | .unit => false
  | _ => true

/-- The kind `k` is in the kind `k'`: a tuple of components of kinds that `VK` takes as `VR` is
of any value. -/
def Sub : LK → LK → Bool
  | .int, .int | .int, .prim | .int, .any | .prim, .prim | .prim, .any | .any, .any => true
  | .data s, .data s' => s == s'
  | .data _, .any => true
  | .code g, .code g' => g == g'
  | .code _, .any => true
  | .wrap c, .wrap c' => c == c'
  | .bool, .bool | .bool, .prim | .bool, .any => true
  | .set e, .set e' => decide (e = e')
  | .set e, .mset e' => decide (e = e')
  | .mset e, .mset e' => decide (e = e')
  | .map k w, .map k' w' => decide (k = k') && decide (w = w')
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .bv _ _, .prim | .bv _ _, .any => true
  | .char, .char | .unit, .unit => true
  | .tuple ks, .any => ks.all LK.plain
  | .tuple ks, .tuple ks' => LK.eqBs ks ks'
  | _, _ => false

theorem has_sub {T : Id → Option (Id × List Ty × List LK)} {k k' : LK} (hs : Sub k k' = true) {v : Value}
    (h : Has T Cd k v) : Has T Cd k' v := by
  cases k <;> cases k' <;> simp [Sub] at hs
  all_goals first
    | exact h
    | exact .any v
    | (cases h; exact .prim rfl)
    | (subst hs; exact h)
    | (obtain ⟨rfl, rfl⟩ := hs; exact h)
    | (subst hs; cases h with | set h => exact .mset h)
    | (obtain rfl := LK.eqBs_eq _ _ hs; exact h)

/-- What the lowering does with the names of the input: each function with the function that
it is lowered to, the kinds of its parameters and the kind of its result, each constructor
with the constructor that it is lowered to, and each field with its field. -/
structure LSig where
  funs : Id → Option (Id × List LK × LK)
  ctors : Id → Option Id
  fields : Id → Option Id
  /-- the datatype of each constructor, with the type arguments of its values, without
  refinements, and the kinds of its fields at these type arguments -/
  kinds : Id → Option (Id × List Ty × List LK) := fun _ => none
  /-- the datatype of each field, with its kind -/
  fieldKinds : Id → Option (Id × LK) := fun _ => none
  /-- the parameter of the invariant of each constructor of a sort with an invariant, its fields
  and the body of the invariant -/
  invs : Id → Option (Id × List Param × Expr) := fun _ => none
  /-- the kinds of the arguments and of the result of each function that applications of
  function values are lowered to, whose first argument is the code of the function value -/
  apps : Id → Option (List LK × LK) := fun _ => none
  /-- the uninterpreted functions of the input that calls without type arguments call, with
  the function of no parameters of Logos that gives the code of their interpretation and the
  function that applications of function values of that code call -/
  unints : Id → Option (Id × Id) := fun _ => none
  /-- the parameters and the body of each function of the input that the lowering inlines -/
  inl : Id → Option (List Id × Expr) := fun _ => none
  /-- the constructor and the datatype that wrap the integers of each type parameter -/
  wraps : Id → Option (Id × Id) := fun _ => none
  /-- the types of the type parameters in scope: those of the instance of the function whose
  body is lowered -/
  tenv : List (Id × Ty) := []
  /-- the type arguments of the one instance of each function of the input with type
  parameters that the lowering lowers at an instance -/
  finst : Id → Option (List Ty) := fun _ => none
  /-- the uninterpreted functions of the input that calls with type arguments call, with the
  type arguments of the one instance of the calls, the function of no parameters of Logos that
  gives the code of its interpretation, and the function that applications of function values of
  that code call -/
  unintsT : Id → Option (List Ty × Id × Id) := fun _ => none
  /-- the uninterpreted functions of the input without type arguments whose results are refined,
  with the parameters and the result of the refinement and the refinement, which the lowering
  assumes of their calls -/
  urefs : List (Id × List Id × Id × Expr) := []
  /-- the functions of `funs` whose bodies are lowered without assuming refinements of results
  of calls, which the lowering of these refinements calls -/
  rfuns : Id → Option (Id × List LK × LK) := fun _ => none
  /-- the functions of the lowered program that merges of maps are lowered to calls of, which
  evaluate to the merge of their arguments (`MergeOk`) -/
  merges : Id → Bool := fun _ => false
  /-- the functions of the lowered program that constant maps are lowered to calls of, which
  evaluate to the constant map of their argument (`ConstOk`) -/
  consts : Id → Bool := fun _ => false
  /-- the datatypes of the input whose values the lowering keeps the equality of: those without
  an equality of their own, of fields of the kinds of `eqKind` -/
  eqSorts : Id → Bool := fun _ => false

/-- The kinds of values whose equality the lowering keeps: integers, primitive values, Booleans
and the values of the datatypes of `E`. -/
def eqKind (E : Id → Bool) : LK → Bool
  | .int | .prim | .bool | .bv _ _ => true
  | .data s => E s
  | _ => false

/-- `S` where the types of the type parameters in scope are `Θ`. -/
def LSig.at (S : LSig) (Θ : List (Id × Ty)) : LSig := { S with tenv := Θ }

/-- `S` in the body of the function `f` of the type parameters `tparams`: where these have the
types of the instance of `f`, if the lowering lowers it at one, and no other. -/
def LSig.scope (S : LSig) (f : Id) (tparams : List Id) : LSig :=
  S.at (match S.finst f with
    | some θ => tparams.zip θ
    | none => [])

/-- `S` where the refinements of results of calls are lowered: with the functions of `rfuns`,
no refinements of results of calls assumed, and no type parameters in scope. -/
def LSig.base (S : LSig) : LSig :=
  { S with
    funs := S.rfuns, urefs := [], tenv := [], merges := fun _ => false, consts := fun _ => false }

/-- The types that are the same in all type environments: the integers and the Booleans. -/
def atomTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The type arguments `tps` are the types `θ`, the integers or the Booleans, where the type
parameters have the types `Θ`. -/
def TysAt (Θ : List (Id × Ty)) : List Ty → List Ty → Prop
  | [], [] => True
  | t :: ts, u :: us => (atomTy u = true ∧ (t = u ∨ ∃ a, t = .TypeParameter a ∧
    Θ.lookup a = some u)) ∧ TysAt Θ ts us
  | _, _ => False

/-- The type parameters have the types `Θ` in the type environment of `env`. -/
def TyOk (O : Oracle) (Θ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ a u, Θ.lookup a = some u → O.resolve (env_types env) (.TypeParameter a) = u

theorem tyOk_nil (O : Oracle) (env : Env) : TyOk O [] env := fun _ _ h => by simp at h

theorem tyOk_types {O : Oracle} {Θ : List (Id × Ty)} {env env' : Env} (h : TyOk O Θ env)
    (he : env_types env' = env_types env) : TyOk O Θ env' := fun a u hu => by
  rw [he]; exact h a u hu

theorem resolve_atom {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) {u : Ty}
    (h : atomTy u = true) : O.resolve tenv u = u := by
  cases u <;> simp [atomTy] at h <;> rw [hO.resolve]

/-- Type arguments of their types resolve to them. -/
theorem tysAt_resolve {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) : ∀ {tps θ : List Ty}, TysAt Θ tps θ →
      O.resolve_all (env_types env) tps = θ
  | [], [], _ => by rw [hO.resolve_all]
  | t :: ts, u :: us, ⟨⟨hu, h⟩, hs⟩ => by
    rw [hO.resolve_all]
    show O.resolve _ t :: O.resolve_all _ ts = u :: us
    rw [tysAt_resolve hO hT hs]
    rcases h with rfl | ⟨a, rfl, ha⟩
    · rw [resolve_atom hO _ hu]
    · rw [hT a u ha]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The type parameters of a function, where its type arguments resolve to `θ`, have the types
of `θ` in the type environment of its body. -/
theorem tyOk_bind {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {bs : List Binding} :
    ∀ {tparams : List Id} {tps θ : List Ty}, O.resolve_all tenv tps = θ →
      TyOk O (tparams.zip θ) (Env.Env (bind_types tparams tps tenv) bs)
  | [], _, _, _ => fun _ _ h => by simp at h
  | _ :: _, [], θ, h => by
    rw [hO.resolve_all] at h; subst h; intro _ _ h; simp at h
  | a :: as, t :: ts, θ, h => by
    rw [hO.resolve_all] at h; subst h
    intro b u hb
    have ih := tyOk_bind hO (bs := bs) (tparams := as) (tps := ts) (θ := O.resolve_all tenv ts) rfl
    simp only [List.zip_cons_cons, List.lookup_cons] at hb
    rw [hO.resolve]
    simp only [env_types, bind_types, lookup_type]
    by_cases hab : b = a
    · subst hab
      simp only [beq_self_eq_true, Option.some.injEq] at hb
      subst hb
      simp
    · have hb' : (b == a) = false := by simp [hab]
      rw [hb'] at hb
      have := ih b u hb
      rw [hO.resolve] at this
      simpa [env_types, hab] using this

/-- What the codes of function values stand for: the class of the function values of each
code. -/
abbrev Codes := Int → Option (Value → Prop)

mutual
/-- The value `v` of the input is the value `v'` of the lowered program up to the names of
the constructors, which are those of `K`. -/
inductive VR (K : Id → Option Id) (C : Codes) : Value → Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : VR K C v v
  | adt {c c' : Id} {tps tps' : List Ty} {vs vs' : List Value} (h : K c = some c')
      (hs : VRs K C vs vs') : VR K C (.ADTV c tps vs) (.ADTV c' tps' vs')
  | tuple {vs vs' : List Value} (hs : VRs K C vs vs') : VR K C (.TupleV vs) (.TupleV vs')
  | code {ps : List Param} {body : Expr} {env : Env} {j : Int} {B : Value → Prop}
      (h : C j = some B) (hb : B (.ClosureV ps body env)) :
      VR K C (.ClosureV ps body env) (.IntV j)
inductive VRs (K : Id → Option Id) (C : Codes) : List Value → List Value → Prop where
  | nil : VRs K C [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : VR K C v v') (hs : VRs K C vs vs') :
      VRs K C (v :: vs) (v' :: vs')
end

/-- The value `v` is of the kind `e` of elements. -/
abbrev HE (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) (e : EK)
    (v : Value) : Prop := Has T Cd e.lk v

/-- The value `v` of the input of the kind `e` is lowered to `v'`. -/
def VE (K : Id → Option Id) (C : Codes) : EK → Value → Value → Prop
  | .prim, v, v' => IsPrim v = true ∧ v' = v
  | .wrap c, v, v' => ∃ i tps, v = .IntV i ∧ v' = .ADTV c tps [.IntV i]
  | .data _, v, v' => VR K C v v'

/-- The elements `xs` of a set of the input of the kind `e` are lowered to `xs'`, position by
position. -/
abbrev VEs (K : Id → Option Id) (C : Codes) (e : EK) : List Value → List Value → Prop :=
  Pw (VE K C e)

/-- The entries `xs` of a map of the input are lowered to `xs'`, position by position, their
keys of the kind `k` and their values of the kind `w`. -/
abbrev VEntries (K : Id → Option Id) (C : Codes) (k w : EK) :
    List MapEntry → List MapEntry → Prop :=
  PwE (VE K C k) (VE K C w)

/-- The lists `xs` and `xs'` are related by `R` member by member: each of `xs` is related to one
of `xs'`, and each of `xs'` to one of `xs`. -/
def Pm (R : Value → Value → Prop) (xs xs' : List Value) : Prop :=
  (∀ x ∈ xs, ∃ x' ∈ xs', R x x') ∧ ∀ x' ∈ xs', ∃ x ∈ xs, R x x'

theorem pm_mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) {xs xs' : List Value}
    (h : Pm R xs xs') : Pm R' xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := h.1 x hx; ⟨x', hx', hR _ _ r⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := h.2 x' hx'; ⟨x, hx, hR _ _ r⟩⟩

theorem pm_cons {R : Value → Value → Prop} {v v' : Value} {xs xs' : List Value} (hv : R v v')
    (h : Pm R xs xs') : Pm R (v :: xs) (v' :: xs') := by
  refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨v', .head _, hv⟩
    · obtain ⟨y, hy, r⟩ := h.1 x hx; exact ⟨y, .tail _ hy, r⟩
  · rcases List.mem_cons.mp hx' with rfl | hx'
    · exact ⟨v, .head _, hv⟩
    · obtain ⟨y, hy, r⟩ := h.2 x' hx'; exact ⟨y, .tail _ hy, r⟩

/-- Lists that are related position by position are related member by member. -/
theorem pw_pm {R : Value → Value → Prop} :
    ∀ {xs xs' : List Value}, Pw R xs xs' → Pm R xs xs'
  | [], [], _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩ => pm_cons h1 (pw_pm h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

/-- The elements `xs` of a set of the input of the kind `e` are lowered to `xs'`, member by
member: each of `xs` is lowered to one of `xs'`, and each of `xs'` is what one of `xs` is lowered
to. -/
def MS (K : Id → Option Id) (C : Codes) (e : EK) (xs xs' : List Value) : Prop :=
  Pm (VE K C e) xs xs'

/-- The value `v` of the input is of the kind `e` and is lowered to `v'`. -/
def VH (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
    (K : Id → Option Id) (C : Codes) (e : EK) (v v' : Value) : Prop :=
  Has T Cd e.lk v ∧ VE K C e v v'

theorem vr_prim {K : Id → Option Id} {v v' : Value} (h : VR K C v v') (hp : IsPrim v = true) :
    v' = v := by
  cases h with
  | prim _ => rfl
  | adt _ _ => simp [IsPrim] at hp
  | tuple _ => simp [IsPrim] at hp
  | code _ _ => simp [IsPrim] at hp

theorem vr_has {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {v v' : Value}
    (h : VR K C v v') : ∀ {k : LK}, Has T Cd k v → k = .int ∨ k = .prim → v' = v
  | _, .int _, _ => vr_prim h rfl
  | _, .prim hp, _ => vr_prim h hp
  | _, .any _, hk => by simp at hk
  | _, .tupleNil, hk => by simp at hk
  | _, .tupleCons _ _, hk => by simp at hk
  | _, .data _ _, hk => by simp at hk
  | _, .code _, hk => by simp at hk
  | _, .wrap _, hk => by simp at hk
  | _, .bool _, hk | _, .set _, hk | _, .map _ _ _, hk | _, .mset _, hk | _, .bv _, hk
  | _, .char _, hk | _, .unit, hk => by simp at hk

mutual
/-- The value `v` of the input is the value `v'` of the lowered program, of the kind `k`: as `VR`
relates them, except that an integer of an uninterpreted sort is lowered to the construction of
its wrapper, of any type arguments, and that the components of a tuple are of their kinds. -/
def VK (K : Id → Option Id) (C : Codes) : LK → Value → Value → Prop
  | .int, v, v' => VR K C v v'
  | .prim, v, v' => VR K C v v'
  | .any, v, v' => VR K C v v'
  | .data _, v, v' => VR K C v v'
  | .code _, v, v' => VR K C v v'
  | .wrap c, v, v' => ∃ i tps, v = .IntV i ∧ v' = .ADTV c tps [.IntV i]
  | .bool, v, v' => VR K C v v'
  | .tuple ks, .TupleV vs, .TupleV vs' => VKs K C ks vs vs'
  | .tuple _, _, _ => False
  | .set e, .SetV _ xs, .SetV _ xs' => VEs K C e xs xs'
  | .set _, _, _ => False
  | .map k w, .MapV _ _ xs d, .MapV _ _ xs' d' => VEntries K C k w xs xs' ∧ VE K C w d d'
  | .map _ _, _, _ => False
  | .mset e, .SetV _ xs, .SetV _ xs' => MS K C e xs xs'
  | .mset _, _, _ => False
  | .bv _ _, v, v' => VR K C v v'
  | .char, v, v' => ∃ c, v = .CharV c ∧ v' = .BVV false 16 c
  | .unit, v, v' => v = .UnitV ∧ v' = .TupleV []
/-- `VK` of each value, of the kind at its position. -/
def VKs (K : Id → Option Id) (C : Codes) : List LK → List Value → List Value → Prop
  | [], [], [] => True
  | k :: ks, v :: vs, v' :: vs' => VK K C k v v' ∧ VKs K C ks vs vs'
  | _, _, _ => False
end

theorem vk_plain {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value} :
    VK K C k v v' ↔ VR K C v v' := by
  cases k <;> simp [LK.plain] at hk <;> exact Iff.rfl

theorem vk_of_vr {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value}
    (h : VR K C v v') : VK K C k v v' := (vk_plain hk).mpr h

theorem vr_of_vk {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value}
    (h : VK K C k v v') : VR K C v v' := (vk_plain hk).mp h

theorem vks_vrs {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value},
    ks.all LK.plain = true → VKs K C ks vs vs' → VRs K C vs vs'
  | [], [], [], _, _ => .nil
  | k :: ks, v :: vs, v' :: vs', hp, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [VKs] at h
    exact .cons (vr_of_vk hp.1 h.1) (vks_vrs hp.2 h.2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

theorem vk_tuple_inv {K : Id → Option Id} {ks : List LK} {vs : List Value} {t : Value}
    (h : VK K C (.tuple ks) (.TupleV vs) t) : ∃ vs', t = .TupleV vs' ∧ VKs K C ks vs vs' := by
  cases t <;> simp only [VK] at h
  exact ⟨_, rfl, h⟩

theorem vks_length {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' → vs.length = vs'.length ∧ ks.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    have := vks_length h.2
    simp [this.1, this.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

/-- A value of a kind that is in another relates to its lowered value at both. -/
theorem vk_sub {K : Id → Option Id} {k k' : LK} (hs : Sub k k' = true) {v v' : Value}
    (h : VK K C k v v') : VK K C k' v v' := by
  cases k <;> cases k' <;> simp [Sub] at hs
  all_goals first
    | exact h
    | (subst hs; exact h)
    | (obtain ⟨rfl, rfl⟩ := hs; exact h)
    | (subst hs
       cases v <;> cases v' <;> simp only [VK, MS] at h ⊢ <;> first | exact h | exact pw_pm h)
    | (obtain rfl := LK.eqBs_eq _ _ hs; exact h)
    | (cases v <;> cases v' <;> simp only [VK] at h ⊢ <;>
        exact .tuple (vks_vrs (List.all_eq_true.mpr hs) h))

/-- `Γ` where the variable `x` is `o`. -/
def bindCtx (Γ : Id → Option (Expr × LK)) (x : Id) (o : Option (Expr × LK)) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then o else Γ z

/-- The argument of the field `sel` among the arguments `args` of a construction whose fields
are `fields`. -/
def pick : List Param → List Expr → Id → Option Expr
  | .Param f _ :: fs, a :: as, sel => if f = sel then some a else pick fs as sel
  | _, _, _ => none

/-- The body `e` of the invariant of a construction, of the parameter `p`, where the selection
of each field of `p` is the argument `args` of the construction of the fields `fields`, `n`
deep, for the bodies that don't depend on the fuel or the types: no calls, constructions or
lets, and no other variables. -/
def instInv (p : Id) (fields : List Param) (args : List Expr) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    let r := instInv p fields args n
    match e with
    | .IntegerLiteral i => some (.IntegerLiteral i)
    | .BooleanLiteral b => some (.BooleanLiteral b)
    | .FractionLiteral a b => some (.FractionLiteral a b)
    | .Error => some .Error
    | .Not a => (r a).map .Not
    | .UMinus a => (r a).map .UMinus
    | .IsConstructor a c => (r a).map (.IsConstructor · c)
    | .ADTSelector a f =>
      match a with
      | .Variable q => if q = p then pick fields args f else none
      | _ => (r a).map (.ADTSelector · f)
    | .Plus a b => (r a).bind fun a' => (r b).map (.Plus a' ·)
    | .Minus a b => (r a).bind fun a' => (r b).map (.Minus a' ·)
    | .Times a b => (r a).bind fun a' => (r b).map (.Times a' ·)
    | .Division a b => (r a).bind fun a' => (r b).map (.Division a' ·)
    | .Remainder a b => (r a).bind fun a' => (r b).map (.Remainder a' ·)
    | .Modulo a b => (r a).bind fun a' => (r b).map (.Modulo a' ·)
    | .LessThan a b => (r a).bind fun a' => (r b).map (.LessThan a' ·)
    | .GreaterThan a b => (r a).bind fun a' => (r b).map (.GreaterThan a' ·)
    | .LessEquals a b => (r a).bind fun a' => (r b).map (.LessEquals a' ·)
    | .GreaterEquals a b => (r a).bind fun a' => (r b).map (.GreaterEquals a' ·)
    | .Equals a b => (r a).bind fun a' => (r b).map (.Equals a' ·)
    | .Implies a b => (r a).bind fun a' => (r b).map (.Implies a' ·)
    | .Assume a b => (r a).bind fun a' => (r b).map (.Assume a' ·)
    | .IfExpr c a b => (r c).bind fun c' => (r a).bind fun a' => (r b).map (.IfExpr c' a' ·)
    | .And es => (es.mapM r).map .And
    | .Or es => (es.mapM r).map .Or
    | _ => none

/-- `Γ` where the variable `x` is `true`. -/
def trueCtx (Γ : Id → Option (Expr × LK)) (x : Id) : Id → Option (Expr × LK) :=
  fun z => if z = x then some (.BooleanLiteral true, .bool) else Γ z

/-- `Γ` in the body of a universal quantifier of the parameter `x`, of the kind `k`: `x` itself,
and the variables that `Γ` lowers to variables other than `x`. -/
def forallCtx (Γ : Id → Option (Expr × LK)) (x x' : Id) (k : LK) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then some (.Variable x', k) else
    match Γ z with
    | some (.Variable y, k') => if y = x' then none else some (.Variable y, k')
    | some (.IntegerLiteral i, k') => some (.IntegerLiteral i, k')
    | _ => none

/-- The variables of the body of a function that is inlined at a call of the arguments `es`:
each of its parameters `ps` whose argument is a variable is what that variable is. -/
def inlineCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr) :
    Id → Option (Expr × LK) :=
  fun p => match (ps.zip es).lookup p with
    | some (.Variable x) => Γ x
    | some (.IntegerLiteral i) => some (.IntegerLiteral i, .int)
    | _ => none

/-- The variables of the body of a lambda that is applied to the arguments `es`: each of its
parameters `ps` is as in `inlineCtx`, and the other variables, which it captures, are those of
`Γ`. -/
def betaCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr) :
    Id → Option (Expr × LK) :=
  fun z => if z ∈ ps then inlineCtx Γ ps es z else Γ z

theorem lookup_append_of {z : Id} {w : Value} :
    ∀ {bs : List Binding} (vars : List Binding), lookup_var bs z = .Ok w →
      lookup_var (append_env bs vars) z = .Ok w
  | [], _, h => by simp [lookup_var] at h
  | .Binding y u :: bs, vars, h => by
    simp only [append_env, lookup_var] at h ⊢
    split
    · next hz => rw [dif_pos hz] at h; exact h
    · next hz => rw [dif_neg hz] at h; exact lookup_append_of vars h

theorem lookup_append_not {z : Id} :
    ∀ {ps : List Id} {vs : List Value} {bs : List Binding} (vars : List Binding),
      bind_all ps vs = .Ok bs → z ∉ ps → lookup_var (append_env bs vars) z = lookup_var vars z
  | [], vs, bs, vars, h, _ => by
    cases vs with
    | nil => simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
    | cons _ _ => simp [bind_all] at h
  | q :: ps, vs, bs, vars, h, hz => by
    cases vs with
    | nil => simp [bind_all] at h
    | cons v vs =>
      simp only [bind_all] at h
      split at h
      · next rest hrest =>
        cases h
        have hq : z ≠ q := fun e => hz (e ▸ List.mem_cons_self)
        simp only [append_env, lookup_var, dif_neg hq]
        exact lookup_append_not vars hrest (fun hm => hz (List.mem_cons_of_mem _ hm))
      · cases h
      · cases h

/-- The context of the refinement of the result of a call of an uninterpreted function: its
parameters `xs` are the lowered arguments `es'`, of the kinds `ks`, and its result `r` is the
lowered call `call`, of the kind `k`. -/
def refCtx (xs : List Id) (ks : List LK) (es' : List Expr) (r : Id) (k : LK) (call : Expr) :
    Id → Option (Expr × LK) :=
  fun z => if z = r then some (call, k) else (xs.zip (es'.zip ks)).lookup z

theorem list_eq_of_all {α : Type} {r : α → α → Bool} (hr : ∀ a b, r a b = true → a = b) :
    ∀ {es es' : List α}, es.length = es'.length → (∀ p ∈ es.zip es', r p.1 p.2 = true) →
      es = es'
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [hr a b h.1, list_eq_of_all hr (by simpa using hl) h.2]

/-- Whether two predicates of refinements are the same, `n` deep, where they are of
comparisons, arithmetic and connectives of variables and literals. -/
def predEq : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Bool :=
      es.length == es'.length && (es.zip es').all fun p => predEq n p.1 p.2
    match e, e' with
    | .Variable x, .Variable y => x == y
    | .IntegerLiteral a, .IntegerLiteral b => a == b
    | .BooleanLiteral a, .BooleanLiteral b => a == b
    | .Plus a b, .Plus a' b' | .Minus a b, .Minus a' b' | .Times a b, .Times a' b'
    | .LessThan a b, .LessThan a' b' | .GreaterThan a b, .GreaterThan a' b'
    | .LessEquals a b, .LessEquals a' b' | .GreaterEquals a b, .GreaterEquals a' b'
    | .Equals a b, .Equals a' b' | .Implies a b, .Implies a' b' =>
      predEq n a a' && predEq n b b'
    | .Not a, .Not a' | .UMinus a, .UMinus a' => predEq n a a'
    | .And es, .And es' | .Or es, .Or es' => all es es'
    | _, _ => false

theorem predEq_eq : ∀ n e e', predEq n e e' = true → e = e'
  | 0, _, _, h => by simp [predEq] at h
  | n + 1, e, e', h => by
    have ih := predEq_eq n
    unfold predEq at h
    split at h <;>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h <;>
      first
      | rfl
      | (subst h; rfl)
      | (obtain ⟨h1, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (rw [ih _ _ h])
      | (obtain ⟨h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | cases h

/-- Whether two types are the same, `n` deep, where they are of the fragment. -/
def tyEq : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, T, T' =>
    let all (Ts Ts' : List Ty) : Bool :=
      Ts.length == Ts'.length && (Ts.zip Ts').all fun p => tyEq n p.1 p.2
    match T, T' with
    | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType
    | .UnitType, .UnitType => true
    | .BVType s w, .BVType s' w' => s == s' && w == w'
    | .TypeParameter a, .TypeParameter b => a == b
    | .FunctionType Ts U, .FunctionType Ts' U' => all Ts Ts' && tyEq n U U'
    | .ADTType s Ts, .ADTType s' Ts' => s == s' && all Ts Ts'
    | .RefinementType x T p, .RefinementType x' T' p' =>
      x == x' && tyEq n T T' && predEq 100 p p'
    | .SetType A, .SetType A' => tyEq n A A'
    | .MapType A B, .MapType A' B' => tyEq n A A' && tyEq n B B'
    | .TupleType Ts, .TupleType Ts' => all Ts Ts'
    | .SigmaType [.Param x A] U, .SigmaType [.Param y A'] U' =>
      x == y && tyEq n A A' && tyEq n U U'
    | _, _ => false

/-- Whether two parameters are the same, with types of the fragment. -/
def paramEq (n : Nat) : Param → Param → Bool
  | .Param x T, .Param y U => x == y && tyEq n T U

/-- Whether two lists of parameters are the same, with types of the fragment. -/
def paramsEq (n : Nat) (ps ps' : List Param) : Bool :=
  ps.length == ps'.length && (ps.zip ps').all fun p => paramEq n p.1 p.2

/-- Whether two expressions are the same, `n` deep, where they are of the fragment. -/
def exprEq : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Bool :=
      es.length == es'.length && (es.zip es').all fun p => exprEq n p.1 p.2
    match e, e' with
    | .Variable x, .Variable y => x == y
    | .IntegerLiteral a, .IntegerLiteral b => a == b
    | .BooleanLiteral a, .BooleanLiteral b => a == b
    | .FractionLiteral a b, .FractionLiteral c d => a == c && b == d
    | .StringLiteral a, .StringLiteral b => a == b
    | .BVLiteral s w x, .BVLiteral s' w' x' => s == s' && w == w' && x == x'
    | .Error, .Error => true
    | .StringConcat a b, .StringConcat a' b' => exprEq n a a' && exprEq n b b'
    | .Plus a b, .Plus a' b' => exprEq n a a' && exprEq n b b'
    | .Minus a b, .Minus a' b' => exprEq n a a' && exprEq n b b'
    | .Times a b, .Times a' b' => exprEq n a a' && exprEq n b b'
    | .Division a b, .Division a' b' => exprEq n a a' && exprEq n b b'
    | .Remainder a b, .Remainder a' b' => exprEq n a a' && exprEq n b b'
    | .Modulo a b, .Modulo a' b' => exprEq n a a' && exprEq n b b'
    | .LessThan a b, .LessThan a' b' => exprEq n a a' && exprEq n b b'
    | .GreaterThan a b, .GreaterThan a' b' => exprEq n a a' && exprEq n b b'
    | .LessEquals a b, .LessEquals a' b' => exprEq n a a' && exprEq n b b'
    | .GreaterEquals a b, .GreaterEquals a' b' => exprEq n a a' && exprEq n b b'
    | .Equals a b, .Equals a' b' => exprEq n a a' && exprEq n b b'
    | .Implies a b, .Implies a' b' => exprEq n a a' && exprEq n b b'
    | .Assume a b, .Assume a' b' => exprEq n a a' && exprEq n b b'
    | .UMinus a, .UMinus a' => exprEq n a a'
    | .Not a, .Not a' => exprEq n a a'
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => exprEq n a a'
    | .BVSignedToUnsigned a, .BVSignedToUnsigned a' => exprEq n a a'
    | .IfExpr c a b, .IfExpr c' a' b' => exprEq n c c' && exprEq n a a' && exprEq n b b'
    | .IsConstructor a c, .IsConstructor a' c' => c == c' && exprEq n a a'
    | .ADTSelector a f, .ADTSelector a' f' => f == f' && exprEq n a a'
    | .TupleSelect a i, .TupleSelect a' i' => i == i' && exprEq n a a'
    | .And es, .And es' => all es es'
    | .Or es, .Or es' => all es es'
    | .Tuple es, .Tuple es' => all es es'
    | .FunctionInvocation f tps es, .FunctionInvocation g tps' es' =>
      f == g && (tps.length == tps'.length && (tps.zip tps').all fun p => tyEq 100 p.1 p.2) &&
        all es es'
    | .ADT c tps es, .ADT c' tps' es' =>
      c == c' && (tps.length == tps'.length && (tps.zip tps').all fun p => tyEq 100 p.1 p.2) &&
        all es es'
    | .Let x a b, .Let y a' b' => x == y && exprEq n a a' && exprEq n b b'
    | .Forall ps b, .Forall ps' b' => paramsEq 1000 ps ps' && exprEq n b b'
    | .Lambda ps b, .Lambda ps' b' => paramsEq 1000 ps ps' && exprEq n b b'
    | .Application f es, .Application f' es' => exprEq n f f' && all es es'
    | .ElementOfSet a b, .ElementOfSet a' b' => exprEq n a a' && exprEq n b b'
    | .SetAdd a b, .SetAdd a' b' => exprEq n a a' && exprEq n b b'
    | .FiniteSet es t, .FiniteSet es' t' => all es es' && tyEq 100 t t'
    | .MapApply a b, .MapApply a' b' => exprEq n a a' && exprEq n b b'
    | .MapMerge m a b, .MapMerge m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPLiteral e s x, .FPLiteral e' s' x' => e == e' && s == s' && x == x'
    | .RoundNearestTiesToEven, .RoundNearestTiesToEven => true
    | .RoundNearestTiesToAway, .RoundNearestTiesToAway => true
    | .RoundTowardPositive, .RoundTowardPositive => true
    | .RoundTowardNegative, .RoundTowardNegative => true
    | .RoundTowardZero, .RoundTowardZero => true
    | .FPEquals a b, .FPEquals a' b' => exprEq n a a' && exprEq n b b'
    | .FPLessThan a b, .FPLessThan a' b' => exprEq n a a' && exprEq n b b'
    | .FPGreaterThan a b, .FPGreaterThan a' b' => exprEq n a a' && exprEq n b b'
    | .FPLessEquals a b, .FPLessEquals a' b' => exprEq n a a' && exprEq n b b'
    | .FPGreaterEquals a b, .FPGreaterEquals a' b' => exprEq n a a' && exprEq n b b'
    | .FPMax a b, .FPMax a' b' => exprEq n a a' && exprEq n b b'
    | .FPMin a b, .FPMin a' b' => exprEq n a a' && exprEq n b b'
    | .FPRound a b, .FPRound a' b' => exprEq n a a' && exprEq n b b'
    | .Sqrt a b, .Sqrt a' b' => exprEq n a a' && exprEq n b b'
    | .FPUMinus a, .FPUMinus a' => exprEq n a a'
    | .FPAbs a, .FPAbs a' => exprEq n a a'
    | .FPToReal a, .FPToReal a' => exprEq n a a'
    | .FPIsZero a, .FPIsZero a' => exprEq n a a'
    | .FPIsInfinite a, .FPIsInfinite a' => exprEq n a a'
    | .FPIsNaN a, .FPIsNaN a' => exprEq n a a'
    | .FPIsNegative a, .FPIsNegative a' => exprEq n a a'
    | .FPIsPositive a, .FPIsPositive a' => exprEq n a a'
    | .FPIsNormal a, .FPIsNormal a' => exprEq n a a'
    | .FPIsSubnormal a, .FPIsSubnormal a' => exprEq n a a'
    | .FPAdd m a b, .FPAdd m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPSub m a b, .FPSub m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPMul m a b, .FPMul m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPDiv m a b, .FPDiv m' a' b' => exprEq n m m' && exprEq n a a' && exprEq n b b'
    | .FPFMA m a b c, .FPFMA m' a' b' c' =>
      exprEq n m m' && exprEq n a a' && exprEq n b b' && exprEq n c c'
    | .FPCast e s m a, .FPCast e' s' m' a' => e == e' && s == s' && exprEq n m m' && exprEq n a a'
    | .FPFromBinary e s a, .FPFromBinary e' s' a' => e == e' && s == s' && exprEq n a a'
    | .FPToBV w g m a, .FPToBV w' g' m' a' =>
      w == w' && g == g' && exprEq n m m' && exprEq n a a'
    | _, _ => false

theorem tyEq_eq : ∀ n T T', tyEq n T T' = true → T = T'
  | 0, _, _, h => by simp [tyEq] at h
  | n + 1, T, T', h => by
    have ih := tyEq_eq n
    unfold tyEq at h
    split at h <;>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h <;>
      first
      | rfl
      | (obtain ⟨rfl, rfl⟩ := h; rfl)
      | (subst h; rfl)
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2, ih _ _ h3])
      | (obtain ⟨rfl, h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨⟨rfl, h1⟩, h2⟩ := h; rw [ih _ _ h1, predEq_eq _ _ _ h2])
      | (rw [ih _ _ h])
      | (obtain ⟨h1, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (obtain ⟨h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨⟨rfl, h1⟩, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | cases h

/-- `TysAt`, as a check. -/
def tysAtB (Θ : List (Id × Ty)) : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => atomTy u && (tyEq 100 t u || (match t with
      | .TypeParameter a => (match Θ.lookup a with
        | some u' => tyEq 100 u' u
        | none => false)
      | _ => false)) && tysAtB Θ ts us
  | _, _ => false

theorem tysAt_of {Θ : List (Id × Ty)} : ∀ {tps θ : List Ty}, tysAtB Θ tps θ = true →
    TysAt Θ tps θ
  | [], [], _ => trivial
  | t :: ts, u :: us, h => by
    simp only [tysAtB, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hu, h | h⟩, hs⟩ := h
    · exact ⟨⟨hu, .inl (tyEq_eq _ _ _ h)⟩, tysAt_of hs⟩
    · split at h
      · next a =>
        split at h
        · next u' hl => exact ⟨⟨hu, .inr ⟨a, rfl, by rw [hl, tyEq_eq _ _ _ h]⟩⟩, tysAt_of hs⟩
        · cases h
      · cases h
  | [], _ :: _, h | _ :: _, [], h => by simp [tysAtB] at h

/-- The type arguments `tps` of a call of `f` are of the types of its instance, if it has one. -/
def finstOk (S : LSig) (f : Id) (tps : List Ty) : Bool :=
  match S.finst f with
  | some θ => tysAtB S.tenv tps θ
  | none => true

theorem finstOk_spec {S : LSig} {f : Id} {tps : List Ty} (h : finstOk S f tps = true) :
    ∀ θ, S.finst f = some θ → TysAt S.tenv tps θ := by
  intro θ hθ
  simp only [finstOk, hθ] at h
  exact tysAt_of h

theorem paramsEq_eq {n : Nat} {ps ps' : List Param} (h : paramsEq n ps ps' = true) : ps = ps' := by
  unfold paramsEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine list_eq_of_all (r := paramEq n) ?_ h.1 h.2
  intro p q hpq
  cases p; cases q
  simp only [paramEq, Bool.and_eq_true, beq_iff_eq] at hpq
  rw [hpq.1, tyEq_eq _ _ _ hpq.2]

theorem exprEq_eq : ∀ n e e', exprEq n e e' = true → e = e'
  | 0, _, _, h => by simp [exprEq] at h
  | n + 1, e, e', h => by
    have ih := exprEq_eq n
    unfold exprEq at h
    split at h <;>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h <;>
      first
      | rfl
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h; rw [ih _ _ h1, ih _ _ h2, ih _ _ h3])
      | (obtain ⟨⟨rfl, h1⟩, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (obtain ⟨rfl, h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨h1, h2⟩ := h; rw [list_eq_of_all ih (by simpa using h1) h2])
      | (obtain ⟨rfl, h1⟩ := h; rw [ih _ _ h1])
      | (obtain ⟨rfl, rfl⟩ := h; rfl)
      | (obtain ⟨h1, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (rw [ih _ _ h])
      | (subst h; rfl)
      | (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
      | (obtain ⟨h1, h2⟩ := h; rw [paramsEq_eq h1, ih _ _ h2])
      | (obtain ⟨h1, h2, h3⟩ := h; rw [ih _ _ h1, list_eq_of_all ih (by simpa using h2) h3])
      | (obtain ⟨⟨h1, h2⟩, h3⟩ := h
         rw [list_eq_of_all ih (by simpa using h1) h2, tyEq_eq _ _ _ h3])
      | (obtain ⟨⟨rfl, h1, h2⟩, h3, h4⟩ := h
         rw [list_eq_of_all (tyEq_eq 100) (by simpa using h1) h2,
           list_eq_of_all ih (by simpa using h3) h4])
      | (obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h; rw [ih _ _ h1, ih _ _ h2, ih _ _ h3, ih _ _ h4])
      | (obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h; rw [ih _ _ h1, ih _ _ h2])
      | (obtain ⟨⟨rfl, rfl⟩, h1⟩ := h; rw [ih _ _ h1])
      | cases h


/-- The types `Ts` and `Ts'` are the same, position by position (`tyEq`). -/
def tysEqB : List Ty → List Ty → Bool
  | [], [] => true
  | T :: Ts, T' :: Ts' => tyEq 100 T T' && tysEqB Ts Ts'
  | _, _ => false

theorem tysEqB_eq : ∀ {Ts Ts' : List Ty}, tysEqB Ts Ts' = true → Ts = Ts'
  | [], [], _ => rfl
  | T :: Ts, T' :: Ts', h => by
    simp only [tysEqB, Bool.and_eq_true] at h
    rw [tyEq_eq _ _ _ h.1, tysEqB_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tysEqB] at h

/-- The operations whose operands are matched position by position, by a tag. -/
def kids : Expr → Option (Nat × List Expr)
  | .Plus a b => some (0, [a, b])
  | .Minus a b => some (1, [a, b])
  | .Times a b => some (2, [a, b])
  | .UMinus a => some (3, [a])
  | .Division a b => some (4, [a, b])
  | .Remainder a b => some (5, [a, b])
  | .Modulo a b => some (6, [a, b])
  | .LessThan a b => some (7, [a, b])
  | .GreaterThan a b => some (8, [a, b])
  | .LessEquals a b => some (9, [a, b])
  | .GreaterEquals a b => some (10, [a, b])
  | .Equals a b => some (11, [a, b])
  | .Not a => some (12, [a])
  | .Implies a b => some (13, [a, b])
  | .And es => some (14, es)
  | .Or es => some (15, es)
  | .IfExpr c a b => some (16, [c, a, b])
  | .Assume p a => some (17, [p, a])
  | .Tuple es => some (18, es)
  | .BVNot a => some (19, [a])
  | .BVAnd a b => some (20, [a, b])
  | .BVOr a b => some (21, [a, b])
  | .BVXor a b => some (22, [a, b])
  | .BVShiftLeft a b => some (23, [a, b])
  | .BVAShiftRight a b => some (24, [a, b])
  | .BVLShiftRight a b => some (25, [a, b])
  | .BVWideningCast a _ => some (26, [a])
  | .BVNarrowingCast a _ => some (27, [a])
  | _ => none

/-- What the lowering inlines for the variable `x` of `e`: the expression at its first position
in `e'`, which `e` is lowered to, if `x` is found, `n` deep. It is only a candidate, which the
check checks. -/
def findVar (x : Id) : Nat → Expr → Expr → Option Expr
  | 0, _, _ => none
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Option Expr :=
      (es.zip es').foldl (fun acc (a, a') => acc <|> findVar x n a a') none
    match e, e' with
    | .Variable y, e' => if y = x then some e' else none
    | .Let y a b, e' =>
      if y = x then none
      else findVar x n b e' <|> (findVar y n b e').bind fun a' => findVar x n a a'
    | .FunctionInvocation _ _ es, .FunctionInvocation _ _ es' => all es es'
    | .ADT _ _ es, .ADT _ _ es' => all es es'
    | .IsConstructor a _, .IsConstructor a' _ => findVar x n a a'
    | .ADTSelector a _, .ADTSelector a' _ => findVar x n a a'
    | .Plus a b, .Plus a' (.Plus b' (.IntegerLiteral 0)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.IntegerLiteral 1)) => all [a, b] [a', b']
    | e, e' =>
      match kids e, kids e' with
      | some (i, es), some (j, es') => if i == j then all es es' else none
      | _, _ => none

/-- Whether `e` is `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h
  split at h
  · rfl
  · cases h

/-- The elements that a set is built of, where it is a finite set with more elements added:
the elements of the finite set and the elements added. -/
def flat : Expr → Option (List Expr)
  | .FiniteSet es _ => some es
  | .SetAdd t a => (flat t).map (a :: ·)
  | _ => none

/-- For each expression of `es`, the first of `es'` that `chk` relates it to. -/
def foldPick (chk : Expr → Expr → Bool) (es es' : List Expr) : Option (List Expr) :=
  es.mapM fun x => es'.find? (chk x)

/-- Whether `chk` relates each expression of `es` to one of `es'`, and these are all of
`es'`. -/
def foldOk (chk : Expr → Expr → Bool) (es es' : List Expr) : Bool :=
  match foldPick chk es es' with
  | some es1 => es'.all fun x' => es1.any (exprEq 1000 x' ·)
  | none => false

/-- `chk` relates the expressions of two lists, position by position. -/
def AllRel (chk : Expr → Expr → Bool) : List Expr → List Expr → Prop
  | [], [] => True
  | x :: xs, y :: ys => chk x y = true ∧ AllRel chk xs ys
  | _, _ => False

theorem foldPick_spec {chk : Expr → Expr → Bool} {es' : List Expr} :
    ∀ {es es1 : List Expr}, foldPick chk es es' = some es1 →
      AllRel chk es es1 ∧ ∀ x ∈ es1, x ∈ es'
  | [], es1, h => by
    simp only [foldPick, List.mapM_nil] at h
    cases h
    exact ⟨trivial, fun _ h => by cases h⟩
  | x :: es, es1, h => by
    simp only [foldPick, List.mapM_cons] at h
    cases hx : es'.find? (chk x) with
    | none => simp [hx] at h
    | some x' =>
      cases hr : es.mapM (fun x => es'.find? (chk x)) with
      | none => simp [hx, hr] at h
      | some r =>
        simp only [hx, hr] at h
        cases h
        obtain ⟨h1, h2⟩ := foldPick_spec (es := es) (es1 := r) hr
        refine ⟨⟨List.find?_some hx, h1⟩, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_of_find?_eq_some hx
        · exact h2 y hy

theorem foldOk_spec {chk : Expr → Expr → Bool} {es es' : List Expr}
    (h : foldOk chk es es' = true) :
    ∃ es1, AllRel chk es es1 ∧ (∀ x ∈ es', x ∈ es1) ∧
      ∀ x ∈ es1, x ∈ es' := by
  unfold foldOk at h
  split at h
  · next es1 he =>
    obtain ⟨h1, h2⟩ := foldPick_spec he
    refine ⟨es1, h1, fun x hx => ?_, h2⟩
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x hx)
    rw [exprEq_eq _ _ _ hxy]
    exact hy
  · cases h

/-- The kind of the keys or of the values of a constant map of the type `T`, where they are
primitive values. -/
def primEK : Ty → Option EK
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ => some .prim
  | _ => none

/-- The kinds of the keys and of the values of the map `e`, where it is a variable of a map, a
merge of maps of whose second map they are, or a constant map of primitive keys and values. -/
def mapKindOf (Γ : Id → Option (Expr × LK)) : Nat → Expr → Option (EK × EK)
  | 0, _ => none
  | _ + 1, .Variable x => match Γ x with
    | some (_, .map kk w) => some (kk, w)
    | _ => none
  | n + 1, .MapMerge _ a _ => mapKindOf Γ n a
  | n + 1, .MapUpdated m _ _ => mapKindOf Γ n m
  | _ + 1, .FiniteMap [] _ K V => match primEK K, primEK V with
    | some kk, some w => some (kk, w)
    | _, _ => none
  | _ + 1, _ => none

/-- The kinds of the components of the tuple `e`: those of a variable that `Γ` gives the kind of
a tuple or of the result of a function of `S` of such a kind, or of a component of such a tuple
that is a tuple. -/
def tupKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option (List LK)
  | .Variable x => match Γ x with
    | some (_, .tuple ks) => some ks
    | _ => none
  | .FunctionInvocation f _ _ => match S.funs f with
    | some (_, _, .tuple ks) => some ks
    | _ => none
  | .TupleSelect a i => match tupKindOf S Γ a with
    | some ks => match nthK ks i with
      | some (.tuple ks') => some ks'
      | _ => none
    | none => none
  | _ => none

/-- The datatype of the values of `e`, where it is a variable or the result of a function of a
kind of a datatype, a construction or a field of one, the value of a key in a map of values of a
datatype, a component of a tuple of such a kind, or a conditional of such a branch. -/
def dataKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option Id
  | .Variable x => match Γ x with
    | some (_, .data s) => some s
    | _ => none
  | .FunctionInvocation f _ _ => match S.funs f with
    | some (_, _, .data s) => some s
    | _ => none
  | .ADT c _ _ => (S.kinds c).map (·.1)
  | .ADTSelector _ f => match S.fieldKinds f with
    | some (_, .data s) => some s
    | _ => none
  | .MapApply m _ => match mapKindOf Γ 100 m with
    | some (_, .data s) => some s
    | _ => none
  | .IfExpr _ a b => (dataKindOf S Γ a).orElse fun _ => dataKindOf S Γ b
  | .TupleSelect a i => match tupKindOf S Γ a with
    | some ks => match nthK ks i with
      | some (.data s) => some s
      | _ => none
    | none => none
  | .Let _ _ b => dataKindOf S Γ b
  | .Assume _ b => dataKindOf S Γ b
  | _ => none

/-- The kind of the elements of a datatype whose equality is kept that `a` is a value of. -/
def dataElemOf (S : LSig) (Γ : Id → Option (Expr × LK)) (a : Expr) : Option EK :=
  (dataKindOf S Γ a).bind fun s => if S.eqSorts s then some (.data s) else none

/-- The kind of the elements of the set `e`, where it is a variable of a set, or of the type of
its elements, or of an element of a datatype whose equality is kept. -/
def elemKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Option EK
  | 0, _ => none
  | _ + 1, .Variable x => match Γ x with
    | some (_, .set e) | some (_, .mset e) => some e
    | _ => none
  | n + 1, .SetAdd t a => (elemKindOf S Γ n t).orElse fun _ => dataElemOf S Γ a
  | n + 1, .SetUnion t u | n + 1, .SetIntersection t u
  | n + 1, .SetDifference t u => (elemKindOf S Γ n t).orElse fun _ => elemKindOf S Γ n u
  | _ + 1, .FunctionInvocation f _ _ => match S.funs f with
    | some (_, _, .set e) | some (_, _, .mset e) => some e
    | _ => none
  | _ + 1, .FiniteSet es T => match T with
    | .IntegerType | .BooleanType => some .prim
    | .ADTType s _ => if S.eqSorts s then some (.data s) else none
    | _ => es.findSome? (dataElemOf S Γ)
  | _ + 1, _ => none

/-- The set `e` is built of elements that `chk` relates to those that `e'` is built of, and
each of those of `e'` is one of these: for elements of a kind whose equality is kept, at a kind
of sets that are related member by member. -/
def foldArm (S : LSig) (Γ : Id → Option (Expr × LK)) (chk : EK → Expr → Expr → Bool) (k : LK)
    (e e' : Expr) : Bool :=
  match elemKindOf S Γ 100 e, flat e, flat e' with
  | some el, some es, some es' => el.ok S.eqSorts && Sub (.mset el) k && foldOk (chk el) es es'
  | _, _, _ => false

/-- The wrapper of the values of an uninterpreted sort that `e` has, where it is a variable of
that sort, an application of a function value of a result of that sort, or the value of a key
in a map of values of that sort. -/
def wrapOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option Id
  | .Variable x => match Γ x with
    | some (_, .wrap c) => some c
    | _ => none
  | .MapApply m _ => match mapKindOf Γ 100 m with
    | some (_, .wrap c) => some c
    | _ => none
  | .Application (.Variable x) _ => match Γ x with
    | some (_, .code g) => match S.apps g with
      | some (_, .wrap c) => some c
      | _ => none
    | _ => none
  | _ => none

/-- The function of a call of a function of no parameters. -/
def nullaryOf : Expr → Option Id
  | .FunctionInvocation c _ [] => some c
  | _ => none

theorem nullaryOf_spec {e : Expr} {c : Id} (h : nullaryOf e = some c) :
    ∃ tpc, e = .FunctionInvocation c tpc [] := by
  unfold nullaryOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-! ## Operations on bit-vectors

A signed bit-vector of the input is the signed view of an unsigned one in the query, as Logos
reads bit-vectors. The operations whose bits don't depend on the signedness of their operands
(`BvBin.flips`, `BvUn.flips`) are lowered to the signed view of the operation on the unsigned
ones, and those that do (`signedOut`) to the signed view of the unsigned view of the operation
on the signed views, which is what the query reads them as. -/

/-- The binary operations on bit-vectors that are lowered as themselves. -/
inductive BvBin where
  | and | or | xor | shl | ashr | lshr | plus | minus | times
  deriving DecidableEq

def BvBin.e : BvBin → Expr → Expr → Expr
  | .and, a, b => .BVAnd a b
  | .or, a, b => .BVOr a b
  | .xor, a, b => .BVXor a b
  | .shl, a, b => .BVShiftLeft a b
  | .ashr, a, b => .BVAShiftRight a b
  | .lshr, a, b => .BVLShiftRight a b
  | .plus, a, b => .Plus a b
  | .minus, a, b => .Minus a b
  | .times, a, b => .Times a b

def BvBin.f : BvBin → Value → Value → Result Value
  | .and, a, b => bv_binary .AndOp a b
  | .or, a, b => bv_binary .OrOp a b
  | .xor, a, b => bv_binary .XorOp a b
  | .shl, a, b => bv_binary .ShiftLeftOp a b
  | .ashr, a, b => bv_binary .AShiftRightOp a b
  | .lshr, a, b => bv_binary .LShiftRightOp a b
  | .plus, a, b => arith_plus a b
  | .minus, a, b => arith_minus a b
  | .times, a, b => arith_times a b

/-- The binary operation that an expression is, with its operands. -/
def binOf : Expr → Option (BvBin × Expr × Expr)
  | .BVAnd a b => some (.and, a, b)
  | .BVOr a b => some (.or, a, b)
  | .BVXor a b => some (.xor, a, b)
  | .BVShiftLeft a b => some (.shl, a, b)
  | .BVAShiftRight a b => some (.ashr, a, b)
  | .BVLShiftRight a b => some (.lshr, a, b)
  | .Plus a b => some (.plus, a, b)
  | .Minus a b => some (.minus, a, b)
  | .Times a b => some (.times, a, b)
  | _ => none

theorem binOf_spec {e a b : Expr} {o : BvBin} (h : binOf e = some (o, a, b)) : e = o.e a b := by
  unfold binOf at h
  split at h <;> first | (cases h; rfl) | cases h

/-- The unary operations on bit-vectors that are lowered as themselves. -/
inductive BvUn where
  | not | neg | wide (v : Int) | narrow (v : Int)
  deriving DecidableEq

def BvUn.e : BvUn → Expr → Expr
  | .not, a => .BVNot a
  | .neg, a => .UMinus a
  | .wide v, a => .BVWideningCast a v
  | .narrow v, a => .BVNarrowingCast a v

def bvNotV : Value → Result Value
  | .BVV s w x => .Ok (.BVV s w (pow2 w - 1 - x))
  | _ => .Stuck

def BvUn.f : BvUn → Value → Result Value
  | .not, a => bvNotV a
  | .neg, a => arith_neg a
  | .wide v, a => bv_cast a v
  | .narrow v, a => bv_cast a v

/-- Whether the bits of the result don't depend on the signedness of the operand. -/
def BvUn.flips : BvUn → Bool
  | .not | .neg => true
  | _ => false

/-- The unary operation that an expression is, with its operand. -/
def unOf : Expr → Option (BvUn × Expr)
  | .BVNot a => some (.not, a)
  | .UMinus a => some (.neg, a)
  | .BVWideningCast a v => some (.wide v, a)
  | .BVNarrowingCast a v => some (.narrow v, a)
  | _ => none

theorem unOf_spec {e a : Expr} {o : BvUn} (h : unOf e = some (o, a)) : e = o.e a := by
  unfold unOf at h
  split at h <;> first | (cases h; rfl) | cases h

/-- The expressions whose values are signed bit-vectors where they have one: the operations
whose result depends on the signedness of the operands, on a signed operand, and a signed
view. -/
def signedOut : Expr → Bool
  | .Division (.BVUnsignedToSigned _) _ | .Remainder (.BVUnsignedToSigned _) _
  | .Modulo (.BVUnsignedToSigned _) _ | .BVWideningCast (.BVUnsignedToSigned _) _ => true
  | _ => false

/-- The width of the bit-vectors that an expression evaluates to, where its form tells it. -/
def widthE : Expr → Option Int
  | .BVLiteral _ w _ => some w
  | .BVWideningCast _ v | .BVNarrowingCast _ v => some v
  | .BVSignedToUnsigned a | .BVUnsignedToSigned a => widthE a
  | _ => none

/-- The rules of the operations on bit-vectors, where `rec` is the check of the operands. -/
def bvArm (rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) : Bool :=
  (match binOf e, binOf e' with
    | some (o, a, b), some (o', a', b') =>
      decide (o = o') && rec Γ a a' .any && rec Γ b b' .any
    | _, _ => false) ||
  (match binOf e, e' with
    | some (o, a, b), .BVUnsignedToSigned e'' =>
      match binOf e'' with
      | some (o', a', b') => decide (o = o') &&
        rec Γ a (.BVUnsignedToSigned a') .prim &&
        rec Γ b (.BVUnsignedToSigned b') .prim
      | none => false
    | _, _ => false) ||
  (match unOf e, unOf e' with
    | some (o, a), some (o', a') => decide (o = o') && rec Γ a a' .any
    | _, _ => false) ||
  (match unOf e, e' with
    | some (o, a), .BVUnsignedToSigned e'' =>
      match unOf e'' with
      | some (o', a') => decide (o = o') && o.flips &&
        rec Γ a (.BVUnsignedToSigned a') .prim
      | none => false
    | _, _ => false) ||
  (match e, e' with
    | .BVNarrowingCast a v, .BVUnsignedToSigned (.BVNarrowingCast a' v') =>
      match widthE a' with
      | some u => decide (v = v') && decide (v ≤ u) &&
        rec Γ a (.BVUnsignedToSigned a') .prim
      | none => false
    | _, _ => false) ||
  (match e' with
    | .BVUnsignedToSigned (.BVSignedToUnsigned e'') =>
      signedOut e'' && rec Γ e e'' .prim
    | _ => false) ||
  (match e' with
    | .BVUnsignedToSigned (.IfExpr c' a' b') =>
      rec Γ e (.IfExpr c' (.BVUnsignedToSigned a') (.BVUnsignedToSigned b')) .prim
    | _ => false)

/-- The kinds of the characters and of the unit type. -/
def LK.conv : LK → Bool
  | .char | .unit => true
  | _ => false

theorem LK.conv_spec {k : LK} (h : k.conv = true) : k = .char ∨ k = .unit := by
  cases k <;> simp_all [LK.conv]

/-- The kind of the characters or of the unit type, where the kind of a variable or the form of
an expression tells it. -/
def convKindOf (Γ : Id → Option (Expr × LK)) : Expr → Option LK
  | .Variable x => match Γ x with
    | some (_, .char) => some .char
    | some (_, .unit) => some .unit
    | _ => none
  | .CharLiteral _ => some .char
  | .UnitLiteral => some .unit
  | .IfExpr _ a _ => convKindOf Γ a
  | _ => none

/-- The neutral element of the binary operation `o` on unsigned bit-vectors of the width `w`:
Logos reads `bvadd`, `bvmul`, `bvand`, `bvor` and `bvxor` with it as their last operand. -/
def BvBin.unit : BvBin → Int → Option Int
  | .plus, _ | .or, _ | .xor, _ => some 0
  | .times, _ => some 1
  | .and, w => some (2 ^ w.toNat - 1)
  | _, _ => none

/-- The operand `b'` and the width `w` of `o.e b' n`, where `n` is the neutral element of `o` at
the width `w`. -/
def neutralOf (o : BvBin) (e : Expr) : Option (Expr × Int) :=
  match binOf e with
  | some (o', b', .BVLiteral false w n) =>
    if o' = o ∧ o.unit w = some n then some (b', w) else none
  | _ => none

theorem neutralOf_spec {o : BvBin} {e b' : Expr} {w : Int} (h : neutralOf o e = some (b', w)) :
    ∃ n, e = o.e b' (.BVLiteral false w n) ∧ o.unit w = some n := by
  unfold neutralOf at h
  split at h
  · next o' b0 w0 n he =>
    split at h
    · next hc =>
      cases h
      obtain ⟨rfl, hn⟩ := hc
      exact ⟨n, binOf_spec he, hn⟩
    · cases h
  · cases h

/-- The width of the results of the unary operation `o` on bit-vectors of the width `u`. -/
def BvUn.width : BvUn → Int → Option Int
  | .not, u | .neg, u => some u
  | .wide v, _ | .narrow v, _ => if 0 < v then some v else none

/-- The signedness and the width of the bit-vectors that an expression evaluates to, where the
kinds of its variables or its form tell it: what the check of the lowering of a narrowing tries
the operand at. -/
def bvKindOf (Γ : Id → Option (Expr × LK)) : Expr → Option (Bool × Int)
  | .Variable x => match Γ x with
    | some (_, .bv s w) => some (s, w)
    | _ => none
  | .BVLiteral s w _ => some (s, w)
  | .BVNarrowingCast a v | .BVWideningCast a v => (bvKindOf Γ a).map fun (s, _) => (s, v)
  | .BVNot a | .UMinus a => bvKindOf Γ a
  | .BVAnd a _ | .BVOr a _ | .BVXor a _ | .BVShiftLeft a _ | .BVAShiftRight a _
  | .BVLShiftRight a _ | .Plus a _ | .Minus a _ | .Times a _ => bvKindOf Γ a
  | .IfExpr _ a _ => bvKindOf Γ a
  | _ => none

/-- Whether `x` are the bits of a bit-vector of the width `w`. -/
def bitsOk (w x : Int) : Bool := 0 < w && 0 ≤ x && x < 2 ^ w.toNat

theorem bitsOk_spec {w x : Int} (h : bitsOk w x = true) : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  simpa [bitsOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- The rules of the bit-vectors of a width (`LK.bv`), where `rec` is the check of the operands:
literals, the operations on operands of the width, the trailing neutral element of the
operations that Logos reads with one, and the narrowing of an operand of a known width. -/
def bvWArm (rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Bool :=
  (match e, e' with
    | .BVLiteral s w x, .BVLiteral s' w' x' =>
      !s && !s' && w == w' && x == x' && bitsOk w x && Sub (.bv false w) k
    | .BVLiteral s w x, .BVUnsignedToSigned (.BVLiteral s' w' x') =>
      s && !s' && w == w' && x == x' && bitsOk w x && Sub (.bv true w) k
    | _, _ => false) ||
  (match binOf e, binOf e' with
    | some (o, a, b), some (o', a', b'') => decide (o = o') &&
      match neutralOf o b'' with
      | some (b', w) => Sub (.bv false w) k && rec Γ a a' (.bv false w) &&
        rec Γ b b' (.bv false w)
      | none => false
    | _, _ => false) ||
  (match binOf e, e' with
    | some (o, a, b), .BVUnsignedToSigned e'' =>
      match binOf e'' with
      | some (o', a', b'') => decide (o = o') &&
        match neutralOf o b'' with
        | some (b', w) => Sub (.bv true w) k && rec Γ a (.BVUnsignedToSigned a') (.bv true w) &&
          rec Γ b (.BVUnsignedToSigned b') (.bv true w)
        | none => false
      | none => false
    | _, _ => false) ||
  (match k, binOf e, binOf e' with
    | .bv false w, some (o, a, b), some (o', a', b') => decide (o = o') &&
      rec Γ a a' (.bv false w) && rec Γ b b' (.bv false w)
    | _, _, _ => false) ||
  (match k, binOf e, e' with
    | .bv true w, some (o, a, b), .BVUnsignedToSigned e'' =>
      match binOf e'' with
      | some (o', a', b') => decide (o = o') && rec Γ a (.BVUnsignedToSigned a') (.bv true w) &&
        rec Γ b (.BVUnsignedToSigned b') (.bv true w)
      | none => false
    | _, _, _ => false) ||
  (match unOf e, unOf e', bvKindOf Γ e with
    | some (o, a), some (o', a'), some (_, v) => decide (o = o') &&
      match bvKindOf Γ a with
      | some (_, u) => o.width u == some v && Sub (.bv false v) k && rec Γ a a' (.bv false u)
      | none => false
    | _, _, _ => false) ||
  (match unOf e, e' with
    | some (o, a), .BVUnsignedToSigned e'' =>
      match unOf e'', bvKindOf Γ a with
      | some (o', a'), some (_, u) => decide (o = o') && o.flips && Sub (.bv true u) k &&
        rec Γ a (.BVUnsignedToSigned a') (.bv true u)
      | _, _ => false
    | _, _ => false) ||
  (match e, e' with
    | .BVNarrowingCast a v, .BVUnsignedToSigned (.BVNarrowingCast a' v') =>
      match bvKindOf Γ a with
      | some (_, u) => v == v' && decide (0 < v) && decide (v ≤ u) && Sub (.bv true v) k &&
        rec Γ a (.BVUnsignedToSigned a') (.bv true u)
      | none => false
    | _, _ => false) ||
  (match k, e' with
    | .bv true _, .BVUnsignedToSigned (.IfExpr c' a' b') =>
      rec Γ e (.IfExpr c' (.BVUnsignedToSigned a') (.BVUnsignedToSigned b')) k
    | _, _ => false)

mutual
/-- Whether `e` is lowered to `e'` with values of the kind `k`, in at most `n` steps of the
check. -/
def lowersCheck (S : LSig) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, e, e', k =>
    match e, e' with
    | .Error, _ => true
    | .Variable x, e' =>
      match Γ x with
      | some (y, k0) => exprEq 1000 y e' && Sub k0 k
      | none => false
    | .Let x a b, e' =>
      match findVar x 1000 b e' with
      | some a' =>
        (lowersCheck S n Γ a a' .int && lowersCheck S n (bindCtx Γ x (some (a', .int))) b e' k) ||
        (lowersCheck S n Γ a a' .prim &&
          lowersCheck S n (bindCtx Γ x (some (a', .prim))) b e' k) ||
        (lowersCheck S n Γ a a' .any && lowersCheck S n (bindCtx Γ x (some (a', .any))) b e' k)
      | none => lowersCheck S n (bindCtx Γ x none) b e' k
    | .IntegerLiteral a, .IntegerLiteral b => a == b && Sub .int k
    | .BooleanLiteral a, .BooleanLiteral b => a == b && Sub .bool k
    | .FractionLiteral a b, .FractionLiteral c d => a == c && b == d && Sub .prim k
    | .CharLiteral c, .BVLiteral s w x =>
      !s && w == 16 && x == c && decide (0 ≤ c) && decide (c < 65536) && Sub .char k
    | .BVLiteral s w x, .BVLiteral s' w' x' => s == s' && w == w' && x == x' && Sub .prim k ||
      bvWArm (lowersCheck S n) Γ (.BVLiteral s w x) (.BVLiteral s' w' x') k
    | .BVLiteral s w x, .BVUnsignedToSigned (.BVLiteral s' w' x') =>
      s && !s' && w == w' && x == x' && Sub .prim k ||
        bvWArm (lowersCheck S n) Γ (.BVLiteral s w x) (.BVUnsignedToSigned (.BVLiteral s' w' x')) k
    | .BVSignedToUnsigned a, e' => Sub .prim k && lowersCheck S n Γ a (.BVUnsignedToSigned e') .prim
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => Sub .prim k && lowersCheck S n Γ a a' .any
    | .BVToInt a, .BVToInt a' => Sub .int k && lowersCheck S n Γ a a' .any
    | .IntToBV w s a, .IntToBV w' s' a' =>
      w == w' && s == s' && Sub .prim k && lowersCheck S n Γ a a' .int
    | .IntToBV w s a, .BVUnsignedToSigned (.IntToBV w' s' a') =>
      s && !s' && w == w' && Sub .prim k && lowersCheck S n Γ a a' .int
    | .Plus a b, .Plus a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int &&
        match b' with
        | .Plus b'' (.IntegerLiteral z) => z == 0 && lowersCheck S n Γ b b'' .int
        | _ => false) ||
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any) ||
      bvWArm (lowersCheck S n) Γ (.Plus a b) (.Plus a' b') k
    | .Plus a (.IntegerLiteral 0), e' =>
      (Sub .int k && lowersCheck S n Γ a e' .int) ||
        (Sub .prim k && bvArm (lowersCheck S n) Γ (.Plus a (.IntegerLiteral 0)) e' ||
          bvWArm (lowersCheck S n) Γ (.Plus a (.IntegerLiteral 0)) e' k)
    | .Minus a b, .Minus a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any) ||
      bvWArm (lowersCheck S n) Γ (.Minus a b) (.Minus a' b') k
    | .Times a b, .Times a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int &&
        match b' with
        | .Times b'' (.IntegerLiteral z) => z == 1 && lowersCheck S n Γ b b'' .int
        | _ => false) ||
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any) ||
      bvWArm (lowersCheck S n) Γ (.Times a b) (.Times a' b') k
    | .UMinus a, .UMinus a' =>
      (Sub .int k && lowersCheck S n Γ a a' .int) || (Sub .prim k && lowersCheck S n Γ a a' .any) ||
      bvWArm (lowersCheck S n) Γ (.UMinus a) (.UMinus a') k
    | .Division a b, .Division a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any)
    | .Remainder a b, .Remainder a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any)
    | .Modulo a b, .Modulo a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any)
    | .LessThan a b, .LessThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .GreaterThan a b, .GreaterThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .LessEquals a b, .LessEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .GreaterEquals a b, .GreaterEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Equals a b, .Equals a' b' =>
      (Sub .prim k && lowersCheck S n Γ a a' .prim && lowersCheck S n Γ b b' .prim) ||
      (Sub .prim k && lowersCheck S n Γ a (.BVUnsignedToSigned a') .prim &&
        lowersCheck S n Γ b (.BVUnsignedToSigned b') .prim) ||
      (Sub .prim k && match wrapOf S Γ a with
        | some c => lowersCheck S n Γ a a' (.wrap c) && lowersCheck S n Γ b b' (.wrap c)
        | none => false) ||
      (Sub .prim k && match (dataKindOf S Γ a).orElse fun _ => dataKindOf S Γ b with
        | some s => S.eqSorts s && lowersCheck S n Γ a a' (.data s) &&
          lowersCheck S n Γ b b' (.data s)
        | none => false) ||
      (Sub .prim k && match elemKindOf S Γ 100 a with
        | some e => e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e)
        | none => false) ||
      (Sub .prim k && match (convKindOf Γ a).orElse fun _ => convKindOf Γ b with
        | some kc => kc.conv && lowersCheck S n Γ a a' kc &&
          lowersCheck S n Γ b b' kc
        | none => false)
    | .Not a, .Not a' => Sub .prim k && lowersCheck S n Γ a a' .any
    | .Implies a b, .Implies a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any ||
      Sub .prim k && isTrueLit a' && lowersCheck S n Γ (.Implies a b) b' .any
    | .And es, .And es' => Sub .prim k && lowersAll S n Γ es es'
    | .Or es, .Or es' => Sub .prim k && lowersAll S n Γ es es'
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S n Γ c c' .any && lowersCheck S n Γ b b' k &&
        (lowersCheck S n Γ a a' k || match c with
          | .Variable x => lowersCheck S n (trueCtx Γ x) a a' k
          | _ => false)
    | .Assume p a, .Assume p' a' => lowersCheck S n Γ p p' .any && lowersCheck S n Γ a a' k
    | .FunctionInvocation f tps es, .FunctionInvocation g _ es' =>
      match S.funs f with
      | some (g0, ks, k0) => g0 == g && Sub k0 k && finstOk S f tps && lowersArgs S n Γ es es' ks
      | none => false
    | .Application f es, .FunctionInvocation g _ (f' :: es') =>
      match S.apps g with
      | some (ks, k0) =>
        lowersCheck S n Γ f f' (.code g) && Sub k0 k && lowersArgs S n Γ es es' ks
      | none => false
    | .Application (.Lambda ps b) es, e' =>
      lowersCheck S n (betaCtx Γ (param_ids ps) es) b e' k
    | .Application (.FunctionInvocation f _ []) es, e' =>
      match S.inl f with
      | some ([], .Lambda ps b) =>
        S.tenv.isEmpty && lowersCheck S n (inlineCtx Γ (param_ids ps) es) b e' k
      | _ => false
    | .UninterpretedCall f tps es, .FunctionInvocation g _ (c' :: es') =>
      (match S.unints f, S.apps g with
      | some (c, g'), some (ks, k0) =>
        tps.isEmpty && g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks
      | _, _ => false) ||
      (match S.unintsT f, S.apps g with
      | some (θ, c, g'), some (ks, k0) =>
        tysAtB S.tenv tps θ && g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks
      | _, _ => false)
    | .UninterpretedCall f tps es, .Assume p' (.FunctionInvocation g tps' (c' :: es')) =>
      match S.unints f, S.apps g, S.urefs.lookup f with
      | some (c, g'), some (ks, k0), some (xs, r, pred) =>
        tps.isEmpty && g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks &&
          lowersCheck S.base n (refCtx xs ks es' r k0 (.FunctionInvocation g tps' (c' :: es')))
            pred p' .any
      | _, _, _ => false
    | .FunctionInvocation f _ es, e' =>
      match S.inl f with
      | some (ps, b) => S.tenv.isEmpty && ps.length == es.length &&
        lowersCheck S n (inlineCtx Γ ps es) b e' k
      | none => false
    | .ADT c tps es, .ADT c' _ es' =>
      match S.ctors c with
      | some c0 => c0 == c' &&
        ((match S.kinds c with
          | some (s, tps0, ks) => closedTys tps && tysEqB (erase_all tps) tps0 && Sub (.data s) k &&
            lowersArgs S n Γ es es' ks &&
            ks.all LK.plain
          | none => false) ||
          (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)))
      | none => false
    | .ADT c tps es, .Assume J (.ADT c' _ es') =>
      match S.ctors c, S.invs c with
      | some c0, some (p, fields, B) => c0 == c' &&
        (match instInv p fields es 1000 B with
          | some I => lowersCheck S n Γ I J .any
          | none => false) &&
        ((match S.kinds c with
          | some (s, tps0, ks) => closedTys tps && tysEqB (erase_all tps) tps0 && Sub (.data s) k &&
            lowersArgs S n Γ es es' ks &&
            ks.all LK.plain
          | none => false) ||
          (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)))
      | _, _ => false
    | .IsConstructor a c, .IsConstructor a' c' =>
      match S.ctors c with
      | some c0 => c0 == c' && Sub .prim k && lowersCheck S n Γ a a' .any
      | none => false
    | .ADTSelector a f, .ADTSelector a' f' =>
      match S.fields f with
      | some f0 => f0 == f' &&
        ((match S.fieldKinds f with
          | some (s, kf) => Sub kf k && kf.plain && lowersCheck S n Γ a a' (.data s)
          | none => false) ||
          (Sub .any k && lowersCheck S n Γ a a' .any))
      | none => false
    | .Forall [.Param x T] b, .Forall [.Param x' T'] b' =>
      Sub .prim k && S.urefs.isEmpty &&
        match T, T' with
        | .IntegerType, .IntegerType => lowersCheck S n (forallCtx Γ x x' .int) b b' .any
        | .BooleanType, .BooleanType => lowersCheck S n (forallCtx Γ x x' .prim) b b' .any
        | _, _ => false
    | .TupleSelect (.Tuple es) i, e' =>
      match nthE es i with
      | some e => lowersCheck S n Γ e e' k
      | none => false
    | .TupleSelect a i, .TupleSelect a' i' =>
      i == i' && ((Sub .any k && lowersCheck S n Γ a a' .any) ||
        match tupKindOf S Γ a with
        | some ks => match nthK ks i with
          | some k0 => Sub k0 k && lowersCheck S n Γ a a' (.tuple ks)
          | none => false
        | none => false)
    | .Tuple es, .Tuple es' =>
      (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)) ||
        match k with
        | .tuple ks => lowersArgs S n Γ es es' ks
        | _ => false
    | .Not (.GreaterThan a b), .LessEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not (.GreaterEquals a b), .LessThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not (.LessThan a b), .GreaterEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not (.LessEquals a b), .GreaterThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not a, .Implies (.BooleanLiteral true) a' =>
      Sub .prim k && lowersCheck S n Γ (.Not a) a' .any
    | .Not (.And []), .Or [] => Sub .prim k
    | .Not (.And (a :: es)), .Or (a' :: es') =>
      Sub .prim k && lowersCheck S n Γ (.Not a) a' .any &&
        lowersCheck S n Γ (.Not (.And es)) (.Or es') .prim
    | .Implies a b, .Or [na, b'] =>
      Sub .prim k && lowersCheck S n Γ (.Not a) na .any && lowersCheck S n Γ b b' .any
    | .IfExpr c a (.BooleanLiteral true), .Or [nc, a'] =>
      Sub .prim k && boolHead a && lowersCheck S n Γ (.Not c) nc .any &&
        lowersCheck S n Γ a a' .any
    | .Not (.Implies a b), .And [a', nb] =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ (.Not b) nb .any
    | .ElementOfSet a t, .ElementOfSet a' t' =>
      Sub .prim k && match elemKindOf S Γ 100 t with
        | some e => (lowersCheck S n Γ a a' e.lk && lowersCheck S n Γ t t' (.set e) &&
          e.ok S.eqSorts) ||
          (e.ok S.eqSorts && lowersCheck S n Γ a a' e.lk && lowersCheck S n Γ t t' (.mset e))
        | none => false
    | .SubsetOf a b, .SubsetOf a' b' =>
      Sub .prim k && match elemKindOf S Γ 100 a with
        | some e => e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e)
        | none => false
    | .SetAdd t a, .SetAdd t' a' =>
      match elemKindOf S Γ 100 (.SetAdd t a) with
      | some e => (Sub (.set e) k && lowersCheck S n Γ t t' (.set e) &&
        lowersCheck S n Γ a a' e.lk && e.ok S.eqSorts) ||
        foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.SetAdd t a) (.SetAdd t' a') ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ t t' (.mset e) &&
          lowersCheck S n Γ a a' e.lk)
      | none => false
    | .SetUnion a b, .SetUnion a' b' =>
      match elemKindOf S Γ 100 a with
      | some e =>
        (Sub (.set e) k && lowersCheck S n Γ a a' (.set e) && lowersCheck S n Γ b b' (.set e) &&
          e.ok S.eqSorts) ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e))
      | none => false
    | .SetIntersection a b, .SetIntersection a' b' =>
      match elemKindOf S Γ 100 a with
      | some e =>
        (Sub (.set e) k && lowersCheck S n Γ a a' (.set e) && lowersCheck S n Γ b b' (.set e) &&
          e.ok S.eqSorts) ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e))
      | none => false
    | .SetDifference a b, .SetDifference a' b' =>
      match elemKindOf S Γ 100 a with
      | some e =>
        (Sub (.set e) k && lowersCheck S n Γ a a' (.set e) && lowersCheck S n Γ b b' (.set e) &&
          e.ok S.eqSorts) ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e))
      | none => false
    | .FiniteSet es T, .FiniteSet es' T' =>
      match elemKindOf S Γ 100 (.FiniteSet es T) with
      | some e => (Sub (.set e) k && lowersArgs S n Γ es es' (es.map fun _ => e.lk) &&
        e.ok S.eqSorts) ||
        foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.FiniteSet es T)
          (.FiniteSet es' T')
      | none => false
    | .MapApply m x, .MapApply m' x' =>
      match mapKindOf Γ 100 m with
      | some (kk, w) =>
        Sub w.lk k && lowersCheck S n Γ m m' (.map kk w) && lowersCheck S n Γ x x' kk.lk &&
          kk.ok S.eqSorts
      | none => false
    | .MapUpdated m x y, .MapUpdated m' x' y' =>
      match mapKindOf Γ 100 m with
      | some (kk, w) =>
        Sub (.map kk w) k && lowersCheck S n Γ m m' (.map kk w) && lowersCheck S n Γ x x' kk.lk &&
          lowersCheck S n Γ y y' w.lk && kk.ok S.eqSorts
      | none => false
    | .MapMerge t a b, .FunctionInvocation g _ [t', a', b'] =>
      match mapKindOf Γ 100 a with
      | some (kk, w) =>
        S.merges g && Sub (.map kk w) k && lowersCheck S n Γ t t' (.set kk) &&
          lowersCheck S n Γ a a' (.map kk w) && lowersCheck S n Γ b b' (.map kk w) &&
          kk.key && w.key
      | none => false
    | .FiniteMap [] d K V, .FunctionInvocation g _ [d'] =>
      match primEK K, primEK V with
      | some kk, some w => S.consts g && Sub (.map kk w) k && lowersCheck S n Γ d d' w.lk
      | _, _ => false
    | .SetAdd t a, .FiniteSet es' T' =>
      (match t, es', elemKindOf S Γ 100 (.SetAdd t a) with
        | .FiniteSet [] _, [a'], some e =>
          Sub (.set e) k && lowersCheck S n Γ a a' e.lk && e.ok S.eqSorts
        | _, _, _ => false) ||
      foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.SetAdd t a)
        (.FiniteSet es' T')
    | .FiniteSet es T, .SetAdd t' a' =>
      foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.FiniteSet es T)
        (.SetAdd t' a')
    | e, e' => Sub .prim k && bvArm (lowersCheck S n) Γ e e' || bvWArm (lowersCheck S n) Γ e e' k

/-- Whether each of `es` is lowered to the expression of `es'` at its position, with any
values. -/
def lowersAll (S : LSig) : Nat → (Id → Option (Expr × LK)) → List Expr → List Expr → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], [] => true
  | n + 1, Γ, a :: es, a' :: es' => lowersCheck S n Γ a a' .any && lowersAll S n Γ es es'
  | _ + 1, _, _, _ => false

/-- Whether each of the arguments `es` is lowered to that of `es'` at its position, of the kind
of `ks` at its position. -/
def lowersArgs (S : LSig) :
    Nat → (Id → Option (Expr × LK)) → List Expr → List Expr → List LK → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, [], [], [] => true
  | n + 1, Γ, a :: es, a' :: es', k :: ks =>
    lowersCheck S n Γ a a' k && lowersArgs S n Γ es es' ks
  | _ + 1, _, _, _, _ => false
end


/-- `Lowers S Γ e e' k`: the expression `e` of the input is lowered to `e'`, and its values are
of the kind `k`, where each variable `x` of `Γ` is lowered to the expression `y` of
`Γ x = some (y, k)`, of the kind `k`: a variable, or what the value of a let is lowered to where
the lowering inlines it. The functions, the constructors and the fields of the input are those
of `S`. -/
inductive Lowers (S : LSig) : (Id → Option (Expr × LK)) → Expr → Expr → LK → Prop where
  | var {Γ : Id → Option (Expr × LK)} {x : Id} {y : Expr} {k : LK} (h : Γ x = some (y, k)) :
      Lowers S Γ (.Variable x) y k
  /-- A let whose value the lowering inlines. -/
  | letIn {Γ : Id → Option (Expr × LK)} {x : Id} {a a' b e' : Expr} {ka k : LK}
      (ha : Lowers S Γ a a' ka) (hb : Lowers S (bindCtx Γ x (some (a', ka))) b e' k) :
      Lowers S Γ (.Let x a b) e' k
  /-- A let whose variable the lowering drops. -/
  | letDrop {Γ : Id → Option (Expr × LK)} {x : Id} {a b e' : Expr} {k : LK}
      (hb : Lowers S (bindCtx Γ x none) b e' k) : Lowers S Γ (.Let x a b) e' k
  | int {Γ : Id → Option (Expr × LK)} (n : Int) :
      Lowers S Γ (.IntegerLiteral n) (.IntegerLiteral n) .int
  | bool {Γ : Id → Option (Expr × LK)} (b : Bool) :
      Lowers S Γ (.BooleanLiteral b) (.BooleanLiteral b) .bool
  | frac {Γ : Id → Option (Expr × LK)} (n d : Int) :
      Lowers S Γ (.FractionLiteral n d) (.FractionLiteral n d) .prim
  | bvLit {Γ : Id → Option (Expr × LK)} (s : Bool) (w x : Int) :
      Lowers S Γ (.BVLiteral s w x) (.BVLiteral s w x) .prim
  /-- A signed bit-vector, as Logos reads it: the signed view of an unsigned one. -/
  | bvSignedLit {Γ : Id → Option (Expr × LK)} (w x : Int) :
      Lowers S Γ (.BVLiteral true w x) (.BVUnsignedToSigned (.BVLiteral false w x)) .prim
  /-- The unsigned view of what is lowered to the signed view of an unsigned bit-vector. -/
  | toUnsigned {Γ : Id → Option (Expr × LK)} {a a' : Expr}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim) :
      Lowers S Γ (.BVSignedToUnsigned a) a' .prim
  | toSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.BVUnsignedToSigned a) (.BVUnsignedToSigned a') .prim
  /-- Signed bit-vectors are equal where their unsigned views are. -/
  | eqSigned {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim)
      (hb : Lowers S Γ b (.BVUnsignedToSigned b') .prim) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- A binary operation on bit-vectors, of operands lowered as themselves. -/
  | bin {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (o : BvBin) (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (o.e a b) (o.e a' b') .prim
  /-- A binary operation on signed bit-vectors: the signed view of the operation on their
  unsigned views, whose bits are the same. -/
  | binSigned {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (o : BvBin)
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim)
      (hb : Lowers S Γ b (.BVUnsignedToSigned b') .prim) :
      Lowers S Γ (o.e a b) (.BVUnsignedToSigned (o.e a' b')) .prim
  /-- A unary operation on bit-vectors, of an operand lowered as itself. -/
  | un {Γ : Id → Option (Expr × LK)} {a a' : Expr} (o : BvUn) (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (o.e a) (o.e a') .prim
  /-- A unary operation on a signed bit-vector whose bits don't depend on its signedness. -/
  | unSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (o : BvUn) (ho : o.flips = true)
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim) :
      Lowers S Γ (o.e a) (.BVUnsignedToSigned (o.e a')) .prim
  /-- The low bits of a signed bit-vector of a known width: those of its unsigned view. -/
  | narrowSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim) (hw : widthE a' = some u) (hv : v ≤ u) :
      Lowers S Γ (.BVNarrowingCast a v) (.BVUnsignedToSigned (.BVNarrowingCast a' v)) .prim
  /-- A character, as the unsigned bit-vector of 16 bits of its code. -/
  | charLit {Γ : Id → Option (Expr × LK)} {c : Int} (h : 0 ≤ c ∧ c < 65536) :
      Lowers S Γ (.CharLiteral c) (.BVLiteral false 16 c) .char
  /-- The equality of characters, or of values of the unit type, is that of what they are
  lowered to. -/
  | eqConv {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {k : LK} (hk : k = .char ∨ k = .unit)
      (ha : Lowers S Γ a a' k) (hb : Lowers S Γ b b' k) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- An unsigned bit-vector of the width `w`. -/
  | bvLitW {Γ : Id → Option (Expr × LK)} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      Lowers S Γ (.BVLiteral false w x) (.BVLiteral false w x) (.bv false w)
  /-- A signed bit-vector of the width `w`, as Logos reads it. -/
  | bvSignedLitW {Γ : Id → Option (Expr × LK)} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      Lowers S Γ (.BVLiteral true w x) (.BVUnsignedToSigned (.BVLiteral false w x)) (.bv true w)
  /-- A binary operation on unsigned bit-vectors of the width `w`. -/
  | binW {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {w : Int} (o : BvBin)
      (ha : Lowers S Γ a a' (.bv false w)) (hb : Lowers S Γ b b' (.bv false w)) :
      Lowers S Γ (o.e a b) (o.e a' b') (.bv false w)
  /-- A binary operation on signed bit-vectors of the width `w`. -/
  | binSignedW {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {w : Int} (o : BvBin)
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') (.bv true w))
      (hb : Lowers S Γ b (.BVUnsignedToSigned b') (.bv true w)) :
      Lowers S Γ (o.e a b) (.BVUnsignedToSigned (o.e a' b')) (.bv true w)
  /-- An unsigned bit-vector of the width `w` is the operation `o` on it and the neutral element
  of `o`, which Logos reads as the last operand of `o`. -/
  | neutral {Γ : Id → Option (Expr × LK)} {e e' : Expr} {w n : Int} (o : BvBin)
      (hn : o.unit w = some n) (h : Lowers S Γ e e' (.bv false w)) :
      Lowers S Γ e (o.e e' (.BVLiteral false w n)) (.bv false w)
  /-- The same of the unsigned view of a signed bit-vector. -/
  | neutralSigned {Γ : Id → Option (Expr × LK)} {e e' : Expr} {w n : Int} (o : BvBin)
      (hn : o.unit w = some n) (h : Lowers S Γ e (.BVUnsignedToSigned e') (.bv true w)) :
      Lowers S Γ e (.BVUnsignedToSigned (o.e e' (.BVLiteral false w n))) (.bv true w)
  /-- A unary operation on an unsigned bit-vector of the width `u`. -/
  | unW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int} (o : BvUn)
      (hv : o.width u = some v) (ha : Lowers S Γ a a' (.bv false u)) :
      Lowers S Γ (o.e a) (o.e a') (.bv false v)
  /-- A unary operation on a signed bit-vector of the width `u` whose bits don't depend on its
  signedness. -/
  | unSignedW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u : Int} (o : BvUn)
      (ho : o.flips = true) (ha : Lowers S Γ a (.BVUnsignedToSigned a') (.bv true u)) :
      Lowers S Γ (o.e a) (.BVUnsignedToSigned (o.e a')) (.bv true u)
  /-- The low bits of a signed bit-vector of the width `u`: those of its unsigned view. -/
  | narrowSignedW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') (.bv true u)) (hv : 0 < v) (hvu : v ≤ u) :
      Lowers S Γ (.BVNarrowingCast a v) (.BVUnsignedToSigned (.BVNarrowingCast a' v)) (.bv true v)
  /-- A conditional of signed bit-vectors: the signed view of the conditional of their unsigned
  views. -/
  | pullIte {Γ : Id → Option (Expr × LK)} {e c' a' b' : Expr} {k : LK}
      (h : Lowers S Γ e (.IfExpr c' (.BVUnsignedToSigned a') (.BVUnsignedToSigned b')) k) :
      Lowers S Γ e (.BVUnsignedToSigned (.IfExpr c' a' b')) k
  /-- A signed bit-vector is the signed view of its unsigned view. -/
  | resign {Γ : Id → Option (Expr × LK)} {e e' : Expr} (h : Lowers S Γ e e' .prim)
      (hs : signedOut e' = true) :
      Lowers S Γ e (.BVUnsignedToSigned (.BVSignedToUnsigned e')) .prim
  /-- An error has no value, whatever it is lowered to. -/
  | error {Γ : Id → Option (Expr × LK)} (e' : Expr) (k : LK) : Lowers S Γ .Error e' k
  | weaken {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k k' : LK} (h : Lowers S Γ e e' k)
      (hs : Sub k k' = true) : Lowers S Γ e e' k'
  | plusInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Plus a b) (.Plus a' b') .int
  /-- A sum of two integers, as Logos reads it. -/
  | plusZero {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) :
      Lowers S Γ (.Plus a b) (.Plus a' (.Plus b' (.IntegerLiteral 0))) .int
  /-- A sum with zero, which Inox simplifies away. -/
  | plusZeroR {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .int) :
      Lowers S Γ (.Plus a (.IntegerLiteral 0)) a' .int
  | plus {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Plus a b) (.Plus a' b') .prim
  | minusInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Minus a b) (.Minus a' b') .int
  | minus {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Minus a b) (.Minus a' b') .prim
  | timesInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Times a b) (.Times a' b') .int
  | times {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Times a b) (.Times a' b') .prim
  | uminusInt {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .int) :
      Lowers S Γ (.UMinus a) (.UMinus a') .int
  /-- The integer of a bit-vector, which is that of the bit-vector it is lowered to, the same
  value. -/
  | bv2int {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.BVToInt a) (.BVToInt a') .int
  /-- The bit-vector of an integer. -/
  | int2bv {Γ : Id → Option (Expr × LK)} {a a' : Expr} (w : Int) (s : Bool)
      (ha : Lowers S Γ a a' .int) : Lowers S Γ (.IntToBV w s a) (.IntToBV w s a') .prim
  /-- The signed bit-vector of an integer, as Logos reads it: the signed view of the unsigned
  one. -/
  | int2bvSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (w : Int)
      (ha : Lowers S Γ a a' .int) :
      Lowers S Γ (.IntToBV w true a) (.BVUnsignedToSigned (.IntToBV w false a')) .prim
  | uminus {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.UMinus a) (.UMinus a') .prim
  /-- A product of two integers, as Logos reads it. -/
  | timesOne {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) :
      Lowers S Γ (.Times a b) (.Times a' (.Times b' (.IntegerLiteral 1))) .int
  | divInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Division a b) (.Division a' b') .int
  | modInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Modulo a b) (.Modulo a' b') .int
  | remInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Remainder a b) (.Remainder a' b') .int
  | div {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Division a b) (.Division a' b') .prim
  | rem {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Remainder a b) (.Remainder a' b') .prim
  | mod {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Modulo a b) (.Modulo a' b') .prim
  | lt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.LessThan a b) (.LessThan a' b') .prim
  | gt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.GreaterThan a b) (.GreaterThan a' b') .prim
  | le {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.LessEquals a b) (.LessEquals a' b') .prim
  | ge {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.GreaterEquals a b) (.GreaterEquals a' b') .prim
  /-- Primitive values are equal alike in both programs. -/
  | eq {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .prim)
      (hb : Lowers S Γ b b' .prim) : Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  | not {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.Not a) (.Not a') .prim
  /-- The negation of a comparison, as Logos reads it: the opposite comparison. -/
  | notGt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.GreaterThan a b)) (.LessEquals a' b') .prim
  | notGe {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.GreaterEquals a b)) (.LessThan a' b') .prim
  | notLt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.LessThan a b)) (.GreaterEquals a' b') .prim
  | notLe {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.LessEquals a b)) (.GreaterThan a' b') .prim
  /-- A negation, as what is implied by true. -/
  | notTrue {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ (.Not a) a' .any) :
      Lowers S Γ (.Not a) (.Implies (.BooleanLiteral true) a') .prim
  /-- An implication, as the disjunction of the negation of its premise and its conclusion. -/
  | implOr {Γ : Id → Option (Expr × LK)} {a b na b' : Expr} (ha : Lowers S Γ (.Not a) na .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Implies a b) (.Or [na, b']) .prim
  /-- A conditional whose else branch is `true` and whose then branch is a Boolean, as the
  disjunction of the negation of its condition and its then branch. -/
  | iteOr {Γ : Id → Option (Expr × LK)} {c a nc a' : Expr} (hh : boolHead a = true)
      (hc : Lowers S Γ (.Not c) nc .any) (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.IfExpr c a (.BooleanLiteral true)) (.Or [nc, a']) .prim
  /-- The negation of an implication, as the conjunction of its premise and the negation of its
  conclusion. -/
  | notImpl {Γ : Id → Option (Expr × LK)} {a b a' nb : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ (.Not b) nb .any) : Lowers S Γ (.Not (.Implies a b)) (.And [a', nb]) .prim
  /-- An implication, as what is implied by true. -/
  | implTrue {Γ : Id → Option (Expr × LK)} {a b e' : Expr}
      (h : Lowers S Γ (.Implies a b) e' .any) :
      Lowers S Γ (.Implies a b) (.Implies (.BooleanLiteral true) e') .prim
  /-- The negation of a conjunction, as the disjunction of the negations. -/
  | notAndNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.Not (.And [])) (.Or []) .prim
  | notAndCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ (.Not a) a' .any) (hr : Lowers S Γ (.Not (.And es)) (.Or es') .prim) :
      Lowers S Γ (.Not (.And (a :: es))) (.Or (a' :: es')) .prim
  | implies {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Implies a b) (.Implies a' b') .prim
  | andNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.And []) (.And []) .prim
  | andCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ a a' .any) (hr : Lowers S Γ (.And es) (.And es') .prim) :
      Lowers S Γ (.And (a :: es)) (.And (a' :: es')) .prim
  | orNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.Or []) (.Or []) .prim
  | orCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ a a' .any) (hr : Lowers S Γ (.Or es) (.Or es') .prim) :
      Lowers S Γ (.Or (a :: es)) (.Or (a' :: es')) .prim
  | ite {Γ : Id → Option (Expr × LK)} {c c' a a' b b' : Expr} {k : LK}
      (hc : Lowers S Γ c c' .any) (ha : Lowers S Γ a a' k) (hb : Lowers S Γ b b' k) :
      Lowers S Γ (.IfExpr c a b) (.IfExpr c' a' b') k
  /-- A conditional on a variable, whose first branch is lowered where the variable is
  `true`. -/
  | iteVar {Γ : Id → Option (Expr × LK)} {x : Id} {c' a a' b b' : Expr} {k : LK}
      (hc : Lowers S Γ (.Variable x) c' .any) (ha : Lowers S (trueCtx Γ x) a a' k)
      (hb : Lowers S Γ b b' k) : Lowers S Γ (.IfExpr (.Variable x) a b) (.IfExpr c' a' b') k
  | assume {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK}
      (hp : Lowers S Γ p p' .any) (ha : Lowers S Γ a a' k) :
      Lowers S Γ (.Assume p a) (.Assume p' a') k
  /-- A universal quantifier over the integers or the Booleans. -/
  | forallQ {Γ : Id → Option (Expr × LK)} {x x' : Id} {T : Ty} {k : LK} {b b' : Expr}
      (hT : (T = .IntegerType ∧ k = .int) ∨ (T = .BooleanType ∧ k = .prim))
      (hnr : S.urefs = [])
      (hb : Lowers S (forallCtx Γ x x' k) b b' .any) :
      Lowers S Γ (.Forall [.Param x T] b) (.Forall [.Param x' T] b') .prim
  | tupleNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.Tuple []) (.Tuple []) (.tuple [])
  | tupleCons {Γ : Id → Option (Expr × LK)} {e e' : Expr} {es es' : List Expr} {k : LK}
      {ks : List LK} (he : Lowers S Γ e e' k)
      (hr : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.Tuple (e :: es)) (.Tuple (e' :: es')) (.tuple (k :: ks))
  /-- A call of a function, whatever its type arguments. -/
  | call {Γ : Id → Option (Expr × LK)} {f g : Id} {ks : List LK} {k : LK} {tps tps' : List Ty}
      {es es' : List Expr} (hf : S.funs f = some (g, ks, k))
      (hi : ∀ θ, S.finst f = some θ → TysAt S.tenv tps θ)
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.FunctionInvocation f tps es) (.FunctionInvocation g tps' es') k
  /-- An application of a function value, of the code kind of `g`, which is a call of `g` with
  its code and the arguments. -/
  | app {Γ : Id → Option (Expr × LK)} {f f' : Expr} {g : Id} {ks : List LK} {k : LK}
      {tps' : List Ty} {es es' : List Expr} (hf : Lowers S Γ f f' (.code g))
      (hg : S.apps g = some (ks, k)) (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.Application f es) (.FunctionInvocation g tps' (f' :: es')) k
  /-- The application of a lambda: its body, where its parameters are its arguments, variables
  or integers, and the variables that it captures are those of `Γ`. -/
  | beta {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {es : List Expr} {e' : Expr}
      {k : LK} (hb : Lowers S (betaCtx Γ (param_ids ps) es) b e' k) :
      Lowers S Γ (.Application (.Lambda ps b) es) e' k
  /-- The application of a call of a function of the input without parameters whose body is a
  lambda: the body of the lambda, where its parameters are the arguments, variables or
  integers. -/
  | betaInl {Γ : Id → Option (Expr × LK)} {f : Id} {tps : List Ty} {ps : List Param} {b : Expr}
      {es : List Expr} {e' : Expr} {k : LK} (hf : S.inl f = some ([], .Lambda ps b))
      (h0 : S.tenv = []) (hb : Lowers S (inlineCtx Γ (param_ids ps) es) b e' k) :
      Lowers S Γ (.Application (.FunctionInvocation f tps []) es) e' k
  /-- A call of an uninterpreted function without type arguments: the call of the function that
  applications of function values of the code of its interpretation call, with that code, which
  a function of no parameters gives, and the arguments. -/
  | unint {Γ : Id → Option (Expr × LK)} {f c g : Id} {ks : List LK} {k : LK}
      {tps' tpc : List Ty} {es es' : List Expr} (hu : S.unints f = some (c, g))
      (hg : S.apps g = some (ks, k)) (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.UninterpretedCall f [] es)
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) k
  /-- A call of an uninterpreted function with type arguments, of their types at its one
  instance: the call of the function that applications of function values of the code of its
  interpretation at that instance call, with that code, which a function of no parameters gives,
  and the arguments. -/
  | unintT {Γ : Id → Option (Expr × LK)} {f c g : Id} {ks : List LK} {k : LK}
      {tps θ tps' tpc : List Ty} {es es' : List Expr} (hu : S.unintsT f = some (θ, c, g))
      (ht : TysAt S.tenv tps θ) (hg : S.apps g = some (ks, k))
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.UninterpretedCall f tps es)
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) k
  /-- A call of an uninterpreted function without type arguments whose result is refined: the
  call of `unint`, under the assumption of the refinement, lowered with `S.base` where its
  parameters are the lowered arguments and its result is the lowered call. -/
  | unintRef {Γ : Id → Option (Expr × LK)} {f c g r : Id} {xs : List Id} {ks : List LK}
      {k : LK} {tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr} {n : Nat}
      (hu : S.unints f = some (c, g)) (hg : S.apps g = some (ks, k))
      (hr : S.urefs.lookup f = some (xs, r, pred))
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hp : lowersCheck S.base n (refCtx xs ks es' r k
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred p' .any = true) :
      Lowers S Γ (.UninterpretedCall f [] es)
        (.Assume p' (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) k
  /-- A call of a function of the input that is inlined: its body, where its parameters are
  its arguments. -/
  | inline {Γ : Id → Option (Expr × LK)} {f : Id} {tps : List Ty} {es : List Expr} {e' : Expr}
      {k : LK} {ps : List Id} {body : Expr} (hf : S.inl f = some (ps, body))
      (h0 : S.tenv = []) (hl : ps.length = es.length)
      (hb : Lowers S (inlineCtx Γ ps es) body e' k) :
      Lowers S Γ (.FunctionInvocation f tps es) e' k
  /-- The selection of a component of a tuple that is constructed: the component. -/
  | tupleSel {Γ : Id → Option (Expr × LK)} {es : List Expr} {i : Int} {e e' : Expr} {k : LK}
      (hi : nthE es i = some e) (h : Lowers S Γ e e' k) :
      Lowers S Γ (.TupleSelect (.Tuple es) i) e' k
  /-- The selection of a component of a tuple of any values. -/
  | tupSel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {i : Int} (he : Lowers S Γ e e' .any) :
      Lowers S Γ (.TupleSelect e i) (.TupleSelect e' i) .any
  /-- The selection of a component of a tuple of components of their kinds: the selection, of
  the kind of the component. -/
  | tupSelK {Γ : Id → Option (Expr × LK)} {e e' : Expr} {i : Int} {ks : List LK} {k : LK}
      (he : Lowers S Γ e e' (.tuple ks)) (hk : nthK ks i = some k) :
      Lowers S Γ (.TupleSelect e i) (.TupleSelect e' i) k
  /-- A tuple of values of kinds that relate them as any values. -/
  | tupAny {Γ : Id → Option (Expr × LK)} {ks : List LK} {es es' : List Expr}
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) (hp : ks.all LK.plain = true) :
      Lowers S Γ (.Tuple es) (.Tuple es') .any
  /-- A construction, of a constructor of a sort without an invariant (`Ctors`). -/
  | adt {Γ : Id → Option (Expr × LK)} {c c' : Id} {ks : List LK} {tps tps' : List Ty}
      {es es' : List Expr} (hc : S.ctors c = some c')
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) (hp : ks.all LK.plain = true) :
      Lowers S Γ (.ADT c tps es) (.ADT c' tps' es') .any
  | isCtor {Γ : Id → Option (Expr × LK)} {e e' : Expr} {c c' : Id} (hc : S.ctors c = some c')
      (he : Lowers S Γ e e' .any) : Lowers S Γ (.IsConstructor e c) (.IsConstructor e' c') .prim
  | sel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {f f' : Id} (hf : S.fields f = some f')
      (he : Lowers S Γ e e' .any) : Lowers S Γ (.ADTSelector e f) (.ADTSelector e' f') .any
  /-- A construction of a value of a datatype, from fields of their kinds. -/
  | adtData {Γ : Id → Option (Expr × LK)} {c c' s : Id} {ks : List LK} {tps tps' : List Ty}
      {es es' : List Expr} {tps0 : List Ty} (hc : S.ctors c = some c')
      (hk : S.kinds c = some (s, tps0, ks))
      (htp : closedTys tps = true ∧ erase_all tps = tps0) (ha : Lowers S Γ (.Tuple es) (.Tuple
          es') (.tuple ks))
      (hp : ks.all LK.plain = true) :
      Lowers S Γ (.ADT c tps es) (.ADT c' tps' es') (.data s)
  /-- A construction of a constructor of a sort with an invariant, which holds of the arguments
  where the construction has a value: any value, or one of the datatype of the constructor where
  the arguments are of the kinds of its fields. -/
  | adtInv {Γ : Id → Option (Expr × LK)} {c c' p : Id} {fields : List Param} {B I J : Expr}
      {n : Nat} {ks : List LK} {k : LK} {tps tps' : List Ty} {es es' : List Expr}
      (hc : S.ctors c = some c') (hv : S.invs c = some (p, fields, B))
      (hI : instInv p fields es n B = some I) (hi : Lowers S Γ I J .any)
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hk : k = .any ∨ ∃ s tps0, k = .data s ∧ S.kinds c = some (s, tps0, ks) ∧
        closedTys tps = true ∧ erase_all tps = tps0)
      (hp : ks.all LK.plain = true) :
      Lowers S Γ (.ADT c tps es) (.Assume J (.ADT c' tps' es')) k
  /-- A selection of a field of a value of a datatype, of the kind of the field. -/
  | selData {Γ : Id → Option (Expr × LK)} {e e' : Expr} {f f' s : Id} {k : LK}
      (hf : S.fields f = some f') (hk : S.fieldKinds f = some (s, k)) (hp : k.plain = true)
      (he : Lowers S Γ e e' (.data s)) : Lowers S Γ (.ADTSelector e f) (.ADTSelector e' f') k
  /-- Values of an uninterpreted sort are equal where their wrappers are. -/
  | eqWrap {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {c : Id}
      (ha : Lowers S Γ a a' (.wrap c)) (hb : Lowers S Γ b b' (.wrap c)) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- Values of a datatype whose equality is kept are equal where what they are lowered to
  are. -/
  | eqData {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {s : Id}
      (hs : S.eqSorts s = true) (ha : Lowers S Γ a a' (.data s))
      (hb : Lowers S Γ b b' (.data s)) : Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- The membership of an element in a set, of elements of a kind of `EK`. -/
  | member {Γ : Id → Option (Expr × LK)} {a a' t t' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' e.lk) (ht : Lowers S Γ t t' (.set e)) :
      Lowers S Γ (.ElementOfSet a t) (.ElementOfSet a' t') .prim
  /-- The membership of an element in a set that is lowered member by member. -/
  | memberM {Γ : Id → Option (Expr × LK)} {a a' t t' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' e.lk) (ht : Lowers S Γ t t' (.mset e)) :
      Lowers S Γ (.ElementOfSet a t) (.ElementOfSet a' t') .prim
  /-- The inclusion of a set in another, of sets related member by member. -/
  | subsetM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SubsetOf a b) (.SubsetOf a' b') .prim
  /-- The equality of sets related member by member. -/
  | eqSetM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- A set that is built of elements (`flat`) is lowered to a finite set of what they are
  lowered to, in any order, with or without repetitions: member by member. -/
  | foldSet {Γ : Id → Option (Expr × LK)} {t t' : Expr} {es es1' es' : List Expr}
      {e : EK} (hok : e.ok S.eqSorts = true) (hf : flat t = some es)
      (h : Lowers S Γ (.Tuple es) (.Tuple es1') (.tuple (es.map fun _ => e.lk)))
      (hf' : flat t' = some es')
      (h1 : ∀ x ∈ es', x ∈ es1') (h2 : ∀ x ∈ es1', x ∈ es') :
      Lowers S Γ t t' (.mset e)
  /-- The empty set with one more element is lowered to the set of that element. -/
  | addEmpty {Γ : Id → Option (Expr × LK)} {a a' : Expr} {T T' : Ty} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' e.lk) :
      Lowers S Γ (.SetAdd (.FiniteSet [] T) a) (.FiniteSet [a'] T') (.set e)
  /-- A set with one more element, of elements of a kind of `EK`. -/
  | setAdd {Γ : Id → Option (Expr × LK)} {t t' a a' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ht : Lowers S Γ t t' (.set e)) (ha : Lowers S Γ a a' e.lk) :
      Lowers S Γ (.SetAdd t a) (.SetAdd t' a') (.set e)
  /-- The union of two sets of elements of a kind of `EK`. -/
  | setUnion {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.set e)) (hb : Lowers S Γ b b' (.set e)) :
      Lowers S Γ (.SetUnion a b) (.SetUnion a' b') (.set e)
  /-- The intersection of two sets of elements of a kind of `EK`. -/
  | setInter {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.set e)) (hb : Lowers S Γ b b' (.set e)) :
      Lowers S Γ (.SetIntersection a b) (.SetIntersection a' b') (.set e)
  /-- The difference of two sets of elements of a kind of `EK`. -/
  | setDiff {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.set e)) (hb : Lowers S Γ b b' (.set e)) :
      Lowers S Γ (.SetDifference a b) (.SetDifference a' b') (.set e)
  /-- A set with one more element, of a kind of sets that are related member by member. -/
  | setAddM {Γ : Id → Option (Expr × LK)} {t t' a a' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ht : Lowers S Γ t t' (.mset e)) (ha : Lowers S Γ a a' e.lk) :
      Lowers S Γ (.SetAdd t a) (.SetAdd t' a') (.mset e)
  /-- The union of two sets that are related member by member. -/
  | setUnionM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SetUnion a b) (.SetUnion a' b') (.mset e)
  /-- The intersection of two sets that are related member by member. -/
  | setInterM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SetIntersection a b) (.SetIntersection a' b') (.mset e)
  /-- The difference of two sets that are related member by member. -/
  | setDiffM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SetDifference a b) (.SetDifference a' b') (.mset e)
  /-- The set of elements of a kind of `EK`, of any type of elements. -/
  | finiteSet {Γ : Id → Option (Expr × LK)} {es es' : List Expr} {T T' : Ty} {e : EK}
      (hok : e.ok S.eqSorts = true)
      (h : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple (es.map fun _ => e.lk))) :
      Lowers S Γ (.FiniteSet es T) (.FiniteSet es' T') (.set e)
  /-- The value of a key in a map, of keys and values of kinds of `EK`. -/
  | mapApply {Γ : Id → Option (Expr × LK)} {m m' x x' : Expr} {kk w : EK}
      (hok : kk.ok S.eqSorts = true) (hm : Lowers S Γ m m' (.map kk w)) (hx : Lowers S Γ x x' kk.lk) :
      Lowers S Γ (.MapApply m x) (.MapApply m' x') w.lk
  /-- A map with the value of a key updated, of keys and values of kinds of `EK`. -/
  | mapUpdated {Γ : Id → Option (Expr × LK)} {m m' x x' y y' : Expr} {kk w : EK}
      (hok : kk.ok S.eqSorts = true) (hm : Lowers S Γ m m' (.map kk w))
      (hx : Lowers S Γ x x' kk.lk) (hy : Lowers S Γ y y' w.lk) :
      Lowers S Γ (.MapUpdated m x y) (.MapUpdated m' x' y') (.map kk w)
  /-- A merge of maps, lowered to a call of a function that evaluates to the merge of its
  arguments (`MergeOk`). -/
  | mapMerge {Γ : Id → Option (Expr × LK)} {t t' a a' b b' : Expr} {kk w : EK} {g : Id}
      {tps : List Ty} (hg : S.merges g = true) (hkk : kk.key = true) (hw : w.key = true)
      (ht : Lowers S Γ t t' (.set kk)) (ha : Lowers S Γ a a' (.map kk w))
      (hb : Lowers S Γ b b' (.map kk w)) :
      Lowers S Γ (.MapMerge t a b) (.FunctionInvocation g tps [t', a', b']) (.map kk w)
  /-- A constant map, lowered to a call of a function that evaluates to the constant map of its
  argument (`ConstOk`), which Logos reads where it doesn't read constant arrays. -/
  | constMap {Γ : Id → Option (Expr × LK)} {d d' : Expr} {K V : Ty} {kk w : EK} {g : Id}
      {tps : List Ty} (hg : S.consts g = true) (hd : Lowers S Γ d d' w.lk) :
      Lowers S Γ (.FiniteMap [] d K V) (.FunctionInvocation g tps [d']) (.map kk w)

/-- The variables of the body of a function: its parameters `params`, which are the parameters
`params'` of the function that it is lowered to, of the kinds `ks`. -/
def paramsCtx (params params' : List Id) (ks : List LK) : Id → Option (Expr × LK) :=
  fun x => ((params.zip (params'.zip ks)).lookup x).map fun p => (.Variable p.1, p.2)

/-- The functions of `S` are those of `Ps`, whose type parameters the relation ignores, and
their bodies are lowered to those of their functions in `P`, without type parameters, whose
parameters are distinct. -/
def Funs (Ps P : Program) (S : LSig) : Prop :=
  ∀ f g ks k, S.funs f = some (g, ks, k) → ∃ tparams params params' body body',
    FunIn f tparams params body Ps ∧ FunIn g [] params' body' P ∧ params'.Nodup ∧
      params.length = ks.length ∧ params'.length = ks.length ∧
      Lowers (S.scope f tparams) (paramsCtx params params' ks) body body' k

/-- The program has the constructor `c`, with the fields `fs`, of a sort without an
invariant. -/
def CtorOf (c : Id) (fs : List Param) : Program → Prop
  | .Program _ cs ss _ _ _ => ∃ s tps eq, lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s tps none eq)

/-- The program has the constructor `c`, with the fields `fs`. -/
def CtorIn (c : Id) (fs : List Param) : Program → Prop
  | .Program _ cs _ _ _ _ => ∃ s, lookup_ctor cs c = .Ok (.Constructor c s fs)

/-- The names of the fields. -/
def fieldNames : List Param → List Id
  | [] => []
  | .Param f _ :: fs => f :: fieldNames fs

/-- The fields `fs'` are those of `F` of the fields `fs`, position by position. -/
def FieldsOk (F : Id → Option Id) : List Id → List Id → Prop
  | [], [] => True
  | f :: fs, f' :: fs' => F f = some f' ∧ FieldsOk F fs fs'
  | _, _ => False

/-- The fields `fs` are of the datatype `s` and of the kinds `ks` in `F`, position by
position. -/
def FieldKinds (F : Id → Option (Id × LK)) (s : Id) : List Param → List LK → Prop
  | [], [] => True
  | .Param f _ :: fs, k :: ks => F f = some (s, k) ∧ FieldKinds F s fs ks
  | _, _ => False

/-- The constructors of `S` are those of `Ps`, and their constructors in `P` are of sorts
without invariants, with the fields of `S` at the same positions. The constructors and the
fields of `S` are distinct, as their names in `P` are. The constructors of `S.kinds` are those
of `Ps` too, whose fields are of the kinds of `S.fieldKinds`, and the invariants of `S.invs` are
those of the sorts of their constructors in `Ps`. -/
structure Ctors (Ps P : Program) (S : LSig) : Prop where
  ctor : ∀ c c', S.ctors c = some c' → ∃ fs fs', CtorIn c fs Ps ∧ CtorOf c' fs' P ∧
    FieldsOk S.fields (fieldNames fs) (fieldNames fs')
  ctorInj : ∀ c d c', S.ctors c = some c' → S.ctors d = some c' → c = d
  fieldInj : ∀ f g f', S.fields f = some f' → S.fields g = some f' → f = g
  kinds : ∀ c s tps ks, S.kinds c = some (s, tps, ks) →
    ∃ fs, CtorIn c fs Ps ∧ FieldKinds S.fieldKinds s fs ks
  inv : ∀ c p fs B, S.invs c = some (p, fs, B) → ∃ fns cs ss is eqm ft c0 s s0 tps eq inv tparams,
    Ps = .Program fns cs ss is eqm ft ∧ lookup_ctor cs c = .Ok (.Constructor c0 s fs) ∧
      lookup_sort ss s = .Ok (.Sort s0 tps (some inv) eq) ∧ FunIn inv tparams [p] B Ps
  /-- the sorts of `P` have no equalities of their own, as those of Logos don't -/
  noEq : ∀ c, sort_equality P c = none
  /-- the fields of the datatypes of `eqSorts` are of the kinds of `eqKind` -/
  eqKinds : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → S.eqSorts s = true →
    ks.all (eqKind S.eqSorts) = true := by intros; simp_all
  /-- where the equality of a datatype is kept, the sorts of the input have no equalities of
  their own -/
  eqSrc : ∀ s, S.eqSorts s = true → ∀ c, sort_equality Ps c = none := by intros; simp_all

/-! ## Values -/

theorem real_prim {n d : Int} {v : Value} (h : real n d = .Ok v) : IsPrim v = true := by
  unfold real at h
  split at h
  · cases h
  · cases h; rfl

local macro "prim_of" h:ident : tactic => `(tactic| (
  repeat' (first | split at $h:ident | (dsimp only at $h:ident))
  all_goals first
    | (cases $h:ident; done)
    | (cases $h:ident; rfl)
    | exact real_prim $h:ident
    | (cases $h:ident; simp [bv, IsPrim])
    | skip))

theorem plus_prim {a b v : Value} (h : arith_plus a b = .Ok v) : IsPrim v = true := by
  unfold arith_plus at h; prim_of h

theorem minus_prim {a b v : Value} (h : arith_minus a b = .Ok v) : IsPrim v = true := by
  unfold arith_minus at h; prim_of h

theorem times_prim {a b v : Value} (h : arith_times a b = .Ok v) : IsPrim v = true := by
  unfold arith_times at h; prim_of h

theorem neg_prim {a v : Value} (h : arith_neg a = .Ok v) : IsPrim v = true := by
  unfold arith_neg at h; prim_of h

theorem div_prim {a b v : Value} (h : arith_div a b = .Ok v) : IsPrim v = true := by
  unfold arith_div at h; prim_of h

theorem rem_prim {a b v : Value} (h : arith_rem a b = .Ok v) : IsPrim v = true := by
  unfold arith_rem at h; prim_of h

theorem mod_prim {a b v : Value} (h : arith_mod a b = .Ok v) : IsPrim v = true := by
  unfold arith_mod at h; prim_of h

theorem mem_of_lookup {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      simp [List.lookup] at h
      simp [h]
    · have hb : (c == d) = false := by simpa using hcd
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)


theorem plus_args {a b v : Value} (h : arith_plus a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_plus, IsPrim]

theorem minus_args {a b v : Value} (h : arith_minus a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_minus, IsPrim]

theorem times_args {a b v : Value} (h : arith_times a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_times, IsPrim]

theorem div_args {a b v : Value} (h : arith_div a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_div, IsPrim]

theorem rem_args {a b v : Value} (h : arith_rem a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_rem, IsPrim]

theorem mod_args {a b v : Value} (h : arith_mod a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_mod, IsPrim]

theorem neg_args {a v : Value} (h : arith_neg a = .Ok v) : IsPrim a = true := by
  cases a <;> simp_all [arith_neg, IsPrim]

theorem lt_args {a b : Value} {r : Bool} (h : arith_lt a b = .Ok r) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_lt, IsPrim]

theorem le_args {a b : Value} {r : Bool} (h : arith_le a b = .Ok r) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_le, arith_lt, IsPrim]

theorem vrs_length {K : Id → Option Id} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [vrs_length hs]

/-- The component of index `i` of values that are related is related to that of the others. -/
theorem nth_vrs {K : Id → Option Id} : ∀ {vs vs' : List Value} {i : Int} {v : Value},
    VRs K C vs vs' → nth vs i = .Ok v → ∃ v', nth vs' i = .Ok v' ∧ VR K C v v'
  | _, _, _, _, .nil, h => by simp [nth] at h
  | _, _, i, _, .cons h1 hs, h => by
    rw [nth] at h
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte, ↓reduceDIte, Result.Ok.injEq] at h
      subst h
      exact ⟨_, by rw [nth]; simp [hi], h1⟩
    · simp only [hi, ↓reduceIte, ↓reduceDIte] at h
      obtain ⟨v', h', r⟩ := nth_vrs hs h
      exact ⟨v', by rw [nth]; simp only [hi, ↓reduceIte, ↓reduceDIte]; exact h', r⟩

/-- The component of index `i` of a tuple of components of the kinds `ks` is of the kind at
that index, and relates to that of the tuple it is lowered to. -/
theorem nth_vks {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} : ∀ {ks : List LK} {vs vs' : List Value} {i : Int} {k : LK}
    {v : Value}, Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' → nthK ks i = some k →
      nth vs i = .Ok v → Has T Cd k v ∧ ∃ v', nth vs' i = .Ok v' ∧ VK K C k v v'
  | [], _, _, _, _, _, _, _, hk, _ => by simp [nthK] at hk
  | k0 :: ks, v0 :: vs, v0' :: vs', i, k, v, hh, hv, hk, hn => by
    cases hh with
    | tupleCons h1 hr =>
    simp only [VKs] at hv
    simp only [nthK] at hk
    rw [nth] at hn
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte, Option.some.injEq, ↓reduceDIte, Result.Ok.injEq] at hk hn
      subst hk; subst hn
      exact ⟨h1, v0', by rw [nth]; simp [hi], hv.1⟩
    · simp only [hi, ↓reduceIte, ↓reduceDIte] at hk hn
      obtain ⟨h', v', hv', r⟩ := nth_vks hr hv.2 hk hn
      exact ⟨h', v', by rw [nth]; simp only [hi, ↓reduceIte, ↓reduceDIte]; exact hv', r⟩
  | _ :: _, [], _, _, _, _, hh, _, _, _ => by cases hh
  | _ :: _, _ :: _, [], _, _, _, _, hv, _, _ => by simp [VKs] at hv

/-- Selecting a field of the values `vs` and the field of `S` of the lowered values `vs'`. -/
theorem select_lowered {S : LSig} (hinj : ∀ f g f', S.fields f = some f' → S.fields g = some f' →
    f = g) : ∀ {fs fs' : List Param} {vs vs' : List Value},
    FieldsOk S.fields (fieldNames fs) (fieldNames fs') →
    VRs S.ctors C vs vs' → ∀ {sel sel' : Id} {v : Value}, S.fields sel = some sel' →
      select_field fs vs sel = .Ok v → ∃ v', select_field fs' vs' sel' = .Ok v' ∧ VR S.ctors C v v'
  | [], [], _, _, _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, .Param f' _ :: fs', v :: vs, v' :: vs', hf, .cons hv hvs, sel, sel', w,
      hs, h => by
    simp only [fieldNames, FieldsOk] at hf
    obtain ⟨hff, hr⟩ := hf
    · by_cases hfs : f = sel
      · subst hfs
        rw [hs] at hff
        cases hff
        simp [select_field] at h
        subst h
        exact ⟨v', by simp [select_field], hv⟩
      · have hne : f' ≠ sel' := fun e => hfs (hinj _ _ _ hff (e ▸ hs))
        simp only [select_field, hfs, dite_false] at h
        obtain ⟨u, hu, hr'⟩ := select_lowered hinj hr hvs hs h
        exact ⟨u, by simp [select_field, hne, hu], hr'⟩
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, hv, _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, hv, _, _, _, _, _ => by cases hv
  | [], .Param _ _ :: _, _, _, hf, _, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf
  | .Param _ _ :: _, [], _, _, hf, _, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf

/-- The field `sel` of the values `vs` of the fields `fs` is of its kind. -/
theorem select_has {T : Id → Option (Id × List Ty × List LK)} {F : Id → Option (Id × LK)} {s : Id} :
    ∀ {fs : List Param} {ks : List LK} {vs : List Value}, FieldKinds F s fs ks →
      Has T Cd (.tuple ks) (.TupleV vs) → ∀ {sel : Id} {k : LK} {v : Value}, F sel = some (s, k) →
        select_field fs vs sel = .Ok v → Has T Cd k v
  | [], [], _, _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, k0 :: ks, v0 :: vs, hf, .tupleCons hv hr, sel, k, v, hs, h => by
    simp only [FieldKinds] at hf
    by_cases hfs : f = sel
    · subst hfs
      rw [hf.1] at hs
      cases hs
      simp [select_field] at h
      subst h
      exact hv
    · simp only [select_field, hfs, dite_false] at h
      exact select_has hf.2 hr hs h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, h => by simp [select_field] at h
  | [], _ :: _, _, hf, _, _, _, _, _, _ => by simp [FieldKinds] at hf
  | .Param _ _ :: _, [], _, hf, _, _, _, _, _, _ => by simp [FieldKinds] at hf

/-- Binding the arguments of a call to the parameters of a function and the lowered arguments
to those of the function that it is lowered to gives the variables of its body their values. -/
theorem bind_lowered {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} :
    ∀ {params params' : List Id} {ks : List LK} {vs vs' : List Value},
    params'.Nodup → params.length = ks.length → params'.length = ks.length →
    Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' → ∀ {bs : List Binding},
      bind_all params vs = .Ok bs →
      ∃ bs', bind_all params' vs' = .Ok bs' ∧
        ∀ x y k, (params.zip (params'.zip ks)).lookup x = some (y, k) →
          ∃ v v', lookup_var bs x = .Ok v ∧ lookup_var bs' y = .Ok v' ∧ VK K C k v v' ∧
            Has T Cd k v
  | [], [], [], [], [], _, _, _, _, _, bs, hb => by
    simp [bind_all] at hb
    subst hb
    exact ⟨[], by simp [bind_all], fun x y k hx => by simp at hx⟩
  | p :: ps, p' :: ps', k :: ks, v :: vs, v' :: vs', hnd, hl1, hl2, h, hvr, bs, hb => by
    cases h with
    | tupleCons hv hr =>
      obtain ⟨hvv, hvrs⟩ : VK K C k v v' ∧ VKs K C ks vs vs' := hvr
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        have hnd' := (List.nodup_cons.mp hnd)
        obtain ⟨bs1', hb1', hl⟩ :=
          bind_lowered hnd'.2 (by simpa using hl1) (by simpa using hl2) hr hvrs hbs1
        refine ⟨.Binding p' v' :: bs1', by simp [bind_all, hb1'], fun x y k2 hx => ?_⟩
        by_cases hxp : x = p
        · subst hxp
          simp at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨v, v', by simp [lookup_var], by simp [lookup_var], hvv, hv⟩
        · have hb : (x == p) = false := by simpa using hxp
          have hx' : (ps.zip (ps'.zip ks)).lookup x = some (y, k2) := by
            simpa only [List.zip_cons_cons, List.lookup, hb] using hx
          obtain ⟨u, u', h1, h2, h3, h4⟩ := hl x y k2 hx'
          have hy : y ∈ ps' := (List.of_mem_zip (List.of_mem_zip (mem_of_lookup hx')).2).1
          have hyp : y ≠ p' := fun e => hnd'.1 (e ▸ hy)
          exact ⟨u, u', by simp [lookup_var, hxp, h1], by simp [lookup_var, hyp, h2], h3, h4⟩
      · cases hb
      · cases hb
  | [], [], [], _ :: _, _, _, _, _, h, _, _, _ => by cases h
  | [], _ :: _, _, _, _, _, hl1, hl2, _, _, _, _ => by simp at hl1 hl2; omega
  | _ :: _, [], _, _, _, _, hl1, hl2, _, _, _, _ => by simp at hl1 hl2; omega
  | [], [], _ :: _, _, _, _, hl1, _, _, _, _, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, _, _, hl1, _, _, _, _, _ => by simp at hl1
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h, _, _, _ => by cases h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, hvr, _, _ => by simp [VKs] at hvr
  | [], [], [], [], _ :: _, _, _, _, _, hvr, _, _ => by simp [VKs] at hvr
theorem vr_tuple_inv {K : Id → Option Id} {vs : List Value} {t : Value}
    (h : VR K C (.TupleV vs) t) : ∃ vs', t = .TupleV vs' ∧ VRs K C vs vs' := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | tuple hs => exact ⟨_, rfl, hs⟩

theorem vr_bool {K : Id → Option Id} {b : Bool} {t : Value} (h : VR K C (.BoolV b) t) :
    t = .BoolV b :=
  vr_prim h rfl

theorem not_ok {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (h : feval G O Q fuel env (.Not e) = .Ok v) :
    ∃ b, feval G O Q fuel env e = .Ok (.BoolV b) ∧ v = .BoolV (!b) := by
  simp only [feval] at h
  split at h
  · next b hb => cases h; exact ⟨b, eval_bool_ok hb, rfl⟩
  · cases h
  · cases h

theorem not_of {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval G O Q fuel env e = .Ok (.BoolV b)) :
    feval G O Q fuel env (.Not e) = .Ok (.BoolV (!b)) := by
  simp [feval, feval_bool, h]

theorem le_lt {a b : Value} {r : Bool} (h : arith_le a b = .Ok r) :
    arith_lt b a = .Ok (!r) := by
  unfold arith_le at h
  split at h <;> cases h
  simp_all

/-- What a comparison of `a` and `b` evaluates to: a comparison of their values. -/
theorem cmp_ok {Q : Program} {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    {c : Expr → Expr → Expr} {op : Value → Value → Result Bool}
    (hc : ∀ x y, feval G O Q fuel env (c x y) = match feval G O Q fuel env x with
      | .Ok va => (match feval G O Q fuel env y with
        | .Ok vb => (match op va vb with
          | .Ok r => .Ok (.BoolV r)
          | .Stuck => .Stuck
          | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel)
    (h : feval G O Q fuel env (c a b) = .Ok v) :
    ∃ va vb r, feval G O Q fuel env a = .Ok va ∧ feval G O Q fuel env b = .Ok vb ∧
      op va vb = .Ok r ∧ v = .BoolV r := by
  rw [hc] at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨_, _, _, by assumption, by assumption, by assumption, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

theorem construct_of {G : Graph} {O : Oracle} {Q : Program} {c : Id} {fs : List Param}
    (h : CtorOf c fs Q) (fuel : Int) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstruct G O Q fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env)
        tps)) vs) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨s, tps0, eq, hc, hs⟩ := h
  simp [fconstruct, hc, hs]

/-! ## Evaluation -/

/-- The value of a call of the uninterpreted function `f` without type arguments with the
arguments `vs`, as the semantics evaluates it: its interpretation in `Ps`, where its parameters
are the arguments. -/
noncomputable def unintEval (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f [] with
    | .Ok (.Interpretation _ _ params body) => match bind_all params vs with
      | .Ok bs => feval noGraph O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

theorem feval_unint {O : Oracle} (hO : O.Sound) {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {es : List Expr} {vs : List Value}
    (h : feval_list noGraph O Ps fuel env es = .Ok vs) :
    feval noGraph O Ps fuel env (.UninterpretedCall f [] es) = unintEval O Ps fuel f vs := by
  rw [feval, h]
  simp only [hO.resolve_all, unintEval]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, if_false]
    cases Ps with
    | Program _ _ _ is _ _ =>
    simp only
    cases lookup_interpretation is f [] with
    | Ok i => cases i; rfl
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The value of a call of the uninterpreted function `f` with the arguments `vs`, where its type
arguments resolve to `θ`, as the semantics evaluates it: its interpretation at `θ` in `Ps`, where
its parameters are the arguments. -/
noncomputable def unintEvalAt (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (θ : List Ty)
    (vs : List Value) : Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f θ with
    | .Ok (.Interpretation _ _ params body) => match bind_all params vs with
      | .Ok bs => feval noGraph O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

theorem unintEval_at (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    unintEvalAt O Ps fuel f [] vs = unintEval O Ps fuel f vs := rfl

theorem feval_unintAt {O : Oracle} {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {tps θ : List Ty} {es : List Expr} {vs : List Value}
    (ht : O.resolve_all (env_types env) tps = θ)
    (h : feval_list noGraph O Ps fuel env es = .Ok vs) :
    feval noGraph O Ps fuel env (.UninterpretedCall f tps es) = unintEvalAt O Ps fuel f θ vs := by
  rw [feval, h]
  simp only [ht, unintEvalAt]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, if_false]
    cases Ps with
    | Program _ _ _ is _ _ =>
    simp only
    cases lookup_interpretation is f θ with
    | Ok i => cases i; rfl
    | Stuck => rfl
    | OutOfFuel => rfl

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

theorem fpick_eval {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {v : Value}
      {a : Expr}, select_field fields vs sel = .Ok v → feval_list G O P fuel env args = .Ok vs →
      pick fields args sel = some a → feval G O P fuel env a = .Ok v
  | .Param f _ :: fs, b :: bs, vs, sel, v, a, hs, hl, hp => by
    rw [feval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field] at hs
        by_cases hf : f = sel
        · simp only [hf, if_true, Option.some.injEq] at hp
          simp only [hf, dite_true, Result.Ok.injEq] at hs
          subst hp; subst hs; exact hb
        · simp only [hf, if_false] at hp
          simp only [hf, dite_false] at hs
          exact fpick_eval fs bs ws sel hs hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, _, _, hp => by simp [pick] at hp

theorem pick_eval {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {v : Value}
      {a : Expr}, select_field fields vs sel = .Ok v → eval_list O P fuel env args = .Ok vs →
      pick fields args sel = some a → eval O P fuel env a = .Ok v
  | .Param f _ :: fs, b :: bs, vs, sel, v, a, hs, hl, hp => by
    rw [eval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field] at hs
        by_cases hf : f = sel
        · simp only [hf, if_true, Option.some.injEq] at hp
          simp only [hf, dite_true, Result.Ok.injEq] at hs
          subst hp; subst hs; exact hb
        · simp only [hf, if_false] at hp
          simp only [hf, dite_false] at hs
          exact pick_eval fs bs ws sel hs hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, _, _, hp => by simp [pick] at hp


theorem construct_ok {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {w : Value} (h : construct O P fuel env c tps vs = .Ok w) : ∃ tps', w = .ADTV c tps' vs := by
  rw [construct] at h
  repeat' (split at h)
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h


theorem pick_eq {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {a : Expr},
      eval_list O P fuel env args = .Ok vs → pick fields args sel = some a →
      eval O P fuel env a = select_field fields vs sel
  | .Param f _ :: fs, b :: bs, vs, sel, a, hl, hp => by
    rw [eval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field]
        by_cases hf : f = sel
        · simp only [hf, if_true, Option.some.injEq] at hp
          subst hp; simp [hf, hb]
        · simp only [hf, if_false] at hp
          simp only [hf, dite_false]
          exact pick_eq fs bs ws sel hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, hp => by simp [pick] at hp


theorem fconstruct_ok {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {w : Value} (h : fconstruct G O P fuel env c tps vs = .Ok w) :
    w = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs := by
  rw [fconstruct] at h
  repeat' (split at h)
  all_goals first | (cases h; rfl) | cases h

theorem fpick_eq {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {a : Expr},
      feval_list G O P fuel env args = .Ok vs → pick fields args sel = some a →
      feval G O P fuel env a = select_field fields vs sel
  | .Param f _ :: fs, b :: bs, vs, sel, a, hl, hp => by
    rw [feval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field]
        by_cases hf : f = sel
        · simp only [hf, if_true, Option.some.injEq] at hp
          subst hp; simp [hf, hb]
        · simp only [hf, if_false] at hp
          simp only [hf, dite_false]
          exact fpick_eq fs bs ws sel hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, hp => by simp [pick] at hp

theorem eval_lists_eq {f1 f2 : Int} {env1 env2 : Env} {r : Expr → Option Expr}
    (ih : ∀ e e', r e = some e' → feval G O P f1 env1 e = feval G O P f2 env2 e') :
    ∀ (es es' : List Expr), es.mapM r = some es' →
      feval_and G O P f1 env1 es = feval_and G O P f2 env2 es' ∧
      feval_or G O P f1 env1 es = feval_or G O P f2 env2 es'
  | [], es', h => by
    simp at h; subst h
    exact ⟨by rw [feval_and, feval_and], by rw [feval_or, feval_or]⟩
  | a :: as, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    obtain ⟨h2, h3⟩ := eval_lists_eq ih as as' has
    have hae := ih a a' ha
    exact ⟨by rw [feval_and, feval_and, feval_bool, feval_bool, hae, h2],
      by rw [feval_or, feval_or, feval_bool, feval_bool, hae, h3]⟩

/-- Where `p` is a construction of `c` of the values `vs` of the arguments `args`, the body of
an invariant has the value of what `instInv` makes of it, whatever the fuel and the types. -/
theorem instInv_eval {p : Id} {fields : List Param} {args : List Expr} {f1 f2 : Int}
    {env1 env2 : Env} {c s : Id} {tps : List Ty} {vs : List Value}
    (hp : lookup_var (env_vars env1) p = .Ok (.ADTV c tps vs))
    (hc : ∃ fns cs ss is eqm ft c0, P = .Program fns cs ss is eqm ft ∧
      lookup_ctor cs c = .Ok (.Constructor c0 s fields))
    (ha : feval_list G O P f2 env2 args = .Ok vs) :
    ∀ n e e', instInv p fields args n e = some e' → feval G O P f1 env1 e = feval G O P f2 env2 e'
  | 0, _, _, h => by simp [instInv] at h
  | n + 1, e, e', h => by
    have ih := instInv_eval (f1 := f1) hp hc ha n
    cases e <;> simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    all_goals first
      | (obtain ⟨a', h1, b', h2, rfl⟩ := h; simp only [feval, feval_bool, ih _ _ h1, ih _ _ h2])
      | (obtain ⟨a', h1, rfl⟩ := h; simp only [feval, feval_bool, ih _ _ h1])
      | (cases h; done)
      | (cases h; simp only [feval]; done)
      | (obtain ⟨c', h1, a', h2, b', h3, rfl⟩ := h
         simp only [feval, feval_bool, ih _ _ h1, ih _ _ h2, ih _ _ h3])
      | (obtain ⟨es', hes, rfl⟩ := h
         simp only [feval]
         first | exact (eval_lists_eq ih _ _ hes).1 | exact (eval_lists_eq ih _ _ hes).2)
      | skip
    split at h
    · next q =>
      by_cases hq : q = p
      · subst hq
        simp only [if_true] at h
        obtain ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ := hc
        simp only [feval, hp, hcs]
        exact (fpick_eq fields args vs _ ha h).symm
      · simp [hq] at h
    · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [feval, ih _ _ h1]

/-- The variables of `Γ` have values in `env` and `env'` that relate, of their kinds. -/
def EnvOk (G : Graph) (O : Oracle) (P : Program) (K : Id → Option Id)
    (C : Codes) (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
        (B : Int)
    (Γ : Id → Option (Expr × LK)) (env env' : Env) : Prop :=
  ∀ x y k, Γ x = some (y, k) → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has T Cd k v ∧
    ∃ v' : Value, VK K C k v v' ∧ ∀ fuel : Int, B ≤ fuel → feval G O P fuel env' y = .Ok v'

theorem envOk_mono {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B B' : Int} {Γ : Id → Option (Expr × LK)} {env
        env' : Env}
    (h : EnvOk G O P K C T Cd B Γ env env') (hB : B ≤ B') : EnvOk G O P K C T Cd B' Γ env env' := by
  intro x y k hx
  obtain ⟨v, h1, h2, v', h3, h4⟩ := h x y k hx
  exact ⟨v, h1, h2, v', h3, fun f hf => h4 f (by omega)⟩

theorem envOk_params {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)}
    {params params' : List Id} {ks : List LK} {tys tys' : List TypeBinding} {bs bs' : List Binding}
    (h : ∀ x y k, (params.zip (params'.zip ks)).lookup x = some (y, k) →
      ∃ v v', lookup_var bs x = .Ok v ∧ lookup_var bs' y = .Ok v' ∧ VK K C k v v' ∧ Has T Cd k v)
    (B : Int) :
    EnvOk G O P K C T Cd B (paramsCtx params params' ks) (.Env tys bs) (.Env tys' bs') := by
  intro x y k hx
  simp only [paramsCtx, Option.map_eq_some_iff] at hx
  obtain ⟨⟨y0, k0⟩, hl, he⟩ := hx
  cases he
  obtain ⟨v, v', h1, h2, h3, h4⟩ := h x y0 k0 hl
  exact ⟨v, h1, h4, v', h3, fun _ _ => by simp only [feval, env_vars, h2]⟩

theorem envOk_letIn {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {x : Id} {a' : Expr} {ka : LK} {va va' : Value}
    {B : Int} (h : EnvOk G O P K C T Cd B Γ env env') (hk : Has T Cd ka va) (hr : VK K C ka va va')
    (he : ∀ fuel : Int, B ≤ fuel → feval G O P fuel env' a' = .Ok va') :
    EnvOk G O P K C T Cd B (bindCtx Γ x (some (a', ka))) (env_bind env x va) env' := by
  intro z y k hz
  cases env with
  | Env tys bs =>
  by_cases hzx : z = x
  · subst hzx
    simp only [bindCtx, if_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨va, by simp [env_bind, env_vars, lookup_var], hk, va', hr, he⟩
  · simp only [bindCtx, hzx, if_false] at hz
    obtain ⟨v, h1, h2, h3⟩ := h z y k hz
    exact ⟨v, by simpa [env_bind, env_vars, lookup_var, hzx] using h1, h2, h3⟩

theorem envOk_letDrop {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {Γ : Id → Option (Expr × LK)} {env env' : Env} {x :
        Id}
    {va : Value} {B : Int} (h : EnvOk G O P K C T Cd B Γ env env') :
    EnvOk G O P K C T Cd B (bindCtx Γ x none) (env_bind env x va) env' := by
  intro z y k hz
  cases env with
  | Env tys bs =>
  by_cases hzx : z = x
  · subst hzx
    simp [bindCtx] at hz
  · simp only [bindCtx, hzx, if_false] at hz
    obtain ⟨v, h1, h2, h3⟩ := h z y k hz
    exact ⟨v, by simpa [env_bind, env_vars, lookup_var, hzx] using h1, h2, h3⟩

theorem toSigned_inv {Q : Program} {fuel : Int} {env : Env} {a : Expr} {v : Value}
    (h : feval G O Q fuel env (.BVUnsignedToSigned a) = .Ok v) :
    ∃ w x, v = .BVV true w x ∧ feval G O Q fuel env a = .Ok (.BVV false w x) := by
  simp only [feval] at h
  split at h
  · next va ha =>
    split at h
    · cases h; exact ⟨_, _, rfl, ha⟩
    · cases h
  · cases h
  · cases h

theorem toUnsigned_inv {Q : Program} {fuel : Int} {env : Env} {a : Expr} {v : Value}
    (h : feval G O Q fuel env (.BVSignedToUnsigned a) = .Ok v) :
    ∃ w x, v = .BVV false w x ∧ feval G O Q fuel env a = .Ok (.BVV true w x) := by
  simp only [feval] at h
  split at h
  · next va ha =>
    split at h
    · cases h; exact ⟨_, _, rfl, ha⟩
    · cases h
  · cases h
  · cases h

/-- What is lowered to the signed view of `a'` is a signed bit-vector, whose unsigned view is the
value of `a'`. -/
theorem unsigned_of {Q : Program} {env : Env} {a' : Expr} {w x : Int} {m : Int}
    (h : ∀ f : Int, m ≤ f → feval G O Q f env (.BVUnsignedToSigned a') = .Ok (.BVV true w x)) :
    ∀ f : Int, m ≤ f → feval G O Q f env a' = .Ok (.BVV false w x) := by
  intro f hf
  obtain ⟨w', x', he, h'⟩ := toSigned_inv (h f hf)
  cases he
  exact h'

/-! ### Bit-vectors -/

theorem toSigned_ok {Q : Program} {fuel : Int} {env : Env} {a : Expr} {w x : Int}
    (h : feval G O Q fuel env a = .Ok (.BVV false w x)) :
    feval G O Q fuel env (.BVUnsignedToSigned a) = .Ok (.BVV true w x) := by
  simp only [feval, h]

theorem toUnsigned_ok {Q : Program} {fuel : Int} {env : Env} {a : Expr} {w x : Int}
    (h : feval G O Q fuel env a = .Ok (.BVV true w x)) :
    feval G O Q fuel env (.BVSignedToUnsigned a) = .Ok (.BVV false w x) := by
  simp only [feval, h]

theorem feval_bin {Q : Program} {fuel : Int} {env : Env} (o : BvBin) (a b : Expr) :
    feval G O Q fuel env (o.e a b) =
      match feval G O Q fuel env a with
      | .Ok va =>
        (match feval G O Q fuel env b with
        | .Ok vb => o.f va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases o <;> simp only [BvBin.e, BvBin.f, feval] <;>
    (generalize feval G O Q fuel env a = ra
     generalize feval G O Q fuel env b = rb
     cases ra <;> cases rb <;> rfl)

theorem feval_un {Q : Program} {fuel : Int} {env : Env} (o : BvUn) (a : Expr) :
    feval G O Q fuel env (o.e a) =
      match feval G O Q fuel env a with
      | .Ok va => o.f va
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases o <;> simp only [BvUn.e, BvUn.f, feval] <;>
    (generalize feval G O Q fuel env a = ra
     cases ra with
     | Ok va => cases va <;> rfl
     | _ => rfl)

theorem bin_args {o : BvBin} {a b v : Value} (h : o.f a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true ∧ IsPrim v = true := by
  cases o
  all_goals
    simp only [BvBin.f] at h
    first
    | exact ⟨(plus_args h).1, (plus_args h).2, plus_prim h⟩
    | exact ⟨(minus_args h).1, (minus_args h).2, minus_prim h⟩
    | exact ⟨(times_args h).1, (times_args h).2, times_prim h⟩
    | (unfold bv_binary at h
       split at h
       · split at h
         · split at h
           · cases h
             exact ⟨rfl, rfl, rfl⟩
           · cases h
         · cases h
       · cases h)

theorem un_args {o : BvUn} {a v : Value} (h : o.f a = .Ok v) : IsPrim a = true ∧ IsPrim v = true := by
  cases o
  all_goals simp only [BvUn.f] at h
  · unfold bvNotV at h; split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · exact ⟨neg_args h, neg_prim h⟩
  all_goals
    unfold bv_cast at h; split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- The bits of a binary operation don't depend on the signedness of its operands. -/
theorem bin_signed {o : BvBin} {w x w' y : Int} {v : Value}
    (h : o.f (.BVV true w x) (.BVV true w' y) = .Ok v) :
    ∃ r, v = .BVV true w r ∧ o.f (.BVV false w x) (.BVV false w' y) = .Ok (.BVV false w r) := by
  cases o
  all_goals
    simp only [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv,
      decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq] at h ⊢
    split at h
    · next hw =>
      subst hw
      cases h
      refine ⟨_, rfl, ?_⟩
      simp [bit_op, bv]
    · cases h

theorem un_signed {o : BvUn} (ho : o.flips = true) {w x : Int} {v : Value}
    (h : o.f (.BVV true w x) = .Ok v) :
    ∃ r, v = .BVV true w r ∧ o.f (.BVV false w x) = .Ok (.BVV false w r) := by
  cases o
  · simp only [BvUn.f, bvNotV] at h ⊢
    cases h; exact ⟨_, rfl, rfl⟩
  · simp only [BvUn.f, arith_neg, bv] at h ⊢
    cases h; exact ⟨_, rfl, rfl⟩
  · cases ho
  · cases ho

/-! ### Bit-vectors of a width -/

theorem pow2_pow : ∀ (k : Nat) (w : Int), w.toNat = k → 0 ≤ w → pow2 w = 2 ^ k
  | 0, w, hk, hw => by
    have : w = 0 := by omega
    subst this
    rw [pow2]; simp
  | k + 1, w, hk, hw => by
    rw [pow2]
    have hn : ¬ w ≤ 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hn), pow2_pow k (w - 1) (by omega) (by omega), Int.pow_succ, Int.mul_comm]

/-- The power of two of the semantics, at a width, is that of the integers. -/
theorem pow2_pow_eq {w : Int} (hw : 0 ≤ w) : pow2 w = 2 ^ w.toNat := pow2_pow _ w rfl hw

theorem two_pow_pos' (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem pow2_pos' (n : Int) : 0 < pow2 n := by
  by_cases h : 0 ≤ n
  · rw [pow2_pow_eq h]; exact two_pow_pos' _
  · unfold pow2; simp [show n ≤ 0 by omega]

theorem bit_and_le : ∀ (k : Nat) (a b : Int), a.toNat = k → 0 ≤ a →
    0 ≤ bit_and a b ∧ bit_and a b ≤ a := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro a b hk ha
    unfold bit_and
    split
    · exact ⟨Int.le_refl 0, ha⟩
    · next h =>
      have ⟨h1, h2⟩ := ih (a / 2).toNat (by omega) (a / 2) (b / 2) rfl (by omega)
      simp only [bit]
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hb with hb | hb <;> rw [hb] <;> omega

theorem bit_or_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_or a b ∧ bit_or a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_or; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_or
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_or_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with h3 | h3 <;> rcases hb2 with h4 | h4 <;> rw [h3, h4] <;> omega

theorem bit_xor_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_xor a b ∧ bit_xor a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_xor; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_xor
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_xor_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        omega

theorem bit_and_ones : ∀ (n : Nat) (y : Int), 0 ≤ y → y < 2 ^ n → bit_and y (2 ^ n - 1) = y
  | 0, y, hy, hy' => by
    have : y = 0 := by simp at hy'; omega
    subst this
    unfold bit_and; simp
  | n + 1, y, hy, hy' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at hy' ⊢
    unfold bit_and
    split
    · omega
    · have h1 : (2 ^ n * 2 - 1) / 2 = (2 : Int) ^ n - 1 := by omega
      rw [h1, bit_and_ones n (y / 2) (by omega) (by omega)]
      simp only [bit]
      have h2 : (2 ^ n * 2 - 1) % 2 = (1 : Int) := by omega
      rw [h2]; omega

theorem bit_or_zero (y : Int) (hy : 0 ≤ y) : bit_or y 0 = y := by
  unfold bit_or; split
  · omega
  · simp

theorem bit_xor_zero (y : Int) (hy : 0 ≤ y) : bit_xor y 0 = y := by
  unfold bit_xor; split
  · omega
  · simp


/-- The bits of a result of `bv` at a positive width are below `2 ^ w`. -/
theorem bv_bits (s : Bool) {w : Int} (hw : 0 < w) (z : Int) :
    ∃ r, bv s w z = .BVV s w r ∧ 0 ≤ r ∧ r < 2 ^ w.toNat := by
  have hp : pow2 w = 2 ^ w.toNat := pow2_pow_eq (Int.le_of_lt hw)
  have hpos : (0 : Int) < 2 ^ w.toNat := by rw [← hp]; exact pow2_pos' w
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [hp]; exact Int.emod_nonneg _ (Int.ne_of_gt hpos)
  · rw [hp]; exact Int.emod_lt_of_pos _ hpos

/-- A binary operation on bit-vectors of the width `w` whose bits are below `2 ^ w` gives one. -/
theorem bin_bits {o : BvBin} {s : Bool} {w x w' y : Int} {v : Value}
    (hx : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) (hy : 0 ≤ y ∧ y < 2 ^ w'.toNat)
    (h : o.f (.BVV s w x) (.BVV s w' y) = .Ok v) :
    ∃ r, v = .BVV s w r ∧ 0 < w ∧ 0 ≤ r ∧ r < 2 ^ w.toNat := by
  obtain ⟨hw, hx0, hx1⟩ := hx
  cases o
  all_goals
    simp only [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv,
      decide_true, Bool.true_and, decide_eq_true_eq] at h
    split at h
    · next he =>
      subst he
      cases h
      first
      | (obtain ⟨r, hr, h0, h1⟩ := bv_bits s hw _; exact ⟨r, hr, hw, h0, h1⟩)
      | (simp only [bit_op]
         first
         | (obtain ⟨r, hr, h0, h1⟩ := bv_bits s hw _; exact ⟨r, hr, hw, h0, h1⟩)
         | (refine ⟨_, rfl, hw, ?_⟩
            first
            | (have := bit_and_le _ x y rfl hx0; exact ⟨this.1, Int.lt_of_le_of_lt this.2 hx1⟩)
            | exact bit_or_lt _ x y hx0 hy.1 hx1 hy.2
            | exact bit_xor_lt _ x y hx0 hy.1 hx1 hy.2
            | exact ⟨Int.ediv_nonneg hx0 (Int.le_of_lt (pow2_pos' _)),
                Int.lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx1⟩))
    · cases h

/-- The operation `o` on an unsigned bit-vector of the width `w` and the neutral element of `o`
at `w` gives the bit-vector. -/
theorem unit_bits {o : BvBin} {w y n : Int} (hn : o.unit w = some n)
    (hy : 0 < w ∧ 0 ≤ y ∧ y < 2 ^ w.toNat) :
    o.f (.BVV false w y) (.BVV false w n) = .Ok (.BVV false w y) := by
  obtain ⟨hw, hy0, hy1⟩ := hy
  have hp : pow2 w = 2 ^ w.toNat := pow2_pow_eq (Int.le_of_lt hw)
  cases o <;> simp only [BvBin.unit, Option.some.injEq, reduceCtorEq] at hn <;> subst hn <;>
    simp only [BvBin.f, bv_binary, arith_plus, arith_times, same_bv, decide_true,
      Bool.and_self, dite_true, bit_op, bv, hp, Int.add_zero, Int.mul_one,
      Int.emod_eq_of_lt hy0 hy1]
  · rw [bit_and_ones _ y hy0 hy1]; simp
  · rw [bit_or_zero y hy0]; simp
  · rw [bit_xor_zero y hy0]; simp

/-- The remainders of `pow2 w` at a positive width are bits of the width. -/
theorem bits_emod {w : Int} (hw : 0 < w) (z : Int) : 0 ≤ z % pow2 w ∧ z % pow2 w < 2 ^ w.toNat := by
  obtain ⟨r, hr, h⟩ := bv_bits false hw z
  simp only [bv, Value.BVV.injEq, true_and] at hr
  rw [hr]; exact h

theorem BvUn.width_flips {o : BvUn} (ho : o.flips = true) (u : Int) : o.width u = some u := by
  cases o <;> simp_all [BvUn.flips, BvUn.width]

/-- A unary operation on a bit-vector of the width `u` whose bits are below `2 ^ u` gives one of
the width `o.width u`. -/
theorem un_bits {o : BvUn} {s : Bool} {u v x : Int} {r : Value} (hw : o.width u = some v)
    (hx : 0 < u ∧ 0 ≤ x ∧ x < 2 ^ u.toNat) (h : o.f (.BVV s u x) = .Ok r) :
    ∃ r', r = .BVV s v r' ∧ 0 < v ∧ 0 ≤ r' ∧ r' < 2 ^ v.toNat := by
  obtain ⟨hu, hx0, hx1⟩ := hx
  cases o with
  | not =>
    simp only [BvUn.width, Option.some.injEq] at hw
    subst hw
    simp only [BvUn.f, bvNotV] at h
    cases h
    have hp : pow2 u = 2 ^ u.toNat := pow2_pow_eq (Int.le_of_lt hu)
    exact ⟨_, rfl, hu, by rw [hp]; omega, by rw [hp]; omega⟩
  | neg =>
    simp only [BvUn.width, Option.some.injEq] at hw
    subst hw
    simp only [BvUn.f, arith_neg] at h
    cases h
    obtain ⟨r', hr, h0, h1⟩ := bv_bits s hu (0 - x)
    exact ⟨r', hr, hu, h0, h1⟩
  | wide w | narrow w =>
    simp only [BvUn.width] at hw
    split at hw
    · next hw0 =>
      simp only [Option.some.injEq] at hw
      subst hw
      simp only [BvUn.f, bv_cast] at h
      cases h
      obtain ⟨r', hr, h0, h1⟩ := bv_bits s hw0 (bv_int s u x)
      exact ⟨r', hr, hw0, h0, h1⟩
    · cases hw

theorem eval_bin_inv {Q : Program} {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    {F : Expr → Expr → Expr} {g : Value → Value → Result Value}
    (hF : ∀ a b, feval G O Q fuel env (F a b) =
      match feval G O Q fuel env a with
      | .Ok va =>
        (match feval G O Q fuel env b with
        | .Ok vb => g va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel)
    (h : feval G O Q fuel env (F a b) = .Ok v) :
    ∃ va vb, feval G O Q fuel env a = .Ok va ∧ feval G O Q fuel env b = .Ok vb ∧ g va vb = .Ok v := by
  rw [hF] at h
  split at h
  · split at h
    · exact ⟨_, _, ‹_›, ‹_›, h⟩
    · cases h
    · cases h
  · cases h
  · cases h

local macro "signed_res" h:ident : tactic => `(tactic| (
  repeat' (first | split at $h:ident | (dsimp only at $h:ident))
  all_goals first
    | (cases $h:ident; done)
    | (cases $h:ident; exact ⟨_, _, rfl⟩)
    | skip))

/-- A conditional of signed views is the signed view of the conditional. -/
theorem ite_signed {Q : Program} {fuel : Int} {env : Env} {c a b : Expr} {v : Value}
    (h : feval G O Q fuel env (.IfExpr c (.BVUnsignedToSigned a) (.BVUnsignedToSigned b)) =
      .Ok v) :
    feval G O Q fuel env (.BVUnsignedToSigned (.IfExpr c a b)) = .Ok v := by
  simp only [feval] at h ⊢
  generalize feval_bool G O Q fuel env c = rc at h ⊢
  cases rc with
  | Ok bc =>
    cases bc
    · simp only [Bool.false_eq_true, dite_false] at h ⊢
      exact h
    · simp only [dite_true] at h ⊢
      exact h
  | Stuck => cases h
  | OutOfFuel => cases h

/-- What `signedOut` says of an expression: its values are signed bit-vectors. -/
theorem signedOut_val {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hs : signedOut e = true) (h : feval G O Q fuel env e = .Ok v) : ∃ w x, v = .BVV true w x := by
  unfold signedOut at hs
  split at hs
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Division) (g := arith_div) (fun a b => by
      simp only [feval]
      generalize feval G O Q fuel env a = ra
      generalize feval G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_div] at hv; signed_res hv
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Remainder) (g := arith_rem) (fun a b => by
      simp only [feval]
      generalize feval G O Q fuel env a = ra
      generalize feval G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_rem] at hv; signed_res hv
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Modulo) (g := arith_mod) (fun a b => by
      simp only [feval]
      generalize feval G O Q fuel env a = ra
      generalize feval G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_mod] at hv; signed_res hv
  · rename_i a u
    have h' := h
    rw [show Expr.BVWideningCast (.BVUnsignedToSigned a) u = (BvUn.wide u).e (.BVUnsignedToSigned a)
      from rfl, feval_un] at h'
    split at h'
    · next va ha =>
      obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
      simp only [BvUn.f, bv_cast, bv] at h'
      cases h'
      exact ⟨_, _, rfl⟩
    · cases h'
    · cases h'
  · cases hs

/-- What `widthE` says of an expression: the width of its values. -/
theorem widthE_val {Q : Program} : ∀ {fuel : Int} {env : Env} {e : Expr} {u : Int} {s : Bool}
    {w x : Int}, widthE e = some u → feval G O Q fuel env e = .Ok (.BVV s w x) → w = u
  | fuel, env, .BVLiteral _ _ _, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    simp only [feval] at h
    cases h; exact hw
  | fuel, env, .BVWideningCast a v, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    rw [show Expr.BVWideningCast a v = (BvUn.wide v).e a from rfl, feval_un] at h
    split at h
    · simp only [BvUn.f, bv_cast, bv] at h
      split at h
      · cases h; exact hw
      · cases h
    · cases h
    · cases h
  | fuel, env, .BVNarrowingCast a v, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    rw [show Expr.BVNarrowingCast a v = (BvUn.narrow v).e a from rfl, feval_un] at h
    split at h
    · simp only [BvUn.f, bv_cast, bv] at h
      split at h
      · cases h; exact hw
      · cases h
    · cases h
    · cases h
  | fuel, env, .BVSignedToUnsigned a, u, s, w, x, hw, h => by
    simp only [widthE] at hw
    obtain ⟨_, _, he, ha⟩ := toUnsigned_inv h
    cases he
    exact widthE_val hw ha
  | fuel, env, .BVUnsignedToSigned a, u, s, w, x, hw, h => by
    simp only [widthE] at hw
    obtain ⟨_, _, he, ha⟩ := toSigned_inv h
    cases he
    exact widthE_val hw ha

theorem pow2_dvd : ∀ (k : Nat) (v w : Int), (w - v).toNat = k → v ≤ w → pow2 v ∣ pow2 w
  | 0, v, w, hk, hvw => by
    have : w = v := by omega
    subst this; exact Int.dvd_refl _
  | k + 1, v, w, hk, hvw => by
    by_cases hw : w ≤ 0
    · have h1 : pow2 w = 1 := by rw [pow2]; simp [hw]
      have h2 : pow2 v = 1 := by rw [pow2]; simp [show v ≤ 0 by omega]
      rw [h1, h2]; exact Int.dvd_refl 1
    · have h1 : pow2 w = 2 * pow2 (w - 1) := by rw [pow2]; simp [hw]
      rw [h1]
      exact Int.dvd_trans (pow2_dvd k v (w - 1) (by omega) (by omega)) (Int.dvd_mul_left _ _)

/-- The low bits of a signed bit-vector are those of its unsigned view. -/
theorem twos_low {w v x : Int} (hvw : v ≤ w) : twos w x % pow2 v = x % pow2 v := by
  unfold twos
  split
  · obtain ⟨c, hc⟩ := pow2_dvd _ v w rfl hvw
    rw [hc, Int.sub_mul_emod_self_left]
  · rfl

/-- The variables of `Γ` in the body of a quantifier, where its parameter is the value `w` of
its kind. -/
theorem envOk_forall {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    {x x' : Id} {k : LK} {w : Value}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars')) (hk : Has T Cd k w)
    (hp : IsPrim w = true) (hpl : k.plain = true) :
    EnvOk G O P K C T Cd B (forallCtx Γ x x' k) (.Env tys (.Binding x w :: vars))
      (.Env tys' (.Binding x' w :: vars')) := by
  intro z y k' hz
  unfold forallCtx at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨w, by simp [env_vars, lookup_var], hk, w, vk_of_vr hpl (.prim hp),
      fun _ _ => by simp [feval, env_vars, lookup_var]⟩
  · simp only [hzx, ite_false] at hz
    split at hz
    · next y0 k0 hΓz =>
      by_cases hyx : y0 = x'
      · simp [hyx] at hz
      · simp only [hyx, ite_false, Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
        refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
        have := h4 f hf
        simp only [feval, env_vars] at this
        simp only [feval, env_vars, lookup_var, hyx, dite_false, this]
    · next i k0 hΓz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
      refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
      have := h4 f hf
      simp only [feval] at this ⊢
      exact this
    · cases hz

theorem instance_one {Q : Program} {fuel : Int} {tys : List TypeBinding} {vars : List Binding}
    {x : Id} {T : Ty} {w : Value} {b : Expr} :
    finstance G O Q fuel (.Env tys vars) [.Param x T] [w] b =
      feval G O Q fuel (.Env tys (.Binding x w :: vars)) b := by
  simp [finstance, param_ids, bind_all, append_env]

/-- The value `w` is of the type `T`, of the integers or the Booleans. -/
def primOf : Ty → Value → Bool
  | .IntegerType, .IntV _ | .BooleanType, .BoolV _ => true
  | _, _ => false

theorem has_primOf {K : Id → Option (Id × List Ty × List LK)} {T : Ty} {k : LK} {w : Value}
    (hT : (T = .IntegerType ∧ k = .int) ∨ (T = .BooleanType ∧ k = .prim))
    (h : primOf T w = true) : Has K Cd k w ∧ IsPrim w = true := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;> simp [primOf] at h
  · exact ⟨.int _, rfl⟩
  · exact ⟨.prim rfl, rfl⟩

/-- The values of the parameters of a quantifier over the integers or the Booleans, which don't
depend on the program or the types. -/
theorem pht_one (hO : O.Sound) {Q : Program} {env : Env} {x : Id} {T : Ty} {k : LK}
    (hT : (T = .IntegerType ∧ k = .int) ∨ (T = .BooleanType ∧ k = .prim)) (vs : List Value) :
    O.params_have_types Q env vs [.Param x T] = true ↔ ∃ w, vs = [w] ∧ primOf T w = true := by
  rw [hO.params_have_types]
  match vs with
  | [] => simp
  | w :: _ :: _ => simp [hO.params_have_types]
  | [w] =>
    simp only [hO.params_have_types, Bool.and_true, List.cons.injEq, and_true, exists_eq_left']
    rw [hO.has_type]
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;> simp [primOf]

theorem feval_list_cons_ok {Q : Program} {fuel : Int} {env : Env} {a : Expr}
    {es : List Expr} {v : Value} {vs : List Value}
    (h : feval_list G O Q fuel env (a :: es) = .Ok (v :: vs)) :
    feval G O Q fuel env a = .Ok v ∧ feval_list G O Q fuel env es = .Ok vs := by
  rw [feval_list] at h
  split at h
  · next w hw =>
    split at h
    · next ws hws => cases h; exact ⟨hw, hws⟩
    · cases h
    · cases h
  · cases h
  · cases h

/-- Binding the arguments of a call to the parameters of a refinement of its result gives these
parameters the values of the lowered arguments. -/
theorem bind_ref {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {env' : Env} :
    ∀ {xs : List Id} {es' : List Expr} {ks : List LK} {vs vs' : List Value} {bs : List Binding},
    Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' →
    (∀ f, B ≤ f → feval_list G O P f env' es' = .Ok vs') → bind_all xs vs = .Ok bs →
    ∀ x e k, (xs.zip (es'.zip ks)).lookup x = some (e, k) → ∃ u u', lookup_var bs x = .Ok u ∧
      (∀ f, B ≤ f → feval G O P f env' e = .Ok u') ∧ VK K C k u u' ∧ Has T Cd k u
  | [], _, _, _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, hHas, _, _, _, _, _, _, _ => by cases hHas
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, hvr, _, _, _, _, _, _ => by simp [VKs] at hvr
  | p :: ps, a :: es, k0 :: ks, v :: vs, v' :: vs', bs, hHas, hvr, hes, hb, x, e, k, h => by
    cases hHas with
    | tupleCons hv hr =>
      obtain ⟨hvv, hvrs⟩ : VK K C k0 v v' ∧ VKs K C ks vs vs' := hvr
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        by_cases hxp : x = p
        · subst hxp
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨v, v', by simp [lookup_var], fun f hf => (feval_list_cons_ok (hes f hf)).1,
            hvv, hv⟩
        · have hb : (x == p) = false := by simpa using hxp
          have hx' : (ps.zip (es.zip ks)).lookup x = some (e, k) := by
            simpa only [List.zip_cons_cons, List.lookup, hb] using h
          obtain ⟨u, u', h1, h2, h3, h4⟩ := bind_ref hr hvrs
            (fun f hf => (feval_list_cons_ok (hes f hf)).2) hbs1 x e k hx'
          exact ⟨u, u', by simp [lookup_var, hxp, h1], h2, h3, h4⟩
      · cases hb
      · cases hb

theorem envOk_ref {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {env' : Env} {xs : List Id} {ks : List LK} {es' : List Expr} {r : Id} {k : LK}
    {call : Expr} {vs vs' : List Value} {bs : List Binding} {v v' : Value}
    {tys : List TypeBinding}
    (hHas : Has T Cd (.tuple ks) (.TupleV vs)) (hvrs : VKs K C ks vs vs')
    (hes : ∀ f, B ≤ f → feval_list G O P f env' es' = .Ok vs') (hbs : bind_all xs vs = .Ok bs)
    (hk : Has T Cd k v) (hr : VK K C k v v')
    (hc : ∀ f, B ≤ f → feval G O P f env' call = .Ok v') :
    EnvOk G O P K C T Cd B (refCtx xs ks es' r k call) (.Env tys (.Binding r v :: bs)) env' := by
  intro z y k' hz
  unfold refCtx at hz
  split at hz
  · next hzr =>
    subst hzr
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨v, by simp [env_vars, lookup_var], hk, v', hr, hc⟩
  · next hzr =>
    obtain ⟨u, u', h1, h2, h3, h4⟩ := bind_ref hHas hvrs hes hbs z y k' hz
    exact ⟨u, by simp [env_vars, lookup_var, hzr, h1], h4, u', h3, h2⟩

/-! ### Sets and maps

The equality of the semantics compares values of a kind of `EK` as it compares what they are
lowered to, so that the membership of an element in a set, and the value of a key in a map, are
those of what they are lowered to. -/

/-- A value of a kind of integers, primitive values or Booleans is primitive. -/
theorem has_eq_prim {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {k : LK} (hk : k = .int ∨ k = .prim ∨ k = .bool ∨ ∃ s w, k = .bv s w) {v : Value}
    (h : Has T Cd k v) : IsPrim v = true := by
  rcases hk with rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> cases h <;> first | rfl | assumption

mutual
/-- Values of a kind of `eqKind` are equal in the input where what they are lowered to are equal
in the lowered program: the constructors of the lowered values are those of the values, up to
the injective renaming `K`, and no sort has an equality of its own. -/
theorem vr_eq {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) (hne : ∀ c, sort_equality P c = none) :
    ∀ (n : Nat) {k : LK} {a b a' b' : Value}, sizeOf a < n → eqKind E k = true →
      Has T Cd k a → Has T Cd k b → VR K C a a' → VR K C b b' →
      ∃ r : Bool, O.value_eq Ps a b = .Ok r ∧ O.value_eq P a' b' = .Ok r
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, k, a, b, a', b', hn, hk, ha, hb, ra, rb => by
    cases k <;> simp only [eqKind] at hk <;> try cases hk
    case data s =>
      cases ha with
      | @data _ c _ _ vs hc h1 =>
      cases hb with
      | @data _ d _ _ ws hd h2 =>
      cases ra with
      | prim hp => simp [IsPrim] at hp
      | adt hKc r1 =>
      cases rb with
      | prim hp => simp [IsPrim] at hp
      | adt hKd r2 =>
      rw [hO.value_eq, hO.value_eq]
      simp only [hs, hne]
      by_cases hcd : c = d
      · subst hcd
        rw [hd] at hc
        cases hc
        rw [hKc] at hKd
        cases hKd
        obtain ⟨q, e1, e2⟩ := vrs_eq hO hK hE hs hne n
          (by simp only [Value.ADTV.sizeOf_spec] at hn; omega) (hE _ _ _ _ hd hk) h1 h2 r1 r2
        exact ⟨q, by simpa using e1, by simpa using e2⟩
      · refine ⟨false, by simp [hcd], ?_⟩
        rw [dif_neg]
        intro h
        subst h
        exact hcd (hK _ _ _ hKc hKd)
    all_goals
      have hpa := has_eq_prim (by simp) ha
      have hpb := has_eq_prim (by simp) hb
      cases vr_prim ra hpa
      cases vr_prim rb hpb
      rw [hO.value_eq, hO.value_eq]
      cases a <;> simp [IsPrim] at hpa <;> exact ⟨_, rfl, rfl⟩
/-- `vr_eq` of the fields of a constructor. -/
theorem vrs_eq {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) (hne : ∀ c, sort_equality P c = none) :
    ∀ (n : Nat) {ks : List LK} {vs ws vs' ws' : List Value}, sizeOf vs < n →
      ks.all (eqKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
      Has T Cd (.tuple ks) (.TupleV ws) → VRs K C vs vs' → VRs K C ws ws' →
      ∃ r : Bool, O.values_eq Ps vs ws = .Ok r ∧ O.values_eq P vs' ws' = .Ok r
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, _, _, _, _, _, hn, hk, .tupleNil, .tupleNil, .nil, .nil => by
    rw [hO.values_eq, hO.values_eq]; exact ⟨_, rfl, rfl⟩
  | n + 1, _, _, _, _, _, hn, hk, .tupleCons h1 hr1, .tupleCons h2 hr2, .cons r1 rs1,
      .cons r2 rs2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨r, e1, e2⟩ := vr_eq hO hK hE hs hne n (by simp at hn; omega) hk.1 h1 h2 r1 r2
    obtain ⟨q, e3, e4⟩ := vrs_eq hO hK hE hs hne n (by simp at hn; omega) hk.2 hr1 hr2 rs1 rs2
    rw [hO.values_eq, hO.values_eq]
    simp only [e1, e2]
    cases r
    · exact ⟨false, by simp, by simp⟩
    · exact ⟨q, by simpa using e3, by simpa using e4⟩
end
/-- The equality of the semantics compares values of the input that `R` relates as it compares
what they are related to in the lowered program. -/
def EqOn (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) : Prop :=
  ∀ {a a' b b' : Value}, R a a' → R b b' →
    ∃ r : Bool, O.value_eq Ps a b = .Ok r ∧ O.value_eq P a' b' = .Ok r

/-- Values of a kind of elements whose equality is kept are equal in the input where what they
are lowered to are equal in the lowered program. -/
theorem vh_eq {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none)
    (hne : ∀ c, sort_equality P c = none) {e : EK} (hok : e.ok E = true) :
    EqOn O Ps P (VH T Cd K C e) := by
  intro a a' b b' ha hb
  cases e with
  | prim =>
    obtain ⟨-, hp, rfl⟩ := ha
    obtain ⟨-, -, rfl⟩ := hb
    rw [hO.value_eq, hO.value_eq]
    cases a' <;> simp [IsPrim] at hp <;> exact ⟨_, rfl, rfl⟩
  | wrap c =>
    obtain ⟨-, i, tpa, rfl, rfl⟩ := ha
    obtain ⟨-, j, tpb, rfl, rfl⟩ := hb
    refine ⟨decide (i = j), by rw [hO.value_eq]; simp, ?_⟩
    rw [hO.value_eq]
    simp only [hne c, dite_true]
    rw [hO.values_eq]
    simp only []
    rw [hO.value_eq]
    by_cases hij : i = j
    · subst hij
      simp [hO.values_eq]
    · simp [hij]
  | data s =>
    exact vr_eq hO hK hE (hs s hok) hne (sizeOf a + 1) (Nat.lt_succ_self _) (k := .data s) hok
      ha.1 hb.1 ha.2 hb.2

/-- A value that is lowered as an element of its kind is lowered as a value of that kind. -/
theorem ve_vk {K : Id → Option Id} {C : Codes} {e : EK} {v v' : Value} (h : VE K C e v v') :
    VK K C e.lk v v' := by
  cases e with
  | prim => obtain ⟨hp, rfl⟩ := h; exact .prim hp
  | wrap c => exact h
  | data s => exact h

theorem lk_ve {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {v v' : Value}
    (hk : Has T Cd e.lk v) (h : VK K C e.lk v v') : VE K C e v v' := by
  cases e with
  | prim =>
    cases hk with
    | prim hp => exact ⟨hp, vr_prim h hp⟩
  | wrap c => exact h
  | data s => exact h

/-- A value of a kind of elements that is lowered as a value of that kind is related as the
elements are. -/
theorem lk_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {v v' : Value}
    (hk : Has T Cd e.lk v) (h : VK K C e.lk v v') : VH T Cd K C e v v' := ⟨hk, lk_ve hk h⟩

theorem pw_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, Has T Cd e.lk x) → VEs K C e xs xs' →
      Pw (VH T Cd K C e) xs xs'
  | [], [], _, _ => trivial
  | x :: xs, x' :: xs', h, ⟨h1, h2⟩ =>
    ⟨⟨h x (.head _), h1⟩, pw_vh (fun y hy => h y (.tail _ hy)) h2⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Pw] at h

/-- The set of the elements `xs` of a value of a kind of sets that is lowered. -/
theorem set_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {A : Ty} {xs xs' : List Value}
    (h : Has T Cd (.set e) (.SetV A xs)) (r : VEs K C e xs xs') : Pw (VH T Cd K C e) xs xs' := by
  cases h with
  | set h => exact pw_vh h r

theorem vh_has {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {xs xs' : List Value}, Pw (VH T Cd K C e) xs xs' → ∀ x ∈ xs, Has T Cd e.lk x
  | [], [], _, x, hx => by simp at hx
  | y :: ys, y' :: ys', ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.1
    · exact vh_has h2 x hx
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [Pw] at h

theorem vh_ves {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {xs xs' : List Value}, Pw (VH T Cd K C e) xs xs' → VEs K C e xs xs'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.2, vh_ves h2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem pwe_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {k w : EK} :
    ∀ {xs xs' : List MapEntry},
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a ∧ Has T Cd w.lk b) →
      VEntries K C k w xs xs' → PwE (VH T Cd K C k) (VH T Cd K C w) xs xs'
  | [], [], _, _ => trivial
  | .MapEntry a b :: xs, .MapEntry a' b' :: xs', h, ⟨h1, h2, h3⟩ =>
    ⟨⟨(h a b (.head _)).1, h1⟩, ⟨(h a b (.head _)).2, h2⟩,
      pwe_vh (fun c d hm => h c d (.tail _ hm)) h3⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [PwE] at h

theorem vh_hasE {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {k w : EK} :
    ∀ {xs xs' : List MapEntry}, PwE (VH T Cd K C k) (VH T Cd K C w) xs xs' →
      ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a ∧ Has T Cd w.lk b
  | [], [], _ => fun _ _ h => by cases h
  | .MapEntry x y :: xs, .MapEntry _ _ :: _, ⟨hx, hy, hr⟩ => fun a b h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨hx.1, hy.1⟩
    · exact vh_hasE hr a b h
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

theorem vh_ventries {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {k w : EK} :
    ∀ {xs xs' : List MapEntry}, PwE (VH T Cd K C k) (VH T Cd K C w) xs xs' →
      VEntries K C k w xs xs'
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨hx, hy, hr⟩ => ⟨hx.2, hy.2, vh_ventries hr⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

/-- Values of the kinds of elements that are lowered, as arguments are, are lowered as the
elements of a set are. -/
theorem ves_of_vks {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {es : List Expr} {vs vs' : List Value},
      Has T Cd (.tuple (es.map fun _ => e.lk)) (.TupleV vs) →
      VKs K C (es.map fun _ => e.lk) vs vs' → Pw (VH T Cd K C e) vs vs'
  | [], [], [], _, _ => trivial
  | _ :: es, v :: vs, v' :: vs', .tupleCons h hr, ⟨h1, h2⟩ =>
    ⟨lk_vh h h1, ves_of_vks (es := es) hr h2⟩
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | [], [], _ :: _, _, h => by simp [VKs] at h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

theorem set_contains_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v') :
    ∀ {xs xs' : List Value}, Pw R xs xs' →
      O.set_contains Ps xs v = O.set_contains P xs' v'
  | [], [], _ => by rw [hO.set_contains, hO.set_contains]
  | x :: xs, x' :: xs', ⟨hx, hr⟩ => by
    rw [hO.set_contains, hO.set_contains]
    obtain ⟨b, e1, e2⟩ := hq hx hv
    simp only [e1, e2]
    split
    · rfl
    · exact set_contains_pw hO hq hv hr
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

/-- Adding an element to the elements of a set, and what it is lowered to to theirs. -/
theorem set_insert_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v')
    {xs xs' ys : List Value} (hx : Pw R xs xs') (h : set_insert O Ps xs v = .Ok ys) :
    ∃ ys', set_insert O P xs' v' = .Ok ys' ∧ Pw R ys ys' := by
  unfold set_insert at h ⊢
  rw [← set_contains_pw (Ps := Ps) hO hq hv hx]
  split at h
  · next b hb =>
    by_cases hbt : b = true
    · simp only [dif_pos hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, hx⟩
    · simp only [dif_neg hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, hv, hx⟩
  all_goals cases h

/-- Adding elements to the elements of a set, and what they are lowered to to theirs. -/
theorem set_insert_all_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) :
    ∀ {vs vs' xs xs' zs : List Value}, Pw R vs vs' → Pw R xs xs' →
      set_insert_all O Ps xs vs = .Ok zs →
      ∃ zs', set_insert_all O P xs' vs' = .Ok zs' ∧ Pw R zs zs'
  | [], [], xs, xs', zs, _, hx, h => by
    unfold set_insert_all at h ⊢
    cases h
    exact ⟨_, rfl, hx⟩
  | v :: vs, v' :: vs', xs, xs', zs, ⟨hv, hr⟩, hx, h => by
    simp only [set_insert_all] at h ⊢
    split at h
    · next ys hys =>
      obtain ⟨ys', hys', hy⟩ := set_insert_pw (Ps := Ps) (P := P) hO hq hv hx hys
      simp only [hys']
      exact set_insert_all_pw hO hq hr hy h
    all_goals cases h
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [Pw] at h

/-- Keeping the elements of a set that are, or are not, in another, and those that they are
lowered to. -/
theorem set_filter_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {keep : Bool} :
    ∀ {xs xs' ys ys' zs : List Value}, Pw R xs xs' → Pw R ys ys' →
      set_filter O Ps xs ys keep = .Ok zs →
      ∃ zs', set_filter O P xs' ys' keep = .Ok zs' ∧ Pw R zs zs'
  | [], [], ys, ys', zs, _, _, h => by
    simp only [set_filter, Result.Ok.injEq] at h ⊢
    subst h
    exact ⟨_, rfl, trivial⟩
  | x :: xs, x' :: xs', ys, ys', zs, ⟨hx, hr⟩, hy, h => by
    simp only [set_filter] at h ⊢
    rw [← set_contains_pw (Ps := Ps) hO hq hx hy]
    split at h
    · next b hb =>
      split at h
      · next ws hws =>
        obtain ⟨ws', hws', hw⟩ := set_filter_pw (Ps := Ps) (P := P) hO hq hr hy hws
        simp only [hws']
        by_cases hk : b = keep
        · simp only [dif_pos hk, Result.Ok.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, hx, hw⟩
        · simp only [dif_neg hk, Result.Ok.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, hw⟩
      all_goals cases h
    all_goals cases h
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [Pw] at h

theorem map_get_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {a a' d d' : Value} (ha : Rk a a')
    (hd : Rw d d') :
    ∀ {xs xs' : List MapEntry} {r : Value}, PwE Rk Rw xs xs' →
      O.map_get Ps xs a d = .Ok r → ∃ r', O.map_get P xs' a' d' = .Ok r' ∧ Rw r r'
  | [], [], r, _, h => by
    rw [hO.map_get] at h
    cases h
    exact ⟨d', by rw [hO.map_get], hd⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', r, ⟨hx, hy, hr⟩, h => by
    rw [hO.map_get] at h
    rw [hO.map_get]
    obtain ⟨b, e1, e2⟩ := hq hx ha
    simp only [e1] at h
    simp only [e2]
    cases b
    · simp only [Bool.false_eq_true, dite_false] at h ⊢
      exact map_get_pw hO hq ha hd hr h
    · simp only [dite_true] at h ⊢
      cases h
      exact ⟨y', rfl, hy⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [PwE] at h

theorem map_remove_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {a a' : Value} (ha : Rk a a') :
    ∀ {xs xs' : List MapEntry} {ys : List MapEntry}, PwE Rk Rw xs xs' →
      map_remove O Ps xs a = .Ok ys → ∃ ys', map_remove O P xs' a' = .Ok ys' ∧ PwE Rk Rw ys ys'
  | [], [], ys, _, h => by
    simp only [map_remove] at h
    cases h
    exact ⟨[], by simp only [map_remove], trivial⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', ys, ⟨hx, hy, hr⟩, h => by
    simp only [map_remove] at h ⊢
    obtain ⟨b, e1, e2⟩ := hq hx ha
    simp only [e1] at h
    simp only [e2]
    cases b
    · simp only [Bool.false_eq_true, dite_false] at h ⊢
      split at h
      · next zs hz =>
        cases h
        obtain ⟨zs', hz', hzr⟩ := map_remove_pw hO hq ha hr hz
        simp only [hz']
        exact ⟨_, rfl, hx, hy, hzr⟩
      · cases h
      · cases h
    · simp only [dite_true] at h ⊢
      cases h
      exact ⟨xs', rfl, hr⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [PwE] at h

theorem map_put_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {a a' v v' : Value} (ha : Rk a a')
    (hv : Rw v v') {xs xs' ys : List MapEntry} (hxs : PwE Rk Rw xs xs')
    (h : map_put O Ps xs a v = .Ok ys) :
    ∃ ys', map_put O P xs' a' v' = .Ok ys' ∧ PwE Rk Rw ys ys' := by
  simp only [map_put] at h ⊢
  split at h
  · next zs hz =>
    cases h
    obtain ⟨zs', hz', hzr⟩ := map_remove_pw hO hq ha hxs hz
    simp only [hz']
    exact ⟨_, rfl, ha, hv, hzr⟩
  · cases h
  · cases h

theorem map_without_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {ks ks' : List Value}
    (hks : Pw Rk ks ks') :
    ∀ {xs xs' : List MapEntry} {ys : List MapEntry}, PwE Rk Rw xs xs' →
      map_without O Ps xs ks = .Ok ys →
        ∃ ys', map_without O P xs' ks' = .Ok ys' ∧ PwE Rk Rw ys ys'
  | [], [], ys, _, h => by
    simp only [map_without] at h
    cases h
    exact ⟨[], by simp only [map_without], trivial⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', ys, ⟨hx, hy, hr⟩, h => by
    simp only [map_without] at h ⊢
    rw [← set_contains_pw (Ps := Ps) hO hq hx hks]
    split at h
    · next b hb =>
      split at h
      · next zs hz =>
        obtain ⟨zs', hz', hzr⟩ := map_without_pw hO hq hks hr hz
        simp only [hz']
        by_cases hb' : b = true
        · simp only [hb', dite_true] at h ⊢
          cases h
          exact ⟨_, rfl, hzr⟩
        · simp only [hb', dite_false] at h ⊢
          cases h
          exact ⟨_, rfl, hx, hy, hzr⟩
      · cases h
      · cases h
    · cases h
    · cases h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [PwE] at h

theorem map_take_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {xs xs' : List MapEntry} {d d' : Value}
    (hxs : PwE Rk Rw xs xs') (hd : Rw d d') :
    ∀ {ks ks' : List Value} {acc acc' zs : List MapEntry}, Pw Rk ks ks' →
      PwE Rk Rw acc acc' → map_take O Ps acc ks xs d = .Ok zs →
        ∃ zs', map_take O P acc' ks' xs' d' = .Ok zs' ∧ PwE Rk Rw zs zs'
  | [], [], acc, acc', zs, _, hacc, h => by
    simp only [map_take] at h
    cases h
    exact ⟨acc', by simp only [map_take], hacc⟩
  | k :: ks, k' :: ks', acc, acc', zs, ⟨hk, hr⟩, hacc, h => by
    simp only [map_take] at h ⊢
    split at h
    · next v hv =>
      obtain ⟨v', hv', hvr⟩ := map_get_pw hO hq hk hd hxs hv
      simp only [hv']
      split at h
      · next acc2 h2 =>
        obtain ⟨acc2', h2', hr2⟩ := map_put_pw hO hq hk hvr hacc h2
        simp only [h2']
        exact map_take_pw hO hq hxs hd hr hr2 h
      · cases h
      · cases h
    · cases h
    · cases h
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [Pw] at h

/-- The merge of the set `ks` of keys and of the maps `m1` and `m2`, as the semantics merges
them: the keys of `ks` take their values in `m1`, the others in `m2`. -/
def mergeRes (O : Oracle) (P : Program) (ks m1 m2 : Value) : Result Value :=
  match m1, m2 with
  | .MapV _ _ xs d1, .MapV kt vt ys d2 =>
    match map_without O P ys (set_elems ks) with
    | .Ok rest => match map_take O P rest (set_elems ks) xs d1 with
      | .Ok zs => .Ok (.MapV kt vt zs d2)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | _, _ => .Stuck

/-- The value `ks` of the lowered program is a set of elements that values of the kind `e` of
the input are lowered to. -/
def SetLow (e : EK) (ks : Value) : Prop :=
  ∃ K C A xs0 xs, ks = .SetV A xs ∧ VEs K C e xs0 xs

/-- The value `m` of the lowered program is a map of entries that entries of the kinds `kk` and
`w` of the input are lowered to. -/
def MapLow (kk w : EK) (m : Value) : Prop :=
  ∃ K C A B xs0 xs d0 d, m = .MapV A B xs d ∧ VEntries K C kk w xs0 xs ∧ VE K C w d0 d

/-- The function `g` of the lowered program evaluates to the merge of its arguments, a set and
two maps of values that values of the input are lowered to, with the fuel `2` or more. -/
def MergeOk (G : Graph) (O : Oracle) (P : Program) (g : Id) : Prop :=
  ∀ kk w ks m1 m2 r, kk.key = true → w.key = true → SetLow kk ks → MapLow kk w m1 →
    MapLow kk w m2 →
    mergeRes O P ks m1 m2 = .Ok r → ∀ fuel, 2 ≤ fuel → ∀ tps tenv,
      fcall G O P fuel g tps tenv [ks, m1, m2] = .Ok r

/-- The function `g` of the lowered program evaluates to the constant map of its argument, with
the fuel `2` or more. -/
def ConstOk (G : Graph) (O : Oracle) (P : Program) (g : Id) : Prop :=
  ∀ v tps tenv, ∃ A B, ∀ fuel, 2 ≤ fuel → fcall G O P fuel g tps tenv [v] = .Ok (.MapV A B [] v)

/-- The functions of `S` that merges of maps and constant maps are lowered to calls of evaluate
to these. -/
def MapsOk (G : Graph) (O : Oracle) (P : Program) (S : LSig) : Prop :=
  (∀ g, S.merges g = true → MergeOk G O P g) ∧ (∀ g, S.consts g = true → ConstOk G O P g)

/-- The graph of a function to the constant maps of keys of the type `K` and values of the type
`V`: the constant map of its argument. -/
def constG (K V : Ty) : List Value → Result Value
  | [v] => .Ok (.MapV K V [] v)
  | _ => .Stuck

/-- A function whose graph is `constG` evaluates to the constant map of its argument. -/
theorem constOk_graph {G : Graph} {O : Oracle} {P : Program} {g : Id} {K V : Ty}
    (h : G g = some (constG K V)) : ConstOk G O P g := by
  intro v tps tenv
  refine ⟨K, V, fun fuel hf => ?_⟩
  rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), h]
  rfl

open Classical in
/-- The equality of the semantics on primitive values is their equality. -/
theorem veq_prim {O : Oracle} (hO : O.Sound) {P : Program} {x v : Value}
    (hx : IsPrim x = true) (hv : IsPrim v = true) :
    O.value_eq P x v = .Ok (decide (x = v)) := by
  rw [hO.value_eq]
  cases x <;> simp [IsPrim] at hx <;> cases v <;> simp_all [IsPrim]

section
open Classical

mutual
/-- A value of a kind of `eqKind` that the equality of the input finds equal to a value that is
lowered is lowered to the same value: the lowering does not look at type arguments, and no sort
has an equality of its own. -/
theorem vr_close {O : Oracle} (hO : O.Sound) {Ps : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) :
    ∀ (n : Nat) {k : LK} {x y y' : Value}, sizeOf x < n → eqKind E k = true →
      Has T Cd k x → Has T Cd k y →
      (O.value_eq Ps x y = .Ok true ∨ O.value_eq Ps y x = .Ok true) → VR K C y y' → VR K C x y'
  | 0, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, k, x, y, y', hn, hk, hx, hy, he, ry => by
    cases k <;> simp only [eqKind] at hk <;> try cases hk
    case data s =>
      cases hx with
      | @data _ c _ _ vs hc h1 =>
      cases hy with
      | @data _ d _ _ ws hd h2 =>
      cases ry with
      | prim hp => simp [IsPrim] at hp
      | adt hKd r2 =>
      have hcd : c = d ∧ (O.values_eq Ps vs ws = .Ok true ∨ O.values_eq Ps ws vs = .Ok true) := by
        rcases he with he | he <;> rw [hO.value_eq] at he <;> simp only [hs] at he <;>
          (split at he
           · next h => exact ⟨by first | exact h | exact h.symm, by first | exact .inl he | exact .inr he⟩
           · cases he)
      obtain ⟨rfl, hv⟩ := hcd
      rw [hd] at hc
      cases hc
      exact .adt hKd (vrs_close hO hE hs n (by simp only [Value.ADTV.sizeOf_spec] at hn; omega)
        (hE _ _ _ _ hd hk) h1 h2 hv r2)
    all_goals
      have hpx := has_eq_prim (by simp) hx
      have hpy := has_eq_prim (by simp) hy
      have hxy : x = y := by
        rcases he with he | he
        · rw [veq_prim hO hpx hpy] at he; exact of_decide_eq_true (Result.Ok.inj he)
        · rw [veq_prim hO hpy hpx] at he; exact (of_decide_eq_true (Result.Ok.inj he)).symm
      subst hxy
      exact ry
/-- `vr_close` of the fields of a constructor. -/
theorem vrs_close {O : Oracle} (hO : O.Sound) {Ps : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) :
    ∀ (n : Nat) {ks : List LK} {vs ws ws' : List Value}, sizeOf vs < n →
      ks.all (eqKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
      Has T Cd (.tuple ks) (.TupleV ws) →
      (O.values_eq Ps vs ws = .Ok true ∨ O.values_eq Ps ws vs = .Ok true) → VRs K C ws ws' →
      VRs K C vs ws'
  | 0, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, _, _, _, _, hn, hk, .tupleNil, .tupleNil, _, .nil => .nil
  | n + 1, _, _, _, _, hn, hk, .tupleCons h1 hr1, .tupleCons h2 hr2, he, .cons r2 rs2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    have hh : ∀ {a b : Value} {as bs : List Value}, O.values_eq Ps (a :: as) (b :: bs) = .Ok true →
        O.value_eq Ps a b = .Ok true ∧ O.values_eq Ps as bs = .Ok true := by
      intro a b as bs h
      rw [hO.values_eq] at h
      simp only [] at h
      split at h
      · next q hq =>
        by_cases hqt : q = true
        · subst hqt; simp only [dite_true] at h; exact ⟨hq, h⟩
        · simp [hqt] at h
      all_goals cases h
    rcases he with he | he
    · exact .cons (vr_close hO hE hs n (by simp at hn; omega) hk.1 h1 h2 (.inl (hh he).1) r2)
        (vrs_close hO hE hs n (by simp at hn; omega) hk.2 hr1 hr2 (.inl (hh he).2) rs2)
    · exact .cons (vr_close hO hE hs n (by simp at hn; omega) hk.1 h1 h2 (.inr (hh he).1) r2)
        (vrs_close hO hE hs n (by simp at hn; omega) hk.2 hr1 hr2 (.inr (hh he).2) rs2)
end

/-- A value of a kind of elements whose equality is kept, that the equality of the input finds
equal to a value that is lowered, is lowered to the same value. -/
theorem vh_close {O : Oracle} (hO : O.Sound) {Ps : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none) {e : EK} (hok : e.ok E = true)
    {x y y' : Value} (hx : Has T Cd e.lk x)
    (he : O.value_eq Ps x y = .Ok true ∨ O.value_eq Ps y x = .Ok true)
    (hy : VH T Cd K C e y y') : VH T Cd K C e x y' := by
  refine ⟨hx, ?_⟩
  cases e with
  | prim =>
    obtain ⟨hpy0, hpy, hyy⟩ := hy
    cases hx with
    | prim hpx =>
    have : x = y := by
      rcases he with he | he
      · rw [veq_prim hO hpx hpy] at he; exact of_decide_eq_true (Result.Ok.inj he)
      · rw [veq_prim hO hpy hpx] at he; exact (of_decide_eq_true (Result.Ok.inj he)).symm
    exact ⟨hpx, hyy.trans this.symm⟩
  | wrap c =>
    obtain ⟨-, i, tps, rfl, rfl⟩ := hy
    cases hx with
    | wrap j =>
    have : j = i := by
      rcases he with he | he
      · rw [veq_prim hO rfl rfl] at he; exact Value.IntV.inj (of_decide_eq_true (Result.Ok.inj he))
      · rw [veq_prim hO rfl rfl] at he
        exact (Value.IntV.inj (of_decide_eq_true (Result.Ok.inj he))).symm
    subst this
    exact ⟨j, tps, rfl, rfl⟩
  | data s =>
    exact vr_close hO hE (hs s hok) (sizeOf x + 1) (Nat.lt_succ_self _) (k := .data s) hok
      hx hy.1 he hy.2

end

/-- Elements of a kind that are lowered member by member are related member by member as the
elements of the kind are. -/
theorem pm_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {xs xs' : List Value}
    (hx : ∀ x ∈ xs, Has T Cd e.lk x) (h : Pm (VE K C e) xs xs') : Pm (VH T Cd K C e) xs xs' :=
  ⟨fun x hm => let ⟨x', hx', r⟩ := h.1 x hm; ⟨x', hx', hx x hm, r⟩,
    fun x' hx' => let ⟨x, hm, r⟩ := h.2 x' hx'; ⟨x, hm, hx x hm, r⟩⟩

open Classical in
/-- Whether a value is in a list whose elements the equality compares with it. -/
theorem contains_ok {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∃ b, O.value_eq P x v = .Ok b) →
      O.set_contains P xs v = .Ok (decide (∃ x ∈ xs, O.value_eq P x v = .Ok true))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := h x (.head _)
    rw [hO.set_contains]
    simp only [hb]
    cases b
    · simp only [Bool.false_eq_true, dite_false]
      rw [contains_ok hO (fun y hy => h y (.tail _ hy))]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨y, hy, he⟩; exact ⟨y, .tail _ hy, he⟩
      · rintro ⟨y, hy, he⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hb] at he; cases he
        · exact ⟨y, hy, he⟩
    · simp only [dite_true]
      congr 1
      exact (decide_eq_true ⟨x, .head _, hb⟩).symm

/-- A value that is in a list is equal to one of its elements. -/
theorem contains_true {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} :
    ∀ {xs : List Value}, O.set_contains P xs v = .Ok true →
      ∃ x ∈ xs, O.value_eq P x v = .Ok true
  | [], h => by rw [hO.set_contains] at h; simp at h
  | x :: xs, h => by
    rw [hO.set_contains] at h
    simp only [] at h
    split at h
    · next b hb =>
      by_cases hbt : b = true
      · subst hbt; exact ⟨x, .head _, hb⟩
      · simp only [hbt] at h
        obtain ⟨y, hy, he⟩ := contains_true hO h
        exact ⟨y, .tail _ hy, he⟩
    all_goals cases h

/-- Whether a value is in elements of a set, and whether what it is lowered to is in what they
are lowered to, member by member. -/
theorem set_contains_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v')
    {xs xs' : List Value} (h : Pm R xs xs') :
    O.set_contains Ps xs v = O.set_contains P xs' v' := by
  rw [contains_ok hO (fun x hx => let ⟨_, _, r⟩ := h.1 x hx; let ⟨b, e1, _⟩ := hq r hv; ⟨b, e1⟩),
    contains_ok hO (fun x' hx' => let ⟨_, _, r⟩ := h.2 x' hx'; let ⟨b, _, e2⟩ := hq r hv; ⟨b, e2⟩)]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨x', hx', r⟩ := h.1 x hx
    obtain ⟨b, e1, e2⟩ := hq r hv
    rw [he] at e1; cases e1
    exact ⟨x', hx', e2⟩
  · rintro ⟨x', hx', he⟩
    obtain ⟨x, hx, r⟩ := h.2 x' hx'
    obtain ⟨b, e1, e2⟩ := hq r hv
    rw [he] at e2; cases e2
    exact ⟨x, hx, e1⟩

/-- Adding an element to the elements of a set, and what it is lowered to to theirs, member by
member. -/
theorem set_insert_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v')
    {xs xs' ys : List Value} (hx : Pm R xs xs') (h : set_insert O Ps xs v = .Ok ys) :
    ∃ ys', set_insert O P xs' v' = .Ok ys' ∧ Pm R ys ys' := by
  unfold set_insert at h ⊢
  rw [← set_contains_pm (Ps := Ps) hO hq hv hx]
  split at h
  · next b hb =>
    by_cases hbt : b = true
    · simp only [dif_pos hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, hx⟩
    · simp only [dif_neg hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, pm_cons hv hx⟩
  all_goals cases h

/-- The list `zs` holds values of `L` and, for each value of `L`, that value or one that is
equal to it. -/
def SetOf (O : Oracle) (P : Program) (zs L : List Value) : Prop :=
  (∀ z ∈ zs, z ∈ L) ∧ ∀ v ∈ L, v ∈ zs ∨ ∃ z ∈ zs, O.value_eq P z v = .Ok true

/-- Adding elements to the elements of a set keeps these and makes a set of all of them. -/
theorem insert_all_setOf {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ {vs xs zs : List Value}, set_insert_all O P xs vs = .Ok zs →
      (∀ x ∈ xs, x ∈ zs) ∧ SetOf O P zs (xs ++ vs)
  | [], xs, zs, h => by
    unfold set_insert_all at h
    cases h
    exact ⟨fun _ h => h, fun z hz => by simpa using hz, fun v hv => .inl (by simpa using hv)⟩
  | v :: vs, xs, zs, h => by
    simp only [set_insert_all] at h
    split at h
    · next ys hys =>
      obtain ⟨hsub, ⟨hzL, hL⟩⟩ := insert_all_setOf hO h
      have hy : (∀ x ∈ xs, x ∈ ys) ∧ (∀ y ∈ ys, y = v ∨ y ∈ xs) ∧
          (v ∈ ys ∨ ∃ y ∈ ys, O.value_eq P y v = .Ok true) := by
        unfold set_insert at hys
        split at hys
        · next b hb =>
          by_cases hbt : b = true
          · simp only [dif_pos hbt, Result.Ok.injEq] at hys
            subst hys hbt
            exact ⟨fun _ h => h, fun _ h => .inr h, .inr (contains_true hO hb)⟩
          · simp only [dif_neg hbt, Result.Ok.injEq] at hys
            subst hys
            exact ⟨fun _ h => .tail _ h, fun _ h => List.mem_cons.mp h, .inl (.head _)⟩
        all_goals cases hys
      obtain ⟨hxy, hyx, hv⟩ := hy
      refine ⟨fun x hx => hsub x (hxy x hx), fun z hz => ?_, fun u hu => ?_⟩
      · rcases List.mem_append.mp (hzL z hz) with hz | hz
        · rcases hyx z hz with rfl | hz
          · simp
          · simp [hz]
        · simp [hz]
      · simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact .inl (hsub u (hxy u hu))
        · rcases hv with hv | ⟨y, hy, he⟩
          · exact .inl (hsub u hv)
          · exact .inr ⟨y, hsub y hy, he⟩
        · exact hL u (by simp [hu])
    all_goals cases h

open Classical in
/-- Adding elements to the elements of a set, where the equality compares all of them, gives a
set. -/
theorem insert_all_ok {O : Oracle} (hO : O.Sound) {P : Program} {L : List Value}
    (hL : ∀ a ∈ L, ∀ b ∈ L, ∃ r, O.value_eq P a b = .Ok r) :
    ∀ {vs xs : List Value}, (∀ v ∈ vs, v ∈ L) → (∀ x ∈ xs, x ∈ L) →
      ∃ zs, set_insert_all O P xs vs = .Ok zs
  | [], xs, _, _ => ⟨xs, by unfold set_insert_all; rfl⟩
  | v :: vs, xs, hv, hx => by
    have hc := contains_ok hO (v := v) (xs := xs) (P := P)
      (fun x hm => hL x (hx x hm) v (hv v (.head _)))
    have hy : ∃ ys, set_insert O P xs v = .Ok ys ∧ ∀ y ∈ ys, y ∈ L := by
      unfold set_insert
      rw [hc]
      by_cases hin : ∃ x ∈ xs, O.value_eq P x v = .Ok true
      · simp only [hin, decide_true, dite_true]
        exact ⟨xs, rfl, hx⟩
      · simp only [hin, decide_false, Bool.false_eq_true, dite_false]
        refine ⟨v :: xs, rfl, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv _ (.head _)
        · exact hx y hy
    obtain ⟨ys, hys, hyL⟩ := hy
    obtain ⟨zs, hzs⟩ := insert_all_ok hO hL (fun w hw => hv w (.tail _ hw)) hyL
    exact ⟨zs, by simp only [set_insert_all, hys, hzs]⟩

/-- Sets of values related member by member, where the equality of the input keeps to the
relation. -/
theorem pm_setOf {O : Oracle} {Ps P : Program} {R : Value → Value → Prop} {H : Value → Prop}
    (hq : EqOn O Ps P R)
    (hcl : ∀ {x y y' : Value}, H x →
      (O.value_eq Ps x y = .Ok true ∨ O.value_eq Ps y x = .Ok true) → R y y' → R x y')
    {L L' zs zs' : List Value} (hH : ∀ x ∈ L, H x) (hL : Pm R L L') (h1 : SetOf O Ps zs L)
    (h2 : SetOf O P zs' L') : Pm R zs zs' := by
  refine ⟨fun z hz => ?_, fun z' hz' => ?_⟩
  · obtain ⟨p', hp', r⟩ := hL.1 z (h1.1 z hz)
    rcases h2.2 p' hp' with hp | ⟨z', hz', he⟩
    · exact ⟨p', hp, r⟩
    · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
      obtain ⟨b, e1, e2⟩ := hq ry r
      rw [he] at e2; cases e2
      exact ⟨z', hz', hcl (hH z (h1.1 z hz)) (.inr e1) ry⟩
  · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
    rcases h1.2 y hy with hy' | ⟨z, hz, he⟩
    · exact ⟨y, hy', ry⟩
    · exact ⟨z, hz, hcl (hH z (h1.1 z hz)) (.inl he) ry⟩

/-- The equality of the lowered program compares any values that values of the input are
related to. -/
theorem eq_of_pm {O : Oracle} {Ps P : Program} {R : Value → Value → Prop} (hq : EqOn O Ps P R)
    {L L' : List Value} (hL : ∀ x' ∈ L', ∃ x ∈ L, R x x') :
    ∀ a ∈ L', ∀ b ∈ L', ∃ r, O.value_eq P a b = .Ok r := fun a ha b hb =>
  let ⟨_, _, ra⟩ := hL a ha
  let ⟨_, _, rb⟩ := hL b hb
  let ⟨r, _, e⟩ := hq ra rb
  ⟨r, e⟩

/-- Keeping the elements of a set that are, or are not, in another. -/
theorem set_filter_eq {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value} {keep : Bool}
    {f : Value → Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.set_contains P ys x = .Ok (f x)) →
      set_filter O P xs ys keep = .Ok (xs.filter fun x => f x == keep)
  | [], _ => by simp [set_filter]
  | x :: xs, h => by
    simp only [set_filter, h x (.head _), set_filter_eq hO (xs := xs) (fun y hy => h y (.tail _ hy))]
    by_cases hk : f x = keep
    · simp [hk]
    · simp [hk]

/-- Keeping the elements, related member by member, for which related values agree. -/
theorem pm_filter {R : Value → Value → Prop} {p p' : Value → Bool} {xs xs' : List Value}
    (h : Pm R xs xs') (hp : ∀ x x', R x x' → p x = p' x') :
    Pm R (xs.filter p) (xs'.filter p') := by
  refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
  · simp only [List.mem_filter] at hx
    obtain ⟨y, hy, r⟩ := h.1 x hx.1
    exact ⟨y, List.mem_filter.mpr ⟨hy, (hp _ _ r) ▸ hx.2⟩, r⟩
  · simp only [List.mem_filter] at hx'
    obtain ⟨y, hy, r⟩ := h.2 x' hx'.1
    exact ⟨y, List.mem_filter.mpr ⟨hy, (hp _ _ r).symm ▸ hx'.2⟩, r⟩

open Classical in
/-- Keeping the elements of a set that are, or are not, in another, and those of what they are
lowered to, member by member. -/
theorem set_filter_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {keep : Bool}
    {xs xs' ys ys' zs : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys')
    (h : set_filter O Ps xs ys keep = .Ok zs) :
    ∃ zs', set_filter O P xs' ys' keep = .Ok zs' ∧ Pm R zs zs' := by
  have hs : ∀ x ∈ xs, O.set_contains Ps ys x =
      .Ok (decide (∃ y ∈ ys, O.value_eq Ps y x = .Ok true)) := fun x hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.1 y hm'
      let ⟨_, _, rx⟩ := hx.1 x hm
      let ⟨b, e, _⟩ := hq ry rx
      ⟨b, e⟩)
  have hs' : ∀ x' ∈ xs', O.set_contains P ys' x' =
      .Ok (decide (∃ y ∈ ys', O.value_eq P y x' = .Ok true)) := fun x' hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.2 y hm'
      let ⟨_, _, rx⟩ := hx.2 x' hm
      let ⟨b, _, e⟩ := hq ry rx
      ⟨b, e⟩)
  rw [set_filter_eq hO hs] at h
  cases h
  refine ⟨_, set_filter_eq hO hs', pm_filter hx fun x x' r => ?_⟩
  show (decide _ == keep) = (decide _ == keep)
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨y, hy1, he⟩
    obtain ⟨y', hy', ry⟩ := hy.1 y hy1
    obtain ⟨b, e1, e2⟩ := hq ry r
    rw [he] at e1; cases e1
    exact ⟨y', hy', e2⟩
  · rintro ⟨y', hy', he⟩
    obtain ⟨y, hy1, ry⟩ := hy.2 y' hy'
    obtain ⟨b, e1, e2⟩ := hq ry r
    rw [he] at e2; cases e2
    exact ⟨y, hy1, e1⟩

theorem pm_append {R : Value → Value → Prop} {xs xs' ys ys' : List Value} (hx : Pm R xs xs')
    (hy : Pm R ys ys') : Pm R (xs ++ ys) (xs' ++ ys') := by
  refine ⟨fun x hm => ?_, fun x' hm => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, hy, r⟩ := hx.1 x hm; exact ⟨y, List.mem_append.mpr (.inl hy), r⟩
    · obtain ⟨y, hy, r⟩ := hy.1 x hm; exact ⟨y, List.mem_append.mpr (.inr hy), r⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, hy, r⟩ := hx.2 x' hm; exact ⟨y, List.mem_append.mpr (.inl hy), r⟩
    · obtain ⟨y, hy, r⟩ := hy.2 x' hm; exact ⟨y, List.mem_append.mpr (.inr hy), r⟩

theorem pm_has {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {xs xs' : List Value}
    (h : Pm (VH T Cd K C e) xs xs') : ∀ x ∈ xs, Has T Cd e.lk x := fun x hx =>
  let ⟨_, _, r⟩ := h.1 x hx; r.1

/-- Adding elements to the elements of a set, and what they are lowered to to theirs, member by
member. -/
theorem set_insert_all_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} {H : Value → Prop} (hq : EqOn O Ps P R)
    (hcl : ∀ {x y y' : Value}, H x →
      (O.value_eq Ps x y = .Ok true ∨ O.value_eq Ps y x = .Ok true) → R y y' → R x y')
    {xs xs' vs vs' zs : List Value} (hH : ∀ x ∈ xs ++ vs, H x) (hx : Pm R xs xs')
    (hv : Pm R vs vs') (h : set_insert_all O Ps xs vs = .Ok zs) :
    ∃ zs', set_insert_all O P xs' vs' = .Ok zs' ∧ Pm R zs zs' := by
  have hL := pm_append hx hv
  obtain ⟨zs', hzs'⟩ := insert_all_ok hO (eq_of_pm hq hL.2) (xs := xs') (vs := vs')
    (fun v hm => List.mem_append.mpr (.inr hm)) (fun x hm => List.mem_append.mpr (.inl hm))
  exact ⟨zs', hzs', pm_setOf hq hcl hH hL (insert_all_setOf hO h).2
    (insert_all_setOf hO hzs').2⟩

open Classical in
/-- Whether elements are all in a set, where the equality compares them with its elements. -/
theorem subset_ok {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value}
    {f : Value → Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.set_contains P ys x = .Ok (f x)) →
      O.subset P xs ys = .Ok (xs.all f)
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]
    simp only [h x (.head _)]
    cases hfx : f x
    · simp [hfx]
    · simp only [dite_true]
      rw [subset_ok hO (fun y hy => h y (.tail _ hy))]
      simp [hfx]

open Classical in
/-- Whether the elements of a set are all in another, and whether what they are lowered to are
all in what those are lowered to, member by member. -/
theorem subset_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {xs xs' ys ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') : O.subset Ps xs ys = O.subset P xs' ys' := by
  have hs : ∀ x ∈ xs, O.set_contains Ps ys x =
      .Ok (decide (∃ y ∈ ys, O.value_eq Ps y x = .Ok true)) := fun x hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.1 y hm'
      let ⟨_, _, rx⟩ := hx.1 x hm
      let ⟨b, e, _⟩ := hq ry rx
      ⟨b, e⟩)
  have hs' : ∀ x' ∈ xs', O.set_contains P ys' x' =
      .Ok (decide (∃ y ∈ ys', O.value_eq P y x' = .Ok true)) := fun x' hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.2 y hm'
      let ⟨_, _, rx⟩ := hx.2 x' hm
      let ⟨b, _, e⟩ := hq ry rx
      ⟨b, e⟩)
  have hf : ∀ {x x'}, R x x' → ((∃ y ∈ ys, O.value_eq Ps y x = .Ok true) ↔
      (∃ y ∈ ys', O.value_eq P y x' = .Ok true)) := fun {x x'} r => by
    constructor
    · rintro ⟨y, hy1, he⟩
      obtain ⟨y', hy', ry⟩ := hy.1 y hy1
      obtain ⟨b, e1, e2⟩ := hq ry r
      rw [he] at e1; cases e1
      exact ⟨y', hy', e2⟩
    · rintro ⟨y', hy', he⟩
      obtain ⟨y, hy1, ry⟩ := hy.2 y' hy'
      obtain ⟨b, e1, e2⟩ := hq ry r
      rw [he] at e2; cases e2
      exact ⟨y, hy1, e1⟩
  rw [subset_ok hO hs, subset_ok hO hs']
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h x' hx'
    obtain ⟨x, hx1, r⟩ := hx.2 x' hx'
    exact (hf r).mp (h x hx1)
  · intro h x hx1
    obtain ⟨x', hx', r⟩ := hx.1 x hx1
    exact (hf r).mpr (h x' hx')

/-- The equality of sets, and of what they are lowered to, member by member. -/
theorem seteq_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {A B A' B' : Ty}
    {xs xs' ys ys' : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys') :
    O.value_eq Ps (.SetV A xs) (.SetV B ys) = O.value_eq P (.SetV A' xs') (.SetV B' ys') := by
  rw [hO.value_eq, hO.value_eq (P := P)]
  simp only []
  rw [subset_pm hO hq hx hy, subset_pm hO hq hy hx]

/-- A set of `L` with more elements added is a set of `L` and of these. -/
theorem setOf_extend {O : Oracle} {P : Program} {xs ys L M : List Value} (h1 : SetOf O P xs L)
    (hsub : ∀ x ∈ xs, x ∈ ys) (h2 : SetOf O P ys (xs ++ M)) : SetOf O P ys (M ++ L) := by
  refine ⟨fun y hy => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp (h2.1 y hy) with hy | hy
    · exact List.mem_append.mpr (.inr (h1.1 y hy))
    · exact List.mem_append.mpr (.inl hy)
  · rcases List.mem_append.mp hu with hu | hu
    · exact h2.2 u (List.mem_append.mpr (.inr hu))
    · rcases h1.2 u hu with hu | ⟨x, hx, he⟩
      · exact .inl (hsub u hu)
      · exact .inr ⟨x, hsub x hx, he⟩

/-- A set that is built of elements is a set of the values of these. -/
theorem flat_eval {G : Graph} {O : Oracle} (hO : O.Sound) {Q : Program} {fuel : Int} {env : Env} :
    ∀ (t : Expr) {es : List Expr} {v : Value}, flat t = some es →
      feval G O Q fuel env t = .Ok v →
      ∃ vs A xs, feval_list G O Q fuel env es = .Ok vs ∧ v = .SetV A xs ∧ SetOf O Q xs vs
  | .FiniteSet es T, es0, v, hf, hv => by
    simp only [flat, Option.some.injEq] at hf
    subst hf
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      split at hv
      · next xs hxs =>
        cases hv
        exact ⟨vs, _, xs, hvs, rfl, by simpa using (insert_all_setOf hO hxs).2⟩
      all_goals cases hv
    all_goals cases hv
  | .SetAdd t a, es0, v, hf, hv => by
    simp only [flat, Option.map_eq_some_iff] at hf
    obtain ⟨es, hes, rfl⟩ := hf
    simp only [feval] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          simp only [feval_set] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨vs, A', xs', hl, hw', hm⟩ := flat_eval hO t hes hw
              cases hw'
              simp only [set_elems] at hys
              have h1 : set_insert_all O Q xs [va] = .Ok ys := by
                simp only [set_insert_all, hys]
              obtain ⟨hsub, h2⟩ := insert_all_setOf hO h1
              exact ⟨va :: vs, A, ys, by rw [feval_list]; simp only [ha, hl], rfl,
                setOf_extend hm hsub h2 (M := [va])⟩
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- A set that is built of elements whose values the equality compares has, with any fuel that
these evaluate with, a value that is a set of them. -/
theorem flat_low {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} :
    ∀ (t' : Expr) {es' : List Expr} {ws : List Value}, flat t' = some es' →
      (∀ a ∈ ws, ∀ b ∈ ws, ∃ r, O.value_eq P a b = .Ok r) →
      ∃ A zs, SetOf O P zs ws ∧
        ∀ f, feval_list G O P f env es' = .Ok ws → feval G O P f env t' = .Ok (.SetV A zs)
  | .FiniteSet es T, es0, ws, hf, hw => by
    simp only [flat, Option.some.injEq] at hf
    subst hf
    obtain ⟨zs, hzs⟩ := insert_all_ok hO hw (xs := []) (vs := ws) (fun _ h => h)
      (fun _ h => by cases h)
    refine ⟨O.resolve (env_types env) T, zs, by simpa using (insert_all_setOf hO hzs).2,
      fun f h => ?_⟩
    simp only [feval, h, hzs]
  | .SetAdd t a, es0, ws, hf, hw => by
    simp only [flat, Option.map_eq_some_iff] at hf
    obtain ⟨es, hes, rfl⟩ := hf
    cases ws with
    | nil =>
      obtain ⟨A, zs, h1, -⟩ := flat_low hO (G := G) (env := env) t hes hw
      refine ⟨A, zs, h1, fun f h => ?_⟩
      rw [feval_list] at h
      split at h
      · split at h <;> cases h
      all_goals cases h
    | cons w ws =>
      obtain ⟨A, zs, h1, h3⟩ := flat_low hO (G := G) (env := env) t hes
        (fun x hx y hy => hw x (.tail _ hx) y (.tail _ hy))
      obtain ⟨ys, hys⟩ := insert_all_ok hO hw (xs := zs) (vs := [w]) (fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact .head _)
        (fun x hx => .tail _ (h1.1 x hx))
      obtain ⟨hsub, h2⟩ := insert_all_setOf hO hys
      refine ⟨A, ys, setOf_extend h1 hsub h2 (M := [w]), fun f h => ?_⟩
      obtain ⟨e1, e2⟩ := feval_list_cons_ok h
      have hys' : set_insert O P zs w = .Ok ys := by
        simp only [set_insert_all] at hys
        split at hys
        · next ys' hy => cases hys; exact hy
        all_goals cases hys
      simp only [feval, feval_set, h3 f e2, e1, set_elems, hys', set_with]

theorem list_pick {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int} :
    ∀ {es : List Expr} {vs : List Value}, feval_list G O Q f0 env es = .Ok vs →
      ∀ x ∈ es, ∃ w ∈ vs, ∀ f, feval_list G O Q f env es = .Ok vs → feval G O Q f env x = .Ok w
  | [], _, _, x, hx => by cases hx
  | a :: es, vs, h, x, hx => by
    cases vs with
    | nil =>
      rw [feval_list] at h
      split at h
      · split at h <;> cases h
      all_goals cases h
    | cons v vs =>
      obtain ⟨-, h2⟩ := feval_list_cons_ok h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨v, .head _, fun f hf => (feval_list_cons_ok hf).1⟩
      · obtain ⟨w, hw, hf⟩ := list_pick h2 x hx
        exact ⟨w, .tail _ hw, fun f hf' => hf f (feval_list_cons_ok hf').2⟩

/-- Each value of a list that evaluates is that of an expression of the list. -/
theorem list_unpick {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int} :
    ∀ {es : List Expr} {vs : List Value}, feval_list G O Q f0 env es = .Ok vs →
      ∀ w ∈ vs, ∃ x ∈ es, feval G O Q f0 env x = .Ok w
  | [], vs, h, w, hw => by
    rw [feval_list] at h
    cases h
    cases hw
  | a :: es, vs, h, w, hw => by
    cases vs with
    | nil => cases hw
    | cons v vs =>
      obtain ⟨h1, h2⟩ := feval_list_cons_ok h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨a, .head _, h1⟩
      · obtain ⟨x, hx, hf⟩ := list_unpick h2 w hw
        exact ⟨x, .tail _ hx, hf⟩

/-- A list of expressions of a list that evaluates evaluates to values of the list, with any
fuel that the list evaluates with, and to all of them where it has all the expressions. -/
theorem list_sub {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int}
    {es1 : List Expr} {vs1 : List Value} (h0 : feval_list G O Q f0 env es1 = .Ok vs1) :
    ∀ (es : List Expr), (∀ x ∈ es, x ∈ es1) →
      ∃ ws, (∀ w ∈ ws, w ∈ vs1) ∧
        (∀ f, feval_list G O Q f env es1 = .Ok vs1 → feval_list G O Q f env es = .Ok ws) ∧
        ∀ x ∈ es, ∃ w ∈ ws, feval G O Q f0 env x = .Ok w
  | [], _ => ⟨[], fun _ h => (by cases h), fun f _ => (by rw [feval_list]), fun _ h => (by cases h)⟩
  | x :: es, h => by
    obtain ⟨w, hw, hf⟩ := list_pick h0 x (h x (.head _))
    obtain ⟨ws, h1, h2, h3⟩ := list_sub h0 es (fun y hy => h y (.tail _ hy))
    refine ⟨w :: ws, fun u hu => ?_, fun f hf' => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact h1 u hu
    · rw [feval_list]; simp only [hf f hf', h2 f hf']
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨w, .head _, hf f0 h0⟩
      · obtain ⟨u, hu, he⟩ := h3 y hy
        exact ⟨u, .tail _ hu, he⟩

/-- The lowering of `S.base` is sound: what it lowers an expression to has the value of the
expression, with enough fuel. -/
def BaseSound (G : Graph) (O : Oracle) (Ps P : Program) (C : Codes)
    (Cd : Id → Value → Prop) (S : LSig) : Prop :=
  ∀ n Γ e e' k, lowersCheck S.base n Γ e e' k = true → ∀ B env env',
    EnvOk G O P S.ctors C S.kinds Cd B Γ env env' → ∀ fuel v,
      feval noGraph O Ps fuel env e = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.ctors C k v v' ∧
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v'

set_option maxHeartbeats 400000 in
/-- Where an expression of the input evaluates to a value with some fuel, the expression that it
is lowered to evaluates to a value that relates to it with that fuel or more, when the variables
have their values with the fuel `B` or more, and the value is of the kind of the relation. The
fuel that the lowered expression needs does not depend on the values of the variables, which
the instances of a universal quantifier need. -/
theorem lowers_eval (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), feval noGraph O Ps fuel env e =
            .Ok v →
          Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' ∧
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' := by
  have hQ : ∀ {e : EK}, e.ok S.eqSorts = true → EqOn O Ps P (VH S.kinds Cd S.ctors C e) :=
    fun h => vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Θ Γ e e' k h
  induction h with
  | var hx =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, h1, hk, w', hr, h2⟩ := hΓ _ _ _ hx
    simp only [feval, h1] at hv
    cases hv
    exact ⟨hk, w', hr, Bf, fun hu => by omega, fun f hf => h2 f (by omega)⟩
  | letIn _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb (max (max fuel Bf) (max fuel Ne1)) _ env'
        (envOk_letIn (envOk_mono hΓ (by omega)) hka ra (fun f hf => e1 f (by omega)))
        (tyOk_types hTy (by cases env; rfl))
        fuel hfn v hv
      exact ⟨hk, v', rv, (max Bf (max Ne1 Ne2)),
          fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => e2 f (by omega)⟩
    · cases hv
    · cases hv
  | letDrop _ ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · exact ihb Bf _ env' (envOk_letDrop hΓ) (tyOk_types hTy (by cases env; rfl)) fuel hfn v hv
    · cases hv
    · cases hv
  | int n =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
    exact ⟨.int n, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [feval]⟩
  | bool b =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
    exact ⟨.bool b, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [feval]⟩
  | frac n d =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    exact ⟨.prim (real_prim hv), v, .prim (real_prim hv),
      Bf, fun hu => by omega, fun _ _ => by simp only [feval]; exact hv⟩
  | error e' k =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
  | bvLit s w x =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [feval]⟩
  | bvSignedLit w x =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [feval]⟩
  | toUnsigned _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, x, rfl, ha⟩ := toUnsigned_inv hv
    obtain ⟨_, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    rw [vr_prim r1 rfl] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
      unsigned_of (fun f hf => e1 f (by omega))⟩
  | toSigned _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨w, x, rfl, ha⟩ := toSigned_inv hv
    obtain ⟨_, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
    rw [vr_prim r1 rfl] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp only [feval, e1 f (by omega)]⟩
  | eqSigned _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka with
        | prim hpa =>
        cases hkb with
        | prim hpb =>
        rw [vr_prim ra hpa] at e1; rw [vr_prim rb hpb] at e2
        obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
        obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
        have ea := unsigned_of e1
        have eb := unsigned_of e2
        split at hv
        · next r hr =>
          cases hv
          have hr' : O.value_eq P (.BVV false wa xa) (.BVV false wb xb) = .Ok r := by
            rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
            simp
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, ea f (by omega), eb f (by omega), hr']
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | bin o _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    obtain ⟨pa, pb, pv⟩ := bin_args hv
    rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
    refine ⟨.prim pv, v, .prim pv, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    rw [feval_bin, e1 f (by omega), e2 f (by omega)]
    exact hv
  | binSigned o _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    cases hka with
    | prim hpa =>
    cases hkb with
    | prim hpb =>
    rw [vr_prim ra hpa] at e1; rw [vr_prim rb hpb] at e2
    obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
    obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
    have ea := unsigned_of e1
    have eb := unsigned_of e2
    obtain ⟨r, rfl, hr⟩ := bin_signed hv
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => toSigned_ok ?_⟩
    rw [feval_bin, ea f (by omega), eb f (by omega)]
    exact hr
  | un o _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      obtain ⟨pa, pv⟩ := un_args hv
      rw [vr_prim ra pa] at e1
      refine ⟨.prim pv, v, .prim pv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => ?_⟩
      rw [feval_un, e1 f (by omega)]
      exact hv
    · cases hv
    · cases hv
  | unSigned o ho _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | prim hpa =>
      rw [vr_prim ra hpa] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      obtain ⟨r, rfl, hr⟩ := un_signed ho hv
      refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => toSigned_ok ?_⟩
      rw [feval_un, ea f (by omega)]
      exact hr
    · cases hv
    · cases hv
  | @narrowSigned _ a a' u w0 _ hw hvu iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [show Expr.BVNarrowingCast a w0 = (BvUn.narrow w0).e a from rfl, feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | prim hpa =>
      rw [vr_prim ra hpa] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      have hwu := widthE_val hw (ea _ (Int.le_refl _))
      subst hwu
      simp only [BvUn.f, bv_cast, bv, bv_int, dite_true] at hv
      cases hv
      refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => ?_⟩
      rw [twos_low hvu]
      apply toSigned_ok
      rw [show Expr.BVNarrowingCast a' w0 = (BvUn.narrow w0).e a' from rfl, feval_un,
        ea f (by omega)]
      simp only [BvUn.f, bv_cast, bv, bv_int]
      rfl
    · cases hv
    · cases hv
  | charLit hc =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
    exact ⟨.char hc, _, ⟨_, rfl, rfl⟩, Bf, fun hu => by omega, fun _ _ => by simp only [feval]⟩
  | eqConv hk _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hr' : O.value_eq P va' vb' = .Ok r := by
            rw [← hr]
            rcases hk with rfl | rfl
            · obtain ⟨x, rfl, rfl⟩ := ra
              obtain ⟨y, rfl, rfl⟩ := rb
              rw [hO.value_eq, hO.value_eq (P := Ps)]
              simp
            · obtain ⟨rfl, rfl⟩ := ra
              obtain ⟨rfl, rfl⟩ := rb
              rw [hO.value_eq, hO.value_eq (P := Ps)]
              simp only [Result.Ok.injEq, decide_true]
              rw [hO.values_eq]
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr']
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | bvLitW hb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
    exact ⟨.bv hb, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [feval]⟩
  | bvSignedLitW hb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    cases hv
    exact ⟨.bv hb, _, .prim rfl, Bf, fun hu => by omega, fun _ _ => by simp only [feval]⟩
  | binW o _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    cases hka with
    | bv hxa =>
    cases hkb with
    | bv hxb =>
    rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
    obtain ⟨r, rfl, hr⟩ := bin_bits hxa hxb.2 hv
    refine ⟨.bv hr, _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    rw [feval_bin, e1 f (by omega), e2 f (by omega)]
    exact hv
  | binSignedW o _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    cases hka with
    | bv hxa =>
    cases hkb with
    | bv hxb =>
    rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
    have ea := unsigned_of e1
    have eb := unsigned_of e2
    obtain ⟨r, rfl, hr⟩ := bin_signed hv
    obtain ⟨r', hre, hr'⟩ := bin_bits hxa hxb.2 hr
    cases hre
    refine ⟨.bv hr', _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => toSigned_ok ?_⟩
    rw [feval_bin, ea f (by omega), eb f (by omega)]
    exact hr
  | neutral o hn _ ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hx =>
    rw [vr_prim r1 rfl] at e1
    refine ⟨.bv hx, _, .prim rfl, Ne1, Ue1, fun f hf => ?_⟩
    rw [feval_bin, e1 f hf]
    simp only [feval]
    exact unit_bits hn hx
  | neutralSigned o hn _ ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | bv hx =>
    rw [vr_prim r1 rfl] at e1
    have ea := unsigned_of e1
    refine ⟨.bv hx, _, .prim rfl, Ne1, Ue1, fun f hf => toSigned_ok ?_⟩
    rw [feval_bin, ea f hf]
    simp only [feval]
    exact unit_bits hn hx
  | unW o hw _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hxa =>
      rw [vr_prim ra rfl] at e1
      obtain ⟨r, rfl, hr⟩ := un_bits hw hxa hv
      refine ⟨.bv hr, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => ?_⟩
      rw [feval_un, e1 f (by omega)]
      exact hv
    · cases hv
    · cases hv
  | unSignedW o ho _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hxa =>
      rw [vr_prim ra rfl] at e1
      have ea := unsigned_of e1
      obtain ⟨r, rfl, hr⟩ := un_signed ho hv
      obtain ⟨r', hre, hr'⟩ := un_bits (BvUn.width_flips ho _) hxa hr
      cases hre
      refine ⟨.bv hr', _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => toSigned_ok ?_⟩
      rw [feval_un, ea f (by omega)]
      exact hr
    · cases hv
    · cases hv
  | @narrowSignedW _ a a' u w0 _ hv0 hvu iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    rw [show Expr.BVNarrowingCast a w0 = (BvUn.narrow w0).e a from rfl, feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka with
      | bv hxa =>
      rw [vr_prim ra rfl] at e1
      have ea := unsigned_of e1
      simp only [BvUn.f, bv_cast, bv, bv_int, dite_true] at hv
      cases hv
      refine ⟨.bv ⟨hv0, bits_emod hv0 _⟩, _, .prim rfl, (max Bf Ne1),
        fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      rw [twos_low hvu]
      apply toSigned_ok
      rw [show Expr.BVNarrowingCast a' w0 = (BvUn.narrow w0).e a' from rfl, feval_un,
        ea f (by omega)]
      simp only [BvUn.f, bv_cast, bv, bv_int]
      rfl
    · cases hv
    · cases hv
  | pullIte _ ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    exact ⟨hk, v', r1, Ne1, Ue1, fun f hf => ite_signed (e1 f hf)⟩
  | resign _ hs iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
    cases hk with
    | prim hp =>
    rw [vr_prim r1 hp] at e1
    obtain ⟨w, x, rfl⟩ := signedOut_val hs (e1 _ (Int.le_refl _))
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
      fun f hf => toSigned_ok (toUnsigned_ok (e1 f (by omega)))⟩
  | weaken _ hs ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hk, v', hr, e1⟩ := ih Bf env env' hΓ hTy fuel hfn v hv
    exact ⟨has_sub hs hk, v', vk_sub hs hr, e1⟩
  | plusInt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_plus] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega), arith_plus]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | plusZero _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_plus] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega), arith_plus, Int.add_zero]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | plusZeroR _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka
      rw [vr_prim ra rfl] at e1
      simp only [arith_plus, Int.add_zero] at hv; cases hv
      exact ⟨.int _, _, .prim rfl, Ne1, Ue1, e1⟩
    · cases hv
    · cases hv
  | plus _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := plus_args hv
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (plus_prim hv), v, .prim (plus_prim hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | minusInt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_minus] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega), arith_minus]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | minus _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := minus_args hv
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (minus_prim hv), v, .prim (minus_prim hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | timesInt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_times] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega), arith_times]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | times _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := times_args hv
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (times_prim hv), v, .prim (times_prim hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | uminusInt _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      cases hka
      rw [vr_prim ra rfl] at e1
      simp only [arith_neg] at hv; cases hv
      exact ⟨.int _, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
          by simp only [feval, e1 f (by omega), arith_neg]⟩
    · cases hv
    · cases hv
  | bv2int _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      split at hv
      · rw [vr_prim ra rfl] at e1
        cases hv
        exact ⟨.int _, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
          fun f hf => by simp only [feval, e1 f (by omega)]⟩
      · cases hv
    · cases hv
    · cases hv
  | @int2bv _ a _ w s _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next i hi =>
      have ha : feval noGraph O Ps fuel env a = .Ok (.IntV i) := by
        rw [feval_int] at hi
        split at hi
        · next va hva =>
          split at hi
          · cases hi; exact hva
          · cases hi
        · cases hi
        · cases hi
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
      rw [vr_prim ra rfl] at e1
      cases hv
      exact ⟨.prim (by simp [bv, IsPrim]), _, .prim (by simp [bv, IsPrim]), (max Bf Ne1),
        fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [feval, feval_int, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | @int2bvSigned _ a _ w _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next i hi =>
      have ha : feval noGraph O Ps fuel env a = .Ok (.IntV i) := by
        rw [feval_int] at hi
        split at hi
        · next va hva =>
          split at hi
          · cases hi; exact hva
          · cases hi
        · cases hi
        · cases hi
      obtain ⟨-, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ ha
      rw [vr_prim ra rfl] at e1
      cases hv
      exact ⟨.prim (by simp [bv, IsPrim]), _, .prim (by simp [bv, IsPrim]), (max Bf Ne1),
        fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [feval, feval_int, e1 f (by omega), bv]⟩
    · cases hv
    · cases hv
  | uminus _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
      rw [vr_prim ra (neg_args hv)] at e1
      exact ⟨.prim (neg_prim hv), v, .prim (neg_prim hv),
        (max Bf Ne1), fun hu => by have := Ue1 hu; omega,
        fun f hf => by simp only [feval, e1 f (by omega)]; exact hv⟩
    · cases hv
    · cases hv
  | timesOne _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_times] at hv; cases hv
        refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega), arith_times, Int.mul_one]
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | divInt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_div] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), arith_div]
          simp_all
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | modInt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_mod] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), arith_mod]
          simp_all
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | remInt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka; cases hkb
        rw [vr_prim ra rfl] at e1; rw [vr_prim rb rfl] at e2
        simp only [arith_rem] at hv
        split at hv
        · cases hv
        · cases hv
          refine ⟨.int _, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), arith_rem]
          simp_all
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | div _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := div_args hv
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (div_prim hv), v, .prim (div_prim hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | rem _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := rem_args hv
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (rem_prim hv), v, .prim (rem_prim hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mod _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨pa, pb⟩ := mod_args hv
        rw [vr_prim ra pa] at e1; rw [vr_prim rb pb] at e2
        refine ⟨.prim (mod_prim hv), v, .prim (mod_prim hv), (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega)]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | lt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          open Classical in
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            first
              | exact lt_args hr
              | exact (lt_args hr).symm
              | exact le_args hr
              | exact (le_args hr).symm
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | gt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            first
              | exact lt_args hr
              | exact (lt_args hr).symm
              | exact le_args hr
              | exact (le_args hr).symm
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | le _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            first
              | exact lt_args hr
              | exact (lt_args hr).symm
              | exact le_args hr
              | exact (le_args hr).symm
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | ge _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          have hp : IsPrim va = true ∧ IsPrim vb = true := by
            first
              | exact lt_args hr
              | exact (lt_args hr).symm
              | exact le_args hr
              | exact (le_args hr).symm
          rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr]
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | eq _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        split at hv
        · next r hr =>
          cases hv
          rw [vr_has ra hka (by simp)] at e1; rw [vr_has rb hkb (by simp)] at e2
          have hr' : O.value_eq P va vb = .Ok r := by
            rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
            cases hka with
            | prim hp => clear hMerge; cases va <;> simp_all [IsPrim]
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr']
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @setAdd _ t t' a a' e hok _ _ iht iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
          simp only [feval_set] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨hsw, w', rs, Ne2, Ue2, e2⟩ := iht Bf env env' hΓ hTy fuel hfn _ hw
              cases w' <;> simp only [VK] at rs
              next A' xs' =>
              simp only [set_elems] at hys
              obtain ⟨ys', hys', hy⟩ :=
                set_insert_pw (Ps := Ps) (P := P) hO (hQ hok) (lk_vh hka ra) (set_vh hsw rs) hys
              simp only [set_with]
              refine ⟨.set (vh_has hy), .SetV A' ys', by simp only [VK]; exact vh_ves hy,
                (max Bf (max Ne1 Ne2)),
                fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hys',
                set_with]
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setUnion _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_set] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_insert_all_pw (Ps := Ps) (P := P) hO (hQ hok) (set_vh hsb' rb)
                      (set_vh hsa' ra) hzs
                  simp only [set_with]
                  refine ⟨.set (vh_has hz), .SetV A' zs', by simp only [VK]; exact vh_ves hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setInter _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_set] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pw (Ps := Ps) (P := P) hO (hQ hok) (set_vh hsa' ra)
                      (set_vh hsb' rb) hzs
                  simp only [set_with]
                  refine ⟨.set (vh_has hz), .SetV A' zs', by simp only [VK]; exact vh_ves hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setDiff _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_set] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pw (Ps := Ps) (P := P) hO (hQ hok) (set_vh hsa' ra)
                      (set_vh hsb' rb) hzs
                  simp only [set_with]
                  refine ⟨.set (vh_has hz), .SetV A' zs', by simp only [VK]; exact vh_ves hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @finiteSet _ es es' T T' e hok _ ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      split at hv
      · next xs hxs =>
        cases hv
        obtain ⟨hks, t', rt, Ne1, Ue1, e1⟩ :=
          ih Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
        obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
        obtain ⟨xs', hxs', hx⟩ := set_insert_all_pw (Ps := Ps) (P := P) (xs := []) (xs' := [])
          hO (hQ hok) (ves_of_vks hks hvks) trivial hxs
        refine ⟨.set (vh_has hx), .SetV (O.resolve (env_types env') T') xs',
          by simp only [VK]; exact vh_ves hx, Ne1, Ue1,
          fun f hf => ?_⟩
        simp only [feval, eval_tuple_inv (e1 f hf), hxs']
      all_goals cases hv
    all_goals cases hv
  | @member _ a a' t t' e hok _ _ iha iht =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next sv hsv =>
        split at hv
        · next r hr =>
          cases hv
          obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
          simp only [feval_set] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨hsw, w', rs, Ne2, Ue2, e2⟩ := iht Bf env env' hΓ hTy fuel hfn _ hw
              cases w' <;> simp only [VK] at rs
              next A' xs' =>
              have hc := set_contains_pw (Ps := Ps) hO (hQ hok) (lk_vh hka ra) (set_vh hsw rs)
              simp only [set_elems] at hr
              refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
                  fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, ← hc, hr]
            · cases hsv
          · cases hsv
          · cases hsv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @memberM _ a a' t t' e hok _ _ iha iht =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next sv hsv =>
        split at hv
        · next r hr =>
          cases hv
          obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
          simp only [feval_set] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨hsw, w', rs, Ne2, Ue2, e2⟩ := iht Bf env env' hΓ hTy fuel hfn _ hw
              cases w' <;> simp only [VK] at rs
              next A' xs' =>
              cases hsw with
              | mset hxs =>
              have hc := set_contains_pm (Ps := Ps) hO (hQ hok) (lk_vh hka ra) (pm_vh hxs rs)
              simp only [set_elems] at hr
              refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
                  fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, ← hc, hr]
            · cases hsv
          · cases hsv
          · cases hsv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @subsetM _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next r hr =>
          cases hv
          simp only [feval_set] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  cases hsa' with
                  | mset hxa =>
                  cases hsb' with
                  | mset hxb =>
                  simp only [set_elems] at hr
                  rw [subset_pm hO (hQ hok) (pm_vh hxa ra) (pm_vh hxb rb)] at hr
                  refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hr]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @eqSetM _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        cases hka with
        | mset hxa =>
        cases hkb with
        | mset hxb =>
        cases va' <;> simp only [VK] at ra
        next A' xs' =>
        cases vb' <;> simp only [VK] at rb
        next B' ys' =>
        rw [seteq_pm hO (hQ hok) (A' := A') (B' := B') (pm_vh hxa ra) (pm_vh hxb rb)] at hv
        split at hv
        · next r hr =>
          cases hv
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr]
        all_goals cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @foldSet _ t t' es es1' es' e hok hf _ hf' h1 h2 ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨vs, A, xs, hl, rfl, hxs⟩ := flat_eval hO t hf hv
    obtain ⟨hks, tv', rt, Ne1, Ue1, e1⟩ :=
      ih Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hl])
    obtain ⟨vs1', rfl, hvks⟩ := vk_tuple_inv rt
    have pv := ves_of_vks hks hvks
    have hvs := vh_has pv
    have hpm := pw_pm pv
    have h0 := eval_tuple_inv (e1 (max fuel Ne1) (Int.le_refl _))
    obtain ⟨ws, hw1, hw2, hw3⟩ := list_sub h0 es' h1
    have hpw : Pm (VH S.kinds Cd S.ctors C e) vs ws := by
      refine ⟨fun x hx => ?_, fun w hw => hpm.2 w (hw1 w hw)⟩
      obtain ⟨w', hw', r⟩ := hpm.1 x hx
      obtain ⟨y, hy, hye⟩ := list_unpick h0 w' hw'
      obtain ⟨w, hw, hwe⟩ := hw3 y (h2 y hy)
      rw [hye] at hwe
      cases hwe
      exact ⟨w', hw, r⟩
    obtain ⟨A', zs, hzs, hev⟩ := flat_low hO (G := G) (env := env') t' hf'
      (eq_of_pm (hQ hok) hpw.2)
    have hr := pm_setOf (hQ hok) (fun hx he hy => vh_close hO hC.eqKinds hC.eqSrc hok hx he hy)
      hvs hpw hxs hzs
    refine ⟨.mset (fun x hx => hvs x (hxs.1 x hx)), .SetV A' zs, ?_, Ne1, Ue1,
      fun f hf => hev f (hw2 f (eval_tuple_inv (e1 f hf)))⟩
    simp only [VK, MS]
    exact pm_mono (fun _ _ h => h.2) hr
  | @setAddM _ t t' a a' e hok _ _ iht iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
          simp only [feval_set] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨hsw, w', rs, Ne2, Ue2, e2⟩ := iht Bf env env' hΓ hTy fuel hfn _ hw
              cases w' <;> simp only [VK] at rs
              next A' xs' =>
              cases hsw with
              | mset hxs =>
              simp only [set_elems] at hys
              obtain ⟨ys', hys', hy⟩ :=
                set_insert_pm (Ps := Ps) (P := P) hO (hQ hok) (lk_vh hka ra) (pm_vh hxs rs) hys
              simp only [set_with]
              refine ⟨.mset (pm_has hy), .SetV A' ys', by
                  simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hy,
                (max Bf (max Ne1 Ne2)),
                fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
              simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hys',
                set_with]
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setUnionM _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hcl := fun {x y y' : Value} (hx : Has S.kinds Cd e.lk x) he
      (hy : VH S.kinds Cd S.ctors C e y y') => vh_close hO hC.eqKinds hC.eqSrc hok hx he hy
    simp only [feval] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_set] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  cases hsa' with
                  | mset hxa =>
                  cases hsb' with
                  | mset hxb =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_insert_all_pm (Ps := Ps) (P := P) hO (hQ hok) hcl
                      (fun x hx => (List.mem_append.mp hx).elim (hxa x) (hxb x)) (pm_vh hxa ra)
                      (pm_vh hxb rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz), .SetV A' zs', by
                      simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setInterM _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hcl := fun {x y y' : Value} (hx : Has S.kinds Cd e.lk x) he
      (hy : VH S.kinds Cd S.ctors C e y y') => vh_close hO hC.eqKinds hC.eqSrc hok hx he hy
    simp only [feval] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_set] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  cases hsa' with
                  | mset hxa =>
                  cases hsb' with
                  | mset hxb =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pm (Ps := Ps) (P := P) hO (hQ hok) (pm_vh hxa ra) (pm_vh hxb rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz), .SetV A' zs', by
                      simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @setDiffM _ a a' b b' e hok _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hcl := fun {x y y' : Value} (hx : Has S.kinds Cd e.lk x) he
      (hy : VH S.kinds Cd S.ctors C e y y') => vh_close hO hC.eqKinds hC.eqSrc hok hx he hy
    simp only [feval] at hv
    split at hv
    · next sa hsa =>
      split at hv
      · next sb hsb =>
        split at hv
        · next zs hzs =>
          cases hv
          simp only [feval_set] at hsa hsb
          split at hsa
          · next wa hwa =>
            split at hsa
            · next A xs =>
              cases hsa
              split at hsb
              · next wb hwb =>
                split at hsb
                · next B ys =>
                  cases hsb
                  obtain ⟨hsa', wa', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ hwa
                  obtain ⟨hsb', wb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hwb
                  cases wa' <;> simp only [VK] at ra
                  next A' xs' =>
                  cases wb' <;> simp only [VK] at rb
                  next B' ys' =>
                  cases hsa' with
                  | mset hxa =>
                  cases hsb' with
                  | mset hxb =>
                  simp only [set_elems] at hzs
                  obtain ⟨zs', hzs', hz⟩ :=
                    set_filter_pm (Ps := Ps) (P := P) hO (hQ hok) (pm_vh hxa ra) (pm_vh hxb rb) hzs
                  simp only [set_with]
                  refine ⟨.mset (pm_has hz), .SetV A' zs', by
                      simp only [VK, MS]; exact pm_mono (fun _ _ h => h.2) hz,
                    (max Bf (max Ne1 Ne2)),
                    fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
                  simp only [feval, feval_set, e1 f (by omega), e2 f (by omega), set_elems, hzs',
                    set_with]
                · cases hsb
              all_goals cases hsb
            · cases hsa
          all_goals cases hsa
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @addEmpty _ a a' T T' e hok _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
          simp only [feval_set, feval, feval_list, set_insert_all] at hsv
          cases hsv
          simp only [set_elems] at hys
          obtain ⟨ys', hys', hy⟩ :=
            set_insert_pw (Ps := Ps) (P := P) (xs := []) (xs' := []) hO (hQ hok) (lk_vh hka ra)
              trivial hys
          simp only [set_with]
          refine ⟨.set (vh_has hy), .SetV (O.resolve (env_types env') T') ys',
            by simp only [VK]; exact vh_ves hy, Ne1, Ue1, fun f hf => ?_⟩
          simp only [feval, feval_list, e1 f hf, set_insert_all, hys']
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @mapApply _ m m' x x' kk w hok _ _ ihm ihx =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next xv hx =>
        split at hv
        · next A B xs d =>
          obtain ⟨hkm, mv', rm, Ne1, Ue1, e1⟩ := ihm Bf env env' hΓ hTy fuel hfn _ hm
          obtain ⟨hkx, xv', rx, Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn xv hx
          cases mv' <;> simp only [VK] at rm
          next A' B' xs' d' =>
          cases hkm with
          | map hmk hmw hmd =>
          obtain ⟨r', hg, hr⟩ := map_get_pw hO (hQ hok) (lk_vh hkx rx)
            (Rw := VH S.kinds Cd S.ctors C w) ⟨hmd, rm.2⟩
            (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1) hv
          refine ⟨hr.1, r', ve_vk hr.2, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hg]
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @mapUpdated _ m m' x x' y y' kk w hok _ _ _ ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next xv hx =>
        split at hv
        · next yv hy =>
          split at hv
          · next A B xs d =>
            split at hv
            · next ys hys =>
              cases hv
              obtain ⟨hkm, mv', rm, Ne1, Ue1, e1⟩ := ihm Bf env env' hΓ hTy fuel hfn _ hm
              obtain ⟨hkx, xv', rx, Ne2, Ue2, e2⟩ := ihx Bf env env' hΓ hTy fuel hfn xv hx
              obtain ⟨hky, yv', ry, Ne3, Ue3, e3⟩ := ihy Bf env env' hΓ hTy fuel hfn yv hy
              cases mv' <;> simp only [VK] at rm
              next A' B' xs' d' =>
              cases hkm with
              | map hmk hmw hmd =>
              obtain ⟨ys', hys', hr⟩ := map_put_pw hO (hQ hok) (lk_vh hkx rx) (lk_vh hky ry)
                (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1) hys
              have hh := vh_hasE hr
              refine ⟨.map (fun a b h => (hh a b h).1) (fun a b h => (hh a b h).2) hmd,
                .MapV A' B' ys' d', ⟨vh_ventries hr, rm.2⟩, (max Bf (max Ne1 (max Ne2 Ne3))),
                fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                fun f hf => ?_⟩
              simp only [feval, e1 f (by omega), e2 f (by omega), e3 f (by omega), hys']
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv
  | @mapMerge _ t t' a a' b b' kk w g tps hg hkk hwk _ _ _ iht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next ks hks =>
      split at hv
      · next m1 hm1 =>
        split at hv
        · next m2 hm2 =>
          split at hv
          · next A1 B1 xs d1 =>
            split at hv
            · next kt vt ys d2 =>
              split at hv
              · next rest hrest =>
                split at hv
                · next zs hzs =>
                  cases hv
                  simp only [feval_set] at hks
                  split at hks
                  · next u hu =>
                    split at hks
                    · next A xs0 =>
                      cases hks
                      obtain ⟨hu0, u', ru, Ne1, Ue1, e1⟩ := iht Bf env env' hΓ hTy fuel hfn _ hu
                      obtain ⟨h10, m1', r1, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn _ hm1
                      obtain ⟨h20, m2', r2, Ne3, Ue3, e3⟩ := ihb Bf env env' hΓ hTy fuel hfn _ hm2
                      cases u' <;> simp only [VK] at ru
                      next A' xs0' =>
                      cases m1' <;> simp only [VK] at r1
                      next A1' B1' xs' d1' =>
                      cases m2' <;> simp only [VK] at r2
                      next kt' vt' ys' d2' =>
                      simp only [set_elems] at hrest hzs
                      cases h10 with
                      | map h1k h1w h1d =>
                      cases h20 with
                      | map h2k h2w h2d =>
                      have h1e := fun a b hm => And.intro (h1k a b hm) (h1w a b hm)
                      have h2e := fun a b hm => And.intro (h2k a b hm) (h2w a b hm)
                      have hqk : EqOn O Ps P (VH S.kinds Cd S.ctors C kk) :=
                        hQ (EK.ok_of_key (E := S.eqSorts) hkk)
                      have ru' := set_vh hu0 ru
                      obtain ⟨rest', hrest', rr⟩ := map_without_pw hO hqk ru' (pwe_vh h2e r2.1) hrest
                      obtain ⟨zs', hzs', rz⟩ := map_take_pw hO hqk (pwe_vh h1e r1.1)
                        (Rw := VH S.kinds Cd S.ctors C w) ⟨h1d, r1.2⟩ ru' rr hzs
                      have hm : mergeRes O P (.SetV A' xs0') (.MapV A1' B1' xs' d1')
                          (.MapV kt' vt' ys' d2') = .Ok (.MapV kt' vt' zs' d2') := by
                        simp only [mergeRes, set_elems, hrest', hzs']
                      refine ⟨.map (fun a b hm => (vh_hasE rz a b hm).1)
                          (fun a b hm => (vh_hasE rz a b hm).2) h2d, .MapV kt' vt' zs' d2',
                        (by simp only [VK]; exact ⟨vh_ventries rz, r2.2⟩),
                        max (max Bf (max Ne1 (max Ne2 Ne3))) 2,
                        fun hu => by have := Ue1 hu; have := Ue2 hu; have := Ue3 hu; omega,
                        fun f hf => ?_⟩
                      simp only [feval, feval_list, e1 f (by omega), e2 f (by omega),
                        e3 f (by omega)]
                      exact hMerge.1 g hg kk w _ _ _ _ hkk hwk ⟨_, _, A', xs0, xs0', rfl, ru⟩
                        ⟨_, _, A1', B1', xs, xs', d1, d1', rfl, r1.1, r1.2⟩
                        ⟨_, _, kt', vt', ys, ys', d2, d2', rfl, r2.1, r2.2⟩ hm f (by omega) _ _
                    · cases hks
                  · cases hks
                  · cases hks
                · cases hv
                · cases hv
              · cases hv
              · cases hv
            · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @constMap _ d d' K V kk w g tps hg _ ihd =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval, feval_map_entries] at hv
    split at hv
    · next dv hd =>
      cases hv
      obtain ⟨hkd, dv', rd, Ne1, Ue1, e1⟩ := ihd Bf env env' hΓ hTy fuel hfn dv hd
      obtain ⟨A', B', hc⟩ := hMerge.2 g hg dv' tps (env_types env')
      refine ⟨.map (fun a b h => by simp at h) (fun a b h => by simp at h) hkd, .MapV A' B' [] dv',
        ⟨trivial, lk_ve hkd rd⟩, max (max Bf Ne1) 2,
        fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [feval, feval_list, e1 f (by omega)]
      exact hc f (by omega)
    · cases hv
    · cases hv
  | not _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vr_bool r1] at e1
      cases hv
      exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf
          => by simp [feval, feval_bool, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | notGt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .GreaterThan) (op := fun va vb => arith_lt vb va)
        (fun _ _ => by simp only [feval]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := (fun h => (lt_args h).symm) hr
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [feval, e1 f (by omega), e2 f (by omega), arith_le, hr]
  | notGe _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .GreaterEquals) (op := fun va vb => arith_le vb va)
        (fun _ _ => by simp only [feval]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := (fun h => (le_args h).symm) hr
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [feval, e1 f (by omega), e2 f (by omega), le_lt hr, Bool.not_not]
  | notLt _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .LessThan) (op := arith_lt)
        (fun _ _ => by simp only [feval]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := lt_args hr
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [feval, e1 f (by omega), e2 f (by omega), arith_le, hr, Bool.not_not]
  | notLe _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨va, vb, r, ha, hb, hr, hrv⟩ :=
      cmp_ok (c := .LessEquals) (op := arith_le)
        (fun _ _ => by simp only [feval]; rfl) hc
    cases hrv
    obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
    obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
    have hp := le_args hr
    rw [vr_prim ra hp.1] at e1; rw [vr_prim rb hp.2] at e2
    refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
    simp only [feval, e1 f (by omega), e2 f (by omega), le_lt hr, Bool.not_not]
  | notTrue _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (not_of hc)
    rw [vr_bool r1] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp [feval, feval_bool, e1 f (by omega)]⟩
  | implOr _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (not_of (eval_bool_ok
          hc))
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next d hd =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hd)
          rw [vr_bool r2] at e2
          cases hv
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval]
          rw [feval_or, feval_or, feval_or]
          cases d <;> simp [feval_bool, e1 f (by omega), e2 f (by omega)]
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [feval]
        rw [feval_or]
        simp [feval_bool, e1 f (by omega)]
    · cases hv
    · cases hv
  | iteOr hh _ _ ihc iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (not_of (eval_bool_ok
          hc))
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨d, rfl⟩ := boolHead_bool hh hv
        obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn _ hv
        rw [vr_bool r2] at e2
        refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval]
        rw [feval_or, feval_or, feval_or]
        cases d <;> simp [feval_bool, e1 f (by omega), e2 f (by omega)]
      | false =>
        simp [feval] at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [feval]
        rw [feval_or]
        simp [feval_bool, e1 f (by omega)]
    · cases hv
    · cases hv
  | notImpl _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    simp only [feval] at hc
    split at hc
    · next x hx =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hx)
      rw [vr_bool r1] at e1
      cases x with
      | true =>
        simp only [dite_true] at hc
        split at hc
        · next d hd =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _
            (not_of (eval_bool_ok hd))
          rw [vr_bool r2] at e2
          have hcd : d = c := by cases hc; rfl
          subst hcd
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval]
          rw [feval_and, feval_and, feval_and]
          cases d <;> simp [feval_bool, e1 f (by omega), e2 f (by omega)]
        · cases hc
        · cases hc
      | false =>
        simp at hc
        cases hc
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [feval]
        rw [feval_and]
        simp [feval_bool, e1 f (by omega)]
    · cases hc
    · cases hc
  | implTrue _ ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    have hb : ∃ c, v = .BoolV c := by
      simp only [feval] at hv
      split at hv
      · split at hv
        · split at hv
          · cases hv; exact ⟨_, rfl⟩
          · cases hv
          · cases hv
        · cases hv; exact ⟨_, rfl⟩
      · cases hv
      · cases hv
    obtain ⟨c, rfl⟩ := hb
    obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ih Bf env env' hΓ hTy fuel hfn _ hv
    rw [vr_bool r1] at e1
    exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf =>
        by simp [feval, feval_bool, e1 f (by omega)]⟩
  | notAndNil =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    simp only [feval] at hc
    rw [feval_and] at hc
    cases hc
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega,
        fun _ _ => by simp only [feval]; rw [feval_or]; rfl⟩
  | notAndCons _ _ iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨c, hc, rfl⟩ := not_ok hv
    simp only [feval] at hc
    rw [feval_and] at hc
    split at hc
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (not_of (eval_bool_ok
          hb))
      rw [vr_bool r1] at e1
      cases b with
      | true =>
        simp only [dite_true] at hc
        obtain ⟨_, v', r2, Ne2, Ue2, e2⟩ := ihr Bf env env' hΓ hTy fuel hfn _
          (not_of (by simp only [feval]; exact hc))
        rw [vr_bool r2] at e2
        refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [feval] at h2 ⊢
        rw [feval_or]
        simp [feval_bool, e1 f (by omega), h2]
      | false =>
        simp at hc
        cases hc
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [feval]
        rw [feval_or]
        simp [feval_bool, e1 f (by omega)]
    · cases hc
    · cases hc
  | implies _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next a ha =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok ha)
      rw [vr_bool r1] at e1
      cases a with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next b hb =>
          obtain ⟨_, _, r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
          rw [vr_bool r2] at e2
          cases hv
          exact ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
            simp [feval, feval_bool, e1 f (by omega), e2 f (by omega)]⟩
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        exact ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf
            => by simp [feval, feval_bool, e1 f (by omega)]⟩
    · cases hv
    · cases hv
  | andNil =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    rw [feval_and] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega,
        fun _ _ => by simp only [feval]; rw [feval_and]⟩
  | andCons _ _ iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    rw [feval_and] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vr_bool r1] at e1
      cases b with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihr Bf env env' hΓ hTy fuel hfn v
            (by simp only [feval]; exact hv)
        refine ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [feval] at h2 ⊢
        rw [feval_and]
        simp only [feval_bool, e1 f (by omega), dite_true, h2]
      | false =>
        simp at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [feval]
        rw [feval_and]
        simp [feval_bool, e1 f (by omega)]
    · cases hv
    · cases hv
  | orNil =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    rw [feval_or] at hv
    cases hv
    exact ⟨.prim rfl, _, .prim rfl, Bf, fun hu => by omega,
        fun _ _ => by simp only [feval]; rw [feval_or]⟩
  | orCons _ _ iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    rw [feval_or] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hb)
      rw [vr_bool r1] at e1
      cases b with
      | false =>
        simp at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihr Bf env env' hΓ hTy fuel hfn v
            (by simp only [feval]; exact hv)
        refine ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [feval] at h2 ⊢
        rw [feval_or]
        simp [feval_bool, e1 f (by omega), h2]
      | true =>
        simp only [dite_true] at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [feval]
        rw [feval_or]
        simp [feval_bool, e1 f (by omega)]
    · cases hv
    · cases hv
  | ite _ _ _ ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [feval, feval_bool, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [feval, feval_bool, e1 f (by omega), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | @iteVar Γ x _ _ _ _ _ _ _ _ _ ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihc Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        have hx := eval_bool_ok hc
        simp only [feval] at hx
        have hΓ' : EnvOk G O P S.ctors C S.kinds Cd Bf (trueCtx Γ x) env env' := by
          intro z y k' hz
          unfold trueCtx at hz
          split at hz
          · next hzx =>
            subst hzx
            simp only [Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, rfl⟩ := hz
            exact ⟨_, hx, .bool true, _, .prim rfl, fun f _ => by simp [feval]⟩
          · exact hΓ z y k' hz
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := iha Bf env env' hΓ' hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [feval, feval_bool, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [feval, feval_bool, e1 f (by omega), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | assume _ _ ihp ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, _, r1, Ne1, Ue1, e1⟩ := ihp Bf env env' hΓ hTy fuel hfn _ (eval_bool_ok hc)
      rw [vr_bool r1] at e1
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨hk, v', r2, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn v hv
        exact ⟨hk, v', r2, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => by
          simp [feval, feval_bool, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
    · cases hv
    · cases hv
  | @forallQ Γ x x' T k b b' hT hnr _ ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    -- each instance of the lowered body has the value of that of the body
    have hinst : ∀ w, primOf T w = true → ∀ r : Bool,
        feval noGraph O Ps fuel (.Env tys (.Binding x w :: vars)) b = .Ok (.BoolV r) →
        ∀ f, max (max fuel 0 + 2) Bf ≤ f →
          feval G O P f (.Env tys' (.Binding x' w :: vars')) b' = .Ok (.BoolV r) := by
      intro w hw r hr f hf
      obtain ⟨hk, hp⟩ := has_primOf (K := S.kinds) hT hw
      obtain ⟨_, v', rv, Ne, Ue, e⟩ := ihb Bf _ _
        (envOk_forall hΓ hk hp (by rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)) hTy fuel hfn _ hr
      rw [vr_prim rv rfl] at e
      have := Ue hnr
      exact e f (by omega)
    simp only [feval] at hv
    split at hv
    · next h1 =>
      cases hv
      simp only [decide_eq_true_eq] at h1
      obtain ⟨vs, hvs⟩ := h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
      obtain ⟨w, rfl, hw⟩ := (pht_one hO hT vs).mp hvs.1
      rw [instance_one] at hvs
      refine ⟨.prim rfl, _, .prim rfl, max (max fuel 0 + 2) Bf, fun _ => by omega,
        fun f hf => ?_⟩
      simp only [feval]
      rw [dite_eq_left_of_eq_true (eq_true ?_)]
      simp only [decide_eq_true_eq]
      refine ⟨[w], ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(pht_one hO hT _).mpr ⟨w, rfl, hw⟩,
        by rw [instance_one]; exact hinst w hw _ hvs.2 f (by omega)⟩
    · split at hv
      · cases hv
      · split at hv
        · next h1 h2 h3 =>
          cases hv
          have hall : ∀ w, primOf T w = true → ∀ f, max (max fuel 0 + 2) Bf ≤ f →
              feval G O P f (.Env tys' (.Binding x' w :: vars')) b' = .Ok (.BoolV true) := by
            intro w hw f hf
            simp only [decide_eq_true_eq] at h3
            have h := h3 [w]
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
            rcases h with h | h
            · rw [(pht_one hO hT _).mpr ⟨w, rfl, hw⟩] at h; cases h
            · rw [instance_one] at h
              exact hinst w hw _ h f hf
          refine ⟨.prim rfl, _, .prim rfl, max (max fuel 0 + 2) Bf, fun _ => by omega,
        fun f hf => ?_⟩
          simp only [feval]
          have hq : ∀ vs, O.params_have_types P (.Env tys' vars') vs [.Param x' T] = true →
              finstance G O P f (.Env tys' vars') [.Param x' T] vs b' = .Ok (.BoolV true) := by
            intro vs hvs
            obtain ⟨w, rfl, hw⟩ := (pht_one hO hT vs).mp hvs
            rw [instance_one]
            exact hall w hw f (by omega)
          open Classical in
          have hn1 : ¬ ∃ vs, (O.params_have_types P (.Env tys' vars') vs [.Param x' T] &&
              decide (finstance G O P f (.Env tys' vars') [.Param x' T] vs b' = .Ok (.BoolV false)))
                = true := by
            intro ⟨vs, hvs⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
            rw [hq vs hvs.1] at hvs
            cases hvs.2
          open Classical in
          have hn2 : ¬ ∃ vs, (O.params_have_types P (.Env tys' vars') vs [.Param x' T] &&
              decide (finstance G O P f (.Env tys' vars') [.Param x' T] vs b' = .OutOfFuel)) =
                true := by
            intro ⟨vs, hvs⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
            rw [hq vs hvs.1] at hvs
            cases hvs.2
          have hp : ∀ vs, (!O.params_have_types P (.Env tys' vars') vs [.Param x' T] ||
              decide (finstance G O P f (.Env tys' vars') [.Param x' T] vs b' = .Ok (.BoolV true)))
                = true := by
            intro vs
            cases h : O.params_have_types P (.Env tys' vars') vs [.Param x' T]
            · rfl
            · simp only [hq vs h, Bool.not_true, Bool.false_or, decide_true]
          simp only [hn1, hn2, hp, decide_false, decide_true, dite_false, dite_true,
            Bool.false_eq_true, implies_true]
        · cases hv
  | tupleNil =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval, feval_list] at hv
    cases hv
    exact ⟨.tupleNil, .TupleV [], trivial, Bf, fun hu => by omega,
        fun _ _ => by simp only [feval, feval_list]⟩
  | tupleCons _ _ ihe ihr =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    rw [feval_list] at hv
    split at hv
    · next vs hvs =>
      cases hv
      split at hvs
      · next w hw =>
        split at hvs
        · next ws hws =>
          cases hvs
          obtain ⟨hk1, w', r1, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn w hw
          obtain ⟨hk2, t', r2, Ne2, Ue2, e2⟩ :=
            ihr Bf env env' hΓ hTy fuel hfn (.TupleV ws) (by simp only [feval, hws])
          obtain ⟨ws', rfl, hws'⟩ := vk_tuple_inv r2
          refine ⟨.tupleCons hk1 hk2, .TupleV (w' :: ws'), ⟨r1, hws'⟩, (max Bf (max Ne1 Ne2)), fun
              hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval]
          rw [feval_list]
          simp only [e1 f (by omega), eval_tuple_inv (e2 f (by omega))]
        · cases hvs
        · cases hvs
      · cases hvs
      · cases hvs
    · cases hv
    · cases hv
  | @call _ f g ks k tps tps' es es' hf hi _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, params, params', body, body', hFS, hFP, hnd, hl1, hl2, hlow⟩ :=
      hF f g ks k hf
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hv
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
      cases n with
      | zero => omega
      | succ m =>
      have hTyf : TyOk O (match S.finst f with
          | some θ => tparams.zip θ
          | none => []) (Env.Env (bind_types tparams tps (env_types env)) bs) := by
        rcases hfi : S.finst f with _ | θ
        · exact tyOk_nil _ _
        · exact tyOk_bind hO (tysAt_resolve hO hTy (hi θ hfi))
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihn m (Nat.lt_succ_self m) hlow 0
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types [] tps' (env_types env')) bs') (envOk_params hl 0) hTyf (fuel - 1)
        (by omega) v hbody
      refine ⟨hk, v', rv, (max Bf (max Ne1 (Ne2 + 1))),
        fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f' hf' => ?_⟩
      simp only [feval, eval_tuple_inv (e1 f' (by omega))]
      rw [fcall_fun (hG f g ks k hf) hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | @app _ f f2 g ks k tps' es es' _ hg _ ihf iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next w hw =>
      obtain ⟨hk, w', hr, Nf, Uf, h2⟩ := ihf Bf env env' hΓ hTy fuel hfn w hw
      cases hk with
      | code hcd =>
      split at hv
      · next vs hvs =>
        obtain ⟨hpos, ps, b, e0, rfl⟩ := fapply_closure hv
        cases hr with
        | prim hp => simp [IsPrim] at hp
        | @code _ _ _ j _ hc hb =>
        obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
          iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
          hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hv
        refine ⟨hkr, r', rr, (max Bf (max Nf Ne1)),
          fun hu => by have := Uf hu; have := Ue1 hu; omega, fun f' hf' => ?_⟩
        have ey := h2 f' (by omega)
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [feval, feval_list, ey, es]
        rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @unint _ f c g ks k tps' tpc es es' hu hg _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      have hu' : unintEval O Ps fuel f vs = .Ok v := by
        rw [← feval_unint hO hvs]; simp only [feval, hvs]; exact hv
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEval, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv⟩ := hUn f c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hfa
      refine ⟨hkr, r', rr, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f' hf' => ?_⟩
      have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
        simp only [feval, feval_list]
        rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [feval, feval_list, ey, es]
      rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggv
    · cases hv
    · cases hv
  | @unintT _ f c g ks k tps θ tps' tpc es es' hu ht hg _ iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      have hu' : unintEvalAt O Ps fuel f θ vs = .Ok v := by
        rw [← feval_unintAt (tysAt_resolve hO hTy ht) hvs]; simp only [feval, hvs]; exact hv
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEvalAt, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv⟩ := hUnT f θ c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hfa
      refine ⟨hkr, r', rr, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f' hf' => ?_⟩
      have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
        simp only [feval, feval_list]
        rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [feval, feval_list, ey, es]
      rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggv
    · cases hv
    · cases hv
  | @unintRef _ f c g r xs ks k tps' tpc es es' pred p' m hu hg hr _ hp iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      have hu' : unintEval O Ps fuel f vs = .Ok v := by
        rw [← feval_unint hO hvs]; simp only [feval, hvs]; exact hv
      have hpos : ¬ fuel ≤ 0 := by
        intro h0; simp [unintEval, h0] at hu'
      obtain ⟨w, j, B, hcd, hc, hb, hfa, gc, hgc, hgcv⟩ := hUn f c g hu fuel vs v hu'
      obtain ⟨hHas, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ :=
        hApp g ks k hg _ hcd j _ hc hb vs vs' hHas hvrs fuel v hfa
      have ecall : ∀ f', max fuel (max Bf Ne1) ≤ f' → feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) = .Ok r' := by
        intro f' hf'
        have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok (.IntV j) := by
          simp only [feval, feval_list]
          rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgcv
        have es := eval_tuple_inv (e1 f' (by omega))
        simp only [feval, feval_list, ey, es]
        rw [fcall, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggv
      have hne : S.urefs ≠ [] := by
        intro h; simp [LSig.at, h] at hr
      obtain ⟨fuel0, bs, hbs, hpred⟩ := hRef f xs r pred hr c g ks k hu hg fuel vs v hHas hu'
      have hE := envOk_ref (B := max fuel (max Bf Ne1)) (r := r) (tys := []) hHas hvrs
        (fun f' hf' => eval_tuple_inv (e1 f' (by omega))) hbs hkr rr ecall
      obtain ⟨_, pv, rp, Bp, hp'⟩ := hBase hne m _ _ _ _ hp _ _ _ hE fuel0 _ hpred
      rw [vr_bool rp] at hp'
      refine ⟨hkr, r', rr, max (max Bf Ne1) Bp, fun hu => absurd hu hne, fun f' hf' => ?_⟩
      simp [feval, feval_bool, hp' f' (by omega), ecall f' (by omega)]
    · cases hv
    · cases hv
  | @inline Γ f tps es e' k ps body hf h0 hl _ ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, hFS⟩ := hInl f ps body hf
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hv
      have hE : EnvOk G O P S.ctors C S.kinds Cd Bf (inlineCtx Γ ps es)
          (Env.Env (bind_types tparams tps (env_types env)) bs) env' := by
        intro p y k' hp
        unfold inlineCtx at hp
        split at hp
        · next x hx =>
          obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
          obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
          simp only [feval, h1, Result.Ok.injEq] at hw2
          subst hw2
          exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
        · next i hx =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
          simp only [feval, Result.Ok.injEq] at hw2
          subst hw2
          exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
            fun _ _ => by simp only [feval]⟩
        · cases hp
      have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env)) bs) := by
        have h0' : Θ = [] := h0
        subst h0'; exact tyOk_nil _ _
      obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) v hbody
      exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega, fun f' hf' => e2 f'
          (by omega)⟩
    · cases hv
    · cases hv
  | @beta Γ ps b es e' k _ ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    cases env with
    | Env tys vars =>
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      simp only [fapply] at hv
      split at hv
      · cases hv
      · next hpos =>
        split at hv
        · next bs hbs =>
          have hE : EnvOk G O P S.ctors C S.kinds Cd Bf (betaCtx Γ (param_ids ps) es)
              (Env.Env tys (append_env bs vars)) env' := by
            intro p y k' hp
            unfold betaCtx at hp
            split at hp
            · next hmem =>
              unfold inlineCtx at hp
              split at hp
              · next x hx =>
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
                simp only [feval, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using lookup_append_of vars hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                simp only [feval, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using lookup_append_of vars hw1, .int i, _,
                  .prim rfl, fun _ _ => by simp only [feval]⟩
              · cases hp
            · next hmem =>
              obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ p y k' hp
              refine ⟨u, ?_, h2, u', h3, h4⟩
              simp only [env_vars] at h1 ⊢
              rw [lookup_append_not vars hbs hmem]
              exact h1
          obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE hTy (fuel - 1) (by omega) v hv
          exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega, fun f' hf' => e2 f'
              (by omega)⟩
        · cases hv
        · cases hv
    · cases hv
    · cases hv
  | @betaInl Γ f tps ps b es e' k hf h0 _ ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨tparams, hFS⟩ := hInl f [] (.Lambda ps b) hf
    simp only [feval] at hv
    split at hv
    · next cl hcl =>
      split at hv
      · next vs hvs =>
        split at hcl
        · next ws hws =>
          obtain ⟨_, bs0, hbs0, hbody⟩ := fcall_inv rfl hFS hcl
          simp only [bind_all] at hbs0
          cases ws with
          | cons _ _ => simp at hbs0
          | nil =>
          simp only [Result.Ok.injEq] at hbs0
          subst hbs0
          simp only [feval, Result.Ok.injEq] at hbody
          subst hbody
          simp only [fapply] at hv
          split at hv
          · cases hv
          · next hpos =>
            split at hv
            · next bs hbs =>
              have hE : EnvOk G O P S.ctors C S.kinds Cd Bf (inlineCtx Γ (param_ids ps) es)
                  (Env.Env (bind_types tparams tps (env_types env)) (append_env bs [])) env' := by
                intro p y k' hp
                unfold inlineCtx at hp
                split at hp
                · next x hx =>
                  obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                  obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
                  simp only [feval, h1, Result.Ok.injEq] at hw2
                  subst hw2
                  exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, h2, u', h3, h4⟩
                · next i hx =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hp
                  obtain ⟨rfl, rfl⟩ := hp
                  obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
                  simp only [feval, Result.Ok.injEq] at hw2
                  subst hw2
                  exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, .int i, _,
                    .prim rfl, fun _ _ => by simp only [feval]⟩
                · cases hp
              have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env))
                  (append_env bs [])) := by
                have h0' : Θ = [] := h0
                subst h0'; exact tyOk_nil _ _
              obtain ⟨hk, v', rv, Ne2, Ue2, e2⟩ := ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) v hv
              exact ⟨hk, v', rv, (max Bf Ne2), fun hu => by have := Ue2 hu; omega,
                fun f' hf' => e2 f' (by omega)⟩
            · cases hv
            · cases hv
        · cases hcl
        · cases hcl
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @tupleSel Γ es i e e' k hi _ ih =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next t ht =>
      split at hv
      · exact ih Bf env env' hΓ hTy fuel hfn v (nth_eval es
          (eval_tuple_inv (by simp only [feval]; exact ht)) hi hv)
      · cases hv
    · cases hv
    · cases hv
  | @tupSel Γ e e' i _ ihe =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next t ht =>
      split at hv
      · obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn _ ht
        obtain ⟨vs', rfl, hvrs⟩ := vr_tuple_inv rt
        obtain ⟨v', hv', rv⟩ := nth_vrs hvrs hv
        refine ⟨.any _, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [feval, e1 f (by omega), hv']
      · cases hv
    · cases hv
    · cases hv
  | @tupSelK Γ e e' i ks k _ hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next t ht =>
      split at hv
      · next vs =>
        obtain ⟨hh, t', rt, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn _ ht
        obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
        obtain ⟨hkv, v', hv', rv⟩ := nth_vks hh hvks hk hv
        refine ⟨hkv, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [feval, e1 f (by omega), hv']
      · cases hv
    · cases hv
    · cases hv
  | @tupAny Γ ks es es' _ hp iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      cases hv
      obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      exact ⟨.any _, .TupleV vs', .tuple (vks_vrs hp hvks), Ne1, Ue1, e1⟩
    all_goals cases hv
  | @adt _ c c' ks tps tps' es es' hc _ hp iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨fs, fs', hS, hP, _⟩ := hC.ctor c c' hc
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      cases fconstruct_ok hv
      obtain ⟨_, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hvrs := vks_vrs hp hvks
      refine ⟨.any _, .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs', .adt hc hvrs,
        (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [feval, eval_tuple_inv (e1 f (by omega))]
      rw [construct_of hP]
    · cases hv
    · cases hv
  | @adtInv _ c c' p fields B I J n0 ks k0 tps tps' es es' hc hv0 hI _ _ hk0 hp ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨fs, fs', _, hP, _⟩ := hC.ctor c c' hc
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      have hw := hv
      cases fconstruct_ok hw
      subst hPs
      rw [fconstruct] at hv
      simp only [hcs, hss] at hv
      split at hv
      · next holds hcall =>
        split at hv
        · obtain ⟨_, bs, hbs, hB⟩ := fcall_inv rfl hfun hcall
          simp only [bind_all, Result.Ok.injEq] at hbs
          subst hbs
          have hI' :
              feval noGraph O (.Program fns cs ss is eqm ft) fuel env I = .Ok (.BoolV true) := by
            rw [← instInv_eval (f1 := fuel - 1) (tps := erase_all (O.resolve_all (env_types env)
                tps))
              (env1 := Env.Env (bind_types tparams tps (env_types env))
                [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
              (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs n0 B I hI]
            exact hB
          obtain ⟨_, w', r1, Ne1, Ue1, e1⟩ := ihi Bf env env' hΓ hTy fuel hfn _ hI'
          rw [vr_bool r1] at e1
          obtain ⟨hks, t', rt, Ne2, Ue2, e2⟩ :=
            iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
          obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
          have hvrs := vks_vrs hp hvks
          have hk : Has S.kinds Cd k0 (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
              := by
            rcases hk0 with rfl | ⟨s1, tps0, rfl, hs1, hcl, rfl⟩
            · exact .any _
            · rw [resolve_all_closed hO _ hcl]; exact .data hs1 hks
          refine ⟨hk, .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs',
            vk_of_vr (by rcases hk0 with rfl | ⟨s1, tps0, rfl, -⟩ <;> rfl) (.adt hc hvrs), (max Bf
                (max Ne1 Ne2)), fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, feval_bool, e1 f (by omega), dite_true,
            eval_tuple_inv (e2 f (by omega))]
          rw [construct_of hP]
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @isCtor _ e e' c c' hc _ ihe =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases ra with
      | prim hp => cases va <;> simp [IsPrim] at hp <;> simp at hv
      | tuple _ => simp at hv
      | code _ _ => simp at hv
      | @adt d d' tps tps' ws ws' hd _ =>
        simp only at hv
        cases hv
        have hiff : (c = d) ↔ (c' = d') := by
          constructor
          · intro h; subst h; rw [show S.ctors _ = _ from hc] at hd; cases hd; rfl
          · intro h; subst h; exact hC.ctorInj _ _ _ hc hd
        refine ⟨.prim rfl, _, .prim rfl, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f
            hf => ?_⟩
        simp only [feval, e1 f (by omega)]
        simp [hiff]
    · cases hv
    · cases hv
  | @sel _ e e' f0 f0' hf _ ihe =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases ra with
      | prim hp => cases va <;> simp [IsPrim] at hp <;> simp at hv
      | tuple _ => simp at hv
      | code _ _ => simp at hv
      | @adt c c' tps tps' ws ws' hc hws =>
        obtain ⟨fs, fs', hS, hP, hfs⟩ := hC.ctor c c' hc
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [hcs] at hv
        obtain ⟨v', hv', rv⟩ := select_lowered hC.fieldInj hfs hws hf hv
        refine ⟨.any _, v', rv, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [feval, e1 f (by omega), hcs', hv']
    · cases hv
    · cases hv
  | @adtData _ c c' s ks tps tps' es es' tps0 hc hk htp _ hp iha =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨fs, fs', hS, hP, _⟩ := hC.ctor c c' hc
    simp only [feval] at hv
    split at hv
    · next vs hvs =>
      cases fconstruct_ok hv
      obtain ⟨hks, t', rt, Ne1, Ue1, e1⟩ :=
        iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [feval, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hvrs := vks_vrs hp hvks
      obtain ⟨hcl, rfl⟩ := htp
      refine ⟨by rw [resolve_all_closed hO _ hcl]; exact .data hk hks,
        .ADTV c' (erase_all (O.resolve_all (env_types env') tps')) vs',
        .adt hc hvrs, (max Bf Ne1), fun hu => by have := Ue1 hu; omega, fun f hf => ?_⟩
      simp only [feval, eval_tuple_inv (e1 f (by omega))]
      rw [construct_of hP]
    · cases hv
    · cases hv
  | @selData _ e e' f0 f0' s0 k0 hf hk hpk _ ihe =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := ihe Bf env env' hΓ hTy fuel hfn va ha
      cases ra with
      | prim hp => cases va <;> simp [IsPrim] at hp <;> simp at hv
      | tuple _ => simp at hv
      | code _ _ => simp at hv
      | @adt c c' tps tps' ws ws' hc hws =>
        cases hka with
        | @data _ _ _ ks _ hck hks =>
        obtain ⟨fs, fs', hS, hP, hfs⟩ := hC.ctor c c' hc
        obtain ⟨fs0, hS0, hfk⟩ := hC.kinds c s0 _ ks hck
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s1, hcs0⟩ := hS0
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        rw [hcs] at hcs0
        cases hcs0
        simp only [hcs] at hv
        obtain ⟨v', hv', rv⟩ := select_lowered hC.fieldInj hfs hws hf hv
        refine ⟨select_has hfk hks hk hv, v', vk_of_vr hpk rv, (max Bf Ne1),
            fun hu => by have := Ue1 hu; omega, fun f hf' => ?_⟩
        simp only [feval, e1 f (by omega), hcs', hv']
    · cases hv
    · cases hv
  | @eqWrap _ a a' b b' c _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨_, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨i, tpa, rfl, rfl⟩ := ra
        obtain ⟨j, tpb, rfl, rfl⟩ := rb
        split at hv
        · next r hr =>
          cases hv
          have h1 : O.value_eq Ps (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by
            rw [hO.value_eq]; simp
          have hr' : O.value_eq P (.ADTV c tpa [.IntV i]) (.ADTV c tpb [.IntV j]) = .Ok r := by
            rw [h1] at hr
            cases hr
            rw [hO.value_eq]
            simp only [hC.noEq c, dite_true]
            rw [hO.values_eq]
            simp only []
            rw [hO.value_eq]
            by_cases hij : i = j
            · subst hij
              simp [hO.values_eq]
            · simp [hij]
          refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
              fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
          simp only [feval, e1 f (by omega), e2 f (by omega), hr']
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @eqData _ a a' b b' s hs _ _ iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v hv
    simp only [feval] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨hka, va', ra, Ne1, Ue1, e1⟩ := iha Bf env env' hΓ hTy fuel hfn va ha
        obtain ⟨hkb, vb', rb, Ne2, Ue2, e2⟩ := ihb Bf env env' hΓ hTy fuel hfn vb hb
        obtain ⟨q, q1, q2⟩ := vr_eq hO hC.ctorInj hC.eqKinds (hC.eqSrc s hs) hC.noEq
          (sizeOf va + 1) (Nat.lt_succ_self _) (k := .data s) hs hka hkb ra rb
        rw [q1] at hv
        cases hv
        refine ⟨.prim rfl, _, .prim rfl, (max Bf (max Ne1 Ne2)),
            fun hu => by have := Ue1 hu; have := Ue2 hu; omega, fun f hf => ?_⟩
        simp only [feval, e1 f (by omega), e2 f (by omega), q2]
      · cases hv
      · cases hv
    · cases hv
    · cases hv

end Evaluation

/-! ## The check -/

theorem LSig.at_self (S : LSig) (h : S.tenv = []) : S.at [] = S := by
  cases S; simp only [LSig.at] at h ⊢; rw [h]

/-- `lowers_eval` where no type parameters are in scope. -/
theorem lowers_eval0 (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hS0 : S.tenv = []) (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env') (fuel : Int) (hf : fuel ≤ n)
    (v : Value) (hv : feval noGraph O Ps fuel env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' ∧ ∃ B' : Int,
      (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
      ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' :=
  lowers_eval hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase n (Θ := [])
    (by rw [LSig.at_self S hS0]; exact h) B env env' hE (tyOk_nil _ _) fuel hf v hv

/-- `lowers_eval0` with a bound of the fuel uniform in the values, where no refinement of a
result is assumed. -/
theorem lowers_eval0U (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hS0 : S.tenv = []) (hNR : S.urefs = []) (n : Nat) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env') (fuel : Int) (hf : fuel ≤ n)
    (v : Value) (hv : feval noGraph O Ps fuel env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' ∧
      ∀ fuel' : Int, max (max fuel 0 + 2) B ≤ fuel' → feval G O P fuel' env' e' = .Ok v' := by
  obtain ⟨hk, v', rv, B', hB, e⟩ :=
    lowers_eval0 hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 n h B env env' hE fuel hf v hv
  have := hB hNR
  exact ⟨hk, v', rv, fun f hf => e f (by omega)⟩

/-- A bound of the fuel for each element of a list is a bound for all of them. -/
theorem bound_all {α : Type} {Q : α → Int → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ B : Int, ∀ f, B ≤ f → Q a f) →
      ∃ B : Int, ∀ f, B ≤ f → ∀ a ∈ l, Q a f
  | [], _ => ⟨0, fun _ _ a ha => by simp at ha⟩
  | x :: xs, h => by
    obtain ⟨B1, h1⟩ := h x (by simp)
    obtain ⟨B2, h2⟩ := bound_all (l := xs) (fun a ha => h a (by simp [ha]))
    refine ⟨max B1 B2, fun f hf a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1 f (by omega)
    · exact h2 f (by omega) a ha

/-- Expressions that are lowered position by position, of a kind, are lowered as a tuple. -/
theorem lowers_tuple {S : LSig} {Γ : Id → Option (Expr × LK)} {k : LK}
    {chk : Expr → Expr → Bool} (h : ∀ x x', chk x x' = true → Lowers S Γ x x' k) :
    ∀ {es es1 : List Expr}, AllRel chk es es1 →
      Lowers S Γ (.Tuple es) (.Tuple es1) (.tuple (es.map fun _ => k))
  | [], [], _ => .tupleNil
  | _ :: _, _ :: _, ⟨h1, h2⟩ => .tupleCons (h _ _ h1) (lowers_tuple h h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [AllRel] at h

theorem foldArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {chk : EK → Expr → Expr → Bool}
    {k : LK} {e e' : Expr} (h : ∀ el x x', chk el x x' = true → Lowers S Γ x x' el.lk)
    (hc : foldArm S Γ chk k e e' = true) : Lowers S Γ e e' k := by
  unfold foldArm at hc
  split at hc
  · next el es es' _ hf hf' =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨es1, h1, h2, h3⟩ := foldOk_spec hc.2
    exact .weaken (.foldSet hc.1.1 hf (lowers_tuple (h el) h1) hf' h2 h3) hc.1.2
  · cases hc

/-- The rules of the operations on bit-vectors are sound where the check of the operands is. -/
theorem bvArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} (h : bvArm rec Γ e e' = true) : Lowers S Γ e e' .prim := by
  unfold bvArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · split at h
    · next o a b o' a' b' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      rw [binOf_spec he, binOf_spec he']
      exact .bin o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
    · cases h
  · split at h
    · next o a b e'' he =>
      split at h
      · next o' a' b' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hb⟩ := h
        rw [binOf_spec he, binOf_spec he'']
        exact .binSigned o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
      · cases h
    · cases h
  · split at h
    · next o a o' a' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, ha⟩ := h
      rw [unOf_spec he, unOf_spec he']
      exact .un o (ih _ _ _ _ ha)
    · cases h
  · split at h
    · next o a e'' he =>
      split at h
      · next o' a' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ho⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he'']
        exact .unSigned o ho (ih _ _ _ _ ha)
      · cases h
    · cases h
  · split at h
    · next a v a' v' =>
      split at h
      · next u hw =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hv⟩, ha⟩ := h
        exact .narrowSigned (ih _ _ _ _ ha) hw hv
      · cases h
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .resign (ih _ _ _ _ h.2) h.1
    · cases h
  · split at h
    · exact .pullIte (ih _ _ _ _ h)
    · cases h

/-- The rules of the bit-vectors of a width are sound where the check of the operands is. -/
theorem bvWArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : bvWArm rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold bvWArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.bvLitW (bitsOk_spec hb)) hk
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.bvSignedLitW (bitsOk_spec hb)) hk
    · cases h
  · split at h
    · next o a b o' a' b'' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next b' w hn =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hk, ha⟩, hb⟩ := h
        obtain ⟨n, rfl, hu⟩ := neutralOf_spec hn
        rw [binOf_spec he, binOf_spec he']
        exact .weaken (.binW o (ih _ _ _ _ ha) (.neutral o hu (ih _ _ _ _ hb))) hk
      · cases h
    · cases h
  · split at h
    · next o a b e'' he =>
      split at h
      · next o' a' b'' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · next b' w hn =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hk, ha⟩, hb⟩ := h
          obtain ⟨n, rfl, hu⟩ := neutralOf_spec hn
          rw [binOf_spec he, binOf_spec he'']
          exact .weaken (.binSignedW o (ih _ _ _ _ ha) (.neutralSigned o hu (ih _ _ _ _ hb))) hk
        · cases h
      · cases h
    · cases h
  · split at h
    · next w o a b o' a' b' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      rw [binOf_spec he, binOf_spec he']
      exact .binW o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
    · cases h
  · split at h
    · next w o a b e'' he =>
      split at h
      · next o' a' b' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hb⟩ := h
        rw [binOf_spec he, binOf_spec he'']
        exact .binSignedW o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
      · cases h
    · cases h
  · split at h
    · next o a o' a' sv v he he' hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next su u hu =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hw, hk⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he']
        exact .weaken (.unW o hw (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next o a e'' he =>
      split at h
      · next o' a' su u he'' hu =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, ho⟩, hk⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he'']
        exact .weaken (.unSignedW o ho (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next a v a' v' =>
      split at h
      · next su u hu =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hv0⟩, hvu⟩, hk⟩, ha⟩ := h
        exact .weaken (.narrowSignedW (ih _ _ _ _ ha) hv0 hvu) hk
      · cases h
    · cases h
  · split at h
    · exact .pullIte (ih _ _ _ _ h)
    · cases h

theorem lowers_sound (S : LSig) : ∀ n : Nat,
    (∀ Γ e e' k, lowersCheck S n Γ e e' k = true → Lowers S Γ e e' k) ∧
    (∀ Γ es es', lowersAll S n Γ es es' = true →
      Lowers S Γ (.And es) (.And es') .prim ∧ Lowers S Γ (.Or es) (.Or es') .prim) ∧
    (∀ Γ es es' ks, lowersArgs S n Γ es es' ks = true →
      Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
  | 0 => ⟨fun _ _ _ _ h => by simp [lowersCheck] at h, fun _ _ _ h => by simp [lowersAll] at h,
      fun _ _ _ _ h => by simp [lowersArgs] at h⟩
  | n + 1 => by
    obtain ⟨ih, iha, ihs⟩ := lowers_sound S n
    refine ⟨fun Γ e e' k h => ?_, fun Γ es es' h => ?_, fun Γ es es' ks h => ?_⟩
    · unfold lowersCheck at h
      split at h
      · exact .error _ _
      · split at h
        · next hx =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨he, hs⟩ := h
          rw [← exprEq_eq _ _ _ he]
          exact .weaken (.var hx) hs
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
          · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb)
        · exact .letDrop (ih _ _ _ _ h)
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hs⟩ := h
        exact .weaken (.int _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hs⟩ := h
        exact .weaken (.bool _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
        exact .weaken (.frac _ _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h0⟩, h1⟩, hs⟩ := h
        exact .weaken (.charLit ⟨h0, h1⟩) hs
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩ := h
          exact .weaken (.bvLit _ _ _) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hs⟩ := h
          exact .weaken (.bvSignedLit _ _) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.toUnsigned (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.toSigned (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.bv2int (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hs⟩, ha⟩ := h
        exact .weaken (.int2bv _ _ (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩, ha⟩ := h
        exact .weaken (.int2bvSigned _ (ih _ _ _ _ ha)) hs
      · simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.plusZero (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.plusInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.plus (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h | h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.plusZeroR (ih _ _ _ _ h.2)) h.1
        · simp only [Bool.and_eq_true] at h
          exact .weaken (bvArm_sound ih h.2) h.1
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.minusInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.minus (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.timesOne (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.timesInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.times (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.uminusInt (ih _ _ _ _ h.2)) h.1
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.uminus (ih _ _ _ _ h.2)) h.1
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.divInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.div (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.remInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.rem (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.modInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.mod (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.lt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.gt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.le (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.ge (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ((((⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩) | ⟨hs, h⟩) | ⟨hs, h⟩) | ⟨hs, h⟩) |
          ⟨hs, h⟩
        · exact .weaken (.eq (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.eqSigned (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqWrap (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)) hs
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqData h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqSetM h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqConv (LK.conv_spec h.1.1) (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
          · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.not (ih _ _ _ _ ha)) hs
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ht⟩, hb⟩
        · exact .weaken (.implies (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · rw [isTrueLit_eq ht]
          exact .weaken (.implTrue (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (iha _ _ _ ha).1 hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (iha _ _ _ ha).2 hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨⟨hc, hb⟩, ha | ha⟩ := h
        · exact .ite (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
        · split at ha
          · exact .iteVar (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · cases ha
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hp, ha⟩ := h
        exact .assume (ih _ _ _ _ hp) (ih _ _ _ _ ha)
      · split at h
        · next hf =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, hs⟩, hi⟩, ha⟩ := h
          exact .weaken (.call hf (finstOk_spec hi) (ihs _ _ _ _ ha)) hs
        · cases h
      · split at h
        · next ks k0 hg =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hf, hs⟩, ha⟩ := h
          exact .weaken (.app (ih _ _ _ _ hf) hg (ihs _ _ _ _ ha)) hs
        · cases h
      · exact .beta (ih _ _ _ _ h)
      · split at h
        · next ps b hf =>
          simp only [Bool.and_eq_true, List.isEmpty_iff] at h
          exact .betaInl hf h.1 (ih _ _ _ _ h.2)
        · cases h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · split at h
          · next c g' ks k0 hu hg =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
            obtain ⟨⟨⟨⟨rfl, rfl⟩, hn⟩, hs⟩, ha⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            exact .weaken (.unint hu hg (ihs _ _ _ _ ha)) hs
          · cases h
        · split at h
          · next θ c g' ks k0 hu hg =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨⟨ht, rfl⟩, hn⟩, hs⟩, ha⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            exact .weaken (.unintT hu (tysAt_of ht) hg (ihs _ _ _ _ ha)) hs
          · cases h
      · split at h
        · next c g' ks k0 xs r pred hu hg hr =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hn⟩, hs⟩, ha⟩, hp⟩ := h
          obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
          exact .weaken (.unintRef hu hg hr (ihs _ _ _ _ ha) hp) hs
        · cases h
      · split at h
        · next ps b hi =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          exact .inline hi h.1.1 h.1.2 (ih _ _ _ _ h.2)
        · cases h
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h | h⟩ := h
          · split at h
            · next s0 tps0 ks hk =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨⟨⟨hcl, htp⟩, hs⟩, ha⟩, hp⟩ := h
              exact .weaken (.adtData hc hk ⟨hcl, tysEqB_eq htp⟩ (ihs _ _ _ _ ha) hp) hs
            · cases h
          · obtain ⟨hs, ha⟩ := h
            exact .weaken (.adt hc (ihs _ _ _ _ ha) (by simp [LK.plain])) hs
        · cases h
      · split at h
        · next c0 p fields B hc hv =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, hI⟩, h⟩ := h
          split at hI
          · next I hI0 =>
            rcases h with h | ⟨hs, ha⟩
            · split at h
              · next s0 tps0 ks hk =>
                simp only [Bool.and_eq_true] at h
                obtain ⟨⟨⟨⟨hcl, htp⟩, hs⟩, ha⟩, hp⟩ := h
                exact .weaken (.adtInv hc hv hI0 (ih _ _ _ _ hI) (ihs _ _ _ _ ha)
                  (.inr ⟨s0, tps0, rfl, hk, hcl, tysEqB_eq htp⟩) hp) hs
              · cases h
            · exact .weaken (.adtInv hc hv hI0 (ih _ _ _ _ hI) (ihs _ _ _ _ ha) (.inl rfl)
                (by simp [LK.plain])) hs
          · cases hI
        · cases h
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, hs⟩, ha⟩ := h
          exact .weaken (.isCtor hc (ih _ _ _ _ ha)) hs
        · cases h
      · split at h
        · next hf =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h | h⟩ := h
          · split at h
            · next s0 kf hk =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨hs, hp⟩, ha⟩ := h
              exact .weaken (.selData hf hk hp (ih _ _ _ _ ha)) hs
            · cases h
          · obtain ⟨hs, ha⟩ := h
            exact .weaken (.sel hf (ih _ _ _ _ ha)) hs
        · cases h
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨hs, hnr⟩, h⟩ := h
        split at h
        · exact .weaken (.forallQ (.inl ⟨rfl, rfl⟩) hnr (ih _ _ _ _ h)) hs
        · exact .weaken (.forallQ (.inr ⟨rfl, rfl⟩) hnr (ih _ _ _ _ h)) hs
        · cases h
      · split at h
        · next e hi => exact .tupleSel hi (ih _ _ _ _ h)
        · cases h
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨rfl, h⟩ := h
        rcases h with ⟨hs, ha⟩ | h
        · exact .weaken (.tupSel (ih _ _ _ _ ha)) hs
        · split at h
          · split at h
            · next k0 hk =>
              simp only [Bool.and_eq_true] at h
              exact .weaken (.tupSelK (ih _ _ _ _ h.2) hk) h.1
            · cases h
          · cases h
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · exact .weaken (.tupAny (ihs _ _ _ _ h.2) (by simp [LK.plain])) h.1
        · split at h
          · exact ihs _ _ _ _ h
          · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notGt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notGe (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notLt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notLe (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.notTrue (ih _ _ _ _ ha)) hs
      · exact .weaken .notAndNil h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hr⟩ := h
        exact .weaken (.notAndCons (ih _ _ _ _ ha) (ih _ _ _ _ hr)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.implOr (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, hh⟩, hc⟩, ha⟩ := h
        exact .weaken (.iteOr hh (ih _ _ _ _ hc) (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notImpl (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, h⟩ := h
        split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.member h.2 (ih _ _ _ _ h.1.1) (ih _ _ _ _ h.1.2)) hs
          · exact .weaken (.memberM h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
        · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, h⟩ := h
        split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.subsetM h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · rcases h with h | h
            · exact .weaken (.setAdd h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
            · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
          · exact .weaken (.setAddM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.setUnion h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
          · exact .weaken (.setUnionM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.setInter h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
          · exact .weaken (.setInterM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.setDiff h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
          · exact .weaken (.setDiffM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.finiteSet h.2 (ihs _ _ _ _ h.1.2)) h.1.1
          · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨hs, hm⟩, hx⟩, hok⟩ := h
          exact .weaken (.mapApply hok (ih _ _ _ _ hm) (ih _ _ _ _ hx)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨hs, hm⟩, hx⟩, hy⟩, hok⟩ := h
          exact .weaken (.mapUpdated hok (ih _ _ _ _ hm) (ih _ _ _ _ hx) (ih _ _ _ _ hy)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨hg, hs⟩, ht⟩, ha⟩, hb⟩, hkk⟩, hw⟩ := h
          exact .weaken (.mapMerge hg hkk hw (ih _ _ _ _ ht) (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hg, hs⟩, hd⟩ := h
          exact .weaken (.constMap hg (ih _ _ _ _ hd)) hs
        · cases h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.addEmpty h.2 (ih _ _ _ _ h.1.2)) h.1.1
          · cases h
        · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
      · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (bvArm_sound ih h.2) h.1
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
    · cases es with
      | nil =>
        cases es' with
        | nil => exact ⟨.andNil, .orNil⟩
        | cons _ _ => simp [lowersAll] at h
      | cons a es =>
        cases es' with
        | nil => simp [lowersAll] at h
        | cons a' es' =>
          simp only [lowersAll, Bool.and_eq_true] at h
          obtain ⟨ha, hr⟩ := h
          exact ⟨.andCons (ih _ _ _ _ ha) (iha _ _ _ hr).1,
            .orCons (ih _ _ _ _ ha) (iha _ _ _ hr).2⟩
    · cases es with
      | nil =>
        cases es' with
        | nil =>
          cases ks with
          | nil => exact .tupleNil
          | cons _ _ => simp [lowersArgs] at h
        | cons _ _ => simp [lowersArgs] at h
      | cons a es =>
        cases es' with
        | nil => simp [lowersArgs] at h
        | cons a' es' =>
          cases ks with
          | nil => simp [lowersArgs] at h
          | cons k ks =>
            simp only [lowersArgs, Bool.and_eq_true] at h
            obtain ⟨ha, hr⟩ := h
            exact .tupleCons (ih _ _ _ _ ha) (ihs _ _ _ _ hr)

/-- The lowering of `S.base` is sound where the functions of `S.rfuns` are lowered with it. -/
theorem base_sound (hO : O.Sound) (hF : Funs Ps P S.base) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.rfuns f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps) :
    BaseSound G O Ps P C Cd S := by
  intro n Γ e e' k h B env env' hE fuel v hv
  obtain ⟨hk, v', rv, B', -, e2⟩ := lowers_eval0 (S := S.base) hO hF
    ⟨hC.ctor, hC.ctorInj, hC.fieldInj, hC.kinds, hC.inv, hC.noEq, hC.eqKinds, hC.eqSrc⟩ hG hApp hUn hUnT hInl
    (fun f xs r pred h => by simp [LSig.base] at h)
    ⟨fun g h => by simp [LSig.base] at h, fun g h => by simp [LSig.base] at h⟩ (fun h => absurd rfl h) rfl fuel.toNat
    ((lowers_sound _ n).1 _ _ _ _ h) B env env' hE fuel (Int.self_le_toNat fuel) v hv
  exact ⟨hk, v', rv, max fuel B', fun f hf => e2 f hf⟩

end Inox.Lowered
