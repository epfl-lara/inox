/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
import all Logos.Sexp

@[expose] public section


/-!
# The terms that Logos doesn't read, as declared symbols

Logos reads neither the constant arrays of SMT-LIB, `((as const (Array K V)) v)`, nor its
floating-point numbers: their sorts, literals, rounding modes and operations. Before Logos reads
a proof and the clauses of a certificate, the checker makes each of these a symbol that the proof
declares (`Checked.opaque`):

- a constant array of the sort `S` the application `(inox.const v)` of a function
  `(declare-fun inox.const (V) S)`, where `V` is the sort of its values; Logos tells the
  functions of one name apart by their sorts, as it reads a constant with its sort;
- a floating-point sort `(_ FloatingPoint e s)` the sort of the bit-vectors of its bits,
  `(_ BitVec e+s)`, and `RoundingMode` that of the bit-vectors of 3 bits, as the semantics holds
  a floating-point number as its bits: the bridge then reads them as bit-vectors, which it
  already reads;
- a literal `(fp #bS #bE #bM)` or a special value such as `(_ +zero e s)` the bit-vector literal
  of its bits, with the bits of the one NaN of the semantics for a NaN, and a rounding mode the
  bit-vector literal of its code, in the order of SMT-LIB (`#b000` for `RNE`);
- an operation on floating-point numbers the application of a function of the sorts of its
  operands, named after the operation and the formats of its operands, which the bit-vectors
  don't tell apart: `inox.fp.lt!8!24` for `fp.lt` on `Float32`, and `inox.to_fp!11!53!8!24` for
  `(_ to_fp 11 53)` of a `Float32`, whose indices give the sort of its result.

Logos then reads the symbols as uninterpreted ones. A step of the proof that needs what these
mean is not one that Logos can check: cvc5 already gives the steps about floating-point numbers as
trusted ones, and the rule `arrays-select-const`, whose conclusion is its argument, becomes a
trusted step too. What these trusted steps conclude is assumed (`Checked.trusted`): the theorems
take as a hypothesis that it holds, in the models where the symbols mean what SMT-LIB says.

A term whose sorts this doesn't find, such as an operation on a field of a datatype, is left as
it is, and Logos then refuses to read it, as before.
-/

namespace Inox.Opaque

open Logos (Sexp)

/-- What the abstraction has declared, and the sorts of the symbols of the certificate. -/
structure St where
  /-- the sorts that it declares, in order -/
  sorts : Array Sexp := #[]
  /-- the constants and functions that it declares, in order -/
  funs : Array Sexp := #[]
  /-- the names that it has declared -/
  names : Std.HashSet String := {}
  /-- the sort of each constant of the certificate, as it writes it -/
  env : Std.HashMap String Sexp := {}
  /-- the sort of the result of each function, constructor and selector of the certificate -/
  rets : Std.HashMap String Sexp := {}
  /-- how many skolems of floating-point numbers it has made constants (`absTerm`) -/
  skolems : Nat := 0

abbrev M := StateM St

/-- The width of the bit-vector literal `a`, `#b...` or `#x...`. -/
def bitsWidth (a : String) : Option Nat :=
  if a.startsWith "#b" then some (a.length - 2)
  else if a.startsWith "#x" then some (4 * (a.length - 2))
  else none

def isNumeral (a : String) : Bool := !a.isEmpty && a.all Char.isDigit

def isDecimal (a : String) : Bool :=
  match a.splitOn "." with
  | [i, f] => isNumeral i && isNumeral f
  | _ => false

/-- The rounding modes, by their long and short names. -/
def roundingModes : List (String × String) :=
  [("roundNearestTiesToEven", "RNE"), ("roundNearestTiesToAway", "RNA"),
   ("roundTowardPositive", "RTP"), ("roundTowardNegative", "RTN"), ("roundTowardZero", "RTZ")]

def roundingMode (a : String) : Option String :=
  (roundingModes.find? fun (l, s) => a == l || a == s).map (·.2)

/-- The floating-point sort `(_ FloatingPoint e s)`, or one of its abbreviations. -/
def fpSort : Sexp → Option (Nat × Nat)
  | .expr [.atom "_", .atom "FloatingPoint", .atom e, .atom s] =>
    match e.toNat?, s.toNat? with
    | some e, some s => some (e, s)
    | _, _ => none
  | .atom "Float16" => some (5, 11)
  | .atom "Float32" => some (8, 24)
  | .atom "Float64" => some (11, 53)
  | .atom "Float128" => some (15, 113)
  | _ => none

def mkFpSort (e s : Nat) : Sexp :=
  .expr [.atom "_", .atom "FloatingPoint", .atom (toString e), .atom (toString s)]

def bvSort (w : Nat) : Sexp := .expr [.atom "_", .atom "BitVec", .atom (toString w)]

/-- The operations on floating-point numbers whose result is Boolean. -/
def fpPredicates : List String :=
  ["fp.eq", "fp.lt", "fp.gt", "fp.leq", "fp.geq", "fp.isNormal", "fp.isSubnormal", "fp.isZero",
    "fp.isInfinite", "fp.isNaN", "fp.isNegative", "fp.isPositive"]

/-- The conversions of floating-point numbers to bit-vectors, of the width of their index, and
their total forms in cvc5's proofs, of the value where SMT-LIB leaves it unspecified as their
last argument, `(fp.to_sbv_total 8 rm x u)`. -/
def fpToBv : List String :=
  ["fp.to_sbv", "fp.to_ubv", "fp.to_sbv_total", "fp.to_ubv_total"]

/-- The operations on floating-point numbers whose result is of the sort of their operands. -/
def fpArith : List String :=
  ["fp.add", "fp.sub", "fp.mul", "fp.div", "fp.fma", "fp.sqrt", "fp.rem", "fp.roundToIntegral",
    "fp.neg", "fp.abs", "fp.min", "fp.max"]

/-- The special values `(_ +zero e s)`, … and the names that they are declared with. -/
def fpSpecials : List (String × String) :=
  [("+zero", "pzero"), ("-zero", "nzero"), ("+oo", "pinf"), ("-oo", "ninf"), ("NaN", "nan")]

/-- The bit-vector of 3 bits of the code of a rounding mode, by its short name, in the order of
SMT-LIB and of the semantics (`Inox.Lowered.rmCode`). -/
def rmBits : String → String
  | "RNE" => "#b000"
  | "RNA" => "#b001"
  | "RTP" => "#b010"
  | "RTN" => "#b011"
  | _ => "#b100"

/-- The bit-vector of the bits of a floating-point number, of its sign, exponent and significand
bits, with the bits of the one NaN of the semantics (`fp_canonical`) for a NaN: the exponent all
ones and the significand its highest bit. -/
def fpBits (sg e m : String) : String :=
  if e.all (· == '1') && m.any (· == '1') then
    "#b0" ++ e ++ (if m.isEmpty then "" else "1" ++ String.ofList (List.replicate (m.length - 1) '0'))
  else "#b" ++ sg ++ e ++ m

/-- The value sort of a sort of arrays. -/
def valueSort : Sexp → Option Sexp
  | .expr [.atom "Array", _, v] => some v
  | _ => none

mutual
/-- The sort of the term `t`, as the certificate writes it, where `loc` gives those of the bound
variables, if this finds it. -/
partial def sortOf (st : St) (loc : List (String × Sexp)) : Sexp → Option Sexp
  | .atom a =>
    match loc.lookup a with
    | some T => some T
    | none =>
      match st.env[a]? with
      | some T => some T
      | none =>
        if a == "true" || a == "false" then some (.atom "Bool")
        else if isNumeral a then some (.atom "Int")
        else if isDecimal a then some (.atom "Real")
        else if (roundingMode a).isSome then some (.atom "RoundingMode")
        else (bitsWidth a).map bvSort
  | .expr [.atom "fp", .atom _, .atom e, .atom m] =>
    match bitsWidth e, bitsWidth m with
    | some e, some m => some (mkFpSort e (m + 1))
    | _, _ => none
  | .expr [.atom "_", .atom n, .atom e, .atom s] =>
    if (fpSpecials.lookup n).isSome then
      match e.toNat?, s.toNat? with
      | some e, some s => some (mkFpSort e s)
      | _, _ => none
    else none
  | .expr [.expr [.atom "as", .atom "const", S], _] => some S
  | .expr [.atom "as", _, S] => some S
  | .expr (.expr [.atom "as", _, S] :: _) => some S
  | .expr [.atom "!", e] => sortOf st loc e
  -- cvc5's purification of a term, a symbol of its sort
  | .expr [.atom "@purify", e] => sortOf st loc e
  -- the application of one of cvc5's skolem functions, `(_ (@const i (-> T₁ … R)) a₁ …)`
  | .expr (.atom "_" :: .expr [.atom "@const", _, .expr (.atom "->" :: Ts)] :: _) => Ts.getLast?
  | .expr (.atom "!" :: e :: _) => sortOf st loc e
  | .expr [.atom "ite", _, a, b] => (sortOf st loc a).orElse fun _ => sortOf st loc b
  | .expr [.atom "let", .expr binds, body] =>
    let loc' := binds.filterMap (fun b => match b with
      | .expr [.atom x, e] => (sortOf st loc e).map (x, ·)
      | _ => none)
    sortOf st (loc' ++ loc) body
  | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom j], _] =>
    match i.toNat?, j.toNat? with
    | some i, some j => some (bvSort (i - j + 1))
    | _, _ => none
  | .expr (.expr [.atom "_", .atom op, .atom e, .atom s] :: _) =>
    if op == "to_fp" || op == "to_fp_unsigned" then
      match e.toNat?, s.toNat? with
      | some e, some s => some (mkFpSort e s)
      | _, _ => none
    else none
  | .expr (.expr [.atom "_", .atom op, .atom w] :: args) =>
    if fpToBv.contains op then w.toNat?.map bvSort
    else if op == "extract" then none
    else if op == "zero_extend" || op == "sign_extend" then
      match args, w.toNat? with
      | [a], some k => match sortOf st loc a with
        | some (.expr [.atom "_", .atom "BitVec", .atom n]) => n.toNat?.map fun m => bvSort (m + k)
        | _ => none
      | _, _ => none
    else none
  | .expr (.atom op :: args) =>
    if ["not", "and", "or", "=>", "=", "distinct", "xor", "<", "<=", ">", ">=", "bvult", "bvule",
        "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge", "set.member", "set.subset",
        "forall", "exists"].contains op || fpPredicates.contains op then some (.atom "Bool")
    else if fpArith.contains op then
      args.reverse.findSome? fun a => match sortOf st loc a with
        | some T => if (fpSort T).isSome then some T else none
        | none => none
    else if op == "fp.to_real" || op == "fp.to_real_total" || op == "/" || op == "to_real" then
      some (.atom "Real")
    else if op == "div" || op == "mod" || op == "to_int" then some (.atom "Int")
    else if op == "select" then
      match args with
      | m :: _ => (sortOf st loc m).bind valueSort
      | [] => none
    else if ["store", "+", "-", "*", "abs", "bvadd", "bvsub", "bvmul", "bvudiv", "bvurem",
        "bvsdiv", "bvsrem", "bvsmod", "bvneg", "bvnot", "bvand", "bvor", "bvxor", "bvshl",
        "bvlshr", "bvashr", "set.union", "set.inter", "set.minus", "set.insert"].contains op then
      args.findSome? fun a => sortOf st loc a
    else st.rets[op]?
  | _ => none
end

def declareFun (name : String) (params : List Sexp) (ret : Sexp) : M Unit := do
  let key := text (.expr [.atom name, .expr params, ret])
  if !(← get).names.contains key then
    let decl : Sexp := if params.isEmpty then .expr [.atom "declare-const", .atom name, ret]
      else .expr [.atom "declare-fun", .atom name, .expr params, ret]
    modify fun st => { st with funs := st.funs.push decl, names := st.names.insert key }

/-- The sort `T` with its floating-point sorts the bit-vectors of their bits, `(_ BitVec e+s)`
for `(_ FloatingPoint e s)`, and `RoundingMode` the bit-vectors of 3 bits of their codes. -/
partial def absSort (T : Sexp) : M Sexp := do
  match fpSort T with
  | some (e, s) => pure (bvSort (e + s))
  | none => match T with
    | .atom "RoundingMode" => pure (bvSort 3)
    | .expr es => pure (.expr (← es.mapM absSort))
    | a => pure a

/-- What the name of an operation says of the sort `T` of an operand, which the bit-vectors that
the floating-point sorts become don't tell apart: `!e!s` of `(_ FloatingPoint e s)`, nothing of
`RoundingMode`, and `!<sort>` of another sort. -/
def sortSuffix (T : Sexp) : String :=
  match fpSort T with
  | some (e, s) => s!"!{e}!{s}"
  | none => match T with
    | .atom "RoundingMode" => ""
    | .expr [.atom "_", .atom "BitVec", .atom w] => s!"!bv{w}"
    | other => "!" ++ text other

/-- The application of the declared function `name` of the sorts of the operands to them, of the
result sort `ret`, if the sorts of the operands are found. -/
def opApp (name : String) (loc : List (String × Sexp)) (args args' : List Sexp) (ret : Sexp) :
    M (Option Sexp) := do
  let st ← get
  match args.mapM (sortOf st loc) with
  | some Ts =>
    let Ts' ← Ts.mapM absSort
    let ret' ← absSort ret
    let name := name ++ String.join (Ts.map sortSuffix)
    declareFun name Ts' ret'
    pure (some (if args'.isEmpty then .atom name else .expr (.atom name :: args')))
  | none => pure none

def orSame : Option Sexp → Sexp → Sexp
  | some t, _ => t
  | none, t => t

mutual
/-- The term `t` with the terms that Logos doesn't read made declared symbols, where `loc` gives
the sorts of the bound variables. -/
partial def absTerm (loc : List (String × Sexp)) (t : Sexp) : M Sexp := do
  match t with
  | .atom a =>
    if (loc.lookup a).isNone && !(← get).env.contains a then
      match roundingMode a with
      | some r => return .atom (rmBits r)
      | none => return t
    return t
  -- a constant array
  | .expr [.expr [.atom "as", .atom "const", S], v] =>
    let v' ← absTerm loc v
    match valueSort S with
    | some V =>
      let S' ← absSort S
      let V' ← absSort V
      declareFun "inox.const" [V'] S'
      return .expr [.atom "inox.const", v']
    | none => return .expr [.expr [.atom "as", .atom "const", ← absSort S], v']
  -- a floating-point literal
  | .expr [.atom "fp", .atom sg, .atom e, .atom m] =>
    match bitsWidth sg, bitsWidth e, bitsWidth m with
    | some 1, some _, some _ =>
      let bits (a : String) : String := match hexBits a with
        | some b => b
        | none => (a.drop 2).toString
      return .atom (fpBits (bits sg) (bits e) (bits m))
    | _, _, _ => return t
  -- a sort, which a step of the proof may be given as an argument
  | .expr [.atom "_", .atom "FloatingPoint", .atom _, .atom _] => absSort t
  -- a special value
  | .expr [.atom "_", .atom n, .atom e, .atom s] =>
    match fpSpecials.lookup n, e.toNat?, s.toNat? with
    | some k, some e, some s =>
      if s = 0 then return t else
      let ones (n : Nat) := String.ofList (List.replicate n '1')
      let zeros (n : Nat) := String.ofList (List.replicate n '0')
      return .atom (match k with
        | "pzero" => fpBits "0" (zeros e) (zeros (s - 1))
        | "nzero" => fpBits "1" (zeros e) (zeros (s - 1))
        | "pinf" => fpBits "0" (ones e) (zeros (s - 1))
        | "ninf" => fpBits "1" (ones e) (zeros (s - 1))
        | _ => fpBits "0" (ones e) ("1" ++ zeros (s - 2)))
    | _, _, _ => return t
  -- the bits of a rounding mode in cvc5's reduction of floating-point numbers to bit-vectors,
  -- `(@fp.RMBITBLAST r)`, one for each of the five rounding modes: the application of a function
  -- of its own, `inox.fprmbits`, of the rounding modes, to the bit-vectors of 5 bits
  | .expr [.atom "@fp.RMBITBLAST", r] =>
    let r' ← absTerm loc r
    declareFun "inox.fprmbits" [← absSort (.atom "RoundingMode")]
      (.expr [.atom "_", .atom "BitVec", .atom "5"])
    return .expr [.atom "inox.fprmbits", r']
  -- a skolem of cvc5's reduction of floating-point numbers to bit-vectors, `(@fp.SIGN S)`, which
  -- cvc5 prints with its sort but without the term it is of, so that two of them can't be told
  -- apart: each occurrence is a constant of its own, which steps make values at which what cvc5
  -- concludes of them holds, where some values make it hold (`witnessSteps`)
  | .expr [.atom k, S] =>
    if k.startsWith "@fp." then
      let i := (← get).skolems
      modify fun st => { st with skolems := i + 1 }
      let name := s!"inox.fpsk!{i}"
      declareFun name [] (← absSort S)
      return .atom name
    else absApp loc t
  -- the application of one of the skolem functions of cvc5 that give the values SMT-LIB leaves
  -- unspecified, of `fp.to_real` of the infinities and NaN and of `fp.to_ubv` and `fp.to_sbv` out
  -- of range, `(_ (@const i (-> T₁ … R)) a₁ …)` of a domain with a floating-point sort, as in the
  -- term `(fp.to_real_total x (_ (@const i (-> (_ FloatingPoint e s) Real)) x))` that cvc5 writes
  -- `(fp.to_real x)` as: the application of a function of its own, `inox.fpfn!i` followed by its
  -- sorts (`inox.fpfn!i!e!s!Real`), one for each index and sort as cvc5 makes them
  | .expr (.atom "_" :: .expr [.atom "@const", .atom i, T@(.expr (.atom "->" :: Ts@(_ :: _)))]
      :: args) =>
    let dom := Ts.dropLast
    if dom.any (fun D => (fpSort D).isSome) then
      let args' ← args.mapM (absTerm loc)
      let R := Ts.getLast?.getD T
      let name := s!"inox.fpfn!{i}" ++ String.join (Ts.map sortSuffix)
      declareFun name (← dom.mapM absSort) (← absSort R)
      return if args'.isEmpty then .atom name else .expr (.atom name :: args')
    else absApp loc t
  | .expr (.atom "!" :: e :: attrs) => return .expr (.atom "!" :: (← absTerm loc e) :: attrs)
  | .expr [.atom "as", x, S] => return .expr [.atom "as", ← absTerm loc x, ← absSort S]
  | .expr [.atom "let", .expr binds, body] =>
    let st ← get
    let binds' ← binds.mapM fun b => match b with
      | .expr [x, e] => do pure (.expr [x, ← absTerm loc e])
      | other => pure other
    let loc' := binds.filterMap fun b => match b with
      | .expr [.atom x, e] => (sortOf st loc e).map (x, ·)
      | _ => none
    return .expr [.atom "let", .expr binds', ← absTerm (loc' ++ loc) body]
  | .expr [.atom q, .expr binds, body] =>
    if q == "forall" || q == "exists" || q == "lambda" then
      let loc' := binds.filterMap fun b => match b with
        | .expr [.atom x, T] => some (x, T)
        | _ => none
      let binds' ← binds.mapM fun b => match b with
        | .expr [x, T] => do pure (.expr [x, ← absSort T])
        | other => pure other
      return .expr [.atom q, .expr binds', ← absTerm (loc' ++ loc) body]
    else absApp loc t
  | _ => absApp loc t

/-- `absTerm` of an application. -/
partial def absApp (loc : List (String × Sexp)) (t : Sexp) : M Sexp := do
  match t with
  | .expr (.atom op :: args) =>
    let args' ← args.mapM (absTerm loc)
    let st ← get
    let ret : Option Sexp :=
      if fpPredicates.contains op then some (.atom "Bool")
      else if op == "fp.to_real" || op == "fp.to_real_total" then some (.atom "Real")
      else if fpArith.contains op then sortOf st loc t
      else none
    let same := Sexp.expr (.atom op :: args')
    match ret with
    | some R => return orSame (← opApp ("inox." ++ op) loc args args' R) same
    | none => return same
  | .expr (.expr [.atom "_", .atom op, .atom e, .atom s] :: args) =>
    let args' ← args.mapM (absTerm loc)
    let same := Sexp.expr (.expr [.atom "_", .atom op, .atom e, .atom s] :: args')
    if op == "to_fp" || op == "to_fp_unsigned" then
      match e.toNat?, s.toNat? with
      | some e', some s' =>
        return orSame (← opApp s!"inox.{op}!{e}!{s}" loc args args' (mkFpSort e' s')) same
      | _, _ => return same
    else return same
  | .expr (.expr [.atom "_", .atom op, .atom w] :: args) =>
    let args' ← args.mapM (absTerm loc)
    let same := Sexp.expr (.expr [.atom "_", .atom op, .atom w] :: args')
    if fpToBv.contains op then
      match w.toNat? with
      | some w' => return orSame (← opApp s!"inox.{op}!{w}" loc args args' (bvSort w')) same
      | none => return same
    else return same
  | .expr es => return .expr (← es.mapM (absTerm loc))
  | a => return a
end

/-- The term `t` with the conversions of floating-point numbers that cvc5's proofs write with
their indices as their first arguments, `(to_fp 8 24 rm x)` and `(fp.to_sbv 8 rm x)`, written as
SMT-LIB writes them, `((_ to_fp 8 24) rm x)` and `((_ fp.to_sbv 8) rm x)`. -/
partial def smtIndexed : Sexp → Sexp
  | .expr (.atom op :: rest) =>
    let rest := rest.map smtIndexed
    let nums := rest.takeWhile (fun a => match a with | .atom a => isNumeral a | _ => false)
    if (op == "to_fp" || op == "to_fp_unsigned") && nums.length == 2 && rest.length > 2 then
      .expr (.expr (.atom "_" :: .atom op :: nums) :: rest.drop 2)
    else if fpToBv.contains op && nums.length ≥ 1 && rest.length > 1 then
      .expr (.expr [.atom "_", .atom op, rest.head!] :: rest.drop 1)
    else .expr (.atom op :: rest)
  | .expr items => .expr (items.map smtIndexed)
  | a => a

/-- Records the sorts that the declaration or definition `c` gives its symbols. -/
def record (c : Sexp) : M Unit := do
  match c with
  | .expr [.atom "declare-const", .atom n, T] | .expr [.atom "declare-fun", .atom n, .expr [], T] =>
    modify fun st => { st with env := st.env.insert n T }
    -- a function that cvc5's proofs declare as a constant of a function sort, `(-> T₁ … R)`
    match T with
    | .expr (.atom "->" :: Ts@(_ :: _)) =>
      modify fun st => { st with rets := st.rets.insert n (Ts.getLast?.getD T) }
    | _ => pure ()
  | .expr [.atom "declare-fun", .atom n, .expr _, T] =>
    modify fun st => { st with rets := st.rets.insert n T }
  | .expr [.atom "define", .atom n, .expr [], body] =>
    match sortOf (← get) [] body with
    | some T => modify fun st => { st with env := st.env.insert n T }
    | none => pure ()
  | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] =>
    for (s, body) in sorts.zip bodies do
      match s, body with
      | .expr (.atom d :: _), .expr cs =>
        for c in cs do
          match c with
          | .atom k => modify fun st => { st with env := st.env.insert k (.atom d) }
          | .expr (.atom k :: fs) =>
            modify fun st => { st with rets := st.rets.insert k (.atom d) }
            for f in fs do
              match f with
              | .expr [.atom sel, T] => modify fun st => { st with rets := st.rets.insert sel T }
              | _ => pure ()
          | _ => pure ()
      | _, _ => pure ()
  | _ => pure ()

/-- The command `c` of a proof or a script with its terms made declared symbols where Logos
doesn't read them, and the step of the rule `arrays-select-const`, which Logos doesn't know, as a
trusted step that concludes its argument. -/
def absCommand (c : Sexp) : M Sexp := do
  let c := smtIndexed c
  let c' ← match c with
    | .expr [.atom "declare-const", n, T] => pure (.expr [.atom "declare-const", n, ← absSort T])
    | .expr [.atom "declare-fun", n, .expr ps, T] =>
      pure (.expr [.atom "declare-fun", n, .expr (← ps.mapM absSort), ← absSort T])
    | .expr [.atom "declare-datatypes", sorts, .expr bodies] =>
      pure (.expr [.atom "declare-datatypes", sorts, .expr (← bodies.mapM absSort)])
    | .expr [.atom "define", n, ps, body] => pure (.expr [.atom "define", n, ps, ← absTerm [] body])
    | .expr [.atom "step", p, .atom ":rule", .atom "arrays-select-const", .atom ":args", .expr [eq]] =>
      pure (.expr [.atom "step", p, .atom ":rule", .atom "trust", .atom ":premises", .expr [],
        .atom ":args", .expr [← absTerm [] eq]])
    | .expr (.atom "step" :: items) => pure (.expr (.atom "step" :: (← items.mapM fun i =>
        match i with
        | .expr ts => do pure (.expr (← ts.mapM (absTerm [])))
        | a => absTerm [] a)))
    | .expr [.atom "assume", n, f] => pure (.expr [.atom "assume", n, ← absTerm [] f])
    | .expr [.atom "assert", f] => pure (.expr [.atom "assert", ← absTerm [] f])
    | other => absTerm [] other
  record c
  pure c'

/-- Whether `c` declares a sort or a datatype, which the declared functions may mention. -/
def declaresSort : Sexp → Bool
  | .expr (.atom h :: _) => h == "declare-sort" || h == "declare-datatypes" || h == "declare-datatype"
  | _ => false

/-- The proof `cpc` with the declarations of the state: the sorts first, the functions after the
last declaration of a sort or a datatype of the proof. -/
def withDeclarations (st : St) (cpc : List Sexp) : List Sexp :=
  if st.sorts.isEmpty && st.funs.isEmpty then cpc else
  let last := (cpc.zipIdx.filter fun (c, _) => declaresSort c).getLast?.map (·.2 + 1) |>.getD 0
  st.sorts.toList ++ cpc.take last ++ st.funs.toList ++ cpc.drop last

/-- Whether `t` mentions a symbol that the abstraction declares, where `defs` says it of the
names that the proof defines. -/
partial def mentions (defs : Std.HashMap String Bool) : Sexp → Bool
  | .atom a => a.startsWith "inox." || defs.getD a false
  | .expr es => es.any (mentions defs)

/-- Whether each name that the proof `cpc` defines mentions a symbol that the abstraction
declares. -/
def definesOpaque (cpc : List Sexp) : Std.HashMap String Bool :=
  cpc.foldl (fun m c => match c with
    | .expr [.atom "define", .atom n, _, body] => m.insert n (mentions m body)
    | _ => m) {}

/-- Whether the certificate has a term that Logos doesn't read, which the abstraction is for. -/
partial def needed : Sexp → Bool
  | .atom a => a == "RoundingMode" || a.startsWith "Float" || a == "const" ||
    -- an operation on floating-point numbers or a rounding mode, which a proof mentions without
    -- the sorts or the literals of floating-point numbers where it converts a real number
    a.startsWith "fp." || a == "to_fp" || a == "to_fp_unsigned" || (roundingMode a).isSome
  | .expr es => es.any fun
    | .atom "fp" | .atom "FloatingPoint" | .atom "const" => true
    | e => needed e

end Inox.Opaque
