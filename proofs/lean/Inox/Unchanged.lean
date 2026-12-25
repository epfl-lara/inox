/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reading
public import Inox.FEval
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Inputs that the encoders keep

The encoders change an input only where it has bags or merges of maps: they replace the operations by
calls of the functions that they define, and add these definitions. A certificate names the
definitions that they made (`encoderSymbols`). Where they made none, and the body of each function and
each constraint are what they are in the input, the encoded program is that of the input.

`unchanged` checks this for a certificate, and `unchanged_encoded` states what it gives: the encoded
constraints have the truth of the constraints. It has no conditions on the types and the operations of
the input, so it also covers those on which `Input.covers` is silent, as functions compared
extensionally and quantifiers over functions are.
-/

namespace Inox.Input

open Inox.Semantics Logos

/-! ## The type arguments of calls

Inox prints the type arguments of a call of an uninterpreted function as `((as f (T U)) e)`, and the
sort of its result, `((as f S) e)`, where the text of a script had it so. The type arguments are then
those that make the sorts of the parameters and of the result those of the arguments and `S`. -/

/-- What the sort `s` gives the type parameters `us` in `p`, added to what is known of them, where
`p` is `s` with it. -/
partial def matchSort (us : List String) (p s : Sexp) (known : List (String × Sexp)) :
    Option (List (String × Sexp)) :=
  match p, s with
  | .atom a, _ =>
    if us.contains a then
      match known.lookup a with
      | some t => if t == s then some known else none
      | none => some ((a, s) :: known)
    else if p == s then some known else none
  | .expr ps, .expr ss =>
    if ps.length == ss.length then
      (ps.zip ss).foldlM (fun known (p, s) => matchSort us p s known) known
    else none
  | _, _ => none

/-- The declarations of uninterpreted functions with type parameters: their names, type
parameters, and the sorts of their parameters and results. -/
def polyDecls (definitions : List Sexp) : List (String × List String × List Sexp × Sexp) :=
  definitions.filterMap fun
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr us, .expr [.atom f, .expr ps, r]]] =>
      some (f, us.filterMap (fun | .atom u => some u | _ => none), ps, r)
    | _ => none

/-- The sort of a variable or a literal, where the variables have the sorts `Γ`. -/
def sortOfLeaf (Γ : List (String × Sexp)) : Sexp → Option Sexp
  | .atom a =>
    if !a.isEmpty && a.all Char.isDigit then some (.atom "Int")
    else if a == "true" || a == "false" then some (.atom "Bool")
    else Γ.lookup a
  | _ => none

/-- The term `s` with the type arguments of the calls that have the sort of their result instead,
where the arguments that a type parameter depends on are variables or literals. -/
partial def withTypeArgs (decls : List (String × List String × List Sexp × Sexp))
    (Γ : List (String × Sexp)) : Sexp → Sexp
  | .expr (.expr [.atom "as", .atom f, s] :: args) =>
    let args' := args.map (withTypeArgs decls Γ)
    let head := match decls.lookup f, s with
      | some (us, ps, r), .atom _ =>
        let known := (ps.zip args).foldl (fun known (p, a) =>
          known.bind fun known => match sortOfLeaf Γ a with
            | some t => matchSort us p t known
            | none => some known) (matchSort us r s [])
        match known.bind fun known => us.mapM fun u => known.lookup u with
        | some ts => .expr ts
        | none => s
      | _, _ => s
    .expr (.expr [.atom "as", .atom f, head] :: args')
  | .expr [.atom q, .expr ps, body] =>
    if q == "forall" || q == "exists" || q == "lambda" then
      let Γ' := ps.filterMap fun | .expr [.atom x, s] => some (x, baseSort s) | _ => none
      .expr [.atom q, .expr ps, withTypeArgs decls (Γ' ++ Γ) body]
    else .expr [.atom q, withTypeArgs decls Γ (.expr ps), withTypeArgs decls Γ body]
  | .expr xs => .expr (xs.map (withTypeArgs decls Γ))
  | s => s

/-- The certificate with the type arguments of the calls of its input. -/
def explicit (certificate : Sexp) : Sexp :=
  let input := sectionOf certificate "input"
  let decls := polyDecls (input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => [])
  let Γ := (Table.of (input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => [])).sorts
  match decls, certificate with
  | _ :: _, .expr sections => .expr (sections.map fun
    | .expr (.atom "input" :: rows) => .expr (.atom "input" :: rows.map (withTypeArgs decls Γ))
    | s => s)
  | _, _ => certificate

/-! ## Inputs that the encoders keep -/

/-- The program whose functions have their bodies after the encoders, which `defs` gives after their
bodies in the input, and that keeps its other definitions. -/
def withBodies (defs : List (Id × Expr × Expr)) : Program → Program
  | .Program fs cs ss is eq ft =>
    .Program (fs.map fun
      | .FunDef f tparams params types result body =>
        .FunDef f tparams params types result (((defs.lookup f).map (·.2)).getD body)) cs ss is eq ft

/-- The functions of the program that `defs` gives have the bodies that it gives them in the
input. -/
def HasBodies (defs : List (Id × Expr × Expr)) : Program → Prop
  | .Program fs _ _ _ _ _ => ∀ f tparams params types result body,
      FunDef.FunDef f tparams params types result body ∈ fs → ∀ b b',
        defs.lookup f = some (b, b') → b = body

theorem withBodies_eq {defs : List (Id × Expr × Expr)} (h : ∀ d ∈ defs, d.2.1 = d.2.2)
    {P : Program} (hP : HasBodies defs P) : withBodies defs P = P := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [withBodies, Program.Program.injEq, and_true]
  refine (List.map_congr_left fun d hd => ?_).trans (List.map_id fs)
  obtain ⟨f, tparams, params, types, result, body⟩ := d
  simp only [id_eq, FunDef.FunDef.injEq, true_and]
  cases hl : defs.lookup f with
  | none => rfl
  | some b =>
    obtain ⟨b, b'⟩ := b
    have e := h _ (Inox.Input.mem_of_lookup hl)
    have e' := hP f tparams params types result body hd b b' hl
    simp only at e
    simp [← e, e']

/-- The functions of an input with their bodies before and after the encoders, and its constraints
with their encoded terms. -/
structure Unchanged where
  defs : List (Id × Expr × Expr)
  constraints : List (Expr × Expr)

/-- The encoders changed no body and no constraint. -/
def Unchanged.Ok (U : Unchanged) : Prop :=
  (∀ d ∈ U.defs, d.2.1 = d.2.2) ∧ ∀ p ∈ U.constraints, p.1 = p.2

/-- Whether a certificate says which definitions the encoders made, and that they made none. -/
def noneMade (certificate : Sexp) : Bool :=
  ((sectionOf certificate "lowering").any fun
    | .expr (.atom "encoders" :: _) => true
    | _ => false) && (encoderSymbols certificate).isEmpty

/-- The definition of a function of the input: its symbol and its body. -/
def bodyOf : Sexp → Option (String × Sexp)
  | .expr [.atom def_, .expr [.atom "par", _, .expr [.atom f, _, _, body]]]
  | .expr [.atom def_, .atom f, _, _, body] =>
    if def_ == "define-fun" || def_ == "define-fun-rec" then some (f, body) else none
  | _ => none

/-- The input of a certificate, where the encoders keep it: they made no definitions, none of those of
the input has a type or an operation that they encode, and each body and each constraint are read as
the same expression before and after them. -/
def unchanged (certificate : Sexp) : Option Unchanged :=
  let input := sectionOf certificate "input"
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []
  let tin := Table.of (input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => [])
  let tout := Table.of (sectionOf certificate "source-symbols")
  let bodies := encodedBodies input
  let read (e e' : Sexp) : Option (Expr × Expr) :=
    match readExpr ⟨tin, [], some .IntegerType, fun _ => none⟩ 1000 e,
      readExpr ⟨tout, [], some .IntegerType, fun _ => none⟩ 1000 e' with
    | .ok a, .ok b => some (a, b)
    | _, _ => none
  let defs := (definitions.filterMap bodyOf).mapM fun (f, body) => do
    let (a, b) ← read body (← bodies.lookup f)
    pure (tin.id f, a, b)
  let constraints := (input.filter fun
    | .expr (.atom "constraint" :: _) => true
    | _ => false).mapM fun
      | .expr (.atom "constraint" :: e :: .expr [.atom "encoded", e'] :: _) => read e e'
      | _ => none
  match defs, constraints with
  | some defs, some constraints =>
    if noneMade certificate &&
        !(definitions.any fun d => ["Bag", "map.merge"].any (sexpMentions · d)) &&
        defs.all (fun d => exprBeq d.2.1 d.2.2) && constraints.all (fun p => exprBeq p.1 p.2) then
      some ⟨defs, constraints⟩
    else none
  | _, _ => none

theorem unchanged_ok {certificate : Sexp} {U : Unchanged} (h : unchanged certificate = some U) :
    U.Ok := by
  unfold unchanged at h
  dsimp only at h
  split at h
  · split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      exact ⟨fun d hd => exprBeq_eq _ _ (hc.1.2 d hd), fun p hp => exprBeq_eq _ _ (hc.2 p hp)⟩
    · cases h
  · cases h

/-- Where the encoders keep the input of a certificate, each encoded constraint has, in the program
of the input with its bodies after the encoders, the truth that the constraint has in the program of
the input. The encoders' definitions are none. -/
theorem unchanged_encoded {certificate : Sexp} {U : Unchanged} (h : unchanged certificate = some U)
    {Ps : Program} (hP : HasBodies U.defs Ps) (G : Graph) (O : Oracle) (env : Env) (n : Int) :
    ∀ p ∈ U.constraints, ftruth G O (withBodies U.defs Ps) n env p.2 = ftruth G O Ps n env p.1 := by
  intro p hp
  rw [withBodies_eq (unchanged_ok h).1 hP, (unchanged_ok h).2 p hp]

end Inox.Input
