/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Hints
public import Inox.Joined.Read
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# One datatype for the tuples of the same sorts

Inox declares a datatype for each type of tuples. The script has the function values as the integers
of their codes, so that two types of tuples, such as `(Int, Int => Int)` and `(Int, Int)`, may get
datatypes whose fields are of the same sorts, while the readings of the script know the tuples by the
sorts of their components only (`Inox.Bridge.findTuple`).

`shareTuples` renames the later of such datatypes to the first, with their constructors and their
fields, in every section of the certificate but those that the input is read from. The certificate
is only a witness: Logos checks the renamed proof of the renamed script, and the input that the
theorems speak of is the same (`readInput_shareTuples`), so nothing else is to be shown of it.
-/

namespace Inox.Certify

open Inox Logos Inox.Joined
open Inox.Input (sectionOf)

/-- The sections of a certificate that the input is read from (`readInput`). -/
def inputSections : List String := ["input", "simplifications", "source-symbols", "source-definitions"]

/-- Whether the item of the section `lowering` gives the functions of the encoders, which the reading of the
input takes the names of (`Inox.Input.encoderSymbols`). -/
def isEncoders : Sexp → Bool
  | .expr (.atom "encoders" :: _) => true
  | _ => false

/-- `certificate` with the sections that the input isn't read from changed by `f`, given their names, but for the functions of the
encoders. -/
def mapSections (f : String → List Sexp → List Sexp) : Sexp → Sexp
  | .expr sections => .expr <| sections.map fun
    | .expr (.atom a :: rest) => .expr (.atom a :: if inputSections.contains a then rest else
        rest.filter isEncoders ++ (f a rest).filter (!isEncoders ·))
    | s => s
  | s => s

theorem sectionOf_mapSections (f : String → List Sexp → List Sexp) (certificate : Sexp) {name : String}
    (h : inputSections.contains name = true) :
    sectionOf (mapSections f certificate) name = sectionOf certificate name := by
  cases certificate with
  | atom a => rfl
  | expr sections =>
    simp only [mapSections, sectionOf, List.flatMap_map]
    congr 1
    funext s
    match s with
    | .atom _ | .expr [] | .expr (.expr _ :: _) => rfl
    | .expr (.atom a :: rest) =>
      by_cases ha : a = name
      · subst ha; simp only [h, ite_true]
      · simp only [beq_iff_eq, ha, ite_false]

theorem encoderSymbols_mapSections (f : String → List Sexp → List Sexp) (certificate : Sexp) :
    Inox.Input.encoderSymbols (mapSections f certificate) = Inox.Input.encoderSymbols certificate := by
  have key : ∀ {β : Type} (g : Sexp → List β), (∀ s, isEncoders s = false → g s = []) → ∀ xs ys : List Sexp,
      (xs.filter isEncoders ++ ys.filter (!isEncoders ·)).flatMap g = xs.flatMap g := by
    intro β g hg xs ys
    have h1 : (ys.filter (!isEncoders ·)).flatMap g = [] := List.flatMap_eq_nil_iff.mpr fun s hs => by
      simp only [List.mem_filter, Bool.not_eq_true'] at hs; exact hg s hs.2
    rw [List.flatMap_append, h1, List.append_nil]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hx : isEncoders x with
      | true => simp only [List.filter_cons, hx, ite_true, List.flatMap_cons, ih]
      | false => simp [hx, List.flatMap_cons, ih, hg x hx]
  cases certificate with
  | atom a => rfl
  | expr sections =>
    simp only [Inox.Input.encoderSymbols, mapSections, sectionOf, List.flatMap_map, List.flatMap_assoc]
    congr 1
    funext s
    match s with
    | .atom _ | .expr [] | .expr (.expr _ :: _) => rfl
    | .expr (.atom a :: rest) =>
      by_cases ha : a = "lowering"
      · subst ha
        simp only [show inputSections.contains "lowering" = false from rfl, Bool.false_eq_true, ite_false, beq_self_eq_true,
          ite_true]
        exact key _ (fun s hs => by
          unfold isEncoders at hs
          split at hs
          · cases hs
          · next h => split
                      · next rows => exact absurd rfl (h rows)
                      · rfl) rest _
      · simp only [beq_iff_eq, ha, ite_false]

/-- The input is read from the sections of `inputSections`, and the functions of the encoders. -/
theorem readInputKinds_mapSections (f : String → List Sexp → List Sexp) (certificate : Sexp) :
    readInputKinds (mapSections f certificate) = readInputKinds certificate := by
  have h1 := sectionOf_mapSections f certificate (name := "input") rfl
  have h2 := sectionOf_mapSections f certificate (name := "simplifications") rfl
  have h3 := sectionOf_mapSections f certificate (name := "source-symbols") rfl
  have h4 := sectionOf_mapSections f certificate (name := "source-definitions") rfl
  have hi : Inox.Input.instInput (mapSections f certificate) = Inox.Input.instInput certificate := by
    simp only [Inox.Input.instInput, h1, h2, h3, h4, encoderSymbols_mapSections]
  unfold readInputKinds readInputKindsRaw inputDeclared inputUnints inputDefinitions inputSymbols inputOf
    inputCertificate
  rw [hi]

/-- The names of datatypes, of their constructors and of their fields, with those that stand for
them. -/
abbrev Renaming := Std.HashMap String String

/-- The name that stands for `a` in the end. -/
partial def Renaming.at (ren : Renaming) (a : String) : String := match ren[a]? with
  | some b => ren.at b
  | none => a

/-- `t` with its symbols renamed by `ren`, without the declarations of the datatypes that it
renames. -/
partial def renameSexp (ren : Renaming) : Sexp → Sexp
  | .atom a => .atom (ren.at a)
  | .expr [.atom "declare-datatypes", .expr heads, .expr bodies] =>
    let kept := (heads.zip bodies).filter fun
      | (.expr (.atom name :: _), _) => !ren.contains name
      | _ => true
    .expr [.atom "declare-datatypes", .expr (kept.map Prod.fst),
      .expr (kept.map fun p => renameSexp ren p.2)]
  | .expr items => .expr (items.map (renameSexp ren))

/-- Whether a command declares no datatype, as `renameSexp` leaves those of renamed ones. -/
def noDatatypes : Sexp → Bool
  | .expr [.atom "declare-datatypes", .expr [], _] => true
  | _ => false

/-- `renameSexp`, without the commands that declare no datatype any more, at any depth. -/
partial def dropEmpty : Sexp → Sexp
  | .expr items => .expr ((items.filter (!noDatatypes ·)).map dropEmpty)
  | t => t

/-- The datatypes that the commands declare, of one constructor and without parameters, with this
constructor, its fields and their sorts. -/
def oneCtorDatatypes (commands : List Sexp) : List (String × String × List (String × Sexp)) :=
  commands.flatMap fun
    | .expr [.atom "declare-datatypes", .expr heads, .expr bodies] =>
      (heads.zip bodies).filterMap fun
        | (.expr [.atom name, .atom "0"], .expr [.expr (.atom c :: fs)]) => do
          let fs ← fs.mapM fun
            | .expr [.atom f, T] => some (f, T)
            | _ => none
          some (name, c, fs)
        | _ => none
    | _ => []

/-- One round of `tupleRenaming`: the datatypes of `ds` whose fields are of the sorts of those of an
earlier one, up to `ren`, are renamed to it. -/
def shareRound (ds : List (String × String × List (String × Sexp))) (ren : Renaming) : Renaming :=
  (ds.foldl (init := (ren, ([] : List (List Sexp × String × String × List String))))
    fun (ren, seen) (name, c, fs) =>
      if ren.contains name then (ren, seen) else
      let sorts := fs.map fun p => renameSexp ren p.2
      match seen.lookup sorts with
      | some (name', c', fs') =>
        (ren.insertMany ((name, name') :: (c, c') :: (fs.map Prod.fst).zip fs'), seen)
      | none => (ren, (sorts, name, c, fs.map Prod.fst) :: seen)).1

/-- The renamings of the datatypes of tuples to the first one of the same sorts, up to these
renamings: a round makes the sorts of others the same where it renames those of their
components. -/
def tupleRenaming (certificate : Sexp) : Renaming :=
  let names := Std.HashSet.ofList (tupleNames certificate)
  let ds := (oneCtorDatatypes (sectionOf certificate "script")).filter fun d => names.contains d.1
  let rec go : Nat → Renaming → Renaming
    | 0, ren => ren
    | n + 1, ren =>
      let ren' := shareRound ds ren
      if ren'.size == ren.size then ren else go n ren'
  go ds.length {}

/-- `certificate` with one datatype for the types of tuples whose components are of the same
sorts. -/
def shareTuples (certificate : Sexp) : Sexp :=
  let ren := tupleRenaming certificate
  mapSections (if ren.isEmpty then fun _ => id else fun _ items =>
    ((items.map (renameSexp ren)).filter (!noDatatypes ·)).map dropEmpty) certificate

/-- The input that a certificate reads is that of `shareTuples` of it. -/
theorem readInput_shareTuples (certificate : Sexp) (sk gd ps : Bool) :
    readInput (shareTuples certificate) sk gd ps = readInput certificate sk gd ps := by
  unfold readInput shareTuples
  rw [readInputKinds_mapSections]

end Inox.Certify
