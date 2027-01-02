/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Cpc.SmtTranslate

@[expose] public section

/-!
# Sorts without the reals

The reals of Logos have irrational numbers, those of Inox don't. So the values of a sort with reals inside may be
ones that Inox hasn't (`smtNoReal`), which the steps of a certificate mustn't take for counterexamples.
-/

namespace Inox.Bridge

open SmtEval Smtm

mutual
/-- A sort without the reals, in its sets and maps and in the fields of its datatypes: the sort of
a type of `QBindTy` each of whose SMT values is that of a value of Inox
(`QBindTy.value_of_typeof`). -/
def smtNoReal : SmtType → Bool
  | .Real => false
  | .Set A => smtNoReal A
  | .Map A B => smtNoReal A && smtNoReal B
  | .Datatype _ dd => ddNoReal dd
  | _ => true
/-- The datatypes of a declaration have no reals in their fields. A reference to a datatype of the
declaration (`TypeRef`) passes: the declaration is read whole. -/
def ddNoReal : SmtDatatypeDecl → Bool
  | .nil => true
  | .cons _ d dd => dtNoReal d && ddNoReal dd
/-- The constructors of a datatype have no reals in their fields. -/
def dtNoReal : SmtDatatype → Bool
  | .null => true
  | .sum c d => dtcNoReal c && dtNoReal d
/-- The fields of a constructor have no reals. -/
def dtcNoReal : SmtDatatypeCons → Bool
  | .unit => true
  | .cons T c => smtNoReal T && dtcNoReal c
end

end Inox.Bridge

namespace Inox.Rules

/-- The name of the function symbols that tell the values of Inox from the others of a sort (`valAt`). -/
def valName : SmtEval.native_String := SmtEval.native_string_lit "@dval"

end Inox.Rules
