module

public import Inox.Joined.LamTR
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The type check under a substitution of the type parameters

`tcE` of an expression at the substitution `[]` (its type parameters left as `TypeParameter`) and at
a substitution `σ`, under any instances of the types that the program declares (`GTSig`): the second
type is the image of the first under `σ`, up to erasure (`tcE_subst`).

What it takes:
- the types of the variables of the two contexts agree through `σ`, up to erasure;
- the uninterpreted functions have declared types, which their interpretations have (`SigsOk`);
- the result types of the functions that the expression calls, and the types of the fields that it
  selects, mention only their own type parameters and those that `σ` doesn't bind (`OpsFit`). The
  uninterpreted sorts of an input are type parameters that no function binds: the types of a program
  may mention them wherever `σ` is the type arguments of a function, as `closedTC` checks. The type
  bindings of any closure may bind them, so there the expression may only call functions and select fields
  whose types don't (`opsE` with `fnFits`, `sigFits` and `selFits`).

No check has to carry over: both typings are given, so only their types have to match.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The image of a type under `σ`, without refinements. -/
def img (σ : List (Id × Ty)) (T : Ty) : Ty := erase (esubst (fun y => σ.lookup y) T)

theorem esubst_nil0 (T : Ty) : esubst (fun x => List.lookup x []) T = erase T :=
  Inox.Local.tsubst_noS _

section Img
variable (σ : List (Id × Ty))

theorem img_erase (t : Ty) : img σ (erase t) = img σ t := by simp only [img, esubst, erase_erase]

theorem erase_img (t : Ty) : erase (img σ t) = img σ t := erase_erase _

theorem imgs_eq : ∀ us : List Ty,
    erase_all (Inox.Local.tsubsts (fun y => σ.lookup y) (erase_all us)) = us.map (img σ)
  | [] => rfl
  | u :: us => by
    simp only [erase_all, Inox.Local.tsubsts, List.map_cons, imgs_eq us]; rfl

@[simp] theorem img_int : img σ .IntegerType = .IntegerType := rfl
@[simp] theorem img_bool : img σ .BooleanType = .BooleanType := rfl
@[simp] theorem img_unit : img σ .UnitType = .UnitType := rfl
@[simp] theorem img_char : img σ .CharType = .CharType := rfl
@[simp] theorem img_real : img σ .RealType = .RealType := rfl
@[simp] theorem img_string : img σ .StringType = .StringType := rfl
@[simp] theorem img_rm : img σ .RoundingModeType = .RoundingModeType := rfl
@[simp] theorem img_prop : img σ .PropType = .PropType := rfl
@[simp] theorem img_bv (s : Bool) (w : Int) : img σ (.BVType s w) = .BVType s w := rfl
@[simp] theorem img_fp (e m : Int) : img σ (.FPType e m) = .FPType e m := rfl
@[simp] theorem img_set (t : Ty) : img σ (.SetType t) = .SetType (img σ t) := rfl
@[simp] theorem img_bag (t : Ty) : img σ (.BagType t) = .BagType (img σ t) := rfl
@[simp] theorem img_map (t u : Ty) : img σ (.MapType t u) = .MapType (img σ t) (img σ u) := rfl
@[simp] theorem img_tuple (ts : List Ty) : img σ (.TupleType ts) = .TupleType (ts.map (img σ)) := by
  show erase (Ty.TupleType (Inox.Local.tsubsts _ (erase_all ts))) = _
  simp only [erase, imgs_eq]
@[simp] theorem img_fun (ts : List Ty) (u : Ty) :
    img σ (.FunctionType ts u) = .FunctionType (ts.map (img σ)) (img σ u) := by
  show erase (Ty.FunctionType (Inox.Local.tsubsts _ (erase_all ts)) (Inox.Local.tsubst _ (erase u))) = _
  simp only [erase, imgs_eq]; rfl
@[simp] theorem img_adt (s : Id) (ts : List Ty) : img σ (.ADTType s ts) = .ADTType s (ts.map (img σ)) := by
  show erase (Ty.ADTType s (Inox.Local.tsubsts _ (erase_all ts))) = _
  simp only [erase, imgs_eq]

/-- An annotation at `[]` and at `σ`. -/
theorem ann_one (t : Ty) :
    erase (esubst (fun x => σ.lookup x) t) = img σ (erase (esubst (fun x => List.lookup x []) t)) := by
  rw [img_erase, esubst_nil0, img_erase]; rfl

theorem ann_map (ts : List Ty) :
    erase_all (ts.map (esubst fun x => σ.lookup x)) =
      (erase_all (ts.map (esubst fun x => List.lookup x []))).map (img σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, List.map_cons, erase_all, erase_all, ih, ann_one]; rfl

end Img

/-! ## Closed types -/

mutual
/-- The type has no refinements or dependent types, and `p` holds of its type parameters. -/
def tpIn (p : Id → Bool) : Ty → Bool
  | .TypeParameter x => p x
  | .TupleType ts => tpInL p ts
  | .SetType u | .BagType u => tpIn p u
  | .MapType u w => tpIn p u && tpIn p w
  | .FunctionType ts u => tpInL p ts && tpIn p u
  | .ADTType _ ts => tpInL p ts
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
/-- `tpIn` of each type. -/
def tpInL (p : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => tpIn p t && tpInL p ts
end

mutual
theorem tpIn_mono {p q : Id → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ t : Ty, tpIn p t = true → tpIn q t = true
  | .TypeParameter x, ht => h x ht
  | .TupleType ts, ht | .ADTType _ ts, ht => by
    simp only [tpIn] at ht ⊢; exact tpInL_mono h ts ht
  | .SetType u, ht | .BagType u, ht => by simp only [tpIn] at ht ⊢; exact tpIn_mono h u ht
  | .MapType u w, ht => by
    simp only [tpIn, Bool.and_eq_true] at ht ⊢; exact ⟨tpIn_mono h u ht.1, tpIn_mono h w ht.2⟩
  | .FunctionType ts u, ht => by
    simp only [tpIn, Bool.and_eq_true] at ht ⊢; exact ⟨tpInL_mono h ts ht.1, tpIn_mono h u ht.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .RefinementType _ _ _, ht | .PiType _ _, ht | .SigmaType _ _, ht => by simp [tpIn] at ht
theorem tpInL_mono {p q : Id → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ ts : List Ty, tpInL p ts = true → tpInL q ts = true
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [tpInL, Bool.and_eq_true] at ht ⊢; exact ⟨tpIn_mono h t ht.1, tpInL_mono h ts ht.2⟩
end

/-- The type has no refinements or dependent types, and its type parameters are among `xs`. -/
abbrev tpClosed (xs : List Id) (T : Ty) : Bool := tpIn (fun x => xs.contains x) T

/-- The type has no refinements or dependent types, and `σ` doesn't bind its type parameters outside of
`xs`. -/
abbrev tpFits (σ : List (Id × Ty)) (xs : List Id) (T : Ty) : Bool :=
  tpIn (fun x => xs.contains x || (σ.lookup x).isNone) T

theorem tpFits_of_closed (σ : List (Id × Ty)) {xs : List Id} {T : Ty} (h : tpClosed xs T = true) :
    tpFits σ xs T = true :=
  tpIn_mono (fun x hx => by rw [hx, Bool.true_or]) T h

theorem lookup_zip_map (f : Ty → Ty) : ∀ (xs : List Id) (K : List Ty) (x : Id),
    (xs.zip (K.map f)).lookup x = ((xs.zip K).lookup x).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: xs, k :: K, x => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_zip_map f xs K x

theorem lookup_zip_isSome : ∀ {xs : List Id} {K : List Ty} {x : Id}, xs.length = K.length →
    xs.contains x = true → ∃ k, (xs.zip K).lookup x = some k
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _ => by simp at hl
  | y :: xs, k :: K, x, hl, h => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    split
    · exact ⟨k, rfl⟩
    · rename_i hxy
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have : xs.contains x = true := by
        simp only [List.contains_cons, Bool.or_eq_true] at h
        rcases h with h | h
        · rw [h] at hxy; cases hxy
        · exact h
      exact lookup_zip_isSome hl this

section Comp
variable (σ : List (Id × Ty)) (xs : List Id) (K : List Ty) (hl : xs.length = K.length)
include hl

set_option linter.unusedSectionVars false in
mutual
/-- Substituting the images of the type arguments is substituting them and then `σ`, for a type
that mentions only the type parameters and those that `σ` doesn't bind. -/
theorem comp : ∀ t : Ty, tpFits σ xs t = true →
    erase (Inox.Local.tsubst (fun x => (xs.zip (K.map (img σ))).lookup x) t) =
      img σ (Inox.Local.tsubst (fun x => (xs.zip K).lookup x) t)
  | .TypeParameter x, h => by
    simp only [tpFits, tpIn, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    cases hk : (xs.zip K).lookup x with
    | some k => simp only [Inox.Local.tsubst, lookup_zip_map, hk, Option.map_some, erase_img]
    | none =>
      have hn : σ.lookup x = none := by
        rcases h with h | h
        · obtain ⟨k, hk'⟩ := lookup_zip_isSome hl h
          rw [hk] at hk'; cases hk'
        · exact h
      simp only [Inox.Local.tsubst, lookup_zip_map, hk, Option.map_none, img, esubst, erase, hn]
  | .TupleType ts, h => by
    simp only [tpIn] at h
    simp only [Inox.Local.tsubst, erase, img_tuple, comps ts h]
  | .SetType u, h => by
    simp only [tpIn] at h
    simp only [Inox.Local.tsubst, erase, img_set, comp u h]
  | .BagType u, h => by
    simp only [tpIn] at h
    simp only [Inox.Local.tsubst, erase, img_bag, comp u h]
  | .MapType u w, h => by
    simp only [tpIn, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, erase, img_map, comp u h.1, comp w h.2]
  | .FunctionType ts u, h => by
    simp only [tpIn, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, erase, img_fun, comps ts h.1, comp u h.2]
  | .ADTType s ts, h => by
    simp only [tpIn] at h
    simp only [Inox.Local.tsubst, erase, img_adt, comps ts h]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [tpIn] at h
theorem comps : ∀ ts : List Ty, tpInL (fun x => xs.contains x || (σ.lookup x).isNone) ts = true →
    erase_all (Inox.Local.tsubsts (fun x => (xs.zip (K.map (img σ))).lookup x) ts) =
      (Inox.Local.tsubsts (fun x => (xs.zip K).lookup x) ts).map (img σ)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tpInL, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, erase_all, List.map_cons, comp t h.1, comps ts h.2]
end

end Comp

/-! ## The check of the program -/

/-- The type parameters of the functions of the program, which their type arguments bind. -/
def boundTps (P : Program) : List Id := (progFuns P).flatMap fun | .FunDef _ tparams _ _ _ _ => tparams

/-- The type parameters of `T` are among `xs`, or are bound by no function of the program: these are
uninterpreted sorts. -/
abbrev tpFree (P : Program) (xs : List Id) (T : Ty) : Bool :=
  tpIn (fun x => xs.contains x || !(boundTps P).contains x) T

/-- The result type of a function mentions only its type parameters and uninterpreted sorts. -/
def fnRClosed (P : Program) : FunDef → Bool
  | .FunDef _ tparams _ _ r _ => tpFree P tparams (erase r)

/-- The fields of a constructor mention only the type parameters of its sort and uninterpreted sorts. -/
def ctorClosedTC (P : Program) : Constructor → Bool
  | .Constructor _ s fs => match lookup_sort (pSs P) s with
    | .Ok (.Sort _ tparams _ _) => (param_types fs).all fun T => tpFree P tparams (erase T)
    | _ => true

/-- **The check of the program**: result types of functions and fields of constructors mention only
their own type parameters and uninterpreted sorts, which are type parameters that no function binds. -/
def closedTC (P : Program) : Bool :=
  (progFuns P).all (fnRClosed P) && (pCs P).all (ctorClosedTC P)

/-- What a program declares of an uninterpreted function: its type parameters, and the types of its
parameters and of its result. -/
abbrev USig : Type := Id → List Id × List Ty × Ty

/-- The interpretations of `P` have the types that `S` declares, at their type arguments, and the
result types that `S` declares mention only their own type parameters and uninterpreted sorts. -/
def SigsOk (P : Program) (S : USig) : Prop :=
  (∀ f, tpFree P (S f).1 (erase (S f).2.2) = true) ∧
    ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P →
      (S f).1.length = us.length ∧
        erase_all pts = erase_all ((S f).2.1.map (esubst fun x => ((S f).1.zip us).lookup x)) ∧
        erase r = erase (esubst (fun x => ((S f).1.zip us).lookup x) (S f).2.2)

theorem pTyOf_mem {sel : Id} : ∀ {fs : List Param} {T : Ty}, pTyOf sel fs = some T → T ∈ param_types fs
  | [], _, h => by simp [pTyOf] at h
  | .Param f U :: fs, T, h => by
    simp only [pTyOf] at h
    simp only [param_types, List.mem_cons]
    split at h
    · cases h; exact Or.inl rfl
    · exact Or.inr (pTyOf_mem h)

/-! ## What an expression calls and selects -/

mutual
/-- `dF` holds of the functions that `e` calls, `dU` of the uninterpreted ones and `dS` of the fields that
it selects, in the forms of `e` that `tcE` reads. -/
def opsE (dF dU dS : Id → Bool) (e : Expr) : Bool :=
  match e with
  | .Let _ v b | .Assume v b => opsE dF dU dS v && opsE dF dU dS b
  | .PropAssume _ b => opsE dF dU dS b
  | .And es | .Or es => opsL dF dU dS es
  | .IfExpr c t f => opsE dF dU dS c && opsE dF dU dS t && opsE dF dU dS f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => opsE dF dU dS a && opsE dF dU dS b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => opsE dF dU dS a && opsE dF dU dS b && opsE dF dU dS c
  | .FPFMA a b c d => opsE dF dU dS a && opsE dF dU dS b && opsE dF dU dS c && opsE dF dU dS d
  | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a => opsE dF dU dS a
  | .ADTSelector a sel => dS sel && opsE dF dU dS a
  | .Tuple es | .FiniteSet es _ => opsL dF dU dS es
  | .FiniteBag ps _ => opsP dF dU dS ps
  | .FiniteMap ps d _ _ => opsP dF dU dS ps && opsE dF dU dS d
  | .ADT _ _ args => opsL dF dU dS args
  | .FunctionInvocation g _ args => dF g && opsL dF dU dS args
  | .Lambda _ b => opsE dF dU dS b
  | .Application f args => opsE dF dU dS f && opsL dF dU dS args
  | .UninterpretedCall f _ args => dU f && opsL dF dU dS args
  | _ => true
/-- `opsE` of each expression. -/
def opsL (dF dU dS : Id → Bool) (es : List Expr) : Bool :=
  match es with
  | [] => true
  | e :: rest => opsE dF dU dS e && opsL dF dU dS rest
/-- `opsE` of each expression of each pair. -/
def opsP (dF dU dS : Id → Bool) (es : List ExprPair) : Bool :=
  match es with
  | [] => true
  | .ExprPair a b :: rest => opsE dF dU dS a && opsE dF dU dS b && opsP dF dU dS rest
end

mutual
theorem opsE_mono {dF dU dS dF' dU' dS' : Id → Bool} (hF : ∀ x, dF x = true → dF' x = true)
    (hU : ∀ x, dU x = true → dU' x = true) (hS : ∀ x, dS x = true → dS' x = true) :
    ∀ e : Expr, opsE dF dU dS e = true → opsE dF' dU' dS' e = true := by
  intro e h
  cases e <;> simp only [opsE, Bool.and_eq_true] at h ⊢ <;> (repeat' apply And.intro) <;>
    first
      | apply opsE_mono hF hU hS; simp only [h]
      | apply opsL_mono hF hU hS; simp only [h]
      | apply opsP_mono hF hU hS; simp only [h]
      | exact hF _ h.1
      | exact hU _ h.1
      | exact hS _ h.1
theorem opsL_mono {dF dU dS dF' dU' dS' : Id → Bool} (hF : ∀ x, dF x = true → dF' x = true)
    (hU : ∀ x, dU x = true → dU' x = true) (hS : ∀ x, dS x = true → dS' x = true) :
    ∀ es : List Expr, opsL dF dU dS es = true → opsL dF' dU' dS' es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [opsL, Bool.and_eq_true] at h ⊢
    exact ⟨opsE_mono hF hU hS e h.1, opsL_mono hF hU hS es h.2⟩
theorem opsP_mono {dF dU dS dF' dU' dS' : Id → Bool} (hF : ∀ x, dF x = true → dF' x = true)
    (hU : ∀ x, dU x = true → dU' x = true) (hS : ∀ x, dS x = true → dS' x = true) :
    ∀ es : List ExprPair, opsP dF dU dS es = true → opsP dF' dU' dS' es = true
  | [], _ => rfl
  | .ExprPair a b :: es, h => by
    simp only [opsP, Bool.and_eq_true] at h ⊢
    exact ⟨⟨opsE_mono hF hU hS a h.1.1, opsE_mono hF hU hS b h.1.2⟩, opsP_mono hF hU hS es h.2⟩
end

/-- The result types of the functions that `dF` and `dU` hold of, and the types of the fields that `dS` holds
of, mention only their own type parameters and those that `σ` doesn't bind. -/
structure OpsFit (P : Program) (S : USig) (σ : List (Id × Ty)) (dF dU dS : Id → Bool) : Prop where
  fn : ∀ {g nm tparams ids pts r body}, dF g = true →
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) → tpFits σ tparams (erase r) = true
  unint : ∀ f, dU f = true → tpFits σ (S f).1 (erase (S f).2.2) = true
  sel : ∀ {sel c s fs n tparams inv eq T}, dS sel = true → Constructor.Constructor c s fs ∈ pCs P →
    lookup_sort (pSs P) s = .Ok (.Sort n tparams inv eq) → pTyOf sel fs = some T →
      tpFits σ tparams (erase T) = true

/-- The result type of the function `g` mentions only its own type parameters. -/
def fnFits (P : Program) (g : Id) : Bool :=
  match lookup_fun (progFuns P) g with
  | .Ok (.FunDef _ tparams _ _ r _) => tpClosed tparams (erase r)
  | _ => true

/-- The result type of the uninterpreted function `f` mentions only its own type parameters. -/
def sigFits (S : USig) (f : Id) : Bool := tpClosed (S f).1 (erase (S f).2.2)

/-- The types of the fields `sel` mention only the type parameters of their sorts. -/
def selFits (P : Program) (sel : Id) : Bool :=
  (pCs P).all fun | .Constructor _ s fs => match lookup_sort (pSs P) s, pTyOf sel fs with
    | .Ok (.Sort _ tparams _ _), some T => tpClosed tparams (erase T)
    | _, _ => true

/-- Any `σ` fits what mentions only its own type parameters. -/
theorem opsFit_closed (P : Program) (S : USig) (σ : List (Id × Ty)) :
    OpsFit P S σ (fnFits P) (sigFits S) (selFits P) where
  fn h hl := by simp only [fnFits, hl] at h; exact tpFits_of_closed σ h
  unint _ h := tpFits_of_closed σ h
  sel h hm hl hp := by
    have := List.all_eq_true.1 h _ hm
    simp only [hl, hp] at this
    exact tpFits_of_closed σ this

theorem tpFits_of_free {P : Program} {σ : List (Id × Ty)}
    (hσ : ∀ x, (σ.lookup x).isSome = true → (boundTps P).contains x = true) {xs : List Id} {T : Ty}
    (h : tpFree P xs T = true) : tpFits σ xs T = true :=
  tpIn_mono (fun x hx => by
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hx ⊢
    refine hx.imp id fun hx => ?_
    cases hs : σ.lookup x with
    | none => rfl
    | some _ => rw [hσ x (by rw [hs]; rfl)] at hx; cases hx) T h

theorem lookup_fun_mem' : ∀ {fs : List FunDef} {g : Id} {fd : FunDef}, lookup_fun fs g = .Ok fd → fd ∈ fs
  | [], _, _, h => by simp [lookup_fun] at h
  | .FunDef g' _ _ _ _ _ :: fs, g, fd, h => by
    simp only [lookup_fun] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_fun_mem' h)

/-- A `σ` that binds only the type parameters of functions fits every function and field of a program of
closed types. -/
theorem opsFit_free {P : Program} {S : USig} {σ : List (Id × Ty)}
    (hσ : ∀ x, (σ.lookup x).isSome = true → (boundTps P).contains x = true) (hcl : closedTC P = true)
    (hS : SigsOk P S) : OpsFit P S σ (fun _ => true) (fun _ => true) (fun _ => true) := by
  simp only [closedTC, Bool.and_eq_true, List.all_eq_true] at hcl
  exact {
    fn := fun _ hl => tpFits_of_free hσ (hcl.1 _ (lookup_fun_mem' hl))
    unint := fun f _ => tpFits_of_free hσ (hS.1 f)
    sel := fun _ hm hl hp => by
      have := hcl.2 _ hm
      simp only [ctorClosedTC, hl, List.all_eq_true] at this
      exact tpFits_of_free hσ (this _ (pTyOf_mem hp)) }

mutual
theorem opsE_true : ∀ e : Expr, opsE (fun _ => true) (fun _ => true) (fun _ => true) e = true := by
  intro e; cases e <;> simp [opsE, opsE_true, opsL_true, opsP_true]
theorem opsL_true : ∀ es : List Expr, opsL (fun _ => true) (fun _ => true) (fun _ => true) es = true
  | [] => rfl
  | e :: es => by simp [opsL, opsE_true e, opsL_true es]
theorem opsP_true : ∀ es : List ExprPair, opsP (fun _ => true) (fun _ => true) (fun _ => true) es = true
  | [] => rfl
  | .ExprPair a b :: es => by simp [opsP, opsE_true a, opsE_true b, opsP_true es]
end

/-- The instances of `GT` have the types that the functions of `P`, or `S` for uninterpreted ones,
declare, at their type arguments. Unlike `GTOk`, this doesn't ask that the bodies type check at these
instances: type checks read the types of the instances alone, so generic bodies are typed with the
instances that they call, even those that no interpretation is at, or that call others without end. -/
def GTSig (P : Program) (S : USig) (GT : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ GT, match q.1 with
    | .DefinedFun g => ∃ nm tparams ids pts r body,
        lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) ∧
          tparams.length = q.2.1.length ∧
          erase_all q.2.2.1 = erase_all (pts.map (esubst fun x => (tparams.zip q.2.1).lookup x)) ∧
          erase q.2.2.2 = erase (esubst (fun x => (tparams.zip q.2.1).lookup x) r)
    | .UninterpretedFun f => (S f).1.length = q.2.1.length ∧
        erase_all q.2.2.1 = erase_all ((S f).2.1.map (esubst fun x => ((S f).1.zip q.2.1).lookup x)) ∧
          erase q.2.2.2 = erase (esubst (fun x => ((S f).1.zip q.2.1).lookup x) (S f).2.2)
    | .Assumption .. => q.2.2 = ([], .BooleanType)

theorem GTSig.asm {P : Program} {S : USig} {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : GTSig P S GT) {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {p : Expr}
    {σ Γ : List (Id × Ty)} (hk : q.1 = .Assumption p σ Γ) : q.2.2 = ([], .BooleanType) := by
  have := h q hq
  rwa [hk] at this

theorem GTSig.fn {P : Program} {S : USig} {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : GTSig P S GT) {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id}
    (hg : q.1 = .DefinedFun g) : ∃ nm tparams ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) ∧
        tparams.length = q.2.1.length ∧
        erase_all q.2.2.1 = erase_all (pts.map (esubst fun x => (tparams.zip q.2.1).lookup x)) ∧
        erase q.2.2.2 = erase (esubst (fun x => (tparams.zip q.2.1).lookup x) r) := by
  have := h q hq
  rwa [hg] at this

theorem GTSig.unint {P : Program} {S : USig} {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : GTSig P S GT) {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {f : Id}
    (hf : q.1 = .UninterpretedFun f) : (S f).1.length = q.2.1.length ∧
      erase_all q.2.2.1 = erase_all ((S f).2.1.map (esubst fun x => ((S f).1.zip q.2.1).lookup x)) ∧
        erase q.2.2.2 = erase (esubst (fun x => ((S f).1.zip q.2.1).lookup x) (S f).2.2) := by
  have := h q hq
  rwa [hf] at this

theorem gtSig_nil {P : Program} {S : USig} : GTSig P S [] := fun q hq => by cases hq

theorem GTSig.append {P : Program} {S : USig} {GT GT' : List (Callee × List Ty × List Ty × Ty)}
    (h : GTSig P S GT) (h' : GTSig P S GT') : GTSig P S (GT ++ GT') := fun q hq =>
  (List.mem_append.1 hq).elim (h q) (h' q)

theorem lookup_interpretation_spec : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {f' : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr},
    lookup_interpretation is f tps = .Ok (.Interpretation f' us qs pts r body) →
      f' = f ∧ us = tps ∧ Interpretation.Interpretation f' us qs pts r body ∈ is
  | [], _, _, _, _, _, _, _, _, h => by simp [lookup_interpretation] at h
  | .Interpretation g us ps pts r b :: is, f, tps, _, _, _, _, _, _, h => by
    rw [lookup_interpretation] at h
    split at h
    · next hc => cases h; exact ⟨hc.1.symm, hc.2.symm, List.mem_cons_self⟩
    · obtain ⟨h1, h2, h3⟩ := lookup_interpretation_spec h
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩

theorem erases_esubst_zip (xs : List Id) (us pts : List Ty) :
    erase_all (pts.map (esubst fun x => (xs.zip us).lookup x)) =
      erase_all (pts.map (esubst fun x => (xs.zip (erase_all us)).lookup x)) := by
  induction pts with
  | nil => rfl
  | cons p pts ih =>
    simp only [List.map_cons, erase_all, ih, List.cons.injEq, and_true]
    rw [esubst, esubst, erase_tsubst_zip xs us (erase p)]

/-- Instances whose bodies type check have the types that the program declares. -/
theorem GTOk.sig {P : Program} {S : USig} (hS : SigsOk P S)
    {GT : List (Callee × List Ty × List Ty × Ty)} (h : GTOk P GT) : GTSig P S GT := by
  intro q hq
  rcases hk : q.1 with g | f | _ <;> simp only
  · obtain ⟨nm, tparams, ids, pts, r, body, hl, -, ⟨h1, h2, -, h3⟩, -⟩ := h.fn hq hk
    exact ⟨nm, tparams, ids, pts, r, body, hl, h3, h1, h2⟩
  · obtain ⟨-, f', us, ps, pts, r, body, hl, -, ⟨h1, h2⟩, -⟩ := h.unint hq hk
    obtain ⟨rfl, rfl, hm⟩ := lookup_interpretation_spec hl
    obtain ⟨e0, e1, e2⟩ := hS.2 _ _ _ _ _ _ hm
    refine ⟨by rw [e0, erase_all_len], ?_, ?_⟩
    · rw [h1, e1, ← erases_esubst_zip]
    · rw [h2, e2, esubst, esubst, ← erase_tsubst_zip]
  · obtain ⟨k, tps, Ts, U⟩ := q
    subst hk
    obtain ⟨⟨-, rfl, rfl⟩, -⟩ := h _ hq
    rfl

theorem findK_spec {GT : List (Callee × List Ty × List Ty × Ty)} {k : Callee} {K : List Ty}
    {r : List Ty × Ty} (h : findK GT k K = some r) :
    ∃ q ∈ GT, q.1 = k ∧ erase_all q.2.1 = K ∧ q.2.2 = r := by
  unfold findK at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hq
  have hp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨q, hm, hp.1, ebeqs_sound hp.2, rfl⟩

section Inst
variable {P : Program} {S : USig} {GT0 GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}

theorem erase_esubst_zip' (xs : List Id) (us : List Ty) (r : Ty) :
    erase (esubst (fun x => (xs.zip us).lookup x) r) =
      erase (Inox.Local.tsubst (fun x => (xs.zip (erase_all us)).lookup x) (erase r)) :=
  erase_tsubst_zip xs us (erase r)

/-- The result types of the instances of a function at type arguments and at their images. -/
theorem inst_rel (hGT0 : GTSig P S GT0) (hGT : GTSig P S GT) {dF dU dS : Id → Bool}
    (hO : OpsFit P S σ dF dU dS) {g : Id} (hg : dF g = true) {tps : List Ty}
    {Ts0 Ts : List Ty} {U0 U : Ty}
    (h0 : findInst GT0 g (erase_all (tps.map (esubst fun x => List.lookup x []))) = some (Ts0, U0))
    (h : findInst GT g (erase_all (tps.map (esubst fun x => σ.lookup x))) = some (Ts, U)) :
    erase U = img σ (erase U0) := by
  obtain ⟨q0, hq0, k0, K0, r0⟩ := findK_spec h0
  obtain ⟨q, hq, k, K, r⟩ := findK_spec h
  obtain ⟨nm, tparams, ids, pts, rr, body, hl, len0, -, e0⟩ := hGT0.fn hq0 k0
  obtain ⟨nm', tparams', ids', pts', rr', body', hl', len, -, e⟩ := hGT.fn hq k
  rw [hl] at hl'
  simp only [Result.Ok.injEq, FunDef.FunDef.injEq] at hl'
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hl'
  have hc := hO.fn hg hl
  rw [r] at e; rw [r0] at e0
  simp only at e e0
  have hlen : tparams.length = (erase_all (tps.map (esubst fun x => List.lookup x []))).length := by
    rw [← K0, erase_all_len]; exact len0
  have h1 : erase U = img σ (Inox.Local.tsubst
      (fun x => (tparams.zip (erase_all (tps.map (esubst fun x => List.lookup x [])))).lookup x) (erase rr)) := by
    rw [e, erase_esubst_zip', K, ann_map, comp σ tparams _ hlen _ hc]
  have h2 : img σ (erase U0) = img σ (Inox.Local.tsubst
      (fun x => (tparams.zip (erase_all (tps.map (esubst fun x => List.lookup x [])))).lookup x) (erase rr)) := by
    rw [e0, erase_esubst_zip', img_erase, K0]
  exact h1.trans h2.symm

end Inst


/-! ## Uninterpreted calls, selectors and contexts -/

section More
variable {P : Program} {S : USig} {GT0 GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}

theorem interp_rel (hGT0 : GTSig P S GT0) (hGT : GTSig P S GT) {dF dU dS : Id → Bool}
    (hO : OpsFit P S σ dF dU dS) {f : Id} (hf : dU f = true) {tps : List Ty}
    {Ts0 Ts : List Ty} {U0 U : Ty}
    (h0 : findInterp GT0 f (erase_all (tps.map (esubst fun x => List.lookup x []))) = some (Ts0, U0))
    (h : findInterp GT f (erase_all (tps.map (esubst fun x => σ.lookup x))) = some (Ts, U)) :
    erase U = img σ (erase U0) := by
  obtain ⟨q0, hq0, k0, K0, r0⟩ := findK_spec h0
  obtain ⟨q, hq, k, K, r⟩ := findK_spec h
  obtain ⟨len0, -, e0⟩ := hGT0.unint hq0 k0
  obtain ⟨-, -, e⟩ := hGT.unint hq k
  have hc := hO.unint f hf
  rw [r] at e; rw [r0] at e0
  simp only at e e0
  have hlen : (S f).1.length = (erase_all (tps.map (esubst fun x => List.lookup x []))).length := by
    rw [← K0, erase_all_len]; exact len0
  have h1 : erase U = img σ (Inox.Local.tsubst (fun x => ((S f).1.zip
      (erase_all (tps.map (esubst fun x => List.lookup x [])))).lookup x) (erase (S f).2.2)) := by
    rw [e, erase_esubst_zip', K, ann_map, comp σ (S f).1 _ hlen _ hc]
  have h2 : img σ (erase U0) = img σ (Inox.Local.tsubst (fun x => ((S f).1.zip
      (erase_all (tps.map (esubst fun x => List.lookup x [])))).lookup x) (erase (S f).2.2)) := by
    rw [e0, erase_esubst_zip', img_erase, K0]
  exact h1.trans h2.symm

theorem same_arity_len : ∀ {xs : List Id} {ts : List Ty}, same_arity xs ts = true → xs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [same_arity] at h
  | _ :: _, [], h => by simp [same_arity] at h
  | _ :: xs, _ :: ts, h => by
    simp only [same_arity] at h
    simp only [List.length_cons, same_arity_len h]

theorem same_arity_map (f : Ty → Ty) : ∀ (xs : List Id) (ts : List Ty),
    same_arity xs (ts.map f) = same_arity xs ts
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ts => by simp only [List.map_cons, same_arity]; exact same_arity_map f xs ts

theorem erase_all_map_img : ∀ ts : List Ty, erase_all (ts.map (img σ)) = ts.map (img σ)
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, erase_all, erase_img, erase_all_map_img ts]

/-- A field at the images of the type arguments of its sort. -/
theorem field_img {tparams : List Id} {tps : List Ty} (hl : tparams.length = tps.length) {T0 : Ty}
    (hc : tpFits σ tparams (erase T0) = true) :
    erase (esubst (fun x => (tparams.zip (tps.map (img σ))).lookup x) T0) =
      img σ (erase (esubst (fun x => (tparams.zip tps).lookup x) T0)) := by
  rw [erase_esubst_zip', erase_all_map_img, comp σ tparams tps hl _ hc, img_erase]; rfl

theorem filterMap_img {ss : List ADTSort} {sel : Id} {s n : Id} {tparams : List Id} {inv eq : Option Id}
    (hls : lookup_sort ss s = .Ok (.Sort n tparams inv eq)) {tps : List Ty}
    (hl : tparams.length = tps.length) : ∀ cs : List Constructor,
    (∀ {c s fs n tparams inv eq T}, Constructor.Constructor c s fs ∈ cs →
      lookup_sort ss s = .Ok (.Sort n tparams inv eq) → pTyOf sel fs = some T →
        tpFits σ tparams (erase T) = true) →
    cs.filterMap (fun k => match k with
        | .Constructor _ s' fs => if s' == s then
            (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip (tps.map (img σ))).lookup x) T0))
          else none) =
      (cs.filterMap (fun k => match k with
        | .Constructor _ s' fs => if s' == s then
            (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip tps).lookup x) T0))
          else none)).map (img σ)
  | [], _ => rfl
  | .Constructor c s' fs :: cs, h => by
    have ih := filterMap_img (sel := sel) hls hl cs (fun hm => h (List.mem_cons_of_mem _ hm))
    simp only [List.filterMap_cons]
    by_cases hs : (s' == s) = true
    · have : s' = s := by simpa using hs
      subst this
      cases hp : pTyOf sel fs with
      | none => simp only [hs, ite_true, Option.map_none, ih]
      | some T0 =>
        simp only [hs, ite_true, Option.map_some, ih, List.map_cons,
          field_img hl (h List.mem_cons_self hls hp)]
    · simp only [hs, ih, Bool.false_eq_true, ite_false]

theorem head_rel (f : Ty → Ty) : ∀ {L : List Ty} {T0 T : Ty},
    (match L with
      | T :: rest => if rest.all (fun U => ebeq U T) then some T else none
      | [] => none) = some T0 →
    (match L.map f with
      | T :: rest => if rest.all (fun U => ebeq U T) then some T else none
      | [] => none) = some T → T = f T0
  | [], _, _, h0, _ => by simp at h0
  | a :: rest, T0, T, h0, h => by
    simp only [List.map_cons] at h
    have e0 : a = T0 := by
      by_cases hc : (rest.all fun U => ebeq U a) = true <;> simp_all
    have e1 : f a = T := by
      by_cases hc : ((rest.map f).all fun U => ebeq U (f a)) = true <;> simp_all
    rw [← e0, ← e1]

/-- The type of a field at the images of the type arguments. -/
theorem selTy_rel {cs : List Constructor} {ss : List ADTSort} {s sel : Id}
    (hcs : ∀ {c s fs n tparams inv eq T}, Constructor.Constructor c s fs ∈ cs →
      lookup_sort ss s = .Ok (.Sort n tparams inv eq) → pTyOf sel fs = some T →
        tpFits σ tparams (erase T) = true)
    {tps : List Ty} {T0 T : Ty} (h0 : selTy cs ss s tps sel = some T0)
    (h : selTy cs ss s (tps.map (img σ)) sel = some T) : T = img σ T0 := by
  unfold selTy at h0 h
  cases hls : lookup_sort ss s with
  | Ok srt =>
    obtain ⟨n, tparams, inv, eq⟩ := srt
    simp only [hls] at h0 h
    by_cases ha : same_arity tparams tps = true
    · have ha' : same_arity tparams (tps.map (img σ)) = true := by rw [same_arity_map]; exact ha
      simp only [ha, ha', ite_true] at h0 h
      rw [filterMap_img hls (same_arity_len ha) cs hcs] at h
      exact head_rel (img σ) h0 h
    · simp [ha] at h0
  | _ => simp only [hls] at h0; cases h0

/-- The types of the variables of two contexts agree through `σ`, up to erasure. -/
def CtxR (σ : List (Id × Ty)) (Γ0 Γ : List (Id × Ty)) : Prop :=
  ∀ x U0 U, ibVarTy Γ0 x = some U0 → ibVarTy Γ x = some U → erase U = img σ U0

theorem CtxR.cons {Γ0 Γ : List (Id × Ty)} (h : CtxR σ Γ0 Γ) (y : Id) {A B : Ty} (hB : erase B = img σ A) :
    CtxR σ ((y, A) :: Γ0) ((y, B) :: Γ) := by
  intro x U0 U h0 h1
  simp only [ibVarTy] at h0 h1
  by_cases hx : x = y
  · simp only [hx, ite_true, Option.some.injEq] at h0 h1
    subst h0; subst h1; exact hB
  · simp only [hx, ite_false] at h0 h1
    exact h x U0 U h0 h1

theorem CtxR.zip_append {Γ0 Γ : List (Id × Ty)} (h : CtxR σ Γ0 Γ) : ∀ (ids : List Id) (As : List Ty),
    CtxR σ (ids.zip As ++ Γ0) (ids.zip (As.map (img σ)) ++ Γ)
  | [], _ => by simpa using h
  | _ :: _, [] => by simpa using h
  | y :: ids, a :: As => by
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
    exact (CtxR.zip_append h ids As).cons y (erase_img σ a)

theorem sc1_some {o : Option Ty} {T : Ty} (h : sc1 o = some T) : o = some T := by
  cases o with
  | none => simp [sc1] at h
  | some u => simp only [sc1] at h; split at h <;> simp_all

theorem sc2_some {a b : Option Ty} {T : Ty} (h : sc2 a b = some T) : a = some T := by
  cases a with
  | none => simp [sc2] at h
  | some u => cases b with
    | none => simp [sc2] at h
    | some v => simp only [sc2] at h; split at h <;> simp_all

end More


/-! ## The two typings -/

theorem img_esubst (σ : List (Id × Ty)) (t : Ty) : erase (esubst (fun y => σ.lookup y) t) = img σ t := rfl

theorem img_esubsts (σ : List (Id × Ty)) : ∀ ts : List Ty,
    erase_all (ts.map (esubst fun y => σ.lookup y)) = ts.map (img σ)
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, erase_all, img_esubst, img_esubsts σ ts]

theorem img_nil (t : Ty) : img [] t = erase t := by
  simp only [img, esubst_nil0, erase_erase]

theorem esubst_none (t : Ty) : esubst (fun _ => none) t = erase t := esubst_nil0 t

theorem map_img_esubst_none (σ : List (Id × Ty)) : ∀ ts : List Ty,
    (erase_all (ts.map (esubst fun _ => none))).map (img σ) = ts.map (img σ)
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, erase_all, esubst_none, img_erase, map_img_esubst_none σ ts]

theorem ite_some_eq {c : Prop} [Decidable c] {a b : Ty} (h : (if c then some a else none) = some b) :
    a = b := by
  by_cases hc : c
  · simp only [hc, ite_true, Option.some.injEq] at h; exact h
  · simp only [hc, ite_false, reduceCtorEq] at h

theorem ite_sc1 {c : Prop} [Decidable c] {o : Option Ty} {b : Ty} (h : (if c then sc1 o else none) = some b) :
    o = some b := by
  by_cases hc : c
  · simp only [hc, ite_true] at h; exact sc1_some h
  · simp only [hc, ite_false, reduceCtorEq] at h

theorem img_comp_erase (σ : List (Id × Ty)) : img σ ∘ erase = img σ := funext (img_erase σ)

set_option hygiene false in
/-- `opsE` of a subexpression, from that of the expression. -/
local macro "ops" : tactic => `(tactic| (simp only [opsE, opsL, Bool.and_eq_true] at ho; simp only [ho]))

set_option hygiene false in
/-- Splits on the types of the subexpression `x` at `[]` and at `σ`, which `tcE_rel` relates. -/
local macro "rsub " x:term : tactic => `(tactic| (
  rcases hx0 : tcE (pCs P) (pSs P) GT0 [] Γ0 $x with _ | X0
  on_goal 1 => first
    | (simp [hx0, sc1, sc2, isTy] at h0; done)
    | (simp only [hx0] at h0; (repeat' split at h0) <;> simp_all [sc1, sc2, isTy])
  rcases hx : tcE (pCs P) (pSs P) GT σ Γ $x with _ | X
  on_goal 1 => first
    | (simp [hx, sc1, sc2, isTy] at h; done)
    | (simp only [hx] at h; (repeat' split at h) <;> simp_all [sc1, sc2, isTy])
  obtain rfl := tcE_rel hGT0 hGT hO $x Γ0 Γ X0 X (by ops) hC hx0 hx
  rw [hx0] at h0; rw [hx] at h))

set_option hygiene false in
/-- Splits on the types of the subexpressions `x` at `[]` and at `σ`, which `tcL_rel` relates. -/
local macro "rlist " x:term : tactic => `(tactic| (
  rcases hx0 : tcL (pCs P) (pSs P) GT0 [] Γ0 $x with _ | X0
  on_goal 1 => first
    | (simp [hx0] at h0; done)
    | (simp only [hx0] at h0; (repeat' split at h0) <;> simp_all)
  rcases hx : tcL (pCs P) (pSs P) GT σ Γ $x with _ | X
  on_goal 1 => first
    | (simp [hx] at h; done)
    | (simp only [hx] at h; (repeat' split at h) <;> simp_all)
  obtain rfl := tcL_rel hGT0 hGT hO $x Γ0 Γ X0 X (by ops) hC hx0 hx
  rw [hx0] at h0; rw [hx] at h))

set_option hygiene false in
/-- Closes a goal from the two typings, split on their conditions. -/
local macro "rfin" : tactic => `(tactic| (
  (try (obtain rfl := Option.some.inj (ite_sc1 h0)))
  (try (obtain rfl := Option.some.inj (ite_sc1 h)))
  (try simp only [sc1, sc2, isTy] at h0 h)
  (try (obtain rfl := ite_some_eq h0))
  (try (obtain rfl := ite_some_eq h))
  (repeat' split at h0) <;> (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.ite_none_right_eq_some] at h0) <;> (try casesm* _ ∧ _) <;>
    (try subst T0) <;>
    (try simp only [img_int, img_bool, img_unit, img_char, img_real, img_string, img_rm, img_prop, img_bv, img_fp, img_set, img_bag, img_map, img_tuple, img_fun, img_adt] at h) <;>
    (repeat' split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.ite_none_right_eq_some] at h) <;> (try casesm* _ ∧ _) <;>
    (try subst T) <;> (try subst_vars) <;>
    simp_all [img_esubst, img_esubsts, img_nil, img_erase, erase_img, img_comp_erase, List.map_map,
      esubst_none, map_img_esubst_none]))

variable {P : Program} {S : USig} {GT0 GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}

set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
mutual
/-- **The type check at `σ` of an expression typed at `[]`**: under instances of
the types that the program declares (`GTSig`), in contexts that agree through `σ`, the second type is the image of the first. -/
theorem tcE_rel (hGT0 : GTSig P S GT0) (hGT : GTSig P S GT) {dF dU dS : Id → Bool}
    (hO : OpsFit P S σ dF dU dS) :
    ∀ (e : Expr) (Γ0 Γ : List (Id × Ty)) (T0 T : Ty), opsE dF dU dS e = true → CtxR σ Γ0 Γ →
      tcE (pCs P) (pSs P) GT0 [] Γ0 e = some T0 → tcE (pCs P) (pSs P) GT σ Γ e = some T → T = img σ T0
  | .Assume a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .Variable x, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    obtain ⟨U0, hu0, rfl⟩ := Option.map_eq_some_iff.1 h0
    obtain ⟨U, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hC x U0 U hu0 hu, img_erase]
  | .Let y v b, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub v
    exact tcE_rel hGT0 hGT hO b _ _ T0 T (by ops) (hC.cons y (erase_img σ X0)) h0 h
  | .Application a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rlist a1
    rfin
  | .Lambda ps b, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    obtain ⟨B0, hb0, rfl⟩ := Option.map_eq_some_iff.1 (ite_none_some h0)
    obtain ⟨B, hb, rfl⟩ := Option.map_eq_some_iff.1 (ite_none_some h)
    rw [ann_map] at hb
    obtain rfl := tcE_rel hGT0 hGT hO b _ _ B0 B (by ops) (hC.zip_append _ _) hb0 hb
    rw [img_fun, ann_map]
  | .Forall a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .UninterpretedCall f tps args, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    (try simp only [List.lookup] at h0)
    rcases hf0 : findInterp GT0 f (erase_all (tps.map (esubst fun _ => none))) with _ | ⟨Ts0, U0⟩
    · simp [hf0] at h0
    rcases hf : findInterp GT f (erase_all (tps.map (esubst fun x => σ.lookup x))) with _ | ⟨Ts, U⟩
    · simp [hf] at h
    rw [hf0] at h0; rw [hf] at h
    have hT0 : T0 = erase U0 := by (repeat' split at h0) <;> simp_all
    have hT : T = erase U := by (repeat' split at h) <;> simp_all
    subst hT0 hT
    exact interp_rel hGT0 hGT hO (by ops) hf0 hf
  | .Error, Γ0, Γ, T0, T, ho, hC, h0, h => by simp [tcE] at h0
  | .FunctionInvocation g tps args, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    (try simp only [List.lookup] at h0)
    rcases hf0 : findInst GT0 g (erase_all (tps.map (esubst fun _ => none))) with _ | ⟨Ts0, U0⟩
    · simp [hf0] at h0
    rcases hf : findInst GT g (erase_all (tps.map (esubst fun x => σ.lookup x))) with _ | ⟨Ts, U⟩
    · simp [hf] at h
    rw [hf0] at h0; rw [hf] at h
    have hT0 : T0 = erase U0 := by (repeat' split at h0) <;> simp_all
    have hT : T = erase U := by (repeat' split at h) <;> simp_all
    subst hT0 hT
    exact inst_rel hGT0 hGT hO (by ops) hf0 hf
  | .IfExpr c t f, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub c
    simp only [isTy] at h0 h
    by_cases hb : ebeq X0 .BooleanType = true
    · obtain rfl := ebeq_sound hb
      have hbb : ebeq .BooleanType .BooleanType = true := rfl
      simp only [img_bool, hbb, ite_true] at h0 h
      by_cases het : isError t = true
      · simp only [het, ite_true] at h0 h
        exact tcE_rel hGT0 hGT hO f _ _ T0 T (by ops) hC h0 h
      · by_cases hef : isError f = true
        · simp only [het, hef, ite_true, Bool.false_eq_true, ite_false] at h0 h
          exact tcE_rel hGT0 hGT hO t _ _ T0 T (by ops) hC h0 h
        · simp only [het, hef, Bool.false_eq_true, ite_false] at h0 h
          rsub t
          rsub f
          rfin
    · simp only [hb, Bool.false_eq_true, ite_false] at h0; cases h0
  | .CharLiteral _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .BVLiteral _ _ _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .IntegerLiteral _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .FractionLiteral _ _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .FPLiteral _ _ _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .BooleanLiteral _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .StringLiteral _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .UnitLiteral, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .RoundNearestTiesToEven, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .RoundNearestTiesToAway, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .RoundTowardPositive, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .RoundTowardNegative, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .RoundTowardZero, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .ADT _ a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rlist a2
    rfin
  | .IsConstructor a0 _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .ADTSelector a sel, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a
    cases X0
    case ADTType s tps =>
      simp only [img_adt] at h0 h
      exact selTy_rel (hO.sel (by ops)) h0 h
    all_goals simp at h0
  | .Equals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .And a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rlist a0
    rfin
  | .Or a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rlist a0
    rfin
  | .Implies a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .Not a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .StringConcat a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .SubString a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .StringLength a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .Plus a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .Minus a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .UMinus a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .Times a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .Division a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .Remainder a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .Modulo a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .LessThan a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .GreaterThan a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .LessEquals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .GreaterEquals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BVNot a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .BVAnd a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BVOr a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BVXor a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BVShiftLeft a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BVAShiftRight a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BVLShiftRight a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BVNarrowingCast a0 _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .BVWideningCast a0 _, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .BVUnsignedToSigned a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .BVSignedToUnsigned a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .BVToInt a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .IntToBV _ _ a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a2
    rfin
  | .FPEquals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPAdd a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPSub a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPUMinus a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPFMA a0 a1 a2 a3, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rsub a3
    rfin
  | .FPMul a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPDiv a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPAbs a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPMax a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPMin a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPRound a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .Sqrt a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPCast _ _ a2 a3, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a2
    rsub a3
    rfin
  | .FPFromBinary _ _ a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a2
    rfin
  | .FPToBV _ _ a2 a3, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a2
    rsub a3
    rfin
  | .FPToReal a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPLessThan a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPGreaterThan a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPLessEquals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPGreaterEquals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FPIsZero a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPIsInfinite a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPIsNaN a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPIsNegative a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPIsPositive a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPIsNormal a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .FPIsSubnormal a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rfin
  | .Tuple a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rlist a0
    rfin
  | .TupleSelect a0 i, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    cases X0
    case TupleType Ts0 =>
      simp only [img_tuple] at h0 h
      by_cases hi : 1 ≤ i
      · simp only [hi, ite_true, List.getElem?_map] at h0 h
        rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; exact h.symm
      · simp [hi] at h0
    all_goals simp at h0
  | .FiniteSet a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rlist a0
    rfin
  | .SetAdd a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .ElementOfSet a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .SubsetOf a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .SetIntersection a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .SetUnion a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .SetDifference a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FiniteBag a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .BagAdd a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .MultiplicityInBag a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BagIntersection a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BagUnion a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .BagDifference a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .FiniteMap a0 a1 a2 a3, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a1
    rfin
  | .MapApply a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rfin
  | .MapUpdated a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .MapMerge a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .PropAnd a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .PropOr a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .PropImplies a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .PropNot a0, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .PropEquals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .PropIf a0 a1 a2, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .PropAssume a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rsub a1
    rfin
  | .ExtEquals a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .ExtElementOfSet a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
  | .ExtSubsetOf a0 a1, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcE] at h0 h
    rfin
/-- `tcE_rel` of each expression. -/
theorem tcL_rel (hGT0 : GTSig P S GT0) (hGT : GTSig P S GT) {dF dU dS : Id → Bool}
    (hO : OpsFit P S σ dF dU dS) :
    ∀ (es : List Expr) (Γ0 Γ : List (Id × Ty)) (Ts0 Ts : List Ty), opsL dF dU dS es = true → CtxR σ Γ0 Γ →
      tcL (pCs P) (pSs P) GT0 [] Γ0 es = some Ts0 → tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
      Ts = Ts0.map (img σ)
  | [], Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcL, Option.some.injEq] at h0 h; subst h0; subst h; rfl
  | e :: es, Γ0, Γ, T0, T, ho, hC, h0, h => by
    simp only [tcL] at h0 h
    rsub e
    rlist es
    simp only [Option.some.injEq] at h0 h; subst h0; subst h; rfl
end

/-- **The type check under a substitution of the type parameters.** -/
theorem tcE_subst (hGT0 : GTSig P S GT0) (hGT : GTSig P S GT) {dF dU dS : Id → Bool}
    (hO : OpsFit P S σ dF dU dS) (e : Expr) (ho : opsE dF dU dS e = true) {Γ0 Γ : List (Id × Ty)} {T0 T : Ty}
    (hC : ∀ x U0 U, ibVarTy Γ0 x = some U0 → ibVarTy Γ x = some U →
      erase U = erase (esubst (fun y => σ.lookup y) U0))
    (h0 : tcE (pCs P) (pSs P) GT0 [] Γ0 e = some T0) (h : tcE (pCs P) (pSs P) GT σ Γ e = some T) :
    T = erase (esubst (fun y => σ.lookup y) T0) :=
  tcE_rel hGT0 hGT hO e Γ0 Γ T0 T ho hC h0 h

/-- `tcE_subst` of each expression. -/
theorem tcL_subst (hGT0 : GTSig P S GT0) (hGT : GTSig P S GT) {dF dU dS : Id → Bool}
    (hO : OpsFit P S σ dF dU dS) (es : List Expr) (ho : opsL dF dU dS es = true) {Γ0 Γ : List (Id × Ty)} {Ts0 Ts : List Ty}
    (hC : ∀ x U0 U, ibVarTy Γ0 x = some U0 → ibVarTy Γ x = some U →
      erase U = erase (esubst (fun y => σ.lookup y) U0))
    (h0 : tcL (pCs P) (pSs P) GT0 [] Γ0 es = some Ts0) (h : tcL (pCs P) (pSs P) GT σ Γ es = some Ts) :
    Ts = Ts0.map fun T0 => erase (esubst (fun y => σ.lookup y) T0) :=
  tcL_rel hGT0 hGT hO es Γ0 Γ Ts0 Ts ho hC h0 h


end Inox.Joined
