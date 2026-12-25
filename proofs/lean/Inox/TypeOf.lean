/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TermEq
public import Cpc.SmtTyping
import all Cpc.SmtEval
import all Cpc.SmtSyntax
import all Cpc.SmtTyping

@[expose] public section

/-!
# The types of terms, with fast comparisons

`__smtx_typeof` compares types with the derived equality, node by node and through a call for each
character of a name, and it reads the declarations of the datatypes of each symbol again to see that they are
well-formed. The checker types the terms of a certificate many times over, so `typeOf`, with the
equalities of `Inox.TermEq`, replaces it in the code compiled after it (`typeof_eq_typeOf`).
-/

namespace Inox.FastTerms

open Smtm SmtEval

/-- `native_streq`, by the pointers of the names first. -/
@[inline] def nameB (s t : native_String) : Bool := @decide (s = t) (ptrName s t)

theorem nameB_eq (s t : native_String) : native_streq s t = nameB s t := decide_eq_decide.mpr Iff.rfl

/-- `native_Teq`, by the pointers of the types first. -/
@[inline] def teqB (T U : SmtType) : Bool :=
  @decide (T = U) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) T U fun _ => tyEq T U)

theorem teqB_eq (T U : SmtType) : native_Teq T U = teqB T U := decide_eq_decide.mpr Iff.rfl

/-! ## Well-formed types -/

/-- `__smtx_dd_has_dt`. -/
def hasDt (s : native_String) : SmtDatatypeDecl → Bool
  | .cons s' _ dd => nameB s s' || hasDt s dd
  | .nil => false

theorem hasDt_eq (s : native_String) : ∀ dd, __smtx_dd_has_dt s dd = hasDt s dd
  | .nil => rfl
  | .cons s' _ dd => by rw [__smtx_dd_has_dt, hasDt, hasDt_eq s dd, nameB_eq]; rfl

mutual
/-- `__smtx_dt_cons_inhabited`. -/
def consInh : SmtDatatypeCons → SmtDatatypeDecl → Bool
  | .cons (.TypeRef s) c, dd => declInh s dd && consInh c dd
  | .cons T c, dd => tyInh T && consInh c dd
  | .unit, _ => true
termination_by c dd => 2 * (sizeOf c + sizeOf dd) + 2

/-- `__smtx_dt_inhabited`. -/
def dtInh : SmtDatatype → SmtDatatypeDecl → Bool
  | .sum c d, dd => consInh c dd || dtInh d dd
  | .null, _ => false
termination_by d dd => 2 * (sizeOf d + sizeOf dd) + 1

/-- `__smtx_decl_inhabited`. -/
def declInh (s : native_String) : SmtDatatypeDecl → Bool
  | .cons s' d dd => if nameB s s' then dtInh d dd else declInh s dd
  | .nil => false
termination_by dd => 2 * sizeOf dd

/-- `__smtx_inhabited_type`. -/
def tyInh : SmtType → Bool
  | .None | .TypeRef _ | .DtcAppType _ _ => false
  | .Map _ B => tyInh B
  | .Datatype s dd => declInh s dd
  | _ => true
termination_by T => 2 * sizeOf T
end

mutual
theorem consInh_eq : ∀ c dd, __smtx_dt_cons_inhabited c dd = consInh c dd
  | .cons T c, dd => by
    have hT := tyInh_eq T
    have hc := consInh_eq c dd
    cases T
    case TypeRef s => rw [__smtx_dt_cons_inhabited, consInh, declInh_eq s dd, hc]; rfl
    all_goals simp only [__smtx_dt_cons_inhabited, consInh, hT, hc, native_and]
  | .unit, dd => by rw [__smtx_dt_cons_inhabited, consInh]
termination_by c dd => 2 * (sizeOf c + sizeOf dd) + 2

theorem dtInh_eq : ∀ d dd, __smtx_dt_inhabited d dd = dtInh d dd
  | .sum c d, dd => by rw [__smtx_dt_inhabited, dtInh, consInh_eq c dd, dtInh_eq d dd]; rfl
  | .null, dd => by rw [__smtx_dt_inhabited, dtInh]
termination_by d dd => 2 * (sizeOf d + sizeOf dd) + 1

theorem declInh_eq (s : native_String) : ∀ dd, __smtx_decl_inhabited s dd = declInh s dd
  | .cons s' d dd => by
    rw [__smtx_decl_inhabited, declInh, dtInh_eq d dd, declInh_eq s dd, nameB_eq]; rfl
  | .nil => by rw [__smtx_decl_inhabited, declInh]
termination_by dd => 2 * sizeOf dd

theorem tyInh_eq : ∀ T, __smtx_inhabited_type T = tyInh T
  | .Map A B => by rw [__smtx_inhabited_type, tyInh, tyInh_eq B]
  | .Datatype s dd => by rw [__smtx_inhabited_type, tyInh, declInh_eq s dd]
  | .None | .TypeRef _ | .DtcAppType _ _ | .Bool | .Int | .Real | .RegLan | .Char | .BitVec _ | .Set _ | .Seq _
  | .USort _ | .FunType _ _ => by simp [__smtx_inhabited_type, tyInh]
termination_by T => 2 * sizeOf T
end

mutual
/-- `__smtx_type_wf_rec`. -/
def tyWf : SmtType → Bool
  | .None | .RegLan | .TypeRef _ | .FunType _ _ | .DtcAppType _ _ => false
  | .Map A B => (tyInh A && tyWf A) && (tyInh B && tyWf B)
  | .Set A | .Seq A => tyInh A && tyWf A
  | .Datatype s dd => hasDt s dd && declWf dd dd
  | _ => true

/-- `__smtx_dt_cons_wf_rec`. -/
def consWf (dd : SmtDatatypeDecl) : SmtDatatypeCons → Bool
  | .cons (.TypeRef s) c => hasDt s dd && consWf dd c
  | .cons T c => (tyInh T && tyWf T) && consWf dd c
  | .unit => true

/-- `__smtx_dt_wf_rec`. -/
def dtWf (dd : SmtDatatypeDecl) : SmtDatatype → Bool
  | .sum c d => consWf dd c && dtWf dd d
  | .null => true

/-- `__smtx_decl_wf_rec`. -/
def declWf (dd : SmtDatatypeDecl) : SmtDatatypeDecl → Bool
  | .cons s d dd' => dtWf dd d && (tyInh (.Datatype s dd) && (declWf dd dd' && !hasDt s dd'))
  | .nil => true
end

mutual
theorem tyWf_eq : ∀ T, __smtx_type_wf_rec T = tyWf T
  | .Map A B => by rw [__smtx_type_wf_rec, tyWf, tyWf_eq A, tyWf_eq B, tyInh_eq, tyInh_eq]; rfl
  | .Set A => by rw [__smtx_type_wf_rec, tyWf, tyWf_eq A, tyInh_eq]; rfl
  | .Seq A => by rw [__smtx_type_wf_rec, tyWf, tyWf_eq A, tyInh_eq]; rfl
  | .Datatype s dd => by rw [__smtx_type_wf_rec, tyWf, declWf_eq dd dd, hasDt_eq]; rfl
  | .None | .TypeRef _ | .DtcAppType _ _ | .Bool | .Int | .Real | .RegLan | .Char | .BitVec _
  | .USort _ | .FunType _ _ => by simp [__smtx_type_wf_rec, tyWf]

theorem consWf_eq (dd : SmtDatatypeDecl) : ∀ c, __smtx_dt_cons_wf_rec dd c = consWf dd c
  | .cons T c => by
    have hT := tyWf_eq T
    cases T <;> simp only [__smtx_dt_cons_wf_rec, consWf, hT, consWf_eq dd c, tyInh_eq, hasDt_eq, native_and]
  | .unit => rfl

theorem dtWf_eq (dd : SmtDatatypeDecl) : ∀ d, __smtx_dt_wf_rec dd d = dtWf dd d
  | .sum c d => by rw [__smtx_dt_wf_rec, dtWf, consWf_eq dd c, dtWf_eq dd d]; rfl
  | .null => rfl

theorem declWf_eq (dd : SmtDatatypeDecl) : ∀ d, __smtx_decl_wf_rec dd d = declWf dd d
  | .cons s d dd' => by
    rw [__smtx_decl_wf_rec, declWf, dtWf_eq dd d, tyInh_eq, declWf_eq dd dd', hasDt_eq]; rfl
  | .nil => rfl
end

/-- `__smtx_type_wf`. -/
def wfB : SmtType → Bool
  | .RegLan | .Bool | .Int => true
  | .FunType T U => (tyInh T && tyWf T) && wfB U
  | T => tyInh T && tyWf T

theorem wfB_eq : ∀ T, __smtx_type_wf T = wfB T
  | .FunType T U => by
    rw [__smtx_type_wf, wfB, __smtx_type_wf_component, tyInh_eq, tyWf_eq, wfB_eq U]; rfl
  | .Bool => by simp [__smtx_type_wf, wfB, __smtx_type_wf_component, tyInh_eq, tyWf_eq, tyInh, tyWf, native_and]
  | .Int => by simp [__smtx_type_wf, wfB, __smtx_type_wf_component, tyInh_eq, tyWf_eq, tyInh, tyWf, native_and]
  | .RegLan => rfl
  | .None | .TypeRef _ | .DtcAppType _ _ | .Real | .Char | .BitVec _ | .USort _ | .Map _ _ | .Set _ | .Seq _
  | .Datatype _ _ => by simp [__smtx_type_wf, wfB, __smtx_type_wf_component, tyInh_eq, tyWf_eq, native_and]

/-! ## Types of terms -/

/-- The type of the field `j` of the constructor `i`, or `None`. -/
def fieldTy : SmtDatatype → Nat → Nat → SmtType
  | .sum (.cons T _) _, 0, 0 => T
  | .sum (.cons _ c) d, 0, j + 1 => fieldTy (.sum c d) 0 j
  | .sum _ d, i + 1, j => fieldTy d i j
  | _, _, _ => .None

/-- The type `T` of a field of a datatype of the declaration `dd`. -/
def resolveTy (dd : SmtDatatypeDecl) : SmtType → SmtType
  | .TypeRef s => .Datatype s dd
  | T => T

theorem resolve_cons (dd : SmtDatatypeDecl) (T : SmtType) (c : SmtDatatypeCons) :
    __smtx_dtc_resolve (.cons T c) dd = .cons (resolveTy dd T) (__smtx_dtc_resolve c dd) := by
  cases T <;> rfl

theorem fieldTy_eq (dd : SmtDatatypeDecl) : ∀ (d : SmtDatatype) (i j : Nat),
    __smtx_ret_typeof_sel_rec (__smtx_dt_resolve d dd) i j = resolveTy dd (fieldTy d i j)
  | .null, i, j => by simp [__smtx_dt_resolve, __smtx_ret_typeof_sel_rec, fieldTy, resolveTy]
  | .sum .unit d, 0, j => by
    simp [__smtx_dt_resolve, __smtx_dtc_resolve, __smtx_ret_typeof_sel_rec, fieldTy, resolveTy]
  | .sum (.cons T c) d, 0, 0 => by
    rw [__smtx_dt_resolve, resolve_cons, __smtx_ret_typeof_sel_rec, fieldTy]
  | .sum (.cons T c) d, 0, j + 1 => by
    have h := fieldTy_eq dd (.sum c d) 0 j
    rw [__smtx_dt_resolve] at h
    rw [__smtx_dt_resolve, resolve_cons, fieldTy, ← h, ← Nat.succ_eq_add_one, __smtx_ret_typeof_sel_rec]
  | .sum c d, i + 1, j => by
    have h := fieldTy_eq dd d i j
    rw [__smtx_dt_resolve, fieldTy, ← h] <;> simp [__smtx_ret_typeof_sel_rec]
termination_by d i j => (sizeOf d, i, j)

/-- `__smtx_ret_typeof_sel`, which reads only the field. -/
@[inline] def selTy (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat) : SmtType :=
  resolveTy dd (fieldTy (__smtx_dd_lookup s dd) i j)

theorem selTy_eq (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat) :
    __smtx_ret_typeof_sel s dd i j = selTy s dd i j := fieldTy_eq dd _ i j

/-- Whether a datatype has the constructor `i`. -/
def hasCons : SmtDatatype → Nat → Bool
  | .sum _ _, 0 => true
  | .sum _ d, i + 1 => hasCons d i
  | .null, _ => false

theorem hasCons_eq (dd : SmtDatatypeDecl) {T : SmtType} (hT : T ≠ .None) : ∀ (d : SmtDatatype) (i : Nat),
    decide (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve d dd) i = .None) = !hasCons d i
  | .null, i => by simp [__smtx_dt_resolve, __smtx_typeof_dt_cons_rec, hasCons]
  | .sum .unit d, 0 => by simp [__smtx_dt_resolve, __smtx_dtc_resolve, __smtx_typeof_dt_cons_rec, hasCons, hT]
  | .sum (.cons U c) d, 0 => by
    simp [__smtx_dt_resolve, resolve_cons, __smtx_typeof_dt_cons_rec, hasCons]
  | .sum c d, i + 1 => by
    have h := hasCons_eq dd hT d i
    rw [__smtx_dt_resolve, hasCons, ← h] <;> simp [__smtx_typeof_dt_cons_rec]

/-- `wfB`, given that the declaration `dd` is well-formed. -/
def wfIn (dd : SmtDatatypeDecl) : SmtType → Bool
  | .Datatype s dd' =>
    if @decide (dd' = dd) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) dd' dd fun _ => declEq dd' dd) then
      declInh s dd' && hasDt s dd'
    else wfB (.Datatype s dd')
  | T => wfB T

theorem wfIn_eq {dd : SmtDatatypeDecl} (h : declWf dd dd = true) (T : SmtType) : wfIn dd T = wfB T := by
  unfold wfIn
  split
  · split
    · next hd =>
      rw [@decide_eq_true_iff _ (_)] at hd
      subst hd
      simp [wfB, tyInh, tyWf, h]
    · rfl
  · rfl

/-- Whether the type of a term is well-formed because the form of the term says so: a chain of selectors
reads the declaration of its datatype only once. -/
def wfArg : SmtTerm → Bool
  | .Var _ _ | .UConst _ _ | .Apply (.DtSel _ _ _ _) _ => true
  | _ => false

/-- `T`, if it is a well-formed type. -/
@[inline] def wfTy (T : SmtType) : SmtType := if wfB T then T else .None

/-- The type of the arguments `T` and `U` of a comparison or of a connective, where both are Booleans. -/
@[inline] def boolBoth (T : SmtType) (U : Unit → SmtType) : SmtType :=
  match T with
  | .Bool => match U () with
    | .Bool => .Bool
    | _ => .None
  | _ => .None

/-- The type of an application of a term of the type `F` to one of the type `X`. -/
@[inline] def applyTy (F : SmtType) (X : Unit → SmtType) : SmtType :=
  match F with
  | .FunType .None _ | .DtcAppType .None _ => .None
  | .FunType A B | .DtcAppType A B => if teqB A (X ()) then B else .None
  | _ => .None

/-- `__smtx_typeof`, which compares types by their pointers first, and only where the answer depends on it. -/
def typeOf : SmtTerm → SmtType
  | .Boolean _ => .Bool
  | .Numeral _ => .Int
  | .ite c a b => match typeOf c with
    | .Bool => let T := typeOf a; if teqB T (typeOf b) then T else .None
    | _ => .None
  | .not a => match typeOf a with
    | .Bool => .Bool
    | _ => .None
  | .or a b | .and a b | .imp a b => boolBoth (typeOf a) fun _ => typeOf b
  | .eq a b => match typeOf a with
    | .None => .None
    | T => if teqB T (typeOf b) then .Bool else .None
  | .plus a b | .neg a b | .mult a b => __smtx_typeof_arith_overload_op_2 (typeOf a) (typeOf b)
  | .lt a b | .leq a b | .gt a b | .geq a b => __smtx_typeof_arith_overload_op_2_ret (typeOf a) (typeOf b) .Bool
  | .uneg a => __smtx_typeof_arith_overload_op_1 (typeOf a)
  | .select a b => match typeOf a with
    | .Map A B => if teqB A (typeOf b) then B else .None
    | _ => .None
  | .set_member a b => match typeOf b with
    | .Set A => if teqB (typeOf a) A then .Bool else .None
    | _ => .None
  | .DtCons s d i => let T : SmtType := .Datatype s d
    if wfB T then __smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s d) d) i else .None
  | .Apply (.DtSel s d i j) x => match typeOf x with
    | .Datatype s' d' =>
      if teqB (.Datatype s d) (.Datatype s' d') then
        let U := selTy s d i j
        if (if wfArg x then wfIn d U else wfB U) then U else .None
      else .None
    | _ => .None
  | .Apply (.DtTester s d i) x =>
    match typeOf x with
    | .Datatype s' d' => if teqB (.Datatype s d) (.Datatype s' d') then
        if hasCons (__smtx_dd_lookup s d) i then .Bool else .None
      else .None
    | _ => .None
  | .Apply f x => applyTy (typeOf f) fun _ => typeOf x
  | .Var _ T | .UConst _ T => wfTy T
  | t => __smtx_typeof t

theorem ite_native {T : Type} (c : Bool) (a b : T) : native_ite c a b = if c then a else b := by
  simp only [native_ite]

theorem teq_eq (T U : SmtType) : native_Teq T U = decide (T = U) := by
  simp only [native_Teq]

theorem teqB_decide (T U : SmtType) : teqB T U = decide (T = U) := decide_eq_decide.mpr Iff.rfl

theorem applyTy_eq (F X : SmtType) : __smtx_typeof_apply F X = applyTy F fun _ => X := by
  cases F <;> try rfl
  all_goals
    rename_i A B
    cases A <;> simp [applyTy, __smtx_typeof_apply, __smtx_typeof_guard, ite_native, teq_eq, teqB_decide]

theorem declWf_of_wfB {s : native_String} {d : SmtDatatypeDecl} (h : wfB (.Datatype s d) = true) :
    declWf d d = true := by
  simp only [wfB, tyWf, Bool.and_eq_true] at h
  exact h.2.2

theorem declWf_of_wfTy {T : SmtType} {s : native_String} {d : SmtDatatypeDecl} (h : wfTy T = .Datatype s d) :
    declWf d d = true := by
  unfold wfTy at h
  split at h
  · next hw => exact declWf_of_wfB (h ▸ hw)
  · cases h

theorem wfArg_spec {s : native_String} {d : SmtDatatypeDecl} (x : SmtTerm) (h : wfArg x = true)
    (hx : typeOf x = .Datatype s d) : declWf d d = true := by
  unfold wfArg at h
  split at h
  · exact declWf_of_wfTy (by rwa [typeOf] at hx)
  · exact declWf_of_wfTy (by rwa [typeOf] at hx)
  · next s' d' i j y =>
    rw [typeOf] at hx
    cases hy : typeOf y <;> simp only [hy, reduceCtorEq] at hx
    split at hx
    · next he =>
      rw [teqB_decide, decide_eq_true_eq] at he
      by_cases ha : wfArg y = true
      · simp only [ha, ite_true] at hx
        split at hx
        · next hw =>
          rw [hx] at hw
          exact declWf_of_wfB (wfIn_eq (wfArg_spec y ha (hy.trans he.symm)) _ ▸ hw)
        · cases hx
      · simp only [ha, Bool.false_eq_true, ite_false] at hx
        split at hx
        · next hw =>
          rw [hx] at hw
          exact declWf_of_wfB hw
        · cases hx
    · cases hx
  · cases h
termination_by x

theorem typeOf_eq : ∀ t : SmtTerm, __smtx_typeof t = typeOf t
  | .Boolean _ | .Numeral _ => rfl
  | .ite c a b => by
    rw [__smtx_typeof, typeOf, typeOf_eq c, typeOf_eq a, typeOf_eq b]
    cases typeOf c <;> simp only [__smtx_typeof_ite, ite_native, teq_eq, teqB_decide]
  | .not a => by
    rw [__smtx_typeof, typeOf, typeOf_eq a]
    cases typeOf a <;> simp [ite_native, teq_eq]
  | .or a b | .and a b | .imp a b => by
    rw [__smtx_typeof, typeOf, typeOf_eq a, typeOf_eq b]
    cases typeOf a <;> simp [ite_native, teq_eq, boolBoth]
    cases typeOf b <;> simp
  | .eq a b => by
    rw [__smtx_typeof, typeOf, typeOf_eq a, typeOf_eq b]
    cases typeOf a <;> simp [ite_native, teq_eq, __smtx_typeof_eq, __smtx_typeof_guard, teqB_decide]
  | .plus a b | .neg a b | .mult a b | .lt a b | .leq a b | .gt a b | .geq a b => by
    rw [__smtx_typeof, typeOf, typeOf_eq a, typeOf_eq b]
  | .uneg a => by rw [__smtx_typeof, typeOf, typeOf_eq a]
  | .select a b => by
    rw [__smtx_typeof, typeOf, typeOf_eq a, typeOf_eq b]
    cases typeOf a <;> simp only [__smtx_typeof_select, ite_native, teq_eq, teqB_decide]
  | .set_member a b => by
    rw [__smtx_typeof, typeOf, typeOf_eq a, typeOf_eq b]
    cases typeOf b <;> simp only [__smtx_typeof_set_member, ite_native, teq_eq, teqB_decide]
  | .DtCons s d i => by
    rw [__smtx_typeof, typeOf]
    simp only [__smtx_typeof_guard_wf, ite_native, wfB_eq]
  | .Var _ T | .UConst _ T => by
    rw [__smtx_typeof, typeOf]
    simp only [__smtx_typeof_guard_wf, ite_native, wfB_eq, wfTy]
  | .Apply f x => by
    have hf := typeOf_eq f
    have hx := typeOf_eq x
    by_cases h1 : ∃ s d i j, f = .DtSel s d i j
    · obtain ⟨s, d, i, j, rfl⟩ := h1
      rw [__smtx_typeof, typeOf, hx]
      simp only [__smtx_typeof_guard_wf, ite_native, wfB_eq, selTy_eq]
      cases hT : typeOf x
      case Datatype s' d' =>
        simp only [__smtx_typeof_apply, __smtx_typeof_guard, ite_native, teq_eq, teqB_decide]
        by_cases he : SmtType.Datatype s d = .Datatype s' d'
        · have hw : (if wfArg x then wfIn d (selTy s d i j) else wfB (selTy s d i j)) = wfB (selTy s d i j) := by
            split
            · next h => exact wfIn_eq (wfArg_spec x h (hT.trans he.symm)) _
            · rfl
          simp [he, hw]
        · simp [he]
      all_goals simp [__smtx_typeof_apply, __smtx_typeof_guard, ite_native, teq_eq]
    by_cases h2 : ∃ s d i, f = .DtTester s d i
    · obtain ⟨s, d, i, rfl⟩ := h2
      rw [__smtx_typeof, typeOf, hx]
      have hc := hasCons_eq d (T := .Datatype s d) (by simp) (__smtx_dd_lookup s d) i
      generalize __smtx_typeof_dt_cons_rec _ _ _ = C at hc ⊢
      generalize hasCons _ _ = H at hc ⊢
      cases typeOf x <;> simp [__smtx_typeof_apply, __smtx_typeof_guard, ite_native, teq_eq, teqB_decide]
      split <;> simp_all
    rw [__smtx_typeof, typeOf, hf, hx, applyTy_eq]
    all_goals
      intros
      rename_i h
      first
        | exact h1 ⟨_, _, _, _, h⟩
        | exact h2 ⟨_, _, _, h⟩
  | .None | .Rational _ | .String _ | .Binary _ _ | .DtSel _ _ _ _ | .DtTester _ _ _ | .xor _ _ | ._at_purify _
  | .to_real _ | .to_int _ | .is_int _ | .abs _ | .div _ _ | .mod _ _ | .divisible _ _ | .int_pow2 _
  | .int_log2 _ | .div_total _ _ | .mod_total _ _ | .store _ _ _ | .map_diff _ _ | .concat _ _ | .extract _ _ _
  | .repeat _ _ | .bvnot _ | .bvand _ _ | .bvor _ _ | .bvnand _ _ | .bvnor _ _ | .bvxor _ _ | .bvxnor _ _
  | .bvcomp _ _ | .bvneg _ | .bvadd _ _ | .bvmul _ _ | .bvudiv _ _ | .bvurem _ _ | .bvsub _ _ | .bvsdiv _ _
  | .bvsrem _ _ | .bvsmod _ _ | .bvult _ _ | .bvule _ _ | .bvugt _ _ | .bvuge _ _ | .bvslt _ _ | .bvsle _ _
  | .bvsgt _ _ | .bvsge _ _ | .bvshl _ _ | .bvlshr _ _ | .bvashr _ _ | .zero_extend _ _ | .sign_extend _ _
  | .rotate_left _ _ | .rotate_right _ _ | .bvuaddo _ _ | .bvnego _ | .bvsaddo _ _ | .bvumulo _ _
  | .bvsmulo _ _ | .bvusubo _ _ | .bvssubo _ _ | .bvsdivo _ _ | .seq_empty _ | .str_len _ | .str_concat _ _
  | .str_substr _ _ _ | .str_contains _ _ | .str_replace _ _ _ | .str_indexof _ _ _ | .str_at _ _
  | .str_prefixof _ _ | .str_suffixof _ _ | .str_rev _ | .str_update _ _ _ | .str_to_lower _ | .str_to_upper _
  | .str_to_code _ | .str_from_code _ | .str_is_digit _ | .str_to_int _ | .str_from_int _ | .str_lt _ _
  | .str_leq _ _ | .str_replace_all _ _ _ | .str_replace_re _ _ _ | .str_replace_re_all _ _ _
  | .str_indexof_re _ _ _ | .re_allchar | .re_none | .re_all | .str_to_re _ | .re_mult _ | .re_plus _
  | .re_exp _ _ | .re_opt _ | .re_comp _ | .re_range _ _ | .re_concat _ _ | .re_inter _ _ | .re_union _ _
  | .re_diff _ _ | .re_loop _ _ _ | .str_in_re _ _ | .seq_unit _ | .seq_nth _ _ | .str_indexof_re_split _ _ _
  | .seq_diff _ _ | ._at_strings_occur_index _ _ _ | ._at_strings_occur_index_re _ _ _ | .choice _ _ _
  | .set_empty _ | .set_singleton _ | .set_union _ _ | .set_inter _ _ | .set_minus _ _ | .set_subset _ _
  | .qdiv _ _ | .qdiv_total _ _ | .forall _ _ _ | .exists _ _ _ | .bind _ _ _ _ | .int_to_bv _ _
  | .ubv_to_int _ | .sbv_to_int _ => rfl

@[csimp] theorem typeof_eq_typeOf : @__smtx_typeof = @typeOf := funext typeOf_eq

end Inox.FastTerms
