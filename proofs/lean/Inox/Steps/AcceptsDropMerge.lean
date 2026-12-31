/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.AcceptsQuant
import all Inox.Semantics

@[expose] public section

/-!
# Converse acceptance theorems for `drop-variables`, `unused`, `merge`, and `matchers`

Complements `Inox.Steps.AcceptsQuant` and `Inox.Steps.Accepts` with direct and generalized
converse acceptance theorems for:

- `drop-variables` / `unused`:
  - `Drop.dropCheck` (for both `avoids` and `offX` bodies, and explicit `inhab` type coverage)
  - `DropPart.dropSome` (extended `inhabTyExt` types including `PropType`, trivial refinements,
    `FunctionType`/`PiType` returning `Int`/`Bool`/`Unit` or trivial refinements thereof,
    shadowed duplicate parameters, arbitrary kept subsequences via `dropSubseq`, and
    `Forall ps false → false` even under partial functions)
  - `DropPart.trueBody`
- `merge`:
  - `Merge.mergeCheck` (non-empty and empty outer parameter lists)
  - `Merge.mergeChain` (arbitrary-depth nested quantifier flattening)
- `matchers`:
  - `Matchers.matchSet` (including empty, singleton, and appended element lists)
  - `Matchers.matchSame`
-/

namespace Inox.Steps.AcceptsDropMerge

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.DropPart
open Inox.Steps.Quant Inox.Steps.Accepts Inox.Steps.AcceptsQuant

/-! ## `inhabTyExt` coverage lemmas -/

theorem inhabTyExt_prop : inhabTyExt .PropType = true := rfl

theorem inhabTyExt_fn_int (Ts : List Ty) : inhabTyExt (.FunctionType Ts .IntegerType) = true := rfl

theorem inhabTyExt_fn_bool (Ts : List Ty) : inhabTyExt (.FunctionType Ts .BooleanType) = true := rfl

theorem inhabTyExt_fn_unit (Ts : List Ty) : inhabTyExt (.FunctionType Ts .UnitType) = true := rfl

theorem inhabTyExt_fn_inert (Ts : List Ty) {U : Ty} {wu : Expr} (h : Drop.inertWit U = some wu) :
    inhabTyExt (.FunctionType Ts U) = true := by
  simp [Drop.inhabTy, h]

theorem inhabTyExt_pi_int (ps : List Param) : inhabTyExt (.PiType ps .IntegerType) = true := rfl

theorem inhabTyExt_pi_bool (ps : List Param) : inhabTyExt (.PiType ps .BooleanType) = true := rfl

theorem inhabTyExt_pi_unit (ps : List Param) : inhabTyExt (.PiType ps .UnitType) = true := rfl

theorem inhabTyExt_pi_inert (ps : List Param) {U : Ty} {wu : Expr} (h : Drop.inertWit U = some wu) :
    inhabTyExt (.PiType ps U) = true := by
  simp [Drop.inhabTy, h]

theorem inhabTyExt_refinement_true (x : Id) {u : Ty} (h : inhabTyExt u = true) :
    inhabTyExt (.RefinementType x u (.BooleanLiteral true)) = true := by
  simp [Drop.inhabTy, Drop.trivTrue, Drop.trivBool, h]

theorem inhabTy_refinement_trivTrue (x : Id) {u : Ty} {p : Expr}
    (hp : Drop.trivTrue p = true) (h : inhabTy u = true) :
    inhabTy (.RefinementType x u p) = true := by
  simp [Drop.inhabTy, hp, h]

theorem inertWit_refinement_trivTrue (x : Id) {u : Ty} {p : Expr} {wu : Expr}
    (hp : Drop.trivTrue p = true) (hu : Drop.inertWit u = some wu) :
    Drop.inertWit (.RefinementType x u p) = some wu := by
  simp [Drop.inertWit, hp, hu]

theorem inhabTyExt_map (u : Ty) {w : Ty} (h : inhabTyExt w = true) :
    inhabTyExt (.MapType u w) = true := by
  simp [Drop.inhabTy, h]

theorem inhabTyExt_tuple {ts : List Ty} (h : inhabTysExt ts = true) :
    inhabTyExt (.TupleType ts) = true := by
  simp [Drop.inhabTy, h]

theorem inhabTyExt_sigma {ps : List Param} {tb : Ty} (hp : inhabExt ps = true)
    (ht : inhabTyExt tb = true) : inhabTyExt (.SigmaType ps tb) = true := by
  simp [Drop.inhabTy, hp, ht]

theorem inhabTyExt_of_inhabTy (T : Ty) (h : inhabTy T = true) : inhabTyExt T = true := h

theorem inhabTysExt_of_inhabTys (ts : List Ty) (h : inhabTys ts = true) : inhabTysExt ts = true := h

theorem inhabExt_of_inhab (ps : List Param) (h : inhab ps = true) : inhabExt ps = true := h

/-! ## `trivTrue` helper facts -/

theorem trivTrue_true : Drop.trivTrue (.BooleanLiteral true) = true := rfl

theorem trivTrue_not_false : Drop.trivTrue (.Not (.BooleanLiteral false)) = true := rfl

theorem trivTrue_and_nil : Drop.trivTrue (.And []) = true := rfl

theorem trivTrue_or_true (es : List Expr) :
    Drop.trivTrue (.Or (.BooleanLiteral true :: es)) = true := rfl

theorem trivTrue_implies_false (b : Expr) :
    Drop.trivTrue (.Implies (.BooleanLiteral false) b) = true := rfl

theorem trivTrue_ite_true (b : Expr) :
    Drop.trivTrue (.IfExpr (.BooleanLiteral true) (.BooleanLiteral true) b) = true := rfl

theorem trivTrue_assume_true :
    Drop.trivTrue (.Assume (.BooleanLiteral true) (.BooleanLiteral true)) = true := rfl

/-! ## `drop-variables` / `unused`: `Drop.dropCheck` -/

theorem dropCheck_avoids (Fs : List Fact) (ps : List Param) (b : Expr)
    (hav : avoids (param_ids ps) b = true) (hin : inhab ps = true) :
    Drop.dropCheck Fs (.Forall ps b) b = true := by
  simp [Drop.dropCheck, exprEq_self, hav, hin]

theorem dropCheck_offX (Fs : List Fact) (ps : List Param) (b : Expr)
    (hoff : offX (param_ids ps) b = true) (hin : inhab ps = true) :
    Drop.dropCheck Fs (.Forall ps b) b = true := by
  simp [Drop.dropCheck, exprEq_self, hoff, hin]

theorem dropCheck_truthCheck_avoids {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (ps : List Param) (b : Expr) (hav : avoids (param_ids ps) b = true) (hin : inhab ps = true) :
    truthCheck true rule Fs (.Forall ps b) b = true :=
  truthCheck_drop hr (by simp [dropCheck_avoids Fs ps b hav hin])

theorem dropCheck_truthCheck_offX {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (ps : List Param) (b : Expr) (hoff : offX (param_ids ps) b = true) (hin : inhab ps = true) :
    truthCheck true rule Fs (.Forall ps b) b = true :=
  truthCheck_drop hr (by simp [dropCheck_offX Fs ps b hoff hin])

theorem dropCheck_of_base_types {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (ps : List Param) (b : Expr)
    (hread : (avoids (param_ids ps) b || offX (param_ids ps) b) = true)
    (hin : inhab ps = true) :
    truthCheck true rule Fs (.Forall ps b) b = true :=
  truthCheck_drop hr (by simp [Drop.dropCheck, exprEq_self, hread, hin])

theorem dropCheck_fn_int_bool {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (x : Id) (Ts : List Ty) (b : Expr) (hoff : offX [x] b = true) :
    truthCheck true rule Fs (.Forall [.Param x (.FunctionType Ts .IntegerType)] b) b = true ∧
    truthCheck true rule Fs (.Forall [.Param x (.FunctionType Ts .BooleanType)] b) b = true :=
  ⟨dropCheck_truthCheck_offX hr Fs _ b (by simpa [param_ids] using hoff)
      (by simp [inhab, inhabTy, Drop.inertWit]),
   dropCheck_truthCheck_offX hr Fs _ b (by simpa [param_ids] using hoff)
      (by simp [inhab, inhabTy, Drop.inertWit])⟩

/-- `Drop.dropCheck` accepts `PropType`, `FunctionType _ Unit`, `PiType _ U` (for any `inertWit U`),
and `trivTrue`-refined parameters directly. -/
theorem dropCheck_ext_types {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (x : Id) (Ts : List Ty) (qs : List Param) {U : Ty} {wu : Expr}
    (hu : Drop.inertWit U = some wu) {u : Ty} {p : Expr}
    (hp : Drop.trivTrue p = true) (hin : inhabTy u = true) (b : Expr)
    (hoff : offX [x] b = true) :
    truthCheck true rule Fs (.Forall [.Param x .PropType] b) b = true ∧
    truthCheck true rule Fs (.Forall [.Param x (.FunctionType Ts .UnitType)] b) b = true ∧
    truthCheck true rule Fs (.Forall [.Param x (.PiType qs U)] b) b = true ∧
    truthCheck true rule Fs (.Forall [.Param x (.RefinementType x u p)] b) b = true :=
  ⟨dropCheck_truthCheck_offX hr Fs _ b (by simpa [param_ids] using hoff) (by simp [inhab, inhabTy]),
   dropCheck_truthCheck_offX hr Fs _ b (by simpa [param_ids] using hoff)
      (by simp [inhab, inhabTy, Drop.inertWit]),
   dropCheck_truthCheck_offX hr Fs _ b (by simpa [param_ids] using hoff)
      (by simp [inhab, inhabTy, hu]),
   dropCheck_truthCheck_offX hr Fs _ b (by simpa [param_ids] using hoff)
      (by simp [inhab, inhabTy_refinement_trivTrue x hp hin])⟩

/-! ## `drop-variables` / `unused`: `DropPart.trueBody` -/

theorem trueBody_accepts (Fs : List Fact) (ps : List Param) :
    DropPart.trueBody Fs (.Forall ps (.BooleanLiteral true)) (.BooleanLiteral true) = true := by
  simp [DropPart.trueBody, exprEq_self]

theorem trueBody_truthCheck (tot : Bool) {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (ps : List Param) :
    truthCheck tot rule Fs (.Forall ps (.BooleanLiteral true)) (.BooleanLiteral true) = true :=
  truthCheck_drop hr (by simp [trueBody_accepts Fs ps])

/-! ## `drop-variables` / `unused`: `DropPart.dropSome` (extended) -/

theorem dropSubseq_refl (b : Expr) : ∀ (ps pre : List Param),
    dropSubseq b pre ps ps = true
  | [], _ => rfl
  | .Param z U :: ps, pre => by
    simp only [dropSubseq, decide_true, Inox.tyBeq_refl, Bool.true_and,
      dropSubseq_refl b ps (pre ++ [.Param z U]), Bool.or_true]

theorem dropSome_refl (Fs : List Fact) (ps : List Param) (b : Expr) :
    DropPart.dropSome Fs (.Forall ps b) (.Forall ps b) = true := by
  simp [DropPart.dropSome, exprEq_self, dropSubseq_refl]

theorem dropSome_of_dropSubseq (Fs : List Fact) (ps ps' : List Param) (b : Expr)
    (h : dropSubseq b [] ps ps' = true) :
    DropPart.dropSome Fs (.Forall ps b) (.Forall ps' b) = true := by
  simp [DropPart.dropSome, exprEq_self, h]

theorem dropSome_truthCheck_of_dropSubseq (tot : Bool) {rule : String} (hr : DropRule rule)
    (Fs : List Fact) (ps ps' : List Param) (b : Expr) (h : dropSubseq b [] ps ps' = true) :
    truthCheck tot rule Fs (.Forall ps b) (.Forall ps' b) = true :=
  truthCheck_drop hr (by simp [dropSome_of_dropSubseq Fs ps ps' b h])

theorem dropSubseq_prefix (b : Expr) : ∀ (pre0 pre ps : List Param),
    dropSubseq b pre0 pre pre = true →
    dropSubseq b pre0 (pre ++ ps) (pre ++ ps) = true := by
  intro pre0 pre ps _
  exact dropSubseq_refl b (pre ++ ps) pre0

theorem dropSubseq_drop_one (b : Expr) : ∀ (pre : List Param) (z : Id) (U : Ty)
    (post pre0 : List Param),
    occurs_free_params z post = false →
    inhabTyExt U = true →
    ((param_ids (pre0 ++ pre)).contains z || avoids [z] b || offX [z] b) = true →
    dropSubseq b pre0 (pre ++ .Param z U :: post) (pre ++ post) = true
  | [], z, U, post, pre0, hz, hin, hav => by
    cases post with
    | nil =>
      simp only [List.nil_append, dropSubseq, hz, Bool.not_false, hin, Bool.true_and]
      simpa using hav
    | cons p ps =>
      cases p with
      | Param y V =>
        rw [List.append_nil] at hav
        change ((!occurs_free_params z (.Param y V :: ps) && inhabTyExt U &&
            ((param_ids pre0).contains z || avoids [z] b || offX [z] b) &&
            dropSubseq b pre0 (.Param y V :: ps) (.Param y V :: ps)) ||
          (decide (z = y) && Inox.tyBeq U V &&
            dropSubseq b (pre0 ++ [.Param z U]) (.Param y V :: ps) ps)) = true
        rw [hz, Bool.not_false, hin, hav, dropSubseq_refl]
        simp only [Bool.true_and, Bool.true_or]
  | .Param y V :: pre, z, U, post, pre0, hz, hin, hav => by
    have ih := dropSubseq_drop_one b pre z U post (pre0 ++ [.Param y V]) hz hin
      (by simpa [List.append_assoc] using hav)
    simp only [List.cons_append, dropSubseq, decide_true, Inox.tyBeq_refl, Bool.true_and, ih,
      Bool.or_true]

/-- Dropping any single `inhabTyExt` parameter at any position (either unread by `b` or shadowed
by an earlier parameter) is accepted by `DropPart.dropSome`. -/
theorem dropSome_drop_one (Fs : List Fact) (pre : List Param) (z : Id) (U : Ty)
    (post : List Param) (b : Expr) (hz : occurs_free_params z post = false)
    (hin : inhabTyExt U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true) :
    DropPart.dropSome Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b) =
      true :=
  dropSome_of_dropSubseq Fs _ _ b (dropSubseq_drop_one b pre z U post [] hz hin (by simpa using hav))

/-- Dropping a shadowed duplicate `inhabTyExt` parameter is accepted for any body `b`. -/
theorem dropSome_drop_shadowed (Fs : List Fact) (pre : List Param) (z : Id) (U : Ty)
    (post : List Param) (b : Expr) (hz : occurs_free_params z post = false)
    (hin : inhabTyExt U = true) (hsh : z ∈ param_ids pre) :
    DropPart.dropSome Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b) =
      true :=
  dropSome_drop_one Fs pre z U post b hz hin (by simp [List.contains_eq_mem, hsh])

theorem dropSome_truthCheck_shadowed (tot : Bool) {rule : String} (hr : DropRule rule)
    (Fs : List Fact) (pre : List Param) (z : Id) (U : Ty) (post : List Param) (b : Expr)
    (hz : occurs_free_params z post = false) (hin : inhabTyExt U = true) (hsh : z ∈ param_ids pre) :
    truthCheck tot rule Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b) =
      true :=
  truthCheck_drop hr (by simp [dropSome_drop_shadowed Fs pre z U post b hz hin hsh])

theorem dropSome_truthCheck_one (tot : Bool) {rule : String} (hr : DropRule rule)
    (Fs : List Fact) (pre : List Param) (z : Id) (U : Ty) (post : List Param) (b : Expr)
    (hz : occurs_free_params z post = false) (hin : inhabTyExt U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true) :
    truthCheck tot rule Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b) =
      true :=
  truthCheck_drop hr (by simp [dropSome_drop_one Fs pre z U post b hz hin hav])

/-- Filtering `ps` by any predicate `keep : Param → Bool` is accepted by `dropSubseq`, including
duplicate parameter names and `inhabTyExt` types (`PropType`, `FunctionType`/`PiType` returning
`Unit`/`Int`/`Bool` or trivial refinements, etc.). -/
theorem dropSubseq_filter (b : Expr) (keep : Param → Bool) :
    ∀ (ps pre : List Param),
      (∀ z U pre' post', ps = pre' ++ .Param z U :: post' → keep (.Param z U) = false →
        occurs_free_params z post' = false ∧ inhabTyExt U = true ∧
        ((param_ids (pre ++ pre'.filter keep)).contains z || avoids [z] b || offX [z] b) = true) →
      dropSubseq b pre ps (ps.filter keep) = true
  | [], _, _ => rfl
  | .Param z U :: ps, pre, hall => by
    have hself := hall z U [] ps rfl
    cases hk : keep (.Param z U) with
    | false =>
      obtain ⟨hz, hin, hav⟩ := hself hk
      simp only [List.filter_nil, List.append_nil] at hav
      have hrest : dropSubseq b pre ps (ps.filter keep) = true :=
        dropSubseq_filter b keep ps pre
          (fun z' U' pre' post' heq hk' => by
            have := hall z' U' (.Param z U :: pre') post' (by rw [heq]; rfl) hk'
            rwa [List.filter_cons_of_neg (by simp [hk])] at this)
      rw [List.filter_cons_of_neg (by simp [hk])]
      cases hf : ps.filter keep with
      | nil =>
        simp only [dropSubseq, hz, Bool.not_false, hin, hav, Bool.true_and]
        exact hf ▸ hrest
      | cons q qs =>
        cases q with
        | Param y V =>
          simp only [dropSubseq, hz, Bool.not_false, hin, hav, Bool.true_and, Bool.or_eq_true]
          exact .inl (hf ▸ hrest)
    | true =>
      have hrest : dropSubseq b (pre ++ [.Param z U]) ps (ps.filter keep) = true :=
        dropSubseq_filter b keep ps (pre ++ [.Param z U])
          (fun z' U' pre' post' heq hk' => by
            have := hall z' U' (.Param z U :: pre') post' (by rw [heq]; rfl) hk'
            rwa [List.filter_cons_of_pos hk,
              show pre ++ .Param z U :: pre'.filter keep = (pre ++ [.Param z U]) ++ pre'.filter keep
                by simp [List.append_assoc]] at this)
      rw [List.filter_cons_of_pos hk]
      simp only [dropSubseq, decide_true, Inox.tyBeq_refl, Bool.true_and, hrest, Bool.or_true]

/-- A quantifier whose body is `false` over `inhabExt` parameters simplifies directly to `false`
even when `tot = false`. -/
theorem dropSome_false (Fs : List Fact) (ps : List Param) (hin : inhabExt ps = true) :
    DropPart.dropSome Fs (.Forall ps (.BooleanLiteral false)) (.BooleanLiteral false) = true := by
  simp [DropPart.dropSome, hin]

theorem dropSome_truthCheck_false (tot : Bool) {rule : String} (hr : DropRule rule)
    (Fs : List Fact) (ps : List Param) (hin : inhabExt ps = true) :
    truthCheck tot rule Fs (.Forall ps (.BooleanLiteral false)) (.BooleanLiteral false) = true :=
  truthCheck_drop hr (by simp [dropSome_false Fs ps hin])

/-- Dropping an `inhabTyExt` parameter of `PropType`, `FunctionType _ Unit`, `PiType _ Unit`,
or trivial refinement is accepted by `truthCheck` for both `"unused"` and `"drop-variables"`. -/
theorem dropSome_drop_ext_types (tot : Bool) {rule : String} (hr : DropRule rule)
    (Fs : List Fact) (x : Id) (Ts : List Ty) (qs : List Param) (b : Expr)
    (hoff : offX [x] b = true) :
    truthCheck tot rule Fs (.Forall [.Param x .PropType] b) (.Forall [] b) = true ∧
    truthCheck tot rule Fs (.Forall [.Param x (.FunctionType Ts .UnitType)] b) (.Forall [] b) = true ∧
    truthCheck tot rule Fs (.Forall [.Param x (.PiType qs .UnitType)] b) (.Forall [] b) = true ∧
    truthCheck tot rule Fs (.Forall [.Param x (.RefinementType x .UnitType (.BooleanLiteral true))] b)
      (.Forall [] b) = true :=
  ⟨dropSome_truthCheck_one tot hr Fs [] x .PropType [] b rfl inhabTyExt_prop (by simp [hoff]),
   dropSome_truthCheck_one tot hr Fs [] x (.FunctionType Ts .UnitType) [] b rfl
      (inhabTyExt_fn_unit Ts) (by simp [hoff]),
   dropSome_truthCheck_one tot hr Fs [] x (.PiType qs .UnitType) [] b rfl
      (inhabTyExt_pi_unit qs) (by simp [hoff]),
   dropSome_truthCheck_one tot hr Fs [] x (.RefinementType x .UnitType (.BooleanLiteral true)) [] b rfl
      (inhabTyExt_refinement_true x rfl) (by simp [hoff])⟩

/-- Dropping a `trivTrue`-refined parameter or a `FunctionType`/`PiType` returning any
`Drop.inertWit` type (including `trivTrue` refinements of `Int`, `Bool`, `Unit`) is accepted by
`truthCheck` for both `"unused"` and `"drop-variables"`. -/
theorem dropSome_drop_trivTrue_and_pi_inert (tot : Bool) {rule : String} (hr : DropRule rule)
    (Fs : List Fact) (x : Id) (Ts : List Ty) (qs : List Param) {U : Ty} {wu : Expr}
    (hu : Drop.inertWit U = some wu) {u : Ty} {p : Expr}
    (hp : Drop.trivTrue p = true) (hin : inhabTy u = true) (b : Expr)
    (hoff : offX [x] b = true) :
    truthCheck tot rule Fs (.Forall [.Param x (.RefinementType x u p)] b) (.Forall [] b) = true ∧
    truthCheck tot rule Fs (.Forall [.Param x (.FunctionType Ts U)] b) (.Forall [] b) = true ∧
    truthCheck tot rule Fs (.Forall [.Param x (.PiType qs U)] b) (.Forall [] b) = true :=
  ⟨dropSome_truthCheck_one tot hr Fs [] x (.RefinementType x u p) [] b rfl
      (inhabTy_refinement_trivTrue x hp hin) (by simp [hoff]),
   dropSome_truthCheck_one tot hr Fs [] x (.FunctionType Ts U) [] b rfl
      (inhabTyExt_fn_inert Ts hu) (by simp [hoff]),
   dropSome_truthCheck_one tot hr Fs [] x (.PiType qs U) [] b rfl
      (inhabTyExt_pi_inert qs hu) (by simp [hoff])⟩

/-! ## `merge`: `Merge.mergeCheck` and `Merge.mergeChain` -/

theorem mergeCheck_accepts (Fs : List Fact) (ps qs : List Param) (b : Expr)
    (hne : ps ≠ []) (hs : sep ps qs = true) (hd : ∀ y ∈ param_ids ps, y ∉ param_ids qs) :
    Merge.mergeCheck Fs (.Forall ps (.Forall qs b)) (.Forall (ps ++ qs) b) = true := by
  have := merge_accepts false Fs ps qs b hne hs hd
  rwa [truthCheck_merge] at this

theorem mergeCheck_nodup (Fs : List Fact) (ps qs : List Param) (b : Expr)
    (hne : ps ≠ []) (hn : (param_ids ps ++ param_ids qs).Nodup) :
    Merge.mergeCheck Fs (.Forall ps (.Forall qs b)) (.Forall (ps ++ qs) b) = true := by
  have := merge_nodup false Fs ps qs b hne hn
  rwa [truthCheck_merge] at this

theorem mergeChain_refl (acc : List Param) (b : Expr) :
    Merge.mergeChain acc b (.Forall acc b) = true := by
  cases b <;> simp [Merge.mergeChain, exprEq_self]

theorem mergeChain_step {acc qs : List Param} {b t' : Expr} (hs : sep acc qs = true)
    (hd : ∀ y ∈ param_ids acc, y ∉ param_ids qs)
    (hrest : Merge.mergeChain (acc ++ qs) b t' = true) :
    Merge.mergeChain acc (.Forall qs b) t' = true := by
  have hda : (param_ids acc).all (fun y => !(param_ids qs).contains y) = true :=
    List.all_eq_true.mpr fun y hy => by simp [List.contains_eq_mem, hd y hy]
  simp only [Merge.mergeChain, hs, hda, hrest, Bool.and_self, Bool.or_true]

theorem mergeChain_two (ps qs : List Param) (b : Expr) (hs : sep ps qs = true)
    (hd : ∀ y ∈ param_ids ps, y ∉ param_ids qs) :
    Merge.mergeChain ps (.Forall qs b) (.Forall (ps ++ qs) b) = true :=
  mergeChain_step hs hd (mergeChain_refl (ps ++ qs) b)

theorem mergeChain_three (ps qs rs : List Param) (b : Expr)
    (hs1 : sep ps qs = true) (hd1 : ∀ y ∈ param_ids ps, y ∉ param_ids qs)
    (hs2 : sep (ps ++ qs) rs = true) (hd2 : ∀ y ∈ param_ids (ps ++ qs), y ∉ param_ids rs) :
    Merge.mergeChain ps (.Forall qs (.Forall rs b)) (.Forall (ps ++ qs ++ rs) b) = true :=
  mergeChain_step hs1 hd1 (mergeChain_two (ps ++ qs) rs b hs2 hd2)

/-- An empty outer quantifier `forall () (forall qs b)` flattens to `forall qs b`. -/
theorem mergeCheck_empty_outer (Fs : List Fact) (qs : List Param) (b : Expr) :
    Merge.mergeCheck Fs (.Forall [] (.Forall qs b)) (.Forall qs b) = true := by
  simpa [Merge.mergeCheck] using mergeChain_refl qs b

theorem mergeCheck_empty_outer_truthCheck (tot : Bool) (Fs : List Fact) (qs : List Param)
    (b : Expr) :
    truthCheck tot "merge" Fs (.Forall [] (.Forall qs b)) (.Forall qs b) = true := by
  rw [truthCheck_merge]
  exact mergeCheck_empty_outer Fs qs b

/-- An empty outer quantifier followed by a chain of nested quantifiers flattens in one step. -/
theorem mergeCheck_empty_outer_chain (tot : Bool) (Fs : List Fact) (qs rs : List Param) (b : Expr)
    (hs : sep qs rs = true) (hd : ∀ y ∈ param_ids qs, y ∉ param_ids rs) :
    truthCheck tot "merge" Fs (.Forall [] (.Forall qs (.Forall rs b))) (.Forall (qs ++ rs) b) =
      true := by
  rw [truthCheck_merge]
  exact mergeChain_two qs rs b hs hd

/-- Unified converse theorem for `truthCheck tot "merge"` covering both empty and non-empty outer
parameter lists. -/
theorem merge_truthCheck_all (tot : Bool) (Fs : List Fact) (ps qs : List Param) (b : Expr)
    (hs : sep ps qs = true) (hd : ∀ y ∈ param_ids ps, y ∉ param_ids qs) :
    truthCheck tot "merge" Fs (.Forall ps (.Forall qs b)) (.Forall (ps ++ qs) b) = true := by
  cases ps with
  | nil => exact mergeCheck_empty_outer_truthCheck tot Fs qs b
  | cons p ps' => exact merge_accepts tot Fs (p :: ps') qs b (List.cons_ne_nil _ _) hs hd

/-! ## `matchers`: `Matchers.matchSet` and `Matchers.matchSame` -/

theorem setAdds_append (s : Expr) : ∀ (es1 es2 : List Expr),
    Matchers.setAdds s (es1 ++ es2) = Matchers.setAdds (Matchers.setAdds s es1) es2
  | [], _ => rfl
  | e :: es1, es2 => setAdds_append (.SetAdd s e) es1 es2

theorem matchSet_accepts (Fs : List Fact) (es : List Expr) (base : Ty) :
    Matchers.matchSet Fs (.FiniteSet es base) (Matchers.setAdds (.FiniteSet [] base) es) = true := by
  simp [Matchers.matchSet, exprEq_self]

theorem matchSet_stepCheck (Fs : List Fact) (es : List Expr) (base : Ty) :
    stepCheck "matchers" Fs (.FiniteSet es base) (Matchers.setAdds (.FiniteSet [] base) es) = true :=
  stepCheck_of (c := ⟨Matchers.matchSet, fun _ _ h => Matchers.matchSet_refines h⟩)
    (by simp [table, List.lookup]) (matchSet_accepts Fs es base)

theorem matchSet_rootCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (es : List Expr) (base : Ty) :
    rootCheck cs ss "matchers" Fs (.FiniteSet es base) (Matchers.setAdds (.FiniteSet [] base) es) =
      true :=
  rootCheck_of_stepCheck (matchSet_stepCheck Fs es base)

theorem matchSet_empty (Fs : List Fact) (base : Ty) :
    Matchers.matchSet Fs (.FiniteSet [] base) (.FiniteSet [] base) = true :=
  matchSet_accepts Fs [] base

theorem matchSet_singleton (Fs : List Fact) (e : Expr) (base : Ty) :
    Matchers.matchSet Fs (.FiniteSet [e] base) (.SetAdd (.FiniteSet [] base) e) = true :=
  matchSet_accepts Fs [e] base

theorem matchSame_accepts (Fs : List Fact) (t : Expr) :
    Matchers.matchSame Fs t t = true := by
  simp [Matchers.matchSame, exprEq_self]

theorem matchSame_eq (Fs : List Fact) (t t' : Expr) :
    Matchers.matchSame Fs t t' = true ↔ exprEq 1000 t t' = true :=
  Iff.rfl

theorem matchSame_stepCheck (Fs : List Fact) (t : Expr) :
    stepCheck "matchers" Fs t t = true :=
  stepCheck_of (c := ⟨Matchers.matchSame, fun _ _ h => Matchers.matchSame_refines h⟩)
    (by simp [table, List.lookup]) (matchSame_accepts Fs t)

theorem matchSame_rootCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t : Expr) :
    rootCheck cs ss "matchers" Fs t t = true :=
  rootCheck_of_stepCheck (matchSame_stepCheck Fs t)

/-! ## Widened `Drop.avoids` coverage (FP, rounding modes, BV casts, strings, bags, maps, finite collections) -/

theorem avoids_error (X : List Id) : avoids X .Error = true := rfl

theorem avoids_fp_literal (X : List Id) (e s b : Int) : avoids X (.FPLiteral e s b) = true := rfl

theorem avoids_rounding_modes (X : List Id) :
    avoids X .RoundNearestTiesToEven = true ∧
    avoids X .RoundNearestTiesToAway = true ∧
    avoids X .RoundTowardPositive = true ∧
    avoids X .RoundTowardNegative = true ∧
    avoids X .RoundTowardZero = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem avoids_bv_casts (X : List Id) {a : Expr} (w : Int) (s : Bool) (h : avoids X a = true) :
    avoids X (.BVNarrowingCast a w) = true ∧
    avoids X (.BVWideningCast a w) = true ∧
    avoids X (.BVUnsignedToSigned a) = true ∧
    avoids X (.BVSignedToUnsigned a) = true ∧
    avoids X (.IntToBV w s a) = true :=
  ⟨h, h, h, h, h⟩

theorem avoids_substring (X : List Id) {c a b : Expr} (hc : avoids X c = true)
    (ha : avoids X a = true) (hb : avoids X b = true) :
    avoids X (.SubString c a b) = true := by
  simp [avoids, hc, ha, hb]

theorem avoids_fp_unary (X : List Id) {a : Expr} (e s : Int) (h : avoids X a = true) :
    avoids X (.FPUMinus a) = true ∧
    avoids X (.FPAbs a) = true ∧
    avoids X (.FPFromBinary e s a) = true ∧
    avoids X (.FPToReal a) = true ∧
    avoids X (.FPIsZero a) = true ∧
    avoids X (.FPIsInfinite a) = true ∧
    avoids X (.FPIsNaN a) = true ∧
    avoids X (.FPIsNegative a) = true ∧
    avoids X (.FPIsPositive a) = true ∧
    avoids X (.FPIsNormal a) = true ∧
    avoids X (.FPIsSubnormal a) = true :=
  ⟨h, h, h, h, h, h, h, h, h, h, h⟩

theorem avoids_fp_ops (X : List Id) {r a b c : Expr} (e s w : Int) (sg : Bool)
    (hr : avoids X r = true) (ha : avoids X a = true)
    (hb : avoids X b = true) (hc : avoids X c = true) :
    avoids X (.FPEquals a b) = true ∧
    avoids X (.FPMax a b) = true ∧
    avoids X (.FPMin a b) = true ∧
    avoids X (.FPRound r a) = true ∧
    avoids X (.Sqrt r a) = true ∧
    avoids X (.FPCast e s r a) = true ∧
    avoids X (.FPToBV w sg r a) = true ∧
    avoids X (.FPAdd r a b) = true ∧
    avoids X (.FPSub r a b) = true ∧
    avoids X (.FPMul r a b) = true ∧
    avoids X (.FPDiv r a b) = true ∧
    avoids X (.FPFMA r a b c) = true := by
  simp [avoids, hr, ha, hb, hc]

theorem avoids_bag_ops (X : List Id) {a b : Expr} (ha : avoids X a = true)
    (hb : avoids X b = true) :
    avoids X (.BagAdd a b) = true ∧
    avoids X (.MultiplicityInBag a b) = true ∧
    avoids X (.BagIntersection a b) = true ∧
    avoids X (.BagUnion a b) = true ∧
    avoids X (.BagDifference a b) = true := by
  simp [avoids, ha, hb]

theorem avoids_map_ops (X : List Id) {c a b : Expr} (hc : avoids X c = true)
    (ha : avoids X a = true) (hb : avoids X b = true) :
    avoids X (.MapApply a b) = true ∧
    avoids X (.MapUpdated c a b) = true ∧
    avoids X (.MapMerge c a b) = true := by
  simp [avoids, hc, ha, hb]

theorem avoids_finite_collections (X : List Id) {es : List Expr} {ps : List ExprPair}
    {d : Expr} (bt kt vt : Ty)
    (hes : avoidsL X es = true) (hps : avoidsP X ps = true) (hd : avoids X d = true) :
    avoids X (.FiniteSet es bt) = true ∧
    avoids X (.FiniteBag ps bt) = true ∧
    avoids X (.FiniteMap ps d kt vt) = true := by
  simp [avoids, hes, hps, hd]

end Inox.Steps.AcceptsDropMerge
