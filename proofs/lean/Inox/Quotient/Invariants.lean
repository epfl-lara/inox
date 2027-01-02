/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Propositions
import all Inox.Semantics

@[expose] public section


/-!
# Invariants and refinements that don't hang on what is assumed

The conditions of `exists_exact` on the invariants of a program and on the predicates that refine
the fields of its data, from a check of their bodies and of the functions that they call. An
invariant is first-order (`FirstOrder`), and the values of the sort may hold any function, or it may
build and apply functions (`Clean`), and the check only accepts the sort where its values hold no
function, as `Decls.inv` asks. A function that these values hold may assume propositions, so that
the results of an invariant that applies it may hang on them.

The results of the invariants of data may be propositions (`InvDecls.props`), as those of quantifiers,
if the propositions nest at most as deep as is declared, and quantify over values that have their
types whatever is assumed. The sorts of these values are declared in levels (`InvDecls.levels`): the
invariants of one level may quantify over values of the levels below.

Limits:

- where a representation holds a function, all the invariants of the program have to be first-order
  (`exists_exact_reps`), and the laws of the equivalences on `AnyRep` are a hypothesis: they are not
  derived from those that Stainless proves;
- so are they where a refinement of the fields of data has a proposition as its result, or where an
  invariant of data has quantifiers over types with parameters, or propositions that nest without a
  bound, as those of a recursive function do;
- an invariant that builds or applies functions is only accepted on values that hold none;
- `anyRep_iff` refuses fields of dependent tuple types.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.Joined
open Inox.Equivalent (RR scalar)
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Values without functions -/

mutual
/-- The values of the type hold no function, where those of the sorts at type arguments of `N`
don't. -/
def noFnT (N : List (Id × List Ty)) : ST → Bool
  | .sh _ | .rep _ _ => true
  | .tup Ts => noFnA N Ts
  | .adt s θ | .raw s θ => inList N s θ
  | .map _ V => noFnT N V
  | .fn _ _ | .prop => false
  | .both T U => noFnT N T || noFnT N U
def noFnA (N : List (Id × List Ty)) : List ST → Bool
  | [] => true
  | T :: Ts => noFnT N T && noFnA N Ts
end

theorem noFnA_mem {N : List (Id × List Ty)} : ∀ {Ts : List ST}, noFnA N Ts = true →
    ∀ T ∈ Ts, noFnT N T = true
  | [], _, _, h => by cases h
  | U :: Ts, h, T, m => by
    simp only [noFnA, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact noFnA_mem h.2 T m

section
variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  (hR : ∀ f θ x, Rep f θ x → NoFn x)
include hR

/-- The values of shapes hold no function, where representations don't. -/
theorem noFn_hasS {F : Id → List Ty → Option (List Shape)} {T : Shape} {v : Value}
    (h : HasS O P F Rep T v) : NoFn v := by
  induction h with
  | @base k v h => cases v <;> simp [baseKind] at h <;> exact .scalar rfl
  | tuple hl _ ih =>
    refine .tup fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm
  | set _ ih => exact .set ih
  | bag _ _ ih => exact .bag ih
  | map _ _ _ _ _ _ i1 i2 i3 => exact .map i1 i2 i3
  | adt _ _ _ hl _ ih =>
    refine .adt fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm
  | quot _ _ h => exact .adt fun v hv => by cases hv with
    | head => exact hR _ _ _ h
    | tail _ h => cases h

/-- Values that are related at a type of values without functions hold none. -/
theorem noFn_related {D : Rules} {Te : List TypeBinding → List TypeBinding → Prop}
    {N : List (Id × List Ty)} (hN : ∀ c s θ Ts, ctorSort P c = some s → inList N s θ = true →
      D.FT c θ = some Ts → noFnA N Ts = true) {T : ST} {a b : Value}
    (h : R D O P Rep Te T a b) : noFnT N T = true → NoFn a ∧ NoFn b := by
  have get : ∀ {Ts : List ST} {xs ys : List Value}, noFnA N Ts = true → xs.length = Ts.length →
      ys.length = Ts.length → (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a →
        ys[i]? = some b → noFnT N T = true → NoFn a ∧ NoFn b) →
          (∀ x ∈ xs, NoFn x) ∧ ∀ y ∈ ys, NoFn y := by
    intro Ts xs ys hT h1 h2 ih
    constructor
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (ih i Ts[i] xs[i] ys[i] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
        (List.getElem?_eq_getElem _) (noFnA_mem hT _ (List.getElem_mem _))).1
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (ih i Ts[i] xs[i] ys[i] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
        (List.getElem?_eq_getElem _) (noFnA_mem hT _ (List.getElem_mem _))).2
  induction h with
  | sh h => intro _; exact ⟨noFn_hasS hR h.1.1, noFn_hasS hR h.2.1.1⟩
  | tup h1 h2 _ ih =>
    intro hT
    have := get (by simpa only [noFnT] using hT) h1 h2 ih
    exact ⟨.tup this.1, .tup this.2⟩
  | adt h1 _ h3 h4 h5 _ _ _ ih | raw h1 _ h3 h4 h5 _ ih =>
    intro hT
    have := get (hN _ _ _ _ h1 (by simpa only [noFnT] using hT) h3) h4 h5 ih
    exact ⟨.adt this.1, .adt this.2⟩
  | map l r h1 h2 _ _ _ _ _ _ _ _ i1 i2 _ i3l i3r _ =>
    intro hT
    simp only [noFnT] at hT
    exact ⟨.map (fun k v m => noFn_hasS hR (h1 k v m).1.1) (fun k v m => (i1 k v m hT).1) (i3l hT).1,
      .map (fun k v m => noFn_hasS hR (h2 k v m).1.1) (fun k v m => (i2 k v m hT).2) (i3r hT).2⟩
  | clo => intro hT; simp [noFnT] at hT
  | opq => intro hT; simp [noFnT] at hT
  | prop => intro hT; simp [noFnT] at hT
  | rep h => intro _; exact ⟨hR _ _ _ h.1, hR _ _ _ h.2.1⟩
  | both _ _ i1 i2 =>
    intro hT
    simp only [noFnT, Bool.or_eq_true] at hT
    exact hT.elim i1 i2

end

/-! ## Invariants and refinements -/

mutual
/-- The type of a field: its refinements are predicates of `hoE`. -/
def fieldB (S B K : Id → Bool) : Ty → Bool
  | .RefinementType _ u p => hoE true S K p && boolE B p && fieldB S B K u
  | .TupleType ts | .ADTType _ ts => fieldsB S B K ts
  | .SetType t | .BagType t => fieldB S B K t
  | .MapType t u => fieldB S B K t && fieldB S B K u
  | .SigmaType _ _ => false
  | _ => true
def fieldsB (S B K : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => fieldB S B K t && fieldsB S B K ts
end

section
variable {O : Oracle} {P : Program} {S B K : Id → Bool}

mutual
theorem fieldOk_of (hp : ∀ p, hoE true S K p = true → boolE B p = true → ExprAlike O P p) :
    ∀ {t : Ty}, fieldB S B K t = true → FieldOk O P t
  | .RefinementType x u p, h => by
    simp only [fieldB, Bool.and_eq_true] at h
    simp only [FieldOk]
    exact ⟨fieldOk_of hp h.2, hp _ h.1.1 h.1.2⟩
  | .TupleType _, h | .ADTType _ _, h => by
    simp only [fieldB] at h; simp only [FieldOk]; exact fieldsOk_of hp h
  | .SetType _, h | .BagType _, h => by
    simp only [fieldB] at h; simp only [FieldOk]; exact fieldOk_of hp h
  | .MapType _ _, h => by
    simp only [fieldB, Bool.and_eq_true] at h
    simp only [FieldOk]; exact ⟨fieldOk_of hp h.1, fieldOk_of hp h.2⟩
  | .SigmaType _ _, h => by simp [fieldB] at h
  | .FunctionType _ _, _ | .PiType _ _, _ | .IntegerType, _ | .BooleanType, _
  | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _
  | .RoundingModeType, _ | .PropType, _ | .TypeParameter _, _ => by simp only [FieldOk]
theorem fieldsOk_of (hp : ∀ p, hoE true S K p = true → boolE B p = true → ExprAlike O P p) :
    ∀ {ts : List Ty}, fieldsB S B K ts = true → FieldsOk O P ts
  | [], _ => by simp only [FieldsOk]
  | t :: ts, h => by
    simp only [fieldsB, Bool.and_eq_true] at h
    simp only [FieldsOk]; exact ⟨fieldOk_of hp h.1, fieldsOk_of hp h.2⟩
end

end

section
variable {O : Oracle} (hO : O.SoundRest) {P : Program} {S Q B K : Id → Bool} (hS : Clean P true S K)
  (hQ : Clean P false Q K) (hE : EqsIn P Q) (hSQ : ∀ f, S f = true → Q f = true) (hB : Bools P B)
include hO hS hQ hE hSQ hB

/-- The calls of functions of `S` with Boolean results have the same whatever is assumed, on values
without functions. -/
theorem clean_calls {f : Id} (h1 : S f = true) (h2 : B f = true) (θ : List Ty) {v : Value}
    (hv : NoFn v) : CallsAlike O P f θ v := by
  intro qa qa' n tps tps' tys tys' r _ _ h
  obtain ⟨b, rfl⟩ := call_boolean hB (fun _ e env r he h => eval_boolean hB he h) h2 h
  refine ⟨b, n, rfl, ?_⟩
  rw [call_with_eq] at h ⊢
  have hO1 := Oracle.soundRest_withAnswers hO qa
  have hO2 := Oracle.soundRest_withAnswers hO qa'
  have := call_vr (gd := true) (gd' := true) (n := n) (t := tys) (t' := tys') hS
    (fun _ => eval_vr hO1 hO2 hQ hE hS hSQ (n - 1)) h1 (tps := tps) (tps' := tps')
    (.cons (hv.vr (H := fun b => hoE true S K b = true)) .nil)
  rw [h] at this
  obtain ⟨w, e, hw⟩ := this.ok rfl
  rw [e]
  cases hw; rfl

omit hB in
/-- Functions of `S` accept the same values without functions, whatever is assumed. -/
theorem clean_taken {f : Id} (h1 : S f = true) (θ : List Ty) {v : Value} (hv : NoFn v) :
    CallsTaken O P f θ v := by
  intro qa qa' n tps tps' tys tys' r _ _ h hr
  rw [call_with_eq] at h
  have := call_vr (gd := true) (gd' := true) (n := n) (t := tys) (t' := tys') hS
    (fun _ => eval_vr (Oracle.soundRest_withAnswers hO qa) (Oracle.soundRest_withAnswers hO qa')
      hQ hE hS hSQ (n - 1)) h1 (tps := tps) (tps' := tps')
    (.cons (hv.vr (H := fun b => hoE true S K b = true)) .nil)
  rw [h] at this
  obtain ⟨w, e, hw⟩ := this.ok rfl
  refine ⟨w, n, by rw [call_with_eq]; exact e, ?_⟩
  rcases hr with rfl | ⟨_, _, rfl⟩
  · cases hw; exact .inl rfl
  · cases hw with
    | scalar h => cases h
    | prop => exact .inr ⟨_, _, rfl⟩

theorem clean_expr {p : Expr} (h1 : hoE true S K p = true) (h2 : boolE B p = true) :
    ExprAlike O P p := by
  intro qa qa' n tys tys' vs r _ hv h
  obtain ⟨b, rfl⟩ := eval_boolean hB h2 h
  refine ⟨b, n, rfl, ?_⟩
  rw [eval_with_eq] at h ⊢
  have := eval_vr (gd := true) (gd' := true) (Oracle.soundRest_withAnswers hO qa)
    (Oracle.soundRest_withAnswers hO qa') hQ hE hS hSQ n (t := tys) (t' := tys') h1 hv.vr
  unfold EvA at this
  rw [h] at this
  obtain ⟨w, e, hw⟩ := this.ok rfl
  rw [e]
  cases hw; rfl

theorem clean_field {t : Ty} (h : fieldB S B K t = true) : FieldOk O P t :=
  fieldOk_of (fun _ => clean_expr hO hS hQ hE hSQ hB) h

end

/-! ## The check -/

/-- The names of functions that the check of invariants reads: those that are first-order (`fo`),
those that don't assume propositions (`ho`), those that are called without checking assumptions
(`un`), the equivalences and the functions of `ho` among them, and those that have Boolean results
(`bools`), with sorts whose values hold no function, at type arguments (`noFn`). The results of the
functions of `props` are propositions, which nest as deep as the number says and quantify over
values of the sorts of the first of the `levels`. A level has sorts at type arguments, and the
functions whose results are propositions that quantify over the values of the next level. -/
structure InvDecls where
  fo : List Id := []
  ho : List Id := []
  un : List Id := []
  bools : List Id := []
  noFn : List (Id × List Ty) := []
  props : List (Id × Nat) := []
  levels : List (List (Id × List Ty) × List (Id × Nat)) := []

/-- The constructors of `invIn P B` are of sorts whose invariants, if any, have Boolean results. -/
theorem invIn_bool {P : Program} {B : Id → Bool} (hB : Bools P B) : ∀ c c' s fs,
    invIn P B c = true → lookup_ctor (ctors P) c = .Ok (.Constructor c' s fs) →
    ∀ m xs f eq, lookup_sort (sorts P) s = .Ok (.Sort m xs (some f) eq) →
      ∀ (O : Oracle) qa n tps t vs p e, call_with O qa P true n f tps t vs ≠ .Ok (.PropV p e) := by
  intro c c' s fs hc hk m xs f eq hl O qa n tps t vs p e he
  have hf : B f = true := by simpa [invIn, hk, hl] using hc
  obtain ⟨b, hb⟩ := call_boolean hB (fun _ e env r he h => eval_boolean hB he h) hf he
  cases hb

/-- The bodies of the functions of the list satisfy `p`. -/
def bodiesB (P : Program) (fs : List Id) (p : Expr → Bool) : Bool :=
  fs.all fun f => match lookup_fun (funs P) f with
    | .Ok (.FunDef _ _ _ _ _ b) => p b
    | _ => true

/-- The sort has no invariant, or one of the list. -/
def invOf (P : Program) (fs : List Id) (s : Id) : Bool :=
  match lookup_sort (sorts P) s with
  | .Ok (.Sort _ _ (some f) _) => fs.contains f
  | _ => true

/-- The invariant and the equivalence of a sort are in the lists. -/
def sortB (P : Program) (dc : Decls) (I : InvDecls) : ADTSort → Bool
  | .Sort s _ inv eq =>
    (inv.all fun f => I.ho.contains f &&
      (invOf P I.fo s || dc.inv.contains s)) && eq.all I.un.contains

/-- How deep the propositions of a function of the list nest. -/
def depth (l : List (Id × Nat)) (f : Id) : Option Nat := (l.find? fun p => p.1 == f).map (·.2)

/-- The types that the invariants above these levels quantify over. -/
def quantT (ls : List (List (Id × List Ty) × List (Id × Nat))) (t : Ty) : Bool :=
  closedT t && detB (inList (ls.head?.elim [] (·.1))) t

/-- The propositions of the functions of the list nest as deep as it says, and quantify over the
types of `Q`. -/
def propsB (P : Program) (S B : Id → Bool) (Q : Ty → Bool) (l : List (Id × Nat)) : Bool :=
  l.all fun p => match lookup_fun (funs P) p.1 with
    | .Ok (.FunDef _ _ _ _ _ b) => propE Q S B (depth l) (invIn P B) b p.2
    | _ => true

/-- The sorts of the levels hold data without refinements that hang on what is assumed, at their type
arguments, and their invariants have Boolean results, or propositions of the level. -/
def levelsB (P : Program) (S B : Id → Bool) : List (List (Id × List Ty) × List (Id × Nat)) → Bool
  | [] => true
  | (V, l) :: ls => levelsB P S B ls && propsB P S B (quantT ls) l && V.all fun p =>
    (match lookup_sort (sorts P) p.1 with
      | .Ok (.Sort _ _ (some f) _) => B f || (depth l f).isSome
      | _ => true) &&
    allCtors P p.1 fun c => (match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ _ fs) => (param_types fs).all (fieldB S B (invIn P B))
      | _ => true) && (fieldTysB P c p.2).all (detBs (inList V))

/-- The invariants of the program don't hang on what is assumed, on the values that the check
accepts. -/
def checkInvs (P : Program) (dc : Decls) (I : InvDecls) : Bool :=
  bodiesB P I.fo (foE I.fo.contains (invInB P I.fo.contains)) &&
  bodiesB P I.ho (hoE true I.ho.contains (invIn P I.bools.contains)) &&
    bodiesB P I.un (hoE false I.un.contains (invIn P I.bools.contains)) &&
  bodiesB P I.bools (boolE I.bools.contains) && I.ho.all I.un.contains &&
  (sorts P).all (sortB P dc I) &&
  I.noFn.all (fun p => allCtors P p.1 fun c => (dc.ft P c p.2).all (noFnA I.noFn)) &&
  (levelsB P I.ho.contains I.bools.contains I.levels &&
    propsB P I.ho.contains I.bools.contains (quantT I.levels) I.props) &&
  dc.data.all fun p => invOf P I.fo p.1 || inList I.noFn p.1 p.2

/-- The quotients of the program are of data, the fields of the sorts of data are only refined by
predicates that don't assume propositions and have Boolean results, and the invariants of these sorts
have Boolean results, or propositions of `props`. -/
def checkData (E : Bool → Id → Bool) (P : Program) (I : InvDecls) : Bool :=
  (sorts P).all (fun
    | .Sort s _ inv _ =>
      !E true s || inv.all fun f => I.bools.contains f || (depth I.props f).isSome) &&
  (ctors P).all fun
    | .Constructor c _ _ =>
      match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ s fs) =>
        (!E true s || (param_types fs).all (fieldB I.ho.contains I.bools.contains (invIn P I.bools.contains))) &&
          ((sort_equality P c).isNone || E true s)
      | _ => true

theorem bodiesB_ok {P : Program} {fs : List Id} {p : Expr → Bool} (h : bodiesB P fs p = true)
    {f g : Id} {xs : List Id} {ps : List Id} {pt : List Ty} {r : Ty} {b : Expr}
    (hf : fs.contains f = true) (hl : lookup_fun (funs P) f = .Ok (.FunDef g xs ps pt r b)) :
    p b = true := by
  have := List.all_eq_true.1 h f (by simpa using hf)
  rwa [hl] at this

theorem lookup_sort_spec {s : Id} {d : ADTSort} : ∀ {ss : List ADTSort},
    lookup_sort ss s = .Ok d → d ∈ ss ∧ ∃ xs inv eq, d = .Sort s xs inv eq
  | [], h => by simp [lookup_sort] at h
  | .Sort _ _ _ _ :: ss, h => by
    simp only [lookup_sort] at h
    split at h
    · next e => cases h; subst e; exact ⟨.head _, _, _, _, rfl⟩
    · exact ⟨.tail _ (lookup_sort_spec h).1, (lookup_sort_spec h).2⟩

section
variable {P : Program} {dc : Decls} {I : InvDecls} (h : checkInvs P dc I = true)
include h

theorem checkInvs_sort {s n f : Id} {xs : List Id} {eq : Option Id}
    (hl : lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq)) :
    I.ho.contains f = true ∧
      (I.fo.contains f = true ∨ dc.inv.contains s = true) := by
  simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hm, _, _, _, e⟩ := lookup_sort_spec hl
  cases e
  have := h.1.1.1.2 _ hm
  simp only [sortB, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, invOf, hl] at this
  exact this.1

theorem checkInvs_sub {f : Id} (hf : I.ho.contains f = true) : I.un.contains f = true := by
  simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.2 f (by simpa using hf)

theorem checkInvs_fo : FirstOrder P I.fo.contains := by
  simp only [checkInvs, Bool.and_eq_true] at h
  exact fun _ _ _ _ _ _ _ hf hl => bodiesB_ok h.1.1.1.1.1.1.1.1 hf hl

theorem checkInvs_bools : Bools P I.bools.contains := by
  simp only [checkInvs, Bool.and_eq_true] at h
  exact fun _ _ _ _ _ _ _ hf hl => bodiesB_ok h.1.1.1.1.1.2 hf hl

theorem checkInvs_ho : Clean P true I.ho.contains (invIn P I.bools.contains) := by
  refine ⟨fun _ _ _ _ _ hl => (checkInvs_sort h hl).1, fun _ _ _ _ _ _ _ hf hl => ?_,
    fun _ => invIn_bool (checkInvs_bools h)⟩
  simp only [checkInvs, Bool.and_eq_true] at h
  exact bodiesB_ok h.1.1.1.1.1.1.1.2 hf hl

theorem checkInvs_un : Clean P false I.un.contains (invIn P I.bools.contains) := by
  refine ⟨fun _ _ _ _ _ hl => checkInvs_sub h (checkInvs_sort h hl).1,
    fun _ _ _ _ _ _ _ hf hl => ?_, fun e => by cases e⟩
  simp only [checkInvs, Bool.and_eq_true] at h
  exact bodiesB_ok h.1.1.1.1.1.1.2 hf hl

theorem checkInvs_eqs : EqsIn P I.un.contains := by
  simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
  intro c f he
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [sort_equality] at he
  split at he
  · split at he
    · next hl =>
      subst he
      have := h.1.1.1.2 _ (lookup_sort_spec hl).1
      simp only [sortB, Option.all_some, Bool.and_eq_true] at this
      exact this.2
    · cases he
  · cases he

variable {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.SoundRest)
include hO

theorem checkInvs_calls {f : Id} (h1 : I.ho.contains f = true) (h2 : I.bools.contains f = true)
    (θ : List Ty) {v : Value} (hv : NoFn v) : CallsAlike O P f θ v :=
  clean_calls hO (checkInvs_ho h) (checkInvs_un h) (checkInvs_eqs h) (fun _ => checkInvs_sub h)
    (checkInvs_bools h) h1 h2 θ hv

theorem checkInvs_taken {f : Id} (h1 : I.ho.contains f = true) (θ : List Ty) {v : Value}
    (hv : NoFn v) : CallsTaken O P f θ v :=
  clean_taken hO (checkInvs_ho h) (checkInvs_un h) (checkInvs_eqs h) (fun _ => checkInvs_sub h) h1 θ hv

omit h hO in
theorem propsB_ok {S B : Id → Bool} {Q : Ty → Bool} {l : List (Id × Nat)}
    (h : propsB P S B Q l = true) : Props Q S B (depth l) (invIn P B) P := by
  intro f g xs ps pt r b k hk hl
  simp only [depth, Option.map_eq_some_iff] at hk
  obtain ⟨⟨f', k'⟩, h1, rfl⟩ := hk
  have h2 := List.find?_some h1
  simp only [beq_iff_eq] at h2
  subst h2
  have := List.all_eq_true.1 h _ (List.mem_of_find?_eq_some h1)
  simpa only [hl] using this

omit h hO in
theorem depth_some {f : Id} {b : Bool} {l : List (Id × Nat)} (h : (b || (depth l f).isSome) = true) :
    b = true ∨ ∃ k, depth l f = some k := by
  rw [Bool.or_eq_true] at h
  exact h.imp id Option.isSome_iff_exists.1

omit h hO in
theorem quantT_ok {ls : List (List (Id × List Ty) × List (Id × Nat))} (t : Ty)
    (h : quantT ls t = true) :
    closedT t = true ∧ detB (inList (ls.head?.elim [] (·.1))) t = true := by
  simpa only [quantT, Bool.and_eq_true] using h

/-- The values of the types that invariants quantify over have them whatever is assumed. -/
theorem levels_ok (hT : O.TypingWF P0) : ∀ {ls : List (List (Id × List Ty) × List (Id × Nat))},
    levelsB P I.ho.contains I.bools.contains ls = true →
      DetFields O P (inList (ls.head?.elim [] (·.1))) ∧ InvDet O P (inList (ls.head?.elim [] (·.1)))
  | [], _ => ⟨fun _ _ _ _ _ h => by simp [inList] at h, fun h => by simp [inList] at h⟩
  | (V, l) :: ls, hl => by
    simp only [levelsB, Bool.and_eq_true, List.all_eq_true] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    obtain ⟨hW, hI⟩ := levels_ok hT h1
    have hV : DetFields O P (inList V) := by
      intro s θ c k fs hm hc
      have hs : ctorSort P c = some s := by
        cases P; simp only [ctors] at hc; simp only [ctorSort, hc]
      have := allCtors_ok (h3 _ (inList_mem hm)).2 hs
      simp only [hc, Bool.and_eq_true, List.all_eq_true] at this
      refine ⟨fun t m => clean_field hO (checkInvs_ho h) (checkInvs_un h) (checkInvs_eqs h)
        (fun _ => checkInvs_sub h) (checkInvs_bools h) (this.1 t m), fun ts hf => ?_⟩
      simpa only [fieldTysB_eq, hf, Option.all_some] using this.2
    refine ⟨hV, invDet_props hT hO (checkInvs_ho h) (checkInvs_un h) (checkInvs_eqs h)
      (fun _ => checkInvs_sub h) (checkInvs_bools h) (propsB_ok h2) hW hI quantT_ok hV
      fun s θ n xs f eq hm hs => ?_⟩
    have := (h3 _ (inList_mem hm)).1
    simp only [hs] at this
    exact depth_some this

theorem checkInvs_det {W : Id → List Ty → Bool} (hT : O.TypingWF P0) (hW : DetFields O P W)
    (hB : ∀ s θ n xs f eq, W s θ = true → lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq) →
      I.bools.contains f = true ∨ ∃ k, depth I.props f = some k) : InvDet O P W := by
  have hl := h
  simp only [checkInvs, Bool.and_eq_true] at hl
  obtain ⟨h1, h2⟩ := levels_ok h hO hT hl.1.2.1
  intro _ _ _ _ _ _ _ _ _ _ _ _
  exact invDet_props hT hO (checkInvs_ho h) (checkInvs_un h) (checkInvs_eqs h)
    (fun _ => checkInvs_sub h) (checkInvs_bools h) (propsB_ok hl.1.2.2) h1 h2 quantT_ok hW hB

omit hO in
/-- An invariant that the check accepts is first-order, or the values that programs compute or compare
hold no function. -/
theorem checkInvs_kept {Rep : Id → List Ty → Value → Prop}
    (hR : ((sorts P).all fun | .Sort s _ _ _ => invOf P I.fo s) = true ∨ ∀ f θ x, Rep f θ x → NoFn x)
    {Te : List TypeBinding → List TypeBinding → Prop} {c k s : Id} {fs : List Param} {n : Id}
    {ys : List Id} {f : Id} {eq : Option Id} {θ : List Ty} {xs : List Value}
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hl : lookup_sort (sorts P) s = .Ok (.Sort n ys (some f) eq))
    (hk : Kept (dc.rules P O) O P Rep Te c θ xs) :
    I.fo.contains f = true ∨ NoFn (.ADTV c θ xs) := by
  obtain ⟨s', hk⟩ := hk
  obtain ⟨-, h3⟩ := checkInvs_sort h hl
  by_cases hf : I.fo.contains f = true
  · exact .inl hf
  have h3 := h3.resolve_left hf
  have hR := hR.resolve_left fun h => by
    obtain ⟨hm, _, _, _, e⟩ := lookup_sort_spec hl
    have := List.all_eq_true.1 h _ hm
    cases e
    simp only [invOf, hl, hf, Bool.false_eq_true] at this
  refine .inr ?_
  rcases hk with hk | hk
  · exact noFn_hasS hR hk
  have hN : ∀ c s θ Ts, ctorSort P c = some s → inList I.noFn s θ = true →
      (dc.rules P O).FT c θ = some Ts → noFnA I.noFn Ts = true := by
    intro c s θ Ts hc hm hT
    simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
    have := allCtors_ok (h.1.1.2 _ (inList_mem hm)) hc
    simp only [Decls.rules] at hT
    simpa only [hT, Option.all_some] using this
  cases hk with
  | @raw _ _ _ Ts _ _ e1 e2 e3 e4 e5 e6 =>
  have es : s' = s := by
    cases P; simp only [ctors] at hc; simp only [ctorSort, hc, Option.some.injEq] at e1
    exact e1.symm
  subst es
  have hTs : noFnA I.noFn Ts = true := by
    by_cases hd : inList dc.data s' θ = true
    · simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
      have := h.2 _ (inList_mem hd)
      simp only [invOf, hl, hf, Bool.or_eq_true, Bool.false_eq_true, false_or] at this
      exact hN _ _ _ _ e1 this e3
    · simp only [Decls.rules, Decls.ft] at e3
      split at e3
      · cases e3
      · next hs =>
        simp only [Decls.skip, e1, h3, hd, Bool.true_and, Bool.not_false,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_not] at hs
        simp only [Decls.cmpCtor, Bool.and_eq_true] at hs
        obtain ⟨-, hs⟩ := hs
        split at hs
        · next ts hts =>
          simp only [hts, Option.map_some, Option.some.injEq, stA_map hs] at e3
          subst e3
          have : ∀ Ss : List Shape, noFnA I.noFn (Ss.map .sh) = true := by
            intro Ss
            induction Ss with
            | nil => rfl
            | cons _ _ ih => simp only [List.map_cons, noFnA, noFnT, ih, Bool.and_self]
          exact this _
        · cases hs
  have := (noFn_related hR hN (.tup e4 e5 e6) (by simpa only [noFnT] using hTs)).1
  cases this with
  | scalar h => cases h
  | tup h => exact .adt h

/-- The invariants that the check accepts accept the same values of the classes of those that programs
compute or compare, whatever is assumed of propositions. -/
theorem checkInvs_classes {Rep : Id → List Ty → Value → Prop}
    (hR : ((sorts P).all fun | .Sort s _ _ _ => invOf P I.fo s) = true ∨ ∀ f θ x, Rep f θ x → NoFn x)
    {Te : List TypeBinding → List TypeBinding → Prop} : InvClasses (dc.rules P O) O P Rep Te := by
  intro c k s fs n ys f eq θ xs hc hl ⟨zs, hs, hk⟩ _ _ _ _ _ _ _ _
  rcases checkInvs_kept h hR hc hl hk with hf | hn
  · exact (checkInvs_fo h).taken hO hf θ _
  · exact checkInvs_taken h hO (checkInvs_sort h hl).1 θ ((noFn_class (hs.map (Value.ADTV c θ)
      fun _ _ h => Equivalent.ev_adt h)).2 hn)

theorem checkInvs_alike {Rep : Id → List Ty → Value → Prop}
    (hR : ((sorts P).all fun | .Sort s _ _ _ => invOf P I.fo s) = true ∨ ∀ f θ x, Rep f θ x → NoFn x)
    {Te : List TypeBinding → List TypeBinding → Prop} : InvAlike (dc.rules P O) O P Rep Te :=
  InvClasses.alike fun hc hl hk => checkInvs_classes h hO hR hc hl hk

omit h hO in
theorem checkData_bools {E : Bool → Id → Bool} (hP : checkData E P I = true)
    (s : Id) (θ : List Ty) (n : Id) (xs : List Id) (f : Id) (eq : Option Id)
    (hs : dataSort E s θ = true) (hl : lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq)) :
    I.bools.contains f = true ∨ ∃ k, depth I.props f = some k := by
  simp only [checkData, Bool.and_eq_true, List.all_eq_true] at hP
  obtain ⟨hm, _, _, _, e⟩ := lookup_sort_spec hl
  cases e
  have := hP.1 _ hm
  simp only [dataSort, Bool.and_eq_true] at hs
  simp only [hs.1, Bool.not_true, Bool.false_or, Option.all_some] at this
  exact depth_some this

theorem checkData_ok {E : Bool → Id → Bool}
    (hP : checkData E P I = true) : DataProgram E O P := by
  simp only [checkData, Bool.and_eq_true, List.all_eq_true] at hP
  replace hP := hP.2
  have key : ∀ {c k s fs}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      (E true s = true → ∀ t ∈ param_types fs, fieldB I.ho.contains I.bools.contains (invIn P I.bools.contains) t = true) ∧
        ((sort_equality P c).isNone = true ∨ E true s = true) := by
    intro c k s fs hk
    obtain ⟨h3, h4⟩ := lookup_ctor_spec hk
    have := hP _ h3
    simp only [ctorId] at h4
    subst h4
    simp only [hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at this
    exact ⟨fun he => this.1.resolve_left (by simp [he]), this.2⟩
  refine ⟨fun c k s fs hk he t m => clean_field hO (checkInvs_ho h) (checkInvs_un h)
    (checkInvs_eqs h) (fun _ => checkInvs_sub h) (checkInvs_bools h) ((key hk).1 he t m),
    fun c s f hs he => ?_⟩
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hs
  exact (key hk).2.resolve_left (by simp [he])

end

/-- Where the quotients are of data, and the invariants and the refinements of data pass the check,
some oracle admits exactly the closures that obey its discipline, if the laws of the equivalences
hold for one oracle. -/
theorem exists_exact_checked {E : Bool → Id → Bool} {P : Program} {dc : Decls}
    (hf : dc.flat = true)
    (hn : ∀ {Ts U v w}, dc.fn Ts U v → equiv_value v w = true → dc.fn Ts U w)
    (hC : SortsCmp E P) {I : InvDecls} (hI : checkInvs P dc I = true)
    (hP : checkData E P I = true) {a₀ : Program → Ty → Value → Bool}
    (h₀ : Admission P a₀) (hL : Laws (admitting a₀) P (TypedRep (CmpArgs E) (admitting a₀) P)) :
    ∃ O : Oracle, O.Sound ∧ (∃ P', O.TypingWF P') ∧ O.Respects ∧
      Laws O P (TypedRep (CmpArgs E) O P) ∧ ∀ T v, O.admits P T v = true ↔
        Disciplined E (dc.rules P O) O P (TypedRep (CmpArgs E) O P) (SameTys O) T v :=
  have hO := h₀.sound.toSoundRest
  have hD := checkData_ok hI hO hP
  exists_exact hf hn hC h₀ hD hL (checkInvs_det hI hO h₀.typingWF (hD.sorts hC) (checkData_bools hP))
    (checkInvs_alike hI hO <| .inr fun _ _ _ hx => noFn_rep h₀.typingWF h₀.sound hD.quot hC hx)

/-! ## Representations that hold functions -/

/-- `x` is the representation of a value of a quotient, for some choice of the closures that the
oracle admits. Where the representations hold functions, the values that have their types hang on
these closures, and the closures that obey the discipline hang on the representations that they
capture. `AnyRep` names no choice, so that the discipline has a meaning before one is made.

The laws of the equivalences on `AnyRep` are a hypothesis of their own where the representations hold
functions. Stainless proves the laws at values that are typed under one choice of the closures, and
`AnyRep` may relate two that are typed under different ones. Where the quotients are of data, the
laws on `AnyRep` are those that Stainless proves (`anyRep_iff`). -/
def AnyRep (C : List Ty → Prop) (P : Program) (f : Id) (θ : List Ty) (x : Value) : Prop :=
  ∃ a, Admission P a ∧ TypedRep C (admitting a) P f θ x

theorem AnyRep.of {C : List Ty → Prop} {P : Program} {a : Program → Ty → Value → Bool}
    (ha : Admission P a) {f : Id} {θ : List Ty} {x : Value} (h : TypedRep C (admitting a) P f θ x) :
    AnyRep C P f θ x := ⟨a, ha, h⟩

theorem respRep_any {C : List Ty → Prop} {P : Program} : RespRep P (AnyRep C P) where
  rep hw := fun ⟨a, ha, h⟩ => ⟨a, ha, (respRep_typed ha.typingWF).rep hw h⟩
  sort := fun ⟨_, ha, h⟩ => (respRep_typed ha.typingWF).sort h

/-- Where the quotients are of data, their representations hold no function, whatever the invariants
and the refinements of the data. -/
theorem anyRep_noFn {E : Bool → Id → Bool} {P : Program} (hC : SortsCmp E P)
    (hQ : ∀ c s f, ctorSort P c = some s → sort_equality P c = some f → E true s = true) {f : Id}
    {θ : List Ty} {x : Value} (h : AnyRep (CmpArgs E) P f θ x) : NoFn x :=
  let ⟨_, ha, h⟩ := h
  noFn_rep ha.typingWF ha.sound hQ hC h

/-- Where the quotients are of data, and the invariants and the refinements of data pass the check,
these are the representations of each oracle. The invariants may have quantifiers. -/
theorem anyRep_iff {E : Bool → Id → Bool} {P : Program} {dc : Decls} (hC : SortsCmp E P)
    {I : InvDecls} (hI : checkInvs P dc I = true)
    (hP : checkData E P I = true) {a : Program → Ty → Value → Bool}
    (ha : Admission P a) {f : Id} {θ : List Ty} {x : Value} :
    AnyRep (CmpArgs E) P f θ x ↔ TypedRep (CmpArgs E) (admitting a) P f θ x := by
  refine ⟨fun ⟨a', ha', h⟩ => ?_, .of ha⟩
  have hO := ha'.sound.toSoundRest
  have hD := checkData_ok hI hO hP
  exact typedRep_same ha'.typingWF ha'.sound ha.typingWF (admitting_same a' a).toSameRest hD hC
    (checkInvs_det hI hO ha'.typingWF (hD.sorts hC) (checkData_bools hP)) h

/-- Where the invariants pass the check, some oracle admits exactly the closures that obey its
discipline, for the representations `Rep`, if the laws of the equivalences hold of these. The
results of the invariants may be propositions, as those of quantifiers. The representations may
hold functions where all the invariants are first-order. `AnyRep` is such a `Rep`, whatever the
types of the representations and the refinements of their fields. -/
theorem exists_exact_reps {E : Bool → Id → Bool} {P : Program} {dc : Decls} (hf : dc.flat = true)
    (hn : ∀ {Ts U v w}, dc.fn Ts U v → equiv_value v w = true → dc.fn Ts U w)
    {I : InvDecls} (hI : checkInvs P dc I = true) {Rep : Id → List Ty → Value → Prop}
    (hs : RespRep P Rep)
    (hR : ((sorts P).all fun | .Sort s _ _ _ => invOf P I.fo s) = true ∨ ∀ f θ x, Rep f θ x → NoFn x)
    {a₀ : Program → Ty → Value → Bool} (h₀ : Admission P a₀) (hL : Laws (admitting a₀) P Rep) :
    ∃ a, Admission P a ∧ Laws (admitting a) P Rep ∧ ∀ T v, (admitting a).admits P T v = true ↔
      Disciplined E (dc.rules P (admitting a)) (admitting a) P Rep (SameTys (admitting a)) T v :=
  exists_exact_rep hf hn hs h₀ hL (checkInvs_alike hI h₀.sound.toSoundRest hR)

end Inox.Quotient
