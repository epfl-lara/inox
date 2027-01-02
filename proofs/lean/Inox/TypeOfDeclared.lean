/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.DeclaredErase
public import Inox.TypedEncodes
import all Inox.Semantics

@[expose] public section


/-!
# The types that `type_of` gives are declared

`type_of_declared`: the type that `type_of` gives a pure expression (`pure_expr`) is declared
(`declared_type`), where the types that it starts from are: those of the context and of the
substitution, the annotations of the expression (which `pure_expr` asks to be declared), the fields
of the constructors and the results of the instances. The program declares its types
(`ProgramDeclared`, checked by `program_declared`) when its constructors are of declared sorts with
declared fields, and its functions and instances have declared signatures; the lemma only reads the
fields of the constructors and the results of the instances (`type_of_declared'`).

`pure_expr` rules out the propositions, the only expressions to which `type_of` gives `PropType`,
which isn't declared. A datatype that `type_of` builds (`ADT`) is of a sort that its invariant
(`invariant_ok`) looks up, so it needs nothing of the program.

Along the way: erasing the refinements of a declared type (`declared_erase`) and substituting
declared types for its type parameters (`declared_subst`) keep it declared.
-/

namespace Inox.Semantics

open Inox.Encoded

/-! ## Declared types -/


/-! ## Programs that declare their types -/

/-- The sort `s` is declared. -/
def sort_declared (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok _ => true
  | _ => false

/-- The constructors are of declared sorts and have declared fields. -/
def ctors_declared (ss : List ADTSort) : List Constructor → Bool
  | [] => true
  | .Constructor _ s fl :: cs => sort_declared ss s && declared_params ss fl && ctors_declared ss cs

/-- The functions have declared signatures. -/
def funs_declared (ss : List ADTSort) : List FunDef → Bool
  | [] => true
  | .FunDef _ _ _ pts r _ :: fs => declared_types ss pts && declared_type ss r && funs_declared ss fs

/-- The instances have declared types. -/
def insts_declared (ss : List ADTSort) : List Inst → Bool
  | [] => true
  | .Instance _ us ts u :: gt | .Interp _ us ts u :: gt =>
    declared_types ss us && declared_types ss ts && declared_type ss u && insts_declared ss gt
  | .Assumption .. :: gt => insts_declared ss gt

/-- The check that a program and its instances declare their types. -/
def program_declared : Program → List Inst → Bool
  | .Program fs cs ss _ _ _, gt => ctors_declared ss cs && funs_declared ss fs && insts_declared ss gt

/-- The sorts `ss` declare the types of the functions `fs`, the constructors `cs` and the
instances `gt`. -/
structure DeclaresTypes (ss : List ADTSort) (fs : List FunDef) (cs : List Constructor)
    (gt : List Inst) : Prop where
  ctor_sorts : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → sort_declared ss s = true
  ctor_fields : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → declared_params ss fl = true
  fun_params : ∀ g tps ids pts r b, FunDef.FunDef g tps ids pts r b ∈ fs →
    declared_types ss pts = true
  fun_result : ∀ g tps ids pts r b, FunDef.FunDef g tps ids pts r b ∈ fs →
    declared_type ss r = true
  inst_result : InstResults (declared_type ss) gt

/-- A program and its instances declare their types. -/
def ProgramDeclared : Program → List Inst → Prop
  | .Program fs cs ss _ _ _, gt => DeclaresTypes ss fs cs gt

theorem ctors_declared_mem {ss : List ADTSort} : ∀ {cs : List Constructor},
    ctors_declared ss cs = true → ∀ c s fl, Constructor.Constructor c s fl ∈ cs →
      sort_declared ss s = true ∧ declared_params ss fl = true
  | [], _, _, _, _, h => by simp at h
  | .Constructor c' s' fl' :: cs, h, c, s, fl, hm => by
    simp only [ctors_declared, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h.1
    · exact ctors_declared_mem h.2 c s fl hm

theorem funs_declared_mem {ss : List ADTSort} : ∀ {fs : List FunDef},
    funs_declared ss fs = true → ∀ g tps ids pts r b, FunDef.FunDef g tps ids pts r b ∈ fs →
      declared_types ss pts = true ∧ declared_type ss r = true
  | [], _, _, _, _, _, _, _, h => by simp at h
  | .FunDef .. :: fs, h, g, tps, ids, pts, r, b, hm => by
    simp only [funs_declared, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h.1
    · exact funs_declared_mem h.2 g tps ids pts r b hm

theorem insts_declared_mem {ss : List ADTSort} : ∀ {gt : List Inst},
    insts_declared ss gt = true → InstResults (declared_type ss) gt
  | [], _ => ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  | .Assumption .. :: gt, h => by
    simp only [insts_declared] at h
    have ih := insts_declared_mem h
    refine ⟨fun g us ts u hm => ?_, fun f us ts u hm => ?_⟩ <;> rcases List.mem_cons.1 hm with he | hm
    all_goals first | exact ih.1 _ _ _ _ hm | exact ih.2 _ _ _ _ hm | cases he
  | .Instance .. :: gt, h | .Interp .. :: gt, h => by
    simp only [insts_declared, Bool.and_eq_true] at h
    have ih := insts_declared_mem h.2
    refine ⟨fun g us ts u hm => ?_, fun f us ts u hm => ?_⟩ <;> rcases List.mem_cons.1 hm with he | hm
    all_goals first | (cases he; exact h.1.2) | exact ih.1 _ _ _ _ hm | exact ih.2 _ _ _ _ hm | cases he

/-- The check gives the declarations. -/
theorem programDeclared_of_check : ∀ {P : Program} {gt : List Inst},
    program_declared P gt = true → ProgramDeclared P gt
  | .Program fs cs ss _ _ _, gt, h => by
    simp only [program_declared, Bool.and_eq_true] at h
    exact {
      ctor_sorts := fun c s fl hm => (ctors_declared_mem h.1.1 c s fl hm).1
      ctor_fields := fun c s fl hm => (ctors_declared_mem h.1.1 c s fl hm).2
      fun_params := fun g tps ids pts r b hm => (funs_declared_mem h.1.2 g tps ids pts r b hm).1
      fun_result := fun g tps ids pts r b hm => (funs_declared_mem h.1.2 g tps ids pts r b hm).2
      inst_result := insts_declared_mem h.2 }

/-! ## Lemmas on the program and the contexts -/

/-- The types of the variables of a context are declared. -/
def CtxDeclared (ss : List ADTSort) (ctx : List Param) : Prop :=
  ∀ x u, ctx_type ctx x = some u → declared_type ss u = true

section
variable {ss : List ADTSort}

private theorem mem_of_find_instance : ∀ {gt : List Inst} {g : Id} {tps : List Ty}
    {i : Inst}, find_instance gt g tps = some i → i ∈ gt
  | [], _, _, _, h => by simp [find_instance] at h
  | .Instance h us ts u :: gt, g, tps, i, hf => by
    simp only [find_instance] at hf
    split at hf
    · cases hf; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_find_instance hf)
  | .Interp .. :: gt, g, tps, i, hf
  | .Assumption .. :: gt, g, tps, i, hf => by
    simp only [find_instance] at hf
    exact List.mem_cons_of_mem _ (mem_of_find_instance hf)

theorem mem_of_find_interp : ∀ {gt : List Inst} {f : Id} {tps : List Ty} {i : Inst},
    find_interp gt f tps = some i → i ∈ gt
  | [], _, _, _, h => by simp [find_interp] at h
  | .Interp h us ts u :: gt, f, tps, i, hf => by
    simp only [find_interp] at hf
    split at hf
    · cases hf; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_find_interp hf)
  | .Instance .. :: gt, f, tps, i, hf
  | .Assumption .. :: gt, f, tps, i, hf => by
    simp only [find_interp] at hf
    exact List.mem_cons_of_mem _ (mem_of_find_interp hf)

private theorem field_type_mem' : ∀ {fs : List Param} {sel : Id} {t : Ty},
    field_type sel fs = some t → t ∈ param_types fs
  | [], _, _, h => by simp [field_type] at h
  | .Param f u :: fs, sel, t, h => by
    simp only [field_type] at h
    simp only [param_types]
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (field_type_mem' h)

private theorem ctx_type_zip_mem' : ∀ {ids : List Id} {ts : List Ty} {x : Id} {u : Ty},
    ctx_type (zip_params ids ts) x = some u → u ∈ ts
  | [], _, _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, _, h => by simp [zip_params, ctx_type] at h
  | y :: ids, t :: ts, x, u, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_mem' h)

private theorem ctx_type_append_cases (x : Id) : ∀ {A c : List Param} {u : Ty},
    ctx_type (append_params A c) x = some u → ctx_type A x = some u ∨ ctx_type c x = some u
  | [], _, _, h => .inr h
  | .Param y t :: A, c, u, h => by
    simp only [append_params, ctx_type] at h ⊢
    by_cases hx : x = y
    · simp only [hx, dite_true] at h ⊢; exact .inl h
    · simp only [hx, dite_false] at h ⊢; exact ctx_type_append_cases x h

theorem ctxDeclared_zip {ids : List Id} {ts : List Ty} (h : declared_types ss ts = true) :
    CtxDeclared ss (zip_params ids ts) := fun _ u hx => declared_types_mem ss h u (ctx_type_zip_mem' hx)

theorem ctxDeclared_cons {ctx : List Param} {y : Id} {t : Ty} (ht : declared_type ss t = true)
    (h : CtxDeclared ss ctx) : CtxDeclared ss (.Param y t :: ctx) := fun x u hx => by
  simp only [ctx_type] at hx
  split at hx
  · cases hx; exact ht
  · exact h x u hx

theorem ctxDeclared_append {A c : List Param} (hA : CtxDeclared ss A) (hc : CtxDeclared ss c) :
    CtxDeclared ss (append_params A c) := fun x u hx =>
  (ctx_type_append_cases x hx).elim (hA x u) (hc x u)

theorem declared_selector_types {s : Id} {s' : List Param} {sel : Id} (hs' : CtxDeclared ss s') :
    ∀ {l : List Constructor}, (∀ c srt fl, Constructor.Constructor c srt fl ∈ l →
      declared_params ss fl = true) → ∀ t ∈ selector_types l s s' sel, declared_type ss t = true
  | [], _, t, ht => by simp [selector_types] at ht
  | .Constructor c s2 fl :: l, hl, t, ht => by
    have hl' : ∀ c srt fl, Constructor.Constructor c srt fl ∈ l → declared_params ss fl = true :=
      fun c srt fl h => hl c srt fl (List.mem_cons_of_mem _ h)
    simp only [selector_types] at ht
    split at ht
    · split at ht
      · rename_i u hu
        rcases List.mem_cons.1 ht with rfl | ht
        · exact declared_erase ss _ (declared_subst hs' _ (declared_types_mem ss
            (declared_param_types ss (hl c s2 fl List.mem_cons_self)) u (field_type_mem' hu)))
        · exact declared_selector_types hs' hl' t ht
      · exact declared_selector_types hs' hl' t ht
    · exact declared_selector_types hs' hl' t ht

theorem declared_selector_type {cs : List Constructor} {s sel : Id} {tps : List Ty} {T : Ty}
    (hcs : ∀ c srt fl, Constructor.Constructor c srt fl ∈ cs → declared_params ss fl = true)
    (htps : declared_types ss tps = true) (h : selector_type cs ss s tps sel = some T) :
    declared_type ss T = true := by
  unfold selector_type at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          exact declared_selector_types (ctxDeclared_zip htps) hcs _
            (by rename_i h _; rw [h]; exact List.mem_cons_self)
        · cases h
      · cases h
    · cases h
  · cases h

theorem declared_type_at : ∀ {ts : List Ty} {i : Int} {T : Ty}, declared_types ss ts = true →
    type_at ts i = some T → declared_type ss T = true
  | [], _, _, _, h => by simp [type_at] at h
  | t :: ts, i, T, hn, h => by
    simp only [declared_types, Bool.and_eq_true] at hn
    unfold type_at at h
    split at h
    · cases h; exact hn.1
    · exact declared_type_at hn.2 h

/-- The type arguments that `field_types` takes are as many as the type parameters of the sort. -/
theorem arity_of_field_types {cs : List Constructor} {s c : Id} {tps fts : List Ty}
    (h : field_types cs ss s tps c = some fts) :
    (match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => same_arity tparams tps
      | _ => false) = true := by
  unfold field_types at h
  split at h
  · split at h
    · rename_i hl
      split at h
      · rename_i hc; simp only [hl]; exact hc.2
      · cases h
    · cases h
  · cases h

theorem sort_declared_of_invariant_ok {gt : List Inst} {s : Id} {tps : List Ty}
    (h : invariant_ok ss gt s tps = true) :
    (match lookup_sort ss s with | .Ok _ => true | _ => false) = true := by
  unfold invariant_ok at h
  split at h
  · rename_i hl; rw [hl]
  · cases h

end

/-! ## The induction -/

section Main
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst}
  {sub : List Param}

set_option hygiene false in
/-- The hypothesis of induction at a subexpression in the same context. -/
local macro "ihc" a:term:max h:term:max : term => `(IH $a (by simp at hs; omega) _ _ hctx
  (by simp only [pure_expr, Bool.and_eq_true] at hp; simp [hp]) $h)

set_option hygiene false in
/-- The hypothesis of induction at a list of subexpressions. -/
local macro "ihl" a:term:max h:term:max : term => `(IHL $a (by simp at hs; omega) _
  (by simp only [pure_expr, Bool.and_eq_true] at hp; simp [hp]) $h)

set_option maxHeartbeats 4000000 in
/-- `type_of_declared'`, by induction on the size of the expression. -/
theorem declared_lt
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → declared_params ss fl = true)
    (hgt : InstResults (declared_type ss) gt)
    (hsub : CtxDeclared ss sub) : ∀ n (e : Expr), sizeOf e < n → ∀ (ctx : List Param) (T : Ty),
    CtxDeclared ss ctx → pure_expr ss e = true →
    type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T → declared_type ss T = true := by
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n IH =>
  intro e hs ctx T hctx hp hT
  have IHL : ∀ (es : List Expr), sizeOf es < n → ∀ (ts : List Ty), pure_exprs ss es = true →
      type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es = some ts →
      declared_types ss ts = true := by
    intro es
    induction es with
    | nil =>
      intro _ ts _ h
      simp only [type_of_list, Option.some.injEq] at h; subst h; rfl
    | cons a es ih =>
      intro hs' ts hp' h
      simp only [type_of_list] at h
      cases ht : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
      | none => simp [ht] at h
      | some t =>
        cases hus : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
        | none => simp [ht, hus] at h
        | some us =>
          simp only [ht, hus, Option.some.injEq] at h
          subst h
          simp only [pure_exprs, Bool.and_eq_true] at hp'
          simp only [List.cons.sizeOf_spec] at hs'
          have ea := IH a (by omega) ctx t hctx hp'.1 ht
          have er := ih (by omega) us hp'.2 hus
          simp [declared_types, ea, er]
  cases e with
  | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | BVAnd a b
  | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b | FPMax a b
  | FPMin a b =>
    simp only [type_of] at hT
    obtain ⟨ha, -, -⟩ := scalar_2_inv hT
    exact ihc a ha
  | LessThan a b | LessEquals a b | GreaterThan a b | GreaterEquals a b | FPEquals a b
  | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b | FPGreaterEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, -⟩ := boolean_of_inv hT
    rfl
  | UMinus a | BVNot a | FPUMinus a | FPAbs a =>
    simp only [type_of] at hT
    obtain ⟨ha, -⟩ := scalar_1_inv hT
    exact ihc a ha
  | FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a
  | FPIsSubnormal a =>
    simp only [type_of] at hT
    obtain ⟨rfl, -⟩ := boolean_of_inv hT
    rfl
  | FPAdd r a b | FPSub r a b | FPMul r a b | FPDiv r a b | FPFMA r a b _ =>
    simp only [type_of] at hT
    split at hT
    · obtain ⟨ha, -, -⟩ := scalar_2_inv hT
      exact ihc a ha
    · cases hT
  | FPRound r a | Sqrt r a =>
    simp only [type_of] at hT
    split at hT
    · obtain ⟨ha, -⟩ := scalar_1_inv hT
      exact ihc a ha
    · cases hT
  | FPCast _ _ _ _ | FPToBV _ _ _ _ | FPFromBinary _ _ _ | FPToReal _ | IntToBV _ _ _
  | StringLength _ | StringConcat _ _ | Implies _ _ | SubString _ _ _ =>
    simp only [type_of] at hT
    split at hT
    · cases hT; rfl
    · cases hT
  | BVNarrowingCast a w | BVWideningCast a w | BVUnsignedToSigned a | BVSignedToUnsigned a
  | BVToInt a | Not a | IsConstructor a _ =>
    simp only [type_of] at hT
    repeat' split at hT
    all_goals first | (cases hT; rfl) | cases hT
  | IntegerLiteral _ | BooleanLiteral _ | UnitLiteral | FractionLiteral _ _ | RoundNearestTiesToEven
  | RoundNearestTiesToAway | RoundTowardPositive | RoundTowardNegative | RoundTowardZero =>
    simp only [type_of, Option.some.injEq] at hT; subst hT; rfl
  | CharLiteral _ | BVLiteral _ _ _ | FPLiteral _ _ _ | StringLiteral _ =>
    simp only [type_of] at hT
    split at hT
    · cases hT; rfl
    · cases hT
  | Error => simp [type_of] at hT
  | Variable x =>
    simp only [type_of] at hT
    cases h : ctx_type ctx x with
    | none => simp [erase_type, h] at hT
    | some t =>
      simp only [erase_type, h, Option.some.injEq] at hT; subst hT
      exact declared_erase ss t (hctx x t h)
  | Let y v b =>
    simp only [type_of] at hT
    cases hv : type_of (.Program fs cs ss is' eqv ft) gt sub ctx v with
    | none => simp [hv] at hT
    | some t =>
      simp only [hv] at hT
      have ev := ihc v hv
      exact IH b (by simp at hs; omega) _ _ (ctxDeclared_cons ev hctx)
        (by simp only [pure_expr, Bool.and_eq_true] at hp; simp [hp]) hT
  | Lambda ps b =>
    simp only [type_of] at hT
    cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps)
        (erase_all (subst_types sub (param_types ps)))) ctx) b with
    | none => simp [hb] at hT
    | some u =>
      simp only [hb] at hT
      split at hT
      case isFalse => cases hT
      simp only [Option.some.injEq] at hT; subst hT
      simp only [pure_expr, Bool.and_eq_true] at hp
      have hts : declared_types ss (erase_all (subst_types sub (param_types ps))) = true :=
        declared_erase_all ss _ (declared_subst_types hsub _ (declared_param_types ss hp.1))
      have eb := IH b (by simp at hs; omega) _ _ (ctxDeclared_append (ctxDeclared_zip hts) hctx)
        hp.2 hb
      show (declared_types ss _ && declared_type ss u) = true
      simp [hts, eb]
  | Assume a b =>
    simp only [type_of] at hT
    split at hT
    · exact ihc b hT
    · cases hT
  | PropAssume _ _ | Forall _ _ | PropAnd _ | PropOr _ | PropImplies _ _ | PropNot _
  | PropEquals _ _ | PropIf _ _ _ | ExtEquals _ _ | ExtElementOfSet _ _ | ExtSubsetOf _ _ =>
    simp [pure_expr] at hp
  | IfExpr c a b =>
    simp only [type_of] at hT
    split at hT
    · split at hT
      · exact ihc b hT
      · split at hT
        · exact ihc a hT
        · cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
          | none => simp [ha] at hT
          | some t =>
            cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
            | none => simp [ha, hb] at hT
            | some u =>
              simp only [ha, hb] at hT
              split at hT
              · cases hT; exact ihc a ha
              · cases hT
    · cases hT
  | Equals a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [ha, hb] at hT
      | some u =>
        simp only [ha, hb] at hT
        split at hT
        · cases comparing_inv hT; rfl
        · cases hT
  | And es | Or es =>
    simp only [type_of] at hT
    split at hT
    · split at hT
      · cases hT; rfl
      · cases hT
    · cases hT
  | Tuple es =>
    simp only [type_of] at hT
    unfold map_tuple_type at hT
    split at hT
    · rename_i ts hts; cases hT
      exact ihl es hts
    · cases hT
  | TupleSelect a i =>
    simp only [type_of] at hT
    split at hT
    · rename_i ts ha
      split at hT
      · exact declared_type_at (ihc a ha) hT
      · cases hT
    · cases hT
  | ADTSelector a sel =>
    simp only [type_of] at hT
    split at hT
    · rename_i s tps ha
      have ea := ihc a ha
      have htps : declared_types ss tps = true := by
        simp only [declared_type, Bool.and_eq_true] at ea; exact ea.2
      exact declared_selector_type hcs htps hT
    · cases hT
  | ADT c tps args =>
    simp only [type_of] at hT
    cases hcs' : ctor_sort cs c with
    | none => simp [hcs'] at hT
    | some s =>
      cases hfs : field_types cs ss s (erase_all (subst_types sub tps)) c with
      | none => simp [hcs', hfs] at hT
      | some fts =>
        cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
        | none => simp [hcs', hfs, hats] at hT
        | some ats =>
          simp only [hcs', hfs, hats] at hT
          split at hT
          · cases hT
            simp only [pure_expr, Bool.and_eq_true] at hp
            simp only [declared_type, Bool.and_eq_true]
            exact ⟨arity_of_field_types hfs, declared_erase_all ss _ (declared_subst_types hsub _ hp.1)⟩
          · cases hT
  | FunctionInvocation g tps args =>
    simp only [type_of] at hT
    cases hfi : find_instance gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨nm, itps, ts, u⟩ | ⟨_, _, _, _⟩ | _ := inst
      rotate_left
      · simp [hfi] at hT
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT
          exact declared_erase ss u (hgt.1 _ _ _ _ (mem_of_find_instance hfi))
        · cases hT
  | UninterpretedCall g tps args =>
    simp only [type_of] at hT
    cases hfi : find_interp gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨_, _, _, _⟩ | ⟨nm, itps, ts, u⟩ | _ := inst
      · simp [hfi] at hT
      rotate_left
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT
          exact declared_erase ss u (hgt.2 _ _ _ _ (mem_of_find_interp hfi))
        · cases hT
  | Application f args =>
    simp only [type_of] at hT
    split at hT
    · rename_i ts u hf
      split at hT
      · split at hT
        · cases hT
          have ef := ihc f hf
          simp only [declared_type, Bool.and_eq_true] at ef; exact ef.2
        · cases hT
      · cases hT
    · cases hT
  | FiniteSet es base =>
    simp only [type_of] at hT
    split at hT
    · split at hT
      · cases hT
        simp only [pure_expr, Bool.and_eq_true] at hp
        exact declared_erase ss _ (declared_subst hsub _ hp.2)
      · cases hT
    · cases hT
  | SetAdd a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i t ha
      split at hT
      · split at hT
        · cases hT; exact ihc a ha
        · cases hT
      · cases hT
    · cases hT
  | ElementOfSet a b | SubsetOf a b =>
    simp only [type_of] at hT
    split at hT
    · split at hT
      · split at hT
        · cases comparing_inv hT; rfl
        · cases hT
      · cases hT
    · cases hT
  | SetIntersection a b | SetUnion a b | SetDifference a b =>
    simp only [type_of] at hT
    try replace hT := comparing_set_inv hT
    obtain ⟨t, ha, -, rfl⟩ := set_op_type_inv hT
    exact ihc a ha
  | FiniteBag es base =>
    simp only [type_of] at hT
    split at hT
    · cases hT
      simp only [pure_expr, Bool.and_eq_true] at hp
      exact declared_erase ss _ (declared_subst hsub _ hp.2)
    · cases hT
  | BagAdd a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i t ha
      split at hT
      · split at hT
        · cases hT; exact ihc a ha
        · cases hT
      · cases hT
    · cases hT
  | MultiplicityInBag a b =>
    simp only [type_of] at hT
    split at hT
    · split at hT
      · split at hT
        · cases hT; rfl
        · cases hT
      · cases hT
    · cases hT
  | BagIntersection a b | BagUnion a b | BagDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, -, rfl⟩ := bag_op_type_inv hT
    exact ihc a ha
  | FiniteMap es d kt vt =>
    simp only [type_of] at hT
    split at hT
    · split at hT
      · cases comparing_inv hT
        simp only [pure_expr, Bool.and_eq_true] at hp
        show (declared_type ss _ && declared_type ss _) = true
        simp [declared_erase ss _ (declared_subst hsub _ hp.2.1),
          declared_erase ss _ (declared_subst hsub _ hp.2.2)]
      · cases hT
    · cases hT
  | MapApply a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i k v ha
      split at hT
      · split at hT
        · cases comparing_inv hT
          have ea := ihc a ha
          simp only [declared_type, Bool.and_eq_true] at ea; exact ea.2
        · cases hT
      · cases hT
    · cases hT
  | MapUpdated a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i k v ha
      split at hT
      · split at hT
        · split at hT
          · cases comparing_inv hT; exact ihc a ha
          · cases hT
        · cases hT
      · cases hT
    · cases hT
  | MapMerge a b c =>
    simp only [type_of] at hT
    split at hT
    · split at hT
      · rename_i k v hb
        split at hT
        · split at hT
          · cases hT; exact ihc b hb
          · cases hT
        · cases hT
      · cases hT
    · cases hT

end Main

/-! ## The lemmas -/

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst}
  {sub ctx : List Param} {e : Expr} {T : Ty}

/-- The type that `type_of` gives a pure expression is declared, where those of the context, the
substitution, the fields of the constructors and the results of the instances are. -/
theorem type_of_declared'
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → declared_params ss fl = true)
    (hgt : InstResults (declared_type ss) gt)
    (hsub : ∀ x u, ctx_type sub x = some u → declared_type ss u = true)
    (hctx : ∀ x u, ctx_type ctx x = some u → declared_type ss u = true)
    (hp : pure_expr ss e = true)
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) : declared_type ss T = true :=
  declared_lt hcs hgt hsub _ e (Nat.lt_succ_self _) ctx T hctx hp hT

/-- The type that `type_of` gives a pure expression is declared, in a program that declares its
types (`ProgramDeclared`, which `program_declared` checks), where those of the context and the
substitution are. -/
theorem type_of_declared (hP : ProgramDeclared (.Program fs cs ss is' eqv ft) gt)
    (hsub : ∀ x u, ctx_type sub x = some u → declared_type ss u = true)
    (hctx : ∀ x u, ctx_type ctx x = some u → declared_type ss u = true)
    (hp : pure_expr ss e = true)
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) : declared_type ss T = true :=
  type_of_declared' hP.ctor_fields hP.inst_result hsub hctx hp hT

end

end Inox.Semantics
