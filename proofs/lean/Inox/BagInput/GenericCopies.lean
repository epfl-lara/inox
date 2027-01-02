/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CmpChecked
public import Inox.TypesFitCheck
public import Inox.ExprEq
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
# The instances of the encoded program for the instances of functions with type parameters

The typing of encodings needs, at each instance of a function `g` of the input at type arguments `us`,
an instance of the encoding of `g` at the encoded type arguments that `instances_ok` accepts
(`Encoded.CopyFit`). For a function without type parameters, the instance of a table `G0` of the
encoded program does (`Encoded.copyFit_mono`). For a function with type parameters `xs`, `G0` has an
instance of `g` at `xs` themselves, and the table `G0` at the substitution of the encoded type arguments
for `xs` has the instance at the encoded type arguments (`copyFit_gen`, from
`TypeOfSubst.inst_ok_sinst`).

What the substitution takes, besides closed programs (`TypeOfSubst.closedCheck`) and uninterpreted
functions whose types have no type parameters (`groundSigs`), is that the comparisons of the bodies of
the instances of `G0` pass at the substitution. `genCopyCheck` checks that the types that they compare
have type parameters outside `xs`, or among those that the same kind of check of the body of `g` in the
input reads (`checkedTps`), where this body is typed at `[]` and has no `PropAssume`: the instance of `g`
at `us` in the input is typed, so its checks pass at `us` (`TypeOfSubst.type_of_rel`), and so do their
encodings in the encoded program (`chkTo_checked`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Joined

/-! ## Tables without type parameters in their instances of uninterpreted functions -/

/-- The uninterpreted functions of `U` have types without type parameters. -/
def groundSigs (U : InterpSigs) : Bool :=
  U.all fun (_, us, ts, u) => noTPs us && noTPs ts && noTP u

theorem noTPs_mem : ∀ {ts : List Ty}, noTPs ts = true → ∀ t ∈ ts, noTP t = true
  | [], _, _, h => by cases h
  | t :: ts, h, x, hx => by
    simp only [noTPs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact noTPs_mem h.2 x hx

/-- Instances of functions next to the instances of uninterpreted functions without type parameters
mention no type parameters in their instances of uninterpreted functions. -/
theorem ground_of {G : List Inst} {U : InterpSigs} (hG : G.all isInstance = true) (hU : groundSigs U = true) :
    TypeOfSubst.Ground (G ++ sigInsts U) := by
  refine ⟨fun f us ts u hm => ?_, fun p s c hm => ?_⟩
  on_goal 2 =>
    rcases List.mem_append.1 hm with hm | hm
    · have := List.all_eq_true.1 hG _ hm; simp [isInstance] at this
    · obtain ⟨⟨f', us', ts', u'⟩, -, he⟩ := List.mem_map.1 hm
      cases he
  rcases List.mem_append.1 hm with hm | hm
  · have := List.all_eq_true.1 hG _ hm; simp [isInstance] at this
  · obtain ⟨⟨f', us', ts', u'⟩, hm', he⟩ := List.mem_map.1 hm
    simp only [Inst.Interp.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    have := List.all_eq_true.1 hU _ hm'
    simp only [Bool.and_eq_true] at this
    exact ⟨noTPs_mem this.1.1, noTPs_mem this.1.2, this.2⟩

/-- The instances of uninterpreted functions of a table mention no type parameters. -/
def groundTable (G : List Inst) : Bool :=
  G.all fun
    | .Interp _ us ts u => noTPs us && noTPs ts && noTP u
    | .Instance .. => true
    | .Assumption .. => false

theorem ground_table {G : List Inst} (h : groundTable G = true) : TypeOfSubst.Ground G := by
  refine ⟨fun f us ts u hm => ?_, fun p s c hm => nomatch List.all_eq_true.1 h _ hm⟩
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true] at this
  exact ⟨noTPs_mem this.1.1, noTPs_mem this.1.2, this.2⟩

/-- The instances of functions that `relInstsOk` accepts, next to the instances of uninterpreted
functions with typed interpretations, are within a table that `instances_ok` accepts. -/
theorem within_of_rel {P : Program} {U : InterpSigs} {G : List Inst} (hU : Interped P U)
    (h : relInstsOk P U G = true) : ∃ ga, TypeOfSubst.Within P (G ++ sigInsts U) ga := by
  obtain ⟨ga, hga, hm, -⟩ := instsOk_complete hU h
  refine ⟨ga, ⟨hga, hm, fun g us ts u hi => ?_⟩⟩
  simp only [relInstsOk_def, Bool.and_eq_true] at h
  rcases List.mem_append.1 hi with hi | hi
  · exact instances_ok_mem h.2 _ hi
  · obtain ⟨⟨f', us', ts', u'⟩, -, he⟩ := List.mem_map.1 hi
    cases he

/-- Instances of the declared types have the types of their functions and interpretations. -/
theorem sigOk_of_decl {P : Program} {T : List Inst} (h : ∀ i ∈ T, InstDecl P i) : TypeOfSubst.SigOk P T := by
  intro g us ts u hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  exact h _ hm

theorem interpOk_of_decl {P : Program} {T : List Inst} (h : ∀ i ∈ T, InstDecl P i) :
    TypeOfSubst.InterpOk P T := by
  intro f us ts u hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  exact h _ hm

/-! ## The type parameters that the checks of a body read -/

/-- The type parameters among `xs` that the checks of a body `b` read at `[]`: those that comparisons or
equalities read (`Sc`), those that equalities read (`Se`), and those that the first-order keys of merges
read (`Sf`). -/
def checkedTps (P : Program) (gt : List Inst) (ctx : List Param) (b : Expr) (xs : List Id) :
    List Id × List Id × List Id :=
  let Se := xs.filter fun x => !TypeOfSubst.cmpF P gt [] (TypeOfSubst.gE (program_sorts P) x) ctx b
  let Sc := xs.filter fun x => !TypeOfSubst.cmpF P gt [] (TypeOfSubst.gC x) ctx b || Se.contains x
  let Sf := xs.filter fun x => !TypeOfSubst.cmpF P gt [] (TypeOfSubst.gFo x) ctx b
  (Sc, Se, Sf)

/-- The maps of types that keep, for each kind of check, the types whose type parameters are in the
list of `S` for that kind, or satisfy `q`. -/
def chkMaps (S : List Id × List Id × List Id) (q : Id → Bool) : TypeOfSubst.CMaps :=
  TypeOfSubst.kMaps (fun y => S.1.contains y || q y) (fun y => S.2.1.contains y || q y)
    (fun y => S.2.2.contains y || q y)

section
variable {N : Bags.Names} {inv bi eq : Id} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {fs' : List FunDef}
  {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation} {eqv2 : FunctionEquality}
  {ft2 : FunctionTypes}

/-- **The checks of the encoded program at the maps that keep the type parameters that the input body
reads hold at the encoded substitution**, where the comparisons of the input body pass at a declared
substitution `σ`, and the encoded substitution keeps the type parameters that satisfy `q`. -/
theorem chkTo_checked (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {Gi : List Inst}
    {ctx : List Param} {b : Expr} {xs : List Id} {σ : List Param}
    (hb : TypeOfSubst.cmpE (.Program fs cs ss is eqv ft) Gi [] σ ctx b = true)
    (hd : declared_params (program_sorts (.Program fs cs ss is eqv ft)) σ = true) {q : Id → Bool}
    (hq : ∀ y, q y = true → TypeOfSubst.sty (encParams N σ) (.TypeParameter y) = .TypeParameter y) :
    TypeOfSubst.ChkTo (.Program fs' cs' ss' is2 eqv2 ft2)
      (chkMaps (checkedTps (.Program fs cs ss is eqv ft) Gi ctx b xs) q) (encParams N σ) := by
  have hsty : ∀ y, TypeOfSubst.sty (encParams N σ) (.TypeParameter y) =
      encTy N (TypeOfSubst.sty σ (.TypeParameter y)) := fun y => erase_subst_enc N σ (.TypeParameter y)
  have hwb : sort_has_equality ss' N.wbag = true := by
    have := hF.wrap.2
    unfold sort_has_equality; rw [this]
  have mSe : ∀ y, (xs.filter fun x => !TypeOfSubst.cmpF (.Program fs cs ss is eqv ft) Gi []
      (TypeOfSubst.gE (program_sorts (.Program fs cs ss is eqv ft)) x) ctx b).contains y = true →
      eq_type ss (eq_sorts cs ss true) true (TypeOfSubst.sty σ (.TypeParameter y)) = true := fun y hy => by
    simp only [List.contains_iff_mem, List.mem_filter, Bool.not_eq_true'] at hy
    exact TypeOfSubst.eq_checked hb hy.2
  simp only [chkMaps, checkedTps]
  refine TypeOfSubst.chkTo_kMaps (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · rcases Bool.or_eq_true_iff.1 hy with hy | hy
    · rw [hsty]
      refine TypeOfSubst.cmp_enc hF.cmpSorts hF.cmpBag _ ?_
      simp only [List.contains_iff_mem, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true'] at hy
      rcases hy.2 with hx | hx
      · exact TypeOfSubst.cmp_checked hb hx
      · exact TypeOfSubst.eq_cmp hF.eqOwn hF.eqCmp _
          (TypeOfSubst.declared_sty hd (by simp [declared_type])) (mSe y (List.contains_iff_mem.2 (List.mem_filter.2 ⟨hx.1, by simp [hx.2]⟩)))
    · rw [hq y hy]; rfl
  · rcases Bool.or_eq_true_iff.1 hy with hy | hy
    · rw [hsty]
      exact TypeOfSubst.eq_enc hF.sort hF.eqSorts hwb _ (mSe y hy)
    · rw [hq y hy]; rfl
  · rcases Bool.or_eq_true_iff.1 hy with hy | hy
    · rw [hsty]
      simp only [List.contains_iff_mem, List.mem_filter, Bool.not_eq_true'] at hy
      exact TypeOfSubst.fo_enc hF.foSorts _ (TypeOfSubst.fo_checked hb hy.2)
    · rw [hq y hy]; rfl

end

/-! ## The checks don't read the interpretations of the programs -/

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is js : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst} {sub : List Param}

theorem type_of_interps_lt : ∀ n : Nat,
    (∀ e ctx, sizeOf e < n → type_of (.Program fs cs ss is eqv ft) gt sub ctx e =
      type_of (.Program fs cs ss js eqv ft) gt sub ctx e) ∧
    (∀ es ctx, sizeOf es < n → type_of_list (.Program fs cs ss is eqv ft) gt sub ctx es =
      type_of_list (.Program fs cs ss js eqv ft) gt sub ctx es) ∧
    ∀ es ctx k v, sizeOf es < n → type_of_pairs (.Program fs cs ss is eqv ft) gt sub ctx k v es =
      type_of_pairs (.Program fs cs ss js eqv ft) gt sub ctx k v es
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := type_of_interps_lt n
    have hb : ∀ t, bag_elem_type (.Program fs cs ss is eqv ft) t =
        bag_elem_type (.Program fs cs ss js eqv ft) t := fun _ => rfl
    have ho : ∀ a b, bag_op_type (.Program fs cs ss is eqv ft) a b =
        bag_op_type (.Program fs cs ss js eqv ft) a b := fun a b => by
      cases a <;> cases b <;> rfl
    refine ⟨fun e ctx h => ?_, fun es ctx h => ?_, fun es ctx k v h => ?_⟩
    · cases e <;> simp at h <;>
        (first
          | simp (disch := omega) only [type_of, he, hl, hp, ho, hb]
            first | done | rfl | (rw [hp _ _ _ _ (by omega)])
          | (unfold type_of; rfl))
    · cases es <;> simp at h <;> simp (disch := omega) only [type_of_list, he, hl]
    · cases es with
      | nil => simp only [type_of_pairs]
      | cons p es =>
        obtain ⟨a, b⟩ := p
        simp at h
        simp (disch := omega) only [type_of_pairs, he, hp]

/-- The type check of an expression doesn't read the interpretations of the program. -/
theorem type_of_interps (ctx : List Param) (e : Expr) :
    type_of (.Program fs cs ss is eqv ft) gt sub ctx e = type_of (.Program fs cs ss js eqv ft) gt sub ctx e :=
  (type_of_interps_lt (sizeOf e + 1)).1 e ctx (Nat.lt_succ_self _)

/-- The type check of propositions doesn't read the interpretations of the program. -/
theorem prop_checks_interps_lt : ∀ n : Nat,
    (∀ p ctx, sizeOf p < n → Semantics.prop_checks (.Program fs cs ss is eqv ft) gt sub ctx p =
      Semantics.prop_checks (.Program fs cs ss js eqv ft) gt sub ctx p) ∧
    (∀ e ctx, sizeOf e < n → operand_checks (.Program fs cs ss is eqv ft) gt sub ctx e =
      operand_checks (.Program fs cs ss js eqv ft) gt sub ctx e) ∧
    (∀ es ctx, sizeOf es < n → operands_check (.Program fs cs ss is eqv ft) gt sub ctx es =
      operands_check (.Program fs cs ss js eqv ft) gt sub ctx es) ∧
    (∀ t ctx, sizeOf t < n → preds_check (.Program fs cs ss is eqv ft) gt sub ctx t =
      preds_check (.Program fs cs ss js eqv ft) gt sub ctx t) ∧
    (∀ ts ctx, sizeOf ts < n → all_preds_check (.Program fs cs ss is eqv ft) gt sub ctx ts =
      all_preds_check (.Program fs cs ss js eqv ft) gt sub ctx ts) ∧
    ∀ ps ctx, sizeOf ps < n → params_check (.Program fs cs ss is eqv ft) gt sub ctx ps =
      params_check (.Program fs cs ss js eqv ft) gt sub ctx ps
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hp, ho, hos, ht, hts, hps⟩ := prop_checks_interps_lt n
    have hP : ∀ p ctx, sizeOf p < n + 1 → Semantics.prop_checks (.Program fs cs ss is eqv ft) gt sub ctx p =
        Semantics.prop_checks (.Program fs cs ss js eqv ft) gt sub ctx p := fun p ctx h => by
      cases p <;> (simp at h) <;> first
        | simp (disch := omega) only [Semantics.prop_checks, ho, hos, hps]
        | (unfold Semantics.prop_checks; rfl)
    refine ⟨hP, fun e ctx h => ?_, fun es ctx h => ?_, fun t ctx h => ?_, fun ts ctx h => ?_,
      fun ps ctx h => ?_⟩
    · rw [operand_checks, operand_checks, hP e ctx h, type_of_interps (is := is) (js := js)]
    · cases es <;> (simp at h) <;> simp (disch := omega) only [operands_check, ho, hos]
    · cases t <;> (simp at h) <;> first
        | simp (disch := omega) only [preds_check, ho, ht, hts, hps]
        | (unfold preds_check; rfl)
    · cases ts <;> (simp at h) <;> simp (disch := omega) only [all_preds_check, ht, hts]
    · rcases ps with _ | ⟨⟨x, t⟩, ps⟩ <;> (simp at h) <;>
        simp (disch := omega) only [params_check, ht, hps]

theorem prop_checks_interps (ctx : List Param) (p : Expr) :
    Semantics.prop_checks (.Program fs cs ss is eqv ft) gt sub ctx p = Semantics.prop_checks (.Program fs cs ss js eqv ft) gt sub ctx p :=
  (prop_checks_interps_lt (sizeOf p + 1)).1 p ctx (Nat.lt_succ_self _)

theorem cmpF_interps_lt {M : TypeOfSubst.CMaps} : ∀ n : Nat,
    (∀ e ctx, sizeOf e < n → TypeOfSubst.cmpF (.Program fs cs ss is eqv ft) gt sub M ctx e =
      TypeOfSubst.cmpF (.Program fs cs ss js eqv ft) gt sub M ctx e) ∧
    (∀ es ctx, sizeOf es < n → TypeOfSubst.cmpLF (.Program fs cs ss is eqv ft) gt sub M ctx es =
      TypeOfSubst.cmpLF (.Program fs cs ss js eqv ft) gt sub M ctx es) ∧
    ∀ es ctx, sizeOf es < n → TypeOfSubst.cmpPairsF (.Program fs cs ss is eqv ft) gt sub M ctx es =
      TypeOfSubst.cmpPairsF (.Program fs cs ss js eqv ft) gt sub M ctx es
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := cmpF_interps_lt (M := M) n
    refine ⟨fun e ctx h => ?_, fun es ctx h => ?_, fun es ctx h => ?_⟩
    · cases e <;> simp at h <;>
        first
          | (simp (disch := omega) only [TypeOfSubst.cmpF, he, hl, hp, type_of_interps (is := is) (js := js)]; done)
          | (simp (disch := omega) only [TypeOfSubst.cmpF, he, hl, hp, type_of_interps (is := is) (js := js)]; rfl)
    · cases es <;> simp at h <;> simp (disch := omega) only [TypeOfSubst.cmpLF, he, hl]
    · cases es with
      | nil => simp only [TypeOfSubst.cmpPairsF]
      | cons p es =>
        obtain ⟨a, b⟩ := p
        simp at h
        simp (disch := omega) only [TypeOfSubst.cmpPairsF, he, hp]

theorem cmpF_interps {M : TypeOfSubst.CMaps} (ctx : List Param) (e : Expr) :
    TypeOfSubst.cmpF (.Program fs cs ss is eqv ft) gt sub M ctx e =
      TypeOfSubst.cmpF (.Program fs cs ss js eqv ft) gt sub M ctx e :=
  (cmpF_interps_lt (sizeOf e + 1)).1 e ctx (Nat.lt_succ_self _)

theorem checkedTps_interps (ctx : List Param) (b : Expr) (xs : List Id) :
    checkedTps (.Program fs cs ss is eqv ft) gt ctx b xs = checkedTps (.Program fs cs ss js eqv ft) gt ctx b xs := by
  simp only [checkedTps, cmpF_interps (is := is) (js := js)]
  rfl

theorem bodiesF_interps {M : TypeOfSubst.CMaps} :
    TypeOfSubst.bodiesF (.Program fs cs ss is eqv ft) gt M = TypeOfSubst.bodiesF (.Program fs cs ss js eqv ft) gt M := by
  simp only [TypeOfSubst.bodiesF, cmpF_interps (is := is) (js := js)]
  rfl

end

/-! ## Substitutions of type arguments for the type parameters of a function -/

theorem declared_params_zip {ss : List ADTSort} : ∀ (xs : List Id) {ts : List Ty},
    declared_types ss ts = true → declared_params ss (zip_params xs ts) = true
  | [], _, _ => by simp [zip_params, declared_params]
  | _ :: _, [], _ => by simp [zip_params, declared_params]
  | x :: xs, t :: ts, h => by
    simp only [declared_types, Bool.and_eq_true] at h
    simp only [zip_params, declared_params, Bool.and_eq_true]
    exact ⟨h.1, declared_params_zip xs h.2⟩

theorem sty_zip_none {xs : List Id} {y : Id} (h : xs.contains y = false) (ts : List Ty) :
    TypeOfSubst.sty (zip_params xs ts) (.TypeParameter y) = .TypeParameter y := by
  simp only [TypeOfSubst.sty, subst_type, ctx_type_zip_none h]; rfl

/-- At distinct type parameters, the substitution of the type arguments gives back their erasures. -/
theorem map_sty_zip : ∀ {xs : List Id} {ts : List Ty}, xs.Nodup → xs.length = ts.length →
    (xs.map Ty.TypeParameter).map (TypeOfSubst.sty (zip_params xs ts)) = erase_all ts
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h
  | x :: xs, t :: ts, hn, hl => by
    simp only [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.map_cons, erase_all, List.map_map]
    congr 1
    · simp [TypeOfSubst.sty, subst_type, zip_params, ctx_type]
    · rw [← map_sty_zip hn.2 hl, List.map_map]
      refine List.map_congr_left fun y hy => ?_
      have hne : y ≠ x := fun e => hn.1 (e ▸ hy)
      simp [TypeOfSubst.sty, subst_type, zip_params, ctx_type, hne]

/-- The parameters of a function at the types of an instance against their types at its type
arguments. -/
theorem ctxRel_zip {σ : List Param} : ∀ {ids : List Id} {ts pts : List Ty}, ids_fit_exactly ids ts = true →
    erase_all ts = erase_all (subst_types σ pts) →
    TypeOfSubst.CtxRel σ (zip_params ids pts) (zip_params ids ts)
  | [], _, _, _, _ => fun x => by simp [zip_params, ctx_type]
  | _ :: _, [], _, h, _ => by simp [ids_fit_exactly] at h
  | _ :: _, _ :: _, [], _, he => by simp [erase_all, subst_types] at he
  | y :: ids, t :: ts, p :: pts, h, he => fun x => by
    simp only [ids_fit_exactly] at h
    simp only [erase_all, subst_types, List.cons.injEq] at he
    simp only [zip_params, ctx_type]
    by_cases hx : x = y
    · simp [hx, he.1, TypeOfSubst.sty]
    · simp only [hx]
      exact ctxRel_zip h he.2 x

/-! ## The check and its soundness -/



/-- **The check of the instances of the encoding of a function `g` with type parameters**, with the
instances `Gi` of the input and `Ge` of the encoded program: the type parameters `xs` of `g` are
distinct, the body of `g` is typed at `[]` under `Gi` and has no `PropAssume`, `Ge` has an instance of
`g` at `xs`, and the types that the bodies of the instances of `Ge` check have type parameters outside
`xs` or among those that the same kind of check of the body of `g` reads (`checkedTps`). -/
def genCopyCheck (Pi : Program) (Gi : List Inst) (Pe : Program) (Ge : List Inst) (g : Id) : Bool :=
  match lookup_fun (TypeOfSubst.progFuns Pi) g with
  | .Ok (.FunDef _ xs ids pts _ body) =>
    decide xs.Nodup && groundTable Gi && (type_of Pi Gi [] (zip_params ids pts) body).isSome &&
      !anyE TypeOfSubst.isPA (fun _ => false) body &&
      Ge.any (fun
        | .Instance h us _ _ => decide (h = g) && Input.tysEq us (xs.map .TypeParameter)
        | .Interp .. | .Assumption .. => false) &&
      TypeOfSubst.bodiesF Pe Ge (chkMaps (checkedTps Pi Gi (zip_params ids pts) body xs) fun y => !xs.contains y)
  | _ => false

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is js : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {Gi Ge : List Inst} {Pe Pi : Program} {g : Id}

/-- `genCopyCheck` doesn't read the interpretations of the input. -/
theorem genCopyCheck_interps :
    genCopyCheck (.Program fs cs ss is eqv ft) Gi Pe Ge g = genCopyCheck (.Program fs cs ss js eqv ft) Gi Pe Ge g := by
  simp only [genCopyCheck, TypeOfSubst.progFuns, type_of_interps (is := is) (js := js),
    checkedTps_interps (is := is) (js := js)]

/-- `genCopyCheck` doesn't read the interpretations of the encoded program. -/
theorem genCopyCheck_interps_enc :
    genCopyCheck Pi Gi (.Program fs cs ss is eqv ft) Ge g = genCopyCheck Pi Gi (.Program fs cs ss js eqv ft) Ge g := by
  simp only [genCopyCheck, bodiesF_interps (is := is) (js := js)]

end

section
variable {N : Bags.Names} {inv bi eq : Id} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {fs' : List FunDef}
  {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation} {eqv2 : FunctionEquality}
  {ft2 : FunctionTypes}

/-- **`CopyFit` for a function with type parameters**: the instances of `G0`, which `relInstsOk`
accepts, at the substitution of the encoded type arguments for the type parameters of the function,
where both programs are closed, the uninterpreted functions of the encoded program have types without
type parameters, and `genCopyCheck` accepts the function with a table `Gi` of the input within a table
that `instances_ok` accepts. -/
theorem copyFit_gen (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hcl : TypeOfSubst.closedCheck (.Program fs cs ss is eqv ft) = true)
    (hcle : TypeOfSubst.closedCheck (.Program fs' cs' ss' is2 eqv2 ft2) = true) {U : InterpSigs}
    {G0 : List Inst} (h0 : relInstsOk (.Program fs' cs' ss' is2 eqv2 ft2) U G0 = true)
    (hgr : groundSigs U = true) {Gi ga : List Inst} (hwi : TypeOfSubst.Within (.Program fs cs ss is eqv ft) Gi ga)
    {g : Id} (hc : genCopyCheck (.Program fs cs ss is eqv ft) Gi (.Program fs' cs' ss' is2 eqv2 ft2)
      (G0 ++ sigInsts U) g = true) :
    CopyFit N (.Program fs cs ss is eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) U g := by
  intro gi us ts u hgi hm
  simp only [relInstsOk_def, Bool.and_eq_true] at h0
  obtain ⟨h0a, h0b⟩ := h0
  unfold genCopyCheck at hc
  split at hc
  on_goal 2 => cases hc
  rename_i nm xs ids pts r body hl
  simp only [TypeOfSubst.progFuns] at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hnd, hgt⟩, hty⟩, hpa⟩, hid⟩, hbod⟩ := hc
  obtain ⟨U0, hU0⟩ := Option.isSome_iff_exists.1 hty
  -- the instance of the input
  have hi1 := Inox.Joined.instances_ok_mem hgi _ hm
  simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi1
  obtain ⟨⟨⟨⟨hids, hxs⟩, hdus⟩, hts, -⟩, htyp⟩ := hi1
  obtain ⟨T, hT⟩ : ∃ T, type_of (.Program fs cs ss is eqv ft) gi (zip_params xs us) (zip_params ids ts) body =
      some T := by
    revert htyp; cases type_of (.Program fs cs ss is eqv ft) gi (zip_params xs us) (zip_params ids ts) body
    · simp [is_type]
    · exact fun _ => ⟨_, rfl⟩
  have hb := (TypeOfSubst.type_of_rel hwi.sigOk hwi.arity (TypeOfSubst.sigOk_of hgi) hcl hwi.interpOk
    (ground_table hgt) (TypeOfSubst.interpOk_of hgi) (TypeOfSubst.anyE_annQ_nil _ body) (ctxRel_zip hids hts)
    hU0 hT).2 hpa
  have hdσ : declared_params (program_sorts (.Program fs cs ss is eqv ft)) (zip_params xs us) = true :=
    declared_params_zip xs hdus
  have hσe : encParams N (zip_params xs us) = zip_params xs (encTys N us) := encParams_zip N xs us
  have hC := chkTo_checked hF (xs := xs) hb hdσ (q := fun y => !xs.contains y) fun y hy => by
    rw [hσe]; exact sty_zip_none (by simpa using hy) _
  have hB := TypeOfSubst.bodiesF_sound hC hbod
  have hde := Inox.Encoded.encParams_decl hF.declEnc _ hdσ
  rw [hσe] at hB hde
  -- the table `G0` at the encoded substitution
  have hsG := TypeOfSubst.sigOk_of h0b
  have haG := TypeOfSubst.arity_of_ok h0b
  have hnI : ∀ f us ts u, Inst.Interp f us ts u ∉ G0 := fun f us ts u hm => by
    have := List.all_eq_true.1 h0a _ hm; simp [isInstance] at this
  have hsA : TypeOfSubst.SigOk (.Program fs' cs' ss' is2 eqv2 ft2) (G0 ++ sigInsts U) := by
    intro g us ts u hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hsG g us ts u hm
    · obtain ⟨_, -, he⟩ := List.mem_map.1 hm; cases he
  have haA : TypeOfSubst.Arity (.Program fs' cs' ss' is2 eqv2 ft2) (G0 ++ sigInsts U) := by
    intro g us ts u hm
    rcases List.mem_append.1 hm with hm | hm
    · exact haG g us ts u hm
    · obtain ⟨_, -, he⟩ := List.mem_map.1 hm; cases he
  have hlen : xs.length = us.length := ids_fit_exactly_length hxs
  refine ⟨G0.map (TypeOfSubst.sinst (zip_params xs (encTys N us))), TypeOfSubst.instDecl_of
    (TypeOfSubst.sigOk_sinst hsG haG hcle (zip_params xs (encTys N us))) (TypeOfSubst.interpOk_sinst (TypeOfSubst.interpOk_of h0b) (zip_params xs (encTys N us))),
    ?_, fun Tb hTb hsub i hi => ?_⟩
  · obtain ⟨i, him, hio⟩ := List.any_eq_true.1 hid
    obtain ⟨g', us0, ts0, u0⟩ | ⟨_, _, _, _⟩ := i
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hio
      obtain ⟨rfl, hus⟩ := hio
      obtain rfl := Input.tysEq_eq hus
      rcases List.mem_append.1 him with him | him
      · have hmem := List.mem_map_of_mem (f := TypeOfSubst.sinst (zip_params xs (encTys N us))) him
        simp only [TypeOfSubst.sinst] at hmem
        rw [map_sty_zip hnd (by rw [hlen, encTys_len]), erase_all_enc] at hmem
        exact ⟨_, _, hmem⟩
      · obtain ⟨_, -, he⟩ := List.mem_map.1 him; cases he
    all_goals simp at hio
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    obtain ⟨g1, us1, ts1, u1⟩ | ⟨f1, _, _, _⟩ | ⟨_, _, _⟩ := j
    on_goal 2 => exact absurd hj (hnI _ _ _ _)
    on_goal 2 =>
      have := List.all_eq_true.1 h0a _ hj
      simp [isInstance] at this
    have hsT := sigOk_of_decl hTb
    have hiT := interpOk_of_decl hTb
    refine TypeOfSubst.inst_ok_sinst hsA haA hcle ?_ (ground_of h0a hgr) hsT hiT ?_ ?_
      hde hB (List.mem_append_left _ hj)
      (Inox.Joined.instances_ok_mem h0b _ hj)
    · intro f2 us2 ts2 u2 hm
      rcases List.mem_append.1 hm with hm | hm
      · exact absurd hm (hnI _ _ _ _)
      · exact hiT f2 us2 ts2 u2 (hsub _ (List.mem_append_right _ hm))
    · intro g2 us2 ts2 u2 hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨a, b, c, h1, h2⟩ := TypeOfSubst.covers_sinst (zip_params xs (encTys N us)) G0 g2 us2 ts2 u2 hm
        exact ⟨a, b, c, hsub _ (List.mem_append_left _ h1), h2⟩
      · obtain ⟨_, -, he⟩ := List.mem_map.1 hm; cases he
    · intro f2 us2 ts2 u2 hm
      rcases List.mem_append.1 hm with hm | hm
      · exact absurd hm (hnI _ _ _ _)
      · exact ⟨us2, ts2, u2, hsub _ (List.mem_append_right _ hm), rfl⟩

/-- **`CopiesFit` from the checks of each function of the input**: a function without type parameters
has an instance in `G0`, and `genCopyCheck` accepts a function with type parameters. -/
theorem copiesFit_of (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {U : InterpSigs}
    {G0 : List Inst} (h0 : relInstsOk (.Program fs' cs' ss' is2 eqv2 ft2) U G0 = true)
    (hfun : ∀ g nm xs ids pts r body, lookup_fun fs g = .Ok (.FunDef nm xs ids pts r body) →
      (xs = [] ∧ ∃ us ts u, Inst.Instance g us ts u ∈ G0) ∨
        CopyFit N (.Program fs cs ss is eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) U g) :
    CopiesFit N (.Program fs cs ss is eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) U := by
  intro g gi us ts u hgi hm
  obtain ⟨nm, xs, ids, pts, r, body, hl, -⟩ := instances_ok_arity (Inox.Joined.instances_ok_mem hgi _ hm)
  rcases hfun g _ _ _ _ _ _ hl with ⟨rfl, hhas⟩ | h
  · refine copyFit_mono hF h0 (fun _ _ _ _ _ _ h => ?_) hhas gi us ts u hgi hm
    rw [hl] at h; cases h; rfl
  · exact h gi us ts u hgi hm

end

end Inox.BagInput
