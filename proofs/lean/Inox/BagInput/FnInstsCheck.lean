/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.VarFns
public import Inox.SortSame
public import Inox.TypedTerms.PairTypes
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
# The check of the datatypes that hold functions, at type arguments with refinements

`encInsts` and `detInsts` compute the sorts at type arguments with refinements, whose fields may hold functions, whose
values have encodings (`Inox.Encoded.fnInsts_enc`), and those whose values correspond to their encodings in both
directions (`fnInsts_det`). Each sort may have fields of the others and of itself, but for the results of functions,
which have only sorts that were found before (`instLayers`).
-/

namespace Inox.BagInput

open Inox.Joined (InputRead)
open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Local

/-! ## One sort -/

/-- The type `F` of a field where the type parameters `tps` are the type arguments `args`. -/
def fieldTyAt (tps : List Id) (args : List Ty) (F : Ty) : Ty :=
  Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tps args [])) F

/-- Whether the types of the fields of a constructor are of `FieldOf`, at the type arguments `args` and `args'`. -/
def fnFieldsCheck (rel : Ty → Ty → Kind → Bool) (tps : List Id) (args args' : List Ty) :
    List Param → List Param → List Kind → Bool
  | [], [], [] => true
  | .Param _ F :: ps, .Param _ F' :: ps', k :: ks =>
    let G := fieldTyAt tps args F
    let G' := fieldTyAt tps args' F'
    tyEq (erase G) (erase (subst_type (zip_params tps (erase_all args)) F)) &&
      tyEq (erase G') (erase (subst_type (zip_params tps (erase_all args')) F')) && rel G G' k &&
        fnFieldsCheck rel tps args args' ps ps' ks
  | _, _, _ => false

/-- Whether the sort `s` of the program has no equality. -/
def plainSortCheck : Program → Id → Bool
  | .Program _ _ ss _ _ _, s => match lookup_sort ss s with
    | .Ok (.Sort _ _ _ none) => true
    | _ => false

/-- Whether a sort at type arguments is of `FnInst`, where `rel` checks the types of its fields, and `inv` its
invariant, whose truth depends only on what the type arguments are without refinements. -/
def fnInstCheck (C : Coverage) (L : InstRead) (rel : Ty → Ty → Kind → Bool)
    (inv : Kind → Id → Expr → Expr → Bool) : SortInst → Bool
  | (s, args, args', k) =>
    let es := erase_all args
    match sortDefCheck L.Ps L.P (C.sig.invs.lookup s) s with
    | some (tps, ctors) =>
      args.length == tps.length && noBags C.names es && tysEq (erase_all args') (encTys C.names es) &&
      (args ++ args').all (fun A => TypedTerms.sameClosed [] A A) && plainSortCheck L.Ps s && plainSortCheck L.P s &&
      (match C.sig.invs.lookup s with
        | some g => L.funsS.contains g && L.funsP.contains g &&
          inv k "x" (invCall g es "x") (invCall g (encTys C.names es) "x")
        | none => true) &&
      ctors.all fun (c, ps, ps') => match ctorKinds C.sig c s args k with
        | some ks => fnFieldsCheck rel tps args args' ps ps' ks
        | none => false
    | none => false

/-- The invariant `g` of a sort and its encoding, and that its truth depends only on what the type arguments are
without refinements. -/
def InvRead (O : Oracle) (C : Coverage) (Ps P : Program) (inv : Kind → Id → Expr → Expr → Bool) (s : Id)
    (args : List Ty) (k : Kind) : Prop :=
  ∀ g, C.sig.invs.lookup s = some g → InvErased O Ps g ∧ InvErased O P g ∧
    inv k "x" (invCall g (erase_all args) "x") (invCall g (encTys C.names (erase_all args)) "x") = true

section
variable {O : Oracle} {Q : Program}

theorem erasedInv_bare (hO : O.Sound) {g : Id} (h : (erasedFuns (bareProg Q)).contains g = true) :
    InvErased O Q g := by
  cases Q with
  | Program fs cs ss is eqs ft =>
  refine erasedInv_sound hO ?_
  have e : erasedFuns (.Program fs cs ss is eqs ft) = erasedFuns (bareProg (.Program fs cs ss is eqs ft)) :=
    TypeFree.freeFuns_same _ _
  rw [e]
  exact h

theorem plainSortCheck_sound {s : Id} (h : plainSortCheck (bareProg Q) s = true) {tps : List Id} {I : Option Id}
    (hd : SortDef Q s tps I) : PlainSort Q s tps I := by
  cases Q with
  | Program fs cs ss is eqs ft =>
  obtain ⟨s3, eqf, hd⟩ := hd
  simp only [bareProg, plainSortCheck, hd] at h
  cases eqf with
  | none => exact ⟨s3, hd⟩
  | some _ => cases h

theorem fnFieldsCheck_sound {Ps P : Program} {rel : Ty → Ty → Kind → Bool} {tps : List Id} {args args' : List Ty}
    (hA : ∀ A ∈ args, pair_type [] [] [] A A = some []) (hA' : ∀ A ∈ args', pair_type [] [] [] A A = some []) :
    ∀ {ps ps' : List Param} {ks : List Kind}, fnFieldsCheck rel tps args args' ps ps' ks = true →
      FieldsRel (FieldOf Ps P (fun G G' k => rel G G' k = true) tps args args') ps ps' ks
  | [], [], [], _ => .nil
  | .Param _ F :: ps, .Param _ F' :: ps', k :: ks, h => by
    simp only [fnFieldsCheck, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact .cons ⟨_, _, typedAs_dsubst hA F, typedAs_dsubst hA' F', tyEq_eq h1, tyEq_eq h2, h3⟩
      (fnFieldsCheck_sound hA hA' h4)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [fnFieldsCheck] at h

theorem fnInstCheck_sound (hO : O.Sound) {C : Coverage} {Ps P : Program} {rel : Ty → Ty → Kind → Bool}
    {inv : Kind → Id → Expr → Expr → Bool} {s : Id} {args args' : List Ty} {k : Kind}
    (h : fnInstCheck C (.of Ps P) rel inv (s, args, args', k) = true) : InvRead O C Ps P inv s args k ∧
      erase_all args' = encTys C.names (erase_all args) ∧
        ∃ tps, FnInst Ps P C.names (sigOf C) (fun G G' k => rel G G' k = true) s args args' k tps := by
  simp only [fnInstCheck, InstRead.of] at h
  split at h
  swap
  · cases h
  next tps ctors hd =>
  rw [sortDefCheck_bare] at hd
  obtain ⟨h1, h2, h3, h4⟩ := sortDefCheck_sound hd
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hn⟩, he⟩, cl⟩, pS⟩, pP⟩, hi⟩, hcs⟩ := h
  refine ⟨fun g hg => ?_, tysEq_eq he, tps, hl, hn, tysEq_eq he, plainSortCheck_sound pS h1, plainSortCheck_sound pP h2,
    fun c ps hc => ?_, h4⟩
  · simp only [hg, Bool.and_eq_true] at hi
    exact ⟨erasedInv_bare hO hi.1.1, erasedInv_bare hO hi.1.2, hi.2⟩
  · obtain ⟨ps', hc', hm⟩ := h3 c ps hc
    have h := hcs _ hm
    dsimp only at h
    split at h
    · next ks hk =>
      exact ⟨ps', ks, hc', ctorKinds_sound hk, fnFieldsCheck_sound
        (fun A hA => TypedTerms.sameClosed_pairs (cl A (List.mem_append_left _ hA)))
        (fun A hA => TypedTerms.sameClosed_pairs (cl A (List.mem_append_right _ hA))) h⟩
    · cases h

/-- What determines an invariant of `InvErased` at type arguments determines it at ones that are the same without
refinements. -/
theorem invErased_det (hO : O.Sound) {g : Id} (h : InvErased O Q g) {args args0 : List Ty}
    (he : erase_all args0 = erase_all args) {v : Value} {x : Id} {β : Bool}
    (hd : O.DetC QEquiv.SQ (.holds Q (.Env [] [.Binding x v]) (invCall g args0 x)) β) :
    O.DetC QEquiv.SQ (.invariant_holds Q g args [] v) β :=
  hd.of_rhs fun qa => by
    rw [← rhs_inv]
    exact h _ _ _ _ (by rw [Inox.Bridge.resolve_all_empty hO, Inox.Bridge.resolve_all_empty hO, he]) v qa

section
variable {C : Coverage} {Ps P : Program} {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool}
  {inv : Kind → Id → Expr → Expr → Bool} {s : Id} {args args' : List Ty} {k : Kind}

theorem InvRead.fwd (hO : O.Sound) (hT : O.Answered) (h : InvRead O C Ps P inv s args k)
    (he : erase_all args' = encTys C.names (erase_all args))
    (hinv : ∀ k x p p', inv k x p p' = true → ∀ v v', Rel O P C.names R E (elemsAt C) (sigOf C) k v v' →
      O.holds Ps (.Env [] [.Binding x v]) p = true → O.holds P (.Env [] [.Binding x v']) p' = true) :
    InvFwdAt O Ps P C.names R E (elemsAt C) (sigOf C) s args args' k := by
  intro g hg v v' hr hv
  obtain ⟨h1, h2, h3⟩ := h g hg
  have ee : erase_all (encTys C.names (erase_all args)) = erase_all args' := by rw [← he, erase_all_erase_all]
  have h0 : O.invariant_holds Ps g (erase_all args) [] v = true :=
    hT.detC _ _ ((hT.true_detC (.invariant_holds Ps g args [] v) (by simp [Question.IsExt]) hv).of_rhs fun qa =>
      h1 _ _ _ _ (by rw [Inox.Bridge.resolve_all_empty hO, Inox.Bridge.resolve_all_empty hO, erase_all_erase_all]) v qa)
  have := hinv _ _ _ _ h3 v v' hr ((inv_iff_holds hT _ _ _ _ _ "x").1 h0)
  exact hT.detC _ _ (invErased_det hO h2 ee (hT.true_detC (.holds P _ _) (by simp [Question.IsExt]) this))

theorem InvRead.same (hO : O.Sound) (hT : O.Answered) (h : InvRead O C Ps P inv s args k)
    (he : erase_all args' = encTys C.names (erase_all args))
    (hinv : ∀ k x p p', inv k x p p' = true → ∀ v v', Rel O P C.names R E (elemsAt C) (sigOf C) k v v' →
      O.WFC (.holds Ps (.Env [] [.Binding x v]) p) ∧ O.WFC (.holds P (.Env [] [.Binding x v']) p') ∧
        O.holds Ps (.Env [] [.Binding x v]) p = O.holds P (.Env [] [.Binding x v']) p') :
    InvSameAt O Ps P C.names R E (elemsAt C) (sigOf C) s args args' k := by
  intro g hg v v' hr
  obtain ⟨h1, h2, h3⟩ := h g hg
  have ee : erase_all (encTys C.names (erase_all args)) = erase_all args' := by rw [← he, erase_all_erase_all]
  obtain ⟨⟨a, d1⟩, ⟨b, d2⟩, e⟩ := hinv _ _ _ _ h3 v v' hr
  have e1 := invErased_det hO h1 (erase_all_erase_all args) d1
  have e2 := invErased_det hO h2 ee d2
  exact ⟨⟨_, e1⟩, ⟨_, e2⟩, (hT.detC _ _ e1).trans ((hT.detC _ _ d1).symm.trans (e.trans ((hT.detC _ _ d2).trans
    (hT.detC _ _ e2).symm)))⟩

end
end

/-! ## All sorts -/

/-- The sorts at type arguments that the fields of one hold, with their refinements. -/
def fnInstStep (C : Coverage) (L : InstRead) : SortInst → List SortInst
  | (s, args, args', k) => match sortDefCheck L.Ps L.P (C.sig.invs.lookup s) s with
    | some (tps, ctors) => ctors.flatMap fun (c, ps, ps') =>
      ((ps.zip ps').zip ((ctorKinds C.sig c s args k).getD [])).flatMap fun ((p, p'), k) =>
        instsIn C.names C.sig (fieldTyAt tps args (paramTy p)) (fieldTyAt tps args' (paramTy p')) k
    | none => []

/-- The sorts at type arguments with refinements that the types of the coverage reach, and those of the coverage whose
fields hold functions but that aren't of `F`, as arguments and as results of functions. -/
def fnInstCands (C : Coverage) (L : InstRead) (F : List (Id × List Ty × Kind)) : List (Bool × SortInst) :=
  let refined := (instClose (fnInstStep C L) 20 [] (typeInsts C)).filter fun i => !tysEq (erase_all i.2.1) i.2.1
  let plain := C.fnSorts.filter fun e => !F.any fun r => r.1 == e.1 && tysEq r.2.1 e.2.1 && kindEq r.2.2 e.2.2
  (refined ++ plain.map fun e => (e.1, e.2.1, encTys C.names e.2.1, e.2.2)).flatMap fun i => [(true, i), (false, i)]

/-- The sorts of `cands` that `check` accepts, which reads those that it accepted before and those of which the
fields may be. -/
def instLayers (check : List (Bool × SortInst) → List (Bool × SortInst) → Bool × SortInst → Bool) :
    Nat → List (Bool × SortInst) → List (Bool × SortInst) → List (Bool × SortInst)
  | 0, I, _ => I
  | n + 1, I, cands =>
    let D := keepAll (check I) (cands.length + 1) cands
    if D.isEmpty then I else
      instLayers check n (D ++ I) (cands.filter fun a => !D.any fun b => a.1 == b.1 && instEq a.2 b.2)

theorem instLayers_all {check : List (Bool × SortInst) → List (Bool × SortInst) → Bool × SortInst → Bool}
    {good : Bool × SortInst → Prop} (h : ∀ I D, (∀ e ∈ I, good e) → (∀ e ∈ D, check I D e = true) → ∀ e ∈ D, good e) :
    ∀ (n : Nat) (I cands : List (Bool × SortInst)), (∀ e ∈ I, good e) → ∀ e ∈ instLayers check n I cands, good e
  | 0, _, _, hI => hI
  | n + 1, I, cands, hI => by
    unfold instLayers
    dsimp only
    split
    · exact hI
    · exact instLayers_all h n _ _ fun e he => (List.mem_append.1 he).elim
        (h I _ hI (fun e he => keepAll_all _ _ e he) e) (hI e)

/-- What holds of the sorts of `I`, and where `d` doesn't hold, of those of `D`, also as arguments, holds of those of
`hasFnInst`. -/
theorem hasFnInst_sound {I D : List (Bool × SortInst)} {a d : Bool} {i : SortInst} (h : hasFnInst I D a d i = true) :
    ∃ b, (b = true → a = true) ∧ ((b, i) ∈ I ∨ d = false ∧ (b, i) ∈ D) := by
  have key : ∀ J : List (Bool × SortInst), (J.any fun b => (!b.1 || a) && instEq b.2 i) = true →
      ∃ b, (b = true → a = true) ∧ (b, i) ∈ J := by
    intro J h
    obtain ⟨⟨b, j⟩, hm, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have : i ∈ [j] := hasInst_mem (by simp [hasInst, h.2])
    simp only [List.mem_singleton] at this
    subst this
    exact ⟨b, fun hb => h.1.resolve_left (by simp [hb]), hm⟩
  simp only [hasFnInst, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨hd, h⟩
  · obtain ⟨b, h1, h2⟩ := key _ h
    exact ⟨b, h1, .inl h2⟩
  · obtain ⟨b, h1, h2⟩ := key _ h
    exact ⟨b, h1, .inr ⟨hd, h2⟩⟩

/-- Whether the values of a sort at type arguments, whose fields may hold functions and values of the sorts of `D` and
of `J`, correspond to their encodings in both directions. -/
def detInstCheck (C : Coverage) (L : InstRead) (J : Insts) (D : List (Bool × SortInst)) : Bool × SortInst → Bool
  | (a, i) =>
    let check := refDetOf C J (refDetCheck C J refFuel true) D a false []
    fnInstCheck C L (fun G G' k => check G G' k && (a || tidyFree (keptAt C.names C.sig.sig) G)) (quantPredCheck C []) i

/-- `refInsts`, with the sorts that hold functions whose values and those of their encodings correspond in both
directions, at the types of elements of the coverage, where functions may take values of the sorts `argSorts`. -/
def detInsts (C : Coverage) (Ps P : Program) : Insts :=
  let J := { refInsts C Ps P C.elems with args := argSorts C }
  let L := InstRead.of Ps P
  { J with fns := instLayers (fun I => detInstCheck C L { J with fns := I }) 20 [] (fnInstCands C L C.fnSorts) }

/-- A sort at type arguments of `SortInst`, with the kind of its values. -/
def argInst (e : Bool × SortInst) : Id × List Ty × Kind := (e.2.1, e.2.2.1, e.2.2.2.2)

/-- Whether the type `t` of a field and the kind `k` of its values are of `SameFld`, with the types that `base` accepts
and the sorts that `sort` does. -/
def sameFldCheck (C : Coverage) (base : Ty → Kind → Bool) (sort : Id → List Ty → Kind → Bool) : Ty → Kind → Bool
  | t, k =>
    (foKind (foOf C.sig) k && elemsFo C.sig.sig.foElem k) || (tyEq (erase t) t && base t k) ||
    match t, k with
    | .RefinementType _ t _, k => sameFldCheck C base sort t k
    | .FunctionType ts u, .fn ks k =>
      base (.FunctionType (erase_all ts) (erase u)) (.fn ks k) && (!C.sig.asms || tysEq (erase_all ts) ts)
    | .PiType ps u, .fn ks k => base (.FunctionType (erase_params ps) (erase u)) (.fn ks k) &&
      (!C.sig.asms || tysEq (erase_params ps) (param_types ps))
    | .ADTType s args, k => sort s args k
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      sameFldCheck C base sort t k && sameFldCheck C base sort (.TupleType ts) (.tuple ks)
    | .SigmaType [] u, .tuple [k] => sameFldCheck C base sort u k
    | .SigmaType (.Param _ t :: ps) u, .tuple (k :: ks) =>
      sameFldCheck C base sort t k && sameFldCheck C base sort (.SigmaType ps u) (.tuple ks)
    | .SetType t, .set k => sameFldCheck C base sort t k
    | .MapType t u, .map kk kv => sameFldCheck C base sort t kk && sameFldCheck C base sort u kv
    | _, _ => false
termination_by t => sizeOf t

theorem sameFldCheck_sound {C : Coverage} {base : Ty → Kind → Bool} {sort : Id → List Ty → Kind → Bool} :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → sameFldCheck C base sort t k = true →
      SameFld (sigOf C) (foOf C.sig) (fun t k => base t k = true) (fun s args k => sort s args k = true) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, h => by
    have asm : ∀ {ts us : List Ty}, (C.sig.asms = false ∨ tysEq ts us = true) → (sigOf C).asms = false ∨ ts = us :=
      fun h => h.imp (fun h => h) tysEq_eq
    rw [sameFldCheck.eq_def] at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp only [Bool.and_eq_true] at h
      exact .fo ⟨h.1, elemsFo_mono (fun _ => foElem_sigOf) _ h.2⟩
    · simp only [Bool.and_eq_true] at h
      exact .base h.2 (tyEq_eq h.1)
    · split at h
      · exact .refine (sameFldCheck_sound n (by simp at hn; omega) h)
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        exact .fn h.1 (asm h.2)
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        exact .pi h.1 (asm h.2)
      · exact .sort h
      · simp only [Bool.and_eq_true] at h
        exact .tupleCons (sameFldCheck_sound n (by simp at hn; omega) h.1)
          (sameFldCheck_sound n (by simp at hn ⊢; omega) h.2)
      · exact .sigmaNil (sameFldCheck_sound n (by simp at hn; omega) h)
      · simp only [Bool.and_eq_true] at h
        exact .sigmaCons (sameFldCheck_sound n (by simp at hn; omega) h.1)
          (sameFldCheck_sound n (by simp at hn ⊢; omega) h.2)
      · exact .set (sameFldCheck_sound n (by simp at hn; omega) h)
      · simp only [Bool.and_eq_true] at h
        exact .map (sameFldCheck_sound n (by simp at hn; omega) h.1) (sameFldCheck_sound n (by simp at hn; omega) h.2)
      · cases h

/-- Whether the sort `s` at the type arguments `args` is one of `D`. -/
def hasSort (D : List (Bool × SortInst)) (s : Id) (args : List Ty) (k : Kind) : Bool :=
  D.any fun e => e.2.1 == s && tysEq e.2.2.1 args && kindEq e.2.2.2.2 k

theorem hasSort_mem {D : List (Bool × SortInst)} {s : Id} {args : List Ty} {k : Kind} (h : hasSort D s args k = true) :
    ∃ a args', (a, (s, args, args', k)) ∈ D := by
  simp only [hasSort, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a, _, _, args', _⟩, hm, ⟨rfl, h2⟩, h3⟩ := h
  cases tysEq_eq h2
  cases kindEq_eq h3
  exact ⟨a, args', hm⟩

/-- Whether the sort at type arguments `i` is as sameness needs, where functions take values of the sorts `Y` and
fields may hold values of the sorts of `D`. -/
def sameInstCheck (C : Coverage) (L : InstRead) (Y : List (Bool × Id × List Ty × Kind)) (D : List (Bool × SortInst))
    (i : SortInst) : Bool :=
  fnInstCheck C L (fun G _ k => sameFldCheck C (argFnTyCheck C false Y) (hasSort D) G k) (fun _ _ _ _ => true) i

/-- Whether `e` is a sort of `A` at type arguments without refinements. -/
def isArgInst (C : Coverage) (A : List (Bool × Id × List Ty × Kind)) (e : Bool × SortInst) : Bool :=
  tysEq (erase_all e.2.2.1) e.2.2.1 && tysEq (encTys C.names e.2.2.1) e.2.2.2.1 && Inox.Lowered.closedTys e.2.2.1 &&
    (A.any fun r => r.1 == !e.1 && (r.2.1 == e.2.1 && tysEq r.2.2.1 e.2.2.1 && kindEq r.2.2.2 e.2.2.2.2)) &&
    tidyFrees (keptAt C.names C.sig.sig) e.2.2.1

theorem isArgInst_sound {C : Coverage} {A : List (Bool × Id × List Ty × Kind)} {e : Bool × SortInst}
    (h : isArgInst C A e = true) : erase_all e.2.2.1 = e.2.2.1 ∧ e.2.2.2.1 = encTys C.names e.2.2.1 ∧
      Inox.Lowered.closedTys e.2.2.1 = true ∧ (!e.1, argInst e) ∈ A ∧ tidyFrees (keptAt C.names C.sig.sig) e.2.2.1 = true := by
  obtain ⟨a, s, args, args', k⟩ := e
  simp only [isArgInst, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨b, s', as', k'⟩, hm, h0, ⟨h4, h5⟩, h6⟩, h7⟩ := h
  cases h0
  cases h4
  cases tysEq_eq h5
  cases kindEq_eq h6
  exact ⟨tysEq_eq h1, (tysEq_eq h2).symm, h3, hm, h7⟩

/-- The sorts of `I` that functions may take, or also give, as `A` tells. -/
def argsOf (C : Coverage) (A : List (Bool × Id × List Ty × Kind)) (I : List (Bool × SortInst)) :
    List (Bool × Id × List Ty × Kind) :=
  (I.filter (isArgInst C A)).map fun e => (!e.1, argInst e)

/-- The sorts of `A`, and those at type arguments, which may have refinements, that these hold, whose values and those of
their encodings are as functions need that take them, or also that give them, as `A` tells by `true` (`SortsArg`): each may
have fields of those that were found before, of the others and of itself, and functions that take the sorts of `A` that
were found before, and give those that were. -/
def argLayers (C : Coverage) (Ps P : Program) (A : List (Bool × Id × List Ty × Kind)) : List (Bool × SortInst) :=
  let J := refInsts C Ps P C.elems
  let L := InstRead.of Ps P
  let A0 := A.map fun (b, s, args, k) => (!b, s, args, encTys C.names args, k)
  instLayers (fun I D e =>
    let Y := argsOf C A I
    detInstCheck C L { J with fns := I, args := Y } D e && sameInstCheck C L Y (I ++ D) e.2)
    20 [] (A0 ++ (instClose (fnInstStep C L) 20 [] (A0.map (·.2))).flatMap fun i => [(true, i), (false, i)])

/-- The sorts of `A` that `argLayers` finds. -/
def argInsts (C : Coverage) (Ps P : Program) (A : List (Bool × Id × List Ty × Kind)) : List (Bool × SortInst) :=
  (argLayers C Ps P A).filter (isArgInst C A)

/-- Whether the sorts that functions may take are of `argInsts`. -/
def argSortsCheck (C : Coverage) (Ps P : Program) : Bool :=
  let A := argInsts C Ps P (argSorts C)
  (argSorts C).all fun (b, s, args, k) =>
    A.any fun e => (!e.1) == b && (e.2.1 == s && tysEq e.2.2.1 args && kindEq e.2.2.2.2 k)

/-- The sorts of `argSorts` whose values functions may give too (`Coverage.fullSorts`). -/
def fullSortsOf (C : Coverage) (Ps P : Program) : List (Id × List Ty × Kind) :=
  (argInsts C Ps P ((argSorts C).flatMap fun (_, e) => [(true, e), (false, e)])).filterMap fun e =>
    if e.1 then none else some (argInst e)

/-- `refInsts`, with the sorts that hold functions whose values have encodings, at the types of elements `Te`, and with
those of `J` in parameters of functions. -/
def encInsts (C : Coverage) (F : List (Id × List Ty × Kind)) (J : Insts) (Ps P : Program) (Te : Types) : Insts :=
  let I0 := refInsts C Ps P Te
  let L := InstRead.of Ps P
  { I0 with
    fns := instLayers (fun I D (a, i) =>
      let I := { I0 with fns := I }
      fnInstCheck C L (fun G G' k => refTyCheck C F I J Te D a false [] G G' k && (a || tidyFree (keptAt C.names C.sig.sig) G))
        (fun k x p p' => termsCheck C Te [(x, k)] p p') i)
      20 [] (fnInstCands C L F) }

/-- `varFnsCheck` with the sorts whose fields hold functions, those of `dataSorts`, `encInsts` and `detInsts`. -/
def varsEncCheck (C : Coverage) (Ps P : Program) : Bool :=
  let F := dataSorts C Ps P
  let J := detInsts C Ps P
  varFnsCheck C F (encInsts C F J Ps P) J

end Inox.BagInput
