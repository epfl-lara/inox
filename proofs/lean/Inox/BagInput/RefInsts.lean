/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Owned
public import Inox.RefSame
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
# The check of the datatypes at type arguments with refinements

The parameters of functions may be of datatypes at type arguments with refinements, such as
`List[{x : Int | 0 < x}]`, whatever the types of the fields and whether they have an invariant (`RefSorts`).
`refInsts` computes the ones that the types of a coverage reach, with the kinds of their values, from the definitions
of the datatypes in the two programs, and keeps those that check (`instCheck`): the invariant and the predicates of the
types of the fields have a truth that depends only on what the type arguments are without refinements
(`Inox.TypeFree.Rule.plain`), where the coverage says that it is the same in both programs.
-/

namespace Inox.BagInput

open Inox.Joined (InputRead)
open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Local Inox.TypeFree

/-- A sort at type arguments in the input and in the encoded program, and the kind of its values. -/
abbrev SortInst := Id × List Ty × List Ty × Kind

/-- Whether two sorts at type arguments are the same. -/
def instEq (a b : SortInst) : Bool :=
  a.1 == b.1 && tysEq a.2.1 b.2.1 && tysEq a.2.2.1 b.2.2.1 && kindEq a.2.2.2 b.2.2.2

/-- Whether the sort at type arguments `a` is one of `I`. -/
def hasInst (I : List SortInst) (a : SortInst) : Bool := I.any fun b => instEq b a

/-- The sorts at type arguments of `I`. -/
def InstOf (I : List SortInst) (s : Id) (args args' : List Ty) (k : Kind) : Prop := (s, args, args', k) ∈ I

theorem hasInst_mem {I : List SortInst} {a : SortInst} (h : hasInst I a = true) : a ∈ I := by
  obtain ⟨⟨s, args, args', k⟩, hm, h⟩ := List.any_eq_true.1 h
  obtain ⟨s', bs, bs', k'⟩ := a
  simp only [instEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
  cases tysEq_eq h1
  cases tysEq_eq h2
  cases kindEq_eq h3
  exact hm

/-- Whether the type `t` of the kind `k` is encoded as `t'`, as a parameter of functions whose type may have
refinements (`RefArg`), after the components `Γ` of a dependent tuple, with the sorts `I` at type arguments with
refinements. -/
def refArgCheck (N : Names) (S : CSig) (Te : Types) (I : List SortInst) (Γ : List (Id × Kind)) : Ty → Ty → Kind → Bool
  | t, t', k =>
    (tyEq (erase t) t && tyEq (encTy N t) t' &&
      match paramKindCheck N S Te t t' with | some k' => kindEq k' k | none => false) ||
    match t, t', k with
    | .RefinementType x t p, .RefinementType x' t' p', k =>
      x == x' && refArgCheck N S Te I [] t t' k &&
        predCheck S Te Γ k x p p'
    | .TupleType [], .TupleType [], .tuple [] => true
    | .TupleType (t :: ts), .TupleType (t' :: ts'), .tuple (k :: ks) =>
      refArgCheck N S Te I [] t t' k && refArgCheck N S Te I [] (.TupleType ts) (.TupleType ts') (.tuple ks)
    | .BagType A, .ADTType s [A'], .bag i =>
      s == N.wbag && S.sig.foElem i && (refArgCheck N S Te I [] A A' (.elem i) || refArgCheck N S Te I [] A A' (S.sig.elemKind i)) &&
        Te.any fun p => p.1 == i && tyEq p.2 (erase A)
    | .SetType A, .SetType A', .set k => refArgCheck N S Te I [] A A' k && foCheck S k && noBag N (erase A)
    | .MapType A B, .MapType A' B', .map kk kv =>
      refArgCheck N S Te I [] A A' kk && refArgCheck N S Te I [] B B' kv && foCheck S kk && noBag N (erase A) &&
        noBag N (erase B) && keyTyB S.arity S.paramKind S.sig.elemKind S.sig.foElem Te kk (erase A)
    | .SigmaType [] U, .SigmaType [] U', .tuple [k] => refArgCheck N S Te I Γ U U' k
    | .SigmaType (.Param x A :: ps) U, .SigmaType (.Param x' A' :: ps') U', .tuple (k :: ks) =>
      x == x' && refArgCheck N S Te I Γ A A' k &&
        refArgCheck N S Te I ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)
    | .ADTType s args, .ADTType s' args', k =>
      s == s' && tysEq (erase_all args') (encTys N (erase_all args)) && hasInst I (s, args, args', k)
    | _, _, _ => false
termination_by t => sizeOf t

theorem refArgCheck_sound {N : Names} {S : CSig} {Te : Types} {I : List SortInst} : ∀ (n : Nat) {Γ : List (Id × Kind)} {t t' : Ty}
    {k : Kind}, sizeOf t < n → refArgCheck N S Te I Γ t t' k = true → RefArg S.sig N (TeOf Te) (InstOf I) Γ t t' k
  | 0, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Γ, t, t', k, hn, h => by
    unfold refArgCheck at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases tyEq_eq h2
      split at h3
      · next hk => exact .base (tyEq_eq h1) (kindEq_eq h3 ▸ paramKindCheck_sound hk)
      · cases h3
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .refine (refArgCheck_sound n (by simp at hn; omega) h1) (predCheck_sound h2)
    · exact .tupleNil
    · simp only [Bool.and_eq_true] at h
      exact .tupleCons (refArgCheck_sound n (by simp at hn; omega) h.1)
        (refArgCheck_sound n (by simp at hn ⊢; omega) h.2)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
      obtain ⟨⟨⟨rfl, hfo⟩, h1⟩, ⟨⟨j, T⟩, hm, hj, hT⟩⟩ := h
      cases hj
      cases tyEq_eq hT
      rcases h1 with h1 | h1
      · exact .bag (refArgCheck_sound n (by simp at hn; omega) h1) ⟨.inl rfl, hfo⟩ hm
      · exact .bag (refArgCheck_sound n (by simp at hn; omega) h1) ⟨.inr rfl, hfo⟩ hm
    · simp only [Bool.and_eq_true] at h
      exact .set (refArgCheck_sound n (by simp at hn; omega) h.1.1) (foCheck_sound h.1.2) h.2
    · simp only [Bool.and_eq_true] at h
      exact .map (refArgCheck_sound n (by simp at hn; omega) h.1.1.1.1.1)
        (refArgCheck_sound n (by simp at hn; omega) h.1.1.1.1.2) (foCheck_sound h.1.1.1.2) h.1.1.2 h.1.2
        (keyTyB_sound h.2)
    · exact .sigmaLast (refArgCheck_sound n (by simp at hn; omega) h)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .sigmaCons (refArgCheck_sound n (by simp at hn; omega) h1)
        (refArgCheck_sound n (by simp at hn ⊢; omega) h2)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .inst (hasInst_mem h2) (tysEq_eq h1)
    · cases h

/-- Whether the type `t` of the kind `k` is encoded as `t'`, and has bags only of elements without refinements
(`RefSame`), with the sorts `I` at type arguments with refinements. -/
def refSameCheck (N : Names) (S : CSig) (Te : Types) (I : List SortInst) (Γ : List (Id × Kind)) : Ty → Ty → Kind → Bool
  | t, t', k =>
    (tyEq (erase t) t && tyEq (encTy N t) t') ||
    match t, t', k with
    | .RefinementType x t p, .RefinementType x' t' p', k => x == x' && refSameCheck N S Te I [] t t' k && predCheck S Te Γ k x p p'
    | .TupleType (t :: ts), .TupleType (t' :: ts'), .tuple (k :: ks) =>
      refSameCheck N S Te I [] t t' k && refSameCheck N S Te I [] (.TupleType ts) (.TupleType ts') (.tuple ks)
    | .SetType A, .SetType A', .set k => refSameCheck N S Te I [] A A' k && tyEq (erase A') (encTy N (erase A))
    | .MapType A B, .MapType A' B', .map kk kv =>
      refSameCheck N S Te I [] A A' kk && refSameCheck N S Te I [] B B' kv && tyEq (erase A') (encTy N (erase A)) &&
        tyEq (erase B') (encTy N (erase B))
    | .SigmaType [] U, .SigmaType [] U', .tuple [k] => refSameCheck N S Te I Γ U U' k
    | .SigmaType (.Param x A :: ps) U, .SigmaType (.Param x' A' :: ps') U', .tuple (k :: ks) =>
      x == x' && refSameCheck N S Te I Γ A A' k &&
        refSameCheck N S Te I ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)
    | .ADTType s args, .ADTType s' args', k => s == s' && hasInst I (s, args, args', k)
    | _, _, _ => false
termination_by t => sizeOf t

theorem refSameCheck_sound {N : Names} {S : CSig} {Te : Types} {I : List SortInst} : ∀ (n : Nat) {Γ : List (Id × Kind)}
    {t t' : Ty} {k : Kind}, sizeOf t < n → refSameCheck N S Te I Γ t t' k = true →
      RefSame S.sig N (TeOf Te) (InstOf I) Γ t t' k
  | 0, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Γ, t, t', k, hn, h => by
    unfold refSameCheck at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · simp only [Bool.and_eq_true] at h
      cases tyEq_eq h.2
      exact .base (tyEq_eq h.1)
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .refine (refSameCheck_sound n (by simp at hn; omega) h1) (predCheck_sound h2)
    · simp only [Bool.and_eq_true] at h
      exact .tupleCons (refSameCheck_sound n (by simp at hn; omega) h.1)
        (refSameCheck_sound n (by simp at hn ⊢; omega) h.2)
    · simp only [Bool.and_eq_true] at h
      exact .set (refSameCheck_sound n (by simp at hn; omega) h.1) (tyEq_eq h.2)
    · simp only [Bool.and_eq_true] at h
      exact .map (refSameCheck_sound n (by simp at hn; omega) h.1.1.1)
        (refSameCheck_sound n (by simp at hn; omega) h.1.1.2) (tyEq_eq h.1.2) (tyEq_eq h.2)
    · exact .sigmaLast (refSameCheck_sound n (by simp at hn; omega) h)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .sigmaCons (refSameCheck_sound n (by simp at hn; omega) h1)
        (refSameCheck_sound n (by simp at hn ⊢; omega) h2)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      exact .inst (hasInst_mem h2)
    · cases h

/-! ## Sorts whose values are ones at type arguments of more values -/

/-- The program without its interpretations, which the checks don't read. -/
def bareProg : Program → Program
  | .Program fs cs ss _ eqs ft => .Program fs cs ss [] eqs ft

/-- The functions of the program whose results depend only on what their type arguments are without refinements. -/
def erasedFuns : Program → List Id
  | .Program fs cs ss is eqs ft => freeFuns Encoded.closedTy (.Program fs cs ss is eqs ft) (fs.length + 1)
      (fs.map fun | .FunDef f _ _ _ _ _ => f)

/-- Whether the truth of a predicate depends only on what type parameters are without refinements, where it calls the
functions `F`, those of `erasedFuns`. -/
def erasedPred (F : List Id) : Program → Expr → Bool
  | .Program _ cs ss _ _ _, p => tyFree Encoded.closedTy F.contains (freeFuns.ctorFree F cs ss) p

/-- Whether a type of a field is of `FieldErased`. -/
def fieldErasedCheck (F : List Id) (Q : Program) (ok : Id → Bool) : Ty → Bool
  | .RefinementType _ T p => erasedPred F Q p && fieldErasedCheck F Q ok T
  | T => Local.plainTy ok (fun _ => true) T

/-- Whether the sort `s` is one of `ErasedSorts`, with the sorts `G`. -/
def erasedSortCheck (F : List Id) (Q : Program) (G : List Id) (s : Id) : Bool :=
  match Q with
  | .Program fs cs ss is eqs ft => match lookup_sort ss s with
    | .Ok (.Sort _ _ inv _) => (match inv with | some g => F.contains g | none => true) &&
      (ctorsAt cs s).all fun (_, ps) => ps.all fun p =>
        fieldErasedCheck F (.Program fs cs ss is eqs ft) G.contains (paramTy p)
    | _ => false

/-- The sorts of the program of `ErasedSorts`. -/
def erasedSorts (Q : Program) : List Id :=
  let F := erasedFuns Q
  let ss := match Q with | .Program _ _ ss _ _ _ => ss
  keepAll (erasedSortCheck F Q) (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)

section
variable {O : Oracle} (hO : O.Sound) {Q : Program}
include hO

theorem erasedPred_sound {p : Expr} (h : erasedPred (erasedFuns Q) Q p = true) : HoldsErased O Q p := by
  cases Q
  exact fun _ _ he w qa => freeCheck_alike (.plain hO) hO h he w qa

theorem erasedInv_sound {g : Id} (h : (erasedFuns Q).contains g = true) : InvErased O Q g := by
  cases Q
  exact fun _ _ _ _ ht v qa => freeFuns_alike (.plain hO) hO _ _ h ht v qa

theorem fieldErasedCheck_sound {ok : Id → Bool} : ∀ {T : Ty}, fieldErasedCheck (erasedFuns Q) Q ok T = true →
    FieldErased O Q ok T := by
  intro T h
  fun_induction fieldErasedCheck (erasedFuns Q) Q ok T with
  | case1 x T p ih =>
    simp only [Bool.and_eq_true] at h
    exact .refine (ih h.2) (erasedPred_sound hO h.1)
  | case2 T _ => exact .plain h

theorem erasedSorts_sound : ErasedSorts O Q (erasedSorts Q).contains := by
  intro s hs
  have h := keepAll_all _ _ s (List.contains_iff_mem.1 hs)
  change erasedSortCheck (erasedFuns Q) Q (erasedSorts Q) s = true at h
  cases Q with
  | Program fs cs ss is eqs ft =>
  unfold erasedSortCheck at h
  dsimp only at h
  split at h
  swap
  · cases h
  next s0 tps I eq hl =>
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨tps, I, ⟨_, _, hl⟩, fun g hg => ?_, fun c ps ⟨_, hc⟩ p hp => ?_⟩
  · subst hg
    exact erasedInv_sound hO h.1
  · exact fieldErasedCheck_sound hO (h.2 _ (ctorsAt_of_lookup hc) p hp)

omit hO in
theorem fieldErased_bare {F : List Id} {fs cs ss is is' eqs ft} {ok : Id → Bool} : ∀ {T : Ty},
    fieldErasedCheck F (.Program fs cs ss is eqs ft) ok T = fieldErasedCheck F (.Program fs cs ss is' eqs ft) ok T := by
  intro T
  fun_induction fieldErasedCheck F (.Program fs cs ss is' eqs ft) ok T with
  | case1 x T p ih => rw [fieldErasedCheck, ih]; rfl
  | case2 T h => rw [fieldErasedCheck.eq_2 _ _ _ _ h]

/-- The checks don't read the interpretations. -/
theorem erasedSorts_bare : ErasedSorts O Q (erasedSorts (bareProg Q)).contains := by
  cases Q with
  | Program fs cs ss is eqs ft =>
  have h := erasedSorts_sound hO (Q := .Program fs cs ss is eqs ft)
  have e : erasedSorts (.Program fs cs ss is eqs ft) = erasedSorts (bareProg (.Program fs cs ss is eqs ft)) := by
    have e : erasedFuns (.Program fs cs ss is eqs ft) = erasedFuns (bareProg (.Program fs cs ss is eqs ft)) :=
      freeFuns_same _ _
    have : ∀ G s, erasedSortCheck (erasedFuns (.Program fs cs ss is eqs ft)) (.Program fs cs ss is eqs ft) G s =
        erasedSortCheck (erasedFuns (bareProg (.Program fs cs ss is eqs ft)))
          (bareProg (.Program fs cs ss is eqs ft)) G s := by
      intro G s
      rw [e]
      simp only [erasedSortCheck, bareProg, fieldErased_bare (is := is) (is' := [])]
    unfold erasedSorts
    dsimp only
    rw [funext fun G => funext (this G)]
    rfl
  rwa [e] at h

theorem erasedPred_bare {p : Expr} (h : erasedPred (erasedFuns (bareProg Q)) (bareProg Q) p = true) :
    HoldsErased O Q p := by
  cases Q with
  | Program fs cs ss is eqs ft =>
  refine erasedPred_sound hO ?_
  have e : erasedFuns (.Program fs cs ss is eqs ft) = erasedFuns (bareProg (.Program fs cs ss is eqs ft)) :=
    freeFuns_same _ _
  rw [e]
  exact h

end

mutual
/-- Whether the type has no functions, and its sorts at type arguments with refinements are of `ok` (`NoFunTy`). -/
def noFunCheck (ok : Id → Bool) : Ty → Bool
  | .RefinementType _ t _ | .SetType t | .BagType t => noFunCheck ok t
  | .MapType t u => noFunCheck ok t && noFunCheck ok u
  | .TupleType ts => noFunsCheck ok ts
  | .SigmaType ps u => noFunPsCheck ok ps && noFunCheck ok u
  | .ADTType s ts => tyEq (erase (.ADTType s ts)) (.ADTType s ts) || ok s && noFunsCheck ok ts
  | t => tyEq (erase t) t
termination_by t => sizeOf t
/-- `noFunCheck` of each type. -/
def noFunsCheck (ok : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => noFunCheck ok t && noFunsCheck ok ts
termination_by ts => sizeOf ts
/-- `noFunCheck` of the type of each parameter. -/
def noFunPsCheck (ok : Id → Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noFunCheck ok t && noFunPsCheck ok ps
termination_by ps => sizeOf ps
end

mutual
theorem noFunCheck_sound {ok : Id → Bool} : ∀ (t : Ty), noFunCheck ok t = true → NoFunTy ok t
  | .RefinementType _ t _, h => by rw [noFunCheck] at h; exact .refine (noFunCheck_sound t h)
  | .SetType t, h => by rw [noFunCheck] at h; exact .set (noFunCheck_sound t h)
  | .BagType t, h => by rw [noFunCheck] at h; exact .bag (noFunCheck_sound t h)
  | .MapType t u, h => by
    rw [noFunCheck, Bool.and_eq_true] at h
    exact .map (noFunCheck_sound t h.1) (noFunCheck_sound u h.2)
  | .TupleType ts, h => by rw [noFunCheck] at h; exact (noFunsCheck_sound ts h).1
  | .SigmaType ps u, h => by
    rw [noFunCheck, Bool.and_eq_true] at h
    exact noFunPsCheck_sound ps h.1 (noFunCheck_sound u h.2)
  | .ADTType s ts, h => by
    rw [noFunCheck, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => .base (tyEq_eq h)) fun h => .sort h.1 (noFunsCheck_sound ts h.2).2
  | .BooleanType, _ | .IntegerType, _ | .RealType, _ | .CharType, _ | .StringType, _
  | .UnitType, _ | .RoundingModeType, _ | .PropType, _ => .base rfl
  | .BVType .., h | .FPType .., h | .TypeParameter .., h | .FunctionType .., h | .PiType .., h => by
    rw [noFunCheck.eq_def] at h
    exact .base (tyEq_eq h)
termination_by t => sizeOf t
theorem noFunsCheck_sound {ok : Id → Bool} : ∀ (ts : List Ty), noFunsCheck ok ts = true →
    NoFunTy ok (.TupleType ts) ∧ ∀ t ∈ ts, NoFunTy ok t
  | [], _ => ⟨.tupleNil, by simp⟩
  | t :: ts, h => by
    rw [noFunsCheck, Bool.and_eq_true] at h
    have h1 := noFunCheck_sound t h.1
    have h2 := noFunsCheck_sound ts h.2
    exact ⟨.tupleCons h1 h2.1, fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ h1) (h2.2 u)⟩
termination_by ts => sizeOf ts
theorem noFunPsCheck_sound {ok : Id → Bool} : ∀ (ps : List Param), noFunPsCheck ok ps = true → ∀ {u : Ty},
    NoFunTy ok u → NoFunTy ok (.SigmaType ps u)
  | [], _, _, hu => .sigmaLast hu
  | .Param _ t :: ps, h, _, hu => by
    rw [noFunPsCheck, Bool.and_eq_true] at h
    exact .sigmaCons (noFunCheck_sound t h.1) (noFunPsCheck_sound ps h.2 hu)
termination_by ps => sizeOf ps
end

/-! ## The sorts at type arguments that types reach -/

/-- What the types of the fields of a constructor in both programs are at the type arguments `args`, `args'`, with the
kinds of their values, where they check (`InstField`). -/
def fieldsInstCheck (N : Names) (arg : Ty → Ty → Kind → Bool) (okS okP : Id → Bool) (refs : List FieldRef)
    (tps : List Id) (args args' : List Ty) : List Param → List Param → List Kind → Bool
  | [], [], [] => true
  | .Param _ F :: ps, .Param _ F' :: ps', k :: ks =>
    (match fieldBase N refs k F F' with
      | some B => Local.plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B &&
        Local.plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) &&
          arg (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k
      | none => false) && fieldsInstCheck N arg okS okP refs tps args args' ps ps' ks
  | _, _, _ => false

/-- The sorts of the encoded program whose values are ones at type arguments of more values: those of `erasedSorts` and
those of the trees. -/
def orTrees (N : Names) (ok : List Id) (s : Id) : Bool := ok.contains s || s == N.bag || s == N.wbag

/-- What `instCheck` reads of the two programs. -/
structure InstRead where
  Ps : Program
  P : Program
  /-- The sorts of `erasedSorts` of each. -/
  okS : List Id
  okP : List Id
  /-- Their functions of `erasedFuns`. -/
  funsS : List Id
  funsP : List Id

/-- What `instCheck` reads of the programs `Ps` and `P`. -/
def InstRead.of (Ps P : Program) : InstRead :=
  let Ps := bareProg Ps
  let P := bareProg P
  ⟨Ps, P, erasedSorts Ps, erasedSorts P, erasedFuns Ps, erasedFuns P⟩

/-- Whether a sort at type arguments with refinements is one of `RefInst`, with those of `I`, and the coverage has its
invariant without the refinements. -/
def instCheck (C : Coverage) (Te : Types) (L : InstRead) (I : List SortInst) : SortInst → Bool
  | (s, args, args', k) =>
    let es := erase_all args
    match sortDefCheck L.Ps L.P (C.sig.invs.lookup s) s with
    | some (tps, ctors) =>
      let refs := refsFor C.refs s es tps
      args.length == tps.length && noBags C.names es && tysEq (erase_all args') (encTys C.names es) &&
      hasInst I (s, es, encTys C.names es, k) && L.okS.contains s && orTrees C.names L.okP s &&
      noFunsCheck L.okS.contains args && noFunsCheck (orTrees C.names L.okP) args' &&
      ((C.sig.invs.lookup s).isNone || C.ranges.any fun r => r.1 == s && tysEq r.2.1 es && kindEq r.2.2 k) &&
      (refs.all fun (_, _, p, p') => erasedPred L.funsS L.Ps p && erasedPred L.funsP L.P p') &&
      ctors.all fun (c, ps, ps') => match ctorKinds C.sig c s args k with
        | some ks => fieldsInstCheck C.names (refArgCheck C.names C.sig Te I []) L.okS.contains (orTrees C.names L.okP) refs
            tps args args' ps ps' ks
        | none => false
    | none => false

/-- Whether a sort at type arguments of `instCheck` has fields that `refSameCheck` checks, with those of `I`
(`SameInsts`). -/
def instSameCheck (C : Coverage) (Te : Types) (L : InstRead) (I : List SortInst) : SortInst → Bool
  | (s, args, args', k) =>
    match sortDefCheck L.Ps L.P (C.sig.invs.lookup s) s with
    | some (tps, ctors) => ctors.all fun (c, ps, ps') => match ctorKinds C.sig c s args k with
        | some ks => fieldsInstCheck C.names (refSameCheck C.names C.sig Te I []) L.okS.contains (orTrees C.names L.okP)
            (refsFor C.refs s (erase_all args) tps) tps args args' ps ps' ks
        | none => false
    | none => false

mutual
/-- The sorts at type arguments in the type `t` of the kind `k`, encoded as `t'`. -/
def instsIn (N : Names) (S : CSig) : Ty → Ty → Kind → List SortInst
  | .RefinementType _ t _, .RefinementType _ t' _, k => instsIn N S t t' k
  | .TupleType ts, .TupleType ts', .tuple ks => instsInAll N S ts ts' ks
  | .SetType t, .SetType t', .set k => instsIn N S t t' k
  | .MapType t u, .MapType t' u', .map k k' => instsIn N S t t' k ++ instsIn N S u u' k'
  | .BagType t, .ADTType _ [t'], .bag i => instsIn N S t t' (S.sig.elemKind i)
  | .SigmaType ps u, .SigmaType ps' u', .tuple ks => instsInPs N S ps ps' ks ++
    match ks.getLast? with
    | some k => instsIn N S u u' k
    | none => []
  | .FunctionType ts u, .FunctionType ts' u', .fn ks k => instsInAll N S ts ts' ks ++ instsIn N S u u' k
  | .PiType ps u, .PiType ps' u', .fn ks k => instsInPs N S ps ps' ks ++ instsIn N S u u' k
  | .ADTType s args, .ADTType s' args', k => if s == s' && !args.isEmpty then [(s, args, args', k)] else []
  | _, _, _ => []
/-- `instsIn` of the types of lists. -/
def instsInAll (N : Names) (S : CSig) : List Ty → List Ty → List Kind → List SortInst
  | t :: ts, t' :: ts', k :: ks => instsIn N S t t' k ++ instsInAll N S ts ts' ks
  | _, _, _ => []
/-- `instsIn` of the types of parameters. -/
def instsInPs (N : Names) (S : CSig) : List Param → List Param → List Kind → List SortInst
  | .Param _ t :: ps, .Param _ t' :: ps', k :: ks => instsIn N S t t' k ++ instsInPs N S ps ps' ks
  | _, _, _ => []
end

/-- The sorts at type arguments that the fields of one hold, and the one without the refinements. -/
def instStep (C : Coverage) (L : InstRead) : SortInst → List SortInst
  | (s, args, args', k) => (s, erase_all args, encTys C.names (erase_all args), k) ::
    match sortDefCheck L.Ps L.P (C.sig.invs.lookup s) s with
    | some (tps, ctors) => ctors.flatMap fun (c, ps, ps') =>
      ((ps.zip ps').zip ((ctorKinds C.sig c s args k).getD [])).flatMap fun ((p, p'), k) =>
        let rec go : Ty → Ty → List SortInst
          | .RefinementType _ F _, .RefinementType _ F' _ => go F F'
          | F, F' => instsIn C.names C.sig (fieldAt tps args F) (fieldAt tps args' F') k
        go (paramTy p) (paramTy p')
    | none => []

/-- The sorts of `new`, and those that they hold, `n` times, besides those of `I`. -/
def instClose (step : SortInst → List SortInst) : Nat → List SortInst → List SortInst → List SortInst
  | 0, I, _ => I
  | n + 1, I, new =>
    let new := new.foldl (fun J a => if hasInst I a || hasInst J a then J else a :: J) []
    if new.isEmpty then I else instClose step n (new ++ I) (new.flatMap step)

/-- Sorts at type arguments with refinements. -/
structure Insts where
  /-- Those whose values and those of their encodings relate (`RefSorts`). -/
  all : List SortInst
  /-- Those whose values are of the sort exactly where their encodings are of the encoded one (`SameInsts`). -/
  same : List SortInst
  /-- Those that may hold functions, whose values have encodings (`RefEnc`), or correspond to them (`RefDet`), as arguments
  only, or also as results of functions. -/
  fns : List (Bool × SortInst)
  /-- The sorts that hold functions whose values functions may take (`SortsArg`). -/
  args : List (Bool × Id × List Ty × Kind)

/-- Whether the sort at type arguments `i` is one of `I`, or, but in the result of a function (`d`), of `D`, as an
argument (`a`), or also as the result of a function. -/
def hasFnInst (I D : List (Bool × SortInst)) (a d : Bool) (i : SortInst) : Bool :=
  let has := fun J : List (Bool × SortInst) => J.any fun b => (!b.1 || a) && instEq b.2 i
  has I || !d && has D

/-- The sorts at type arguments in the types of the coverage. -/
def typeInsts (C : Coverage) : List SortInst :=
  (C.varFns.map (·.2.2) ++ C.sig.fns.map (·.2)).flatMap fun (k, t, t') => instsIn C.names C.sig t t' k

/-- The sorts at type arguments with refinements that the types of the coverage reach, where the elements are of the
types `Te`. -/
def refInsts (C : Coverage) (Ps P : Program) (Te : Types) : Insts :=
  let new := typeInsts C
  if new.isEmpty then ⟨[], [], [], []⟩ else
    let L := InstRead.of Ps P
    let I := instClose (instStep C L) 20 [] new
    let I := keepAll (instCheck C Te L) (I.length + 1) I
    ⟨I, keepAll (instSameCheck C Te L) (I.length + 1) I, [], []⟩

/-! ## Soundness -/

theorem fieldsInstCheck_sound {N : Names} {arg : Ty → Ty → Kind → Bool} {A : Ty → Ty → Kind → Prop}
    (harg : ∀ t t' k, arg t t' k = true → A t t' k) {okS okP : Id → Bool} {refs : List FieldRef} {tps : List Id}
    {args args' : List Ty} : ∀ {ps ps' : List Param} {ks : List Kind},
      fieldsInstCheck N arg okS okP refs tps args args' ps ps' ks = true →
        FieldsRel (fun F F' k => ∃ B, FieldEnc N (fun x p p' => (k, x, p, p') ∈ refs) F F' B ∧
          Local.plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B = true ∧
            Local.plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) = true ∧
              A (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k) ps ps' ks
  | [], [], [], _ => .nil
  | .Param _ F :: ps, .Param _ F' :: ps', k :: ks, h => by
    simp only [fieldsInstCheck, Bool.and_eq_true] at h
    obtain ⟨h, hr⟩ := h
    split at h
    · next B hB =>
      simp only [Bool.and_eq_true] at h
      exact .cons ⟨B, fieldBase_sound hB, h.1.1, h.1.2, harg _ _ _ h.2⟩ (fieldsInstCheck_sound harg hr)
    · cases h
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [fieldsInstCheck] at h

/-- The sorts that `sortDefCheck` finds without the interpretations. -/
theorem sortDefCheck_bare {Ps P : Program} {I : Option Id} {s : Id} :
    sortDefCheck (bareProg Ps) (bareProg P) I s = sortDefCheck Ps P I s := by
  cases Ps
  cases P
  rfl

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}

theorem fieldErased_mono {Q : Program} {ok ok' : Id → Bool} (h : ∀ s, ok s = true → ok' s = true) {T : Ty}
    (hT : FieldErased O Q ok T) : FieldErased O Q ok' T := by
  induction hT with
  | plain hT => exact .plain (plainTy_mono h hT)
  | refine _ hp ih => exact .refine ih hp

/-- The sorts of the encoder's trees are of `ErasedSorts`. -/
theorem erasedSorts_trees {N : Names} {P : Program} {ok : List Id} (h : ErasedSorts O P ok.contains) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P) :
    ErasedSorts O P (orTrees N ok) := by
  have mono : ∀ s, ok.contains s = true → orTrees N ok s = true := fun s h => by simp only [orTrees, h, Bool.true_or]
  have bag : orTrees N ok N.bag = true := by simp [orTrees]
  have wbag : orTrees N ok N.wbag = true := by simp [orTrees]
  have hmv : InvErased O P inv := by
    intro t1 t2 ts1 ts2 _ v qa
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
    have e : ∀ n, call_with O qa (.Program fs cs ss is eqs ft) true n inv ts1 t1 [v] =
        call_with O qa (.Program fs cs ss is eqs ft) true n inv ts2 t2 [v] := fun n => by
      rw [call_with, call_with]
      split
      · rfl
      · simp only [hinv, bind_all, invBody, eval_with, eval_or_with, eval_bool_with, env_vars]
    simp only [Oracle.rhsWith, decide_eq_decide]
    exact exists_congr fun n => by rw [e n]
  intro s hs
  by_cases h0 : ok.contains s = true
  · obtain ⟨tps, I, h1, h2, h3⟩ := h s h0
    exact ⟨tps, I, h1, h2, fun c ps hc p hp => fieldErased_mono mono (h3 c ps hc p hp)⟩
  replace hs : s = N.bag ∨ s = N.wbag := by
    simp only [orTrees, Bool.or_eq_true, beq_iff_eq] at hs
    exact hs.elim (fun hs => hs.elim (fun hs => absurd hs h0) .inl) .inr
  cases P with
  | Program fs cs ss is eqs ft =>
  rcases hs with rfl | rfl
  · refine ⟨_, _, ⟨_, _, hS.2.1⟩, fun g hg => (by cases hg; exact hmv), fun c ps ⟨_, hl⟩ => ?_⟩
    rcases hot c _ ps hl with rfl | rfl | rfl
    · rw [hP.2.1] at hl
      cases hl
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl) <;> exact .plain (by simp [plainTy, plainTys, primTy, paramTy, bag])
    · rw [hP.2.2] at hl
      cases hl
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl) <;> exact .plain (by simp [plainTy, primTy, paramTy])
    · rw [hS.2.2] at hl
      cases hl
      simp
  · refine ⟨_, _, ⟨_, _, hW.2⟩, fun g hg => (by cases hg), fun c ps ⟨_, hl⟩ => ?_⟩
    obtain rfl := how c _ ps hl
    rw [hW.1] at hl
    cases hl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact .plain (by simp [plainTy, plainTys, paramTy, bag])

/-- The predicates of the types of the fields of a sort. -/
def InstPred (C : Coverage) (s : Id) (args : List Ty) (tps : List Id) (k : Kind) (x : Id) (p p' : Expr) : Prop :=
  (k, x, p, p') ∈ refsFor C.refs s args tps

/-- The sorts that `refInsts` computes are of `RefSorts` at `sigOf C`. -/
theorem refInsts_sound (hO : O.Sound) (hok : C.Ok) (h : coverCheck L C R0 Re = true) (hc : sigOfCheck C = true)
    (hbl : belowCheck C = true) (hFs : C.FunsDefs O R0.program Re.program (elemsAt C))
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) (Te : Types) :
    RefSorts O R0.program Re.program C.names R E (elemsAt C) (sigOf C) (TeOf Te)
      (InstOf (refInsts C R0.program Re.program Te).all) (InstPred C) (erasedSorts (bareProg R0.program)).contains
      (orTrees C.names (erasedSorts (bareProg Re.program))) := by
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hI, hR⟩ := coverCheck_alikes hO hok h hbl (sigOfCheck_keysCov hc) hFs hB.toBaseCore
  -- what the check of each says
  have all : ∀ {s args args' k}, InstOf (refInsts C R0.program Re.program Te).all s args args' k →
      instCheck C Te (.of R0.program Re.program) (refInsts C R0.program Re.program Te).all (s, args, args', k) = true := by
    intro s args args' k hs
    unfold InstOf at hs
    revert hs
    generalize hJ : (refInsts C R0.program Re.program Te).all = J
    intro hs
    unfold refInsts at hJ
    dsimp only at hJ
    split at hJ
    · subst hJ; cases hs
    · subst hJ; exact keepAll_all _ _ _ hs
  generalize (refInsts C R0.program Re.program Te).all = I at all
  have parts : ∀ {s args args' k}, InstOf I s args args' k → ∃ tps, RefInst R0.program Re.program C.sig.sig C.names
      (TeOf Te) (InstOf I) (InstPred C) (erasedSorts (bareProg R0.program)).contains
        (orTrees C.names (erasedSorts (bareProg Re.program))) s args args' k tps ∧
      ((C.sig.invs.lookup s).isNone ∨ (s, erase_all args, k) ∈ C.ranges) ∧
      ∀ k' x p p', InstPred C s (erase_all args) tps k' x p p' → HoldsErased O R0.program p ∧ HoldsErased O Re.program p' := by
    intro s args args' k hs
    have h := all hs
    simp only [instCheck, InstRead.of] at h
    split at h
    swap
    · cases h
    next tps ctors hd =>
    rw [sortDefCheck_bare] at hd
    obtain ⟨h1, h2, h3, h4⟩ := sortDefCheck_sound hd
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hn⟩, he⟩, hp⟩, oS⟩, oP⟩, fS⟩, fP⟩, hi⟩, hr⟩, hcs⟩ := h
    have hi : (C.sig.invs.lookup s).isNone ∨ (s, erase_all args, k) ∈ C.ranges := by
      refine hi.imp_right fun ⟨⟨s', bs, k'⟩, hm, ⟨h5, h6⟩, h7⟩ => ?_
      dsimp only at h5 h6 h7
      subst h5
      cases tysEq_eq h6
      cases kindEq_eq h7
      exact hm
    refine ⟨tps, ⟨hl, hn, tysEq_eq he, hasInst_mem hp, oS, oP, (noFunsCheck_sound _ fS).2, (noFunsCheck_sound _ fP).2, h1, h2,
      fun c ps hc => ?_, h4⟩, hi, fun k' x p p' hx => ?_⟩
    · obtain ⟨ps', hc', hm⟩ := h3 c ps hc
      have h := hcs _ hm
      dsimp only at h
      split at h
      · next ks hk =>
        exact ⟨ps', ks, hc', ctorKinds_sound hk,
          fieldsInstCheck_sound (A := RefArg C.sig.sig C.names (TeOf Te) (InstOf I) [])
            (fun t t' k h => refArgCheck_sound _ (Nat.lt_succ_self _) h) h⟩
      · cases h
    · have h := hr _ hx
      exact ⟨erasedPred_bare hO h.1, erasedPred_bare hO h.2⟩
  refine ⟨erasedSorts_bare hO, erasedSorts_trees (erasedSorts_bare hO) hB.bags hB.sort hB.wrap hB.onlyTrees hB.onlyWrap,
    by simp [orTrees], fun s args args' k hs => ?_, fun s args args' k hs g hg => ?_, fun s args args' k tps _ hl =>
      hR s _ tps (by rw [length_erase_all, hl]), fun s args args' k tps hs hd k' x p p' hx => ?_⟩
  · obtain ⟨tps, h, -⟩ := parts hs
    exact ⟨tps, { h with
      ctorS := fun c ps hc => by
        obtain ⟨ps', ks, h1, h2, h3⟩ := h.ctorS c ps hc
        exact ⟨ps', ks, h1, h2, h3.mono fun ⟨B, h1, h2, h3, h4⟩ => ⟨B, h1, h2, h3, h4.move (sigOf_extends hfa)⟩⟩ }⟩
  · obtain ⟨tps, -, hi, -⟩ := parts hs
    replace hg : C.sig.invs.lookup s = some g := hg
    rcases hi with hi | hi
    · rw [hg] at hi; cases hi
    · exact hI s _ k hi g hg
  · obtain ⟨tps', h, -, hp⟩ := parts hs
    exact hp k' x p p' ((sortDef_eq hd h.sortS).1 ▸ hx)

/-- The sorts of `refInsts` that are of `SameInsts` at `sigOf C`. -/
theorem refInsts_same (hc : sigOfCheck C = true) (Te : Types) :
    SameInsts R0.program Re.program (sigOf C) C.names (TeOf Te) (InstOf (refInsts C R0.program Re.program Te).all)
      (InstOf (refInsts C R0.program Re.program Te).same) (InstPred C) (erasedSorts (bareProg R0.program)).contains
      (orTrees C.names (erasedSorts (bareProg Re.program))) := by
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  have all : ∀ {a}, a ∈ (refInsts C R0.program Re.program Te).same → a ∈ (refInsts C R0.program Re.program Te).all ∧
      instSameCheck C Te (.of R0.program Re.program) (refInsts C R0.program Re.program Te).same a = true := by
    unfold refInsts
    dsimp only
    split
    · intro a h; cases h
    · exact fun h => ⟨keepAll_sub _ h, keepAll_all _ _ _ h⟩
  refine ⟨fun s args args' k hs => (all hs).1, fun s args args' k tps hs hd c ps hcd => ?_⟩
  have h := (all hs).2
  simp only [instSameCheck, InstRead.of] at h
  split at h
  swap
  · cases h
  next tps' ctors hd' =>
  rw [sortDefCheck_bare] at hd'
  obtain ⟨h1, -, h3, -⟩ := sortDefCheck_sound hd'
  cases (sortDef_eq hd h1).1
  obtain ⟨ps', hc', hm⟩ := h3 c ps hcd
  have h := List.all_eq_true.1 h _ hm
  dsimp only at h
  split at h
  · next ks hk =>
    refine ⟨ps', ks, hc', ctorKinds_sound hk, (fieldsInstCheck_sound (A := RefSame C.sig.sig C.names (TeOf Te)
      (InstOf (refInsts C R0.program Re.program Te).same) [])
        (fun t t' k h => refSameCheck_sound _ (Nat.lt_succ_self _) h) h).mono fun ⟨B, h1, h2, h3, h4⟩ =>
          ⟨B, h1, h2, h3, h4.move (sigOf_extends hfa)⟩⟩
  · cases h

end

end Inox.BagInput
