/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Functions
public import Inox.BagInput.LamsEncOf
public import Inox.BagInput.MergeAdm
public import Inox.BagInput.LamsSubstOf
public import Inox.BagInput.InvFwd
public import Inox.BagInput.FieldSorts
public import Inox.BagInput.RefInsts
public import Inox.RefParams
public import Inox.FnEncDet
public import Inox.DataResults
public import Inox.DropTyped
public import Inox.BagInput.DropOnlyOf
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
# Inputs with bags whose variables are functions

Where no quantifier of the input ranges over functions, and no function takes functions, a solution needs an
encoding of each function that it gives to a variable, and no more (`posTy_enc`): the encoded program may admit
every function, as the oracle of the input does. `solution_vars` gives a solution of the encoded input under an
oracle that admits what the given oracle does (`varOracle_typingWF`), so that the refutation of the encoded
input under the oracles that admit every function applies (`Inox.Certify.linkedWhy_sound`). Otherwise the
oracle admits only the encodings of the functions of the input at the types of functions of the coverage
(`exactFns`), as each function that a quantifier ranges over, or that a function takes, is to have a counterpart
in the input.

The coverage reads the types of the variables this way in `Coverage.varFns` (`varsCover`), where
its check accepts the constraints and the functions of the input without quantifiers over functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- Whether a program has total functions. -/
def totalProg : Program → Bool
  | .Program _ _ _ _ _ .TotalFunctions => true
  | _ => false

theorem totalProg_sound {P0 : Program} (h : totalProg P0 = true) :
    Inox.AsmConverse.ftOf P0 = .TotalFunctions := by
  obtain ⟨_, _, _, _, _, ft⟩ := P0
  cases ft <;> simp_all [totalProg, Inox.AsmConverse.ftOf]

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of `G` and the sorts `F` at
type arguments, where the functions that functions take are of the types `X`, with the sorts `Y`, and kinds are of
`argFo` for the sorts `A`. -/
def posTyCheck (N : Names) (S : CSig) (T0 : Nat → Ty) (Te : Types) (own prs : List Nat) (A : Id → Bool)
    (X : List (Ty × Kind)) (Y : List (Bool × Id × List Ty × Kind)) (G : List (Ty × Kind)) (F : List (Id × List Ty × Kind)) :
    Ty → Kind → Bool
  | t, k =>
    (fnTyCheck N S T0 Te own prs X Y true t k && argFo A k && tidyFree (keptAt N S.sig) t) ||
    match t, k with
    | .ADTType s args, k => F.any fun r => r.1 == s && tysEq r.2.1 args && kindEq r.2.2 k
    | .FunctionType ts u, .fn ks k =>
      (G.any fun p => tyEq p.1 (atTy T0 Te (.FunctionType ts u)) && kindEq p.2 (.fn ks k)) &&
        fnTyCheck N S T0 Te own prs X Y false (.TupleType ts) (.tuple ks) && argFo A (.tuple ks) &&
        (posTyCheck N S T0 Te own prs A X Y G F u k &&
            (tidyFree (keptAt N S.sig) u || dropsAt N S.sig (.FunctionType ts u)) ||
          match u, k with
          | .BagType B, .bag i =>
            fnTyCheck N S T0 Te own prs X Y false (.BagType B) (.bag i) && argFo A (.bag i) &&
              Te.any (fun p => p.1 == i && tyEq p.2 B) && dropsAt N S.sig (.FunctionType ts (.BagType B)) &&
              (argTyCheck N S Te B (.elem i) || argTyCheck N S Te B (S.sig.elemKind i)) && S.sig.foElem i
          | _, _ => false)
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      posTyCheck N S T0 Te own prs A X Y G F t k && posTyCheck N S T0 Te own prs A X Y G F (.TupleType ts) (.tuple ks)
    | .SetType t, .set k => noBag N t && tidyFree (keptAt N S.sig) t && posTyCheck N S T0 Te own prs A X Y G F t k
    | .MapType t u, .map kk kv => noBag N t && noBag N u && tidyFree (keptAt N S.sig) t &&
      tidyFree (keptAt N S.sig) u && posTyCheck N S T0 Te own prs A X Y G F t kk &&
      posTyCheck N S T0 Te own prs A X Y G F u kv && keyTyB S.arity S.paramKind S.sig.elemKind S.sig.foElem Te kk t
    | _, _ => false
termination_by t => sizeOf t

theorem posTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own prs : List Nat} {A : Id → Bool}
    {X G : List (Ty × Kind)} {Y : List (Bool × Id × List Ty × Kind)} {F : List (Id × List Ty × Kind)} {ok okp : Nat → Prop} (h : ∀ i ∈ own, ok i)
    (hp : ∀ i ∈ prs, okp i) :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → posTyCheck N S T0 Te own prs A X Y G F t k = true →
      PosTy S.sig N (TeOf Te) (PartOk (TeOf Te) ok okp) (argFo A · = true)
        (fun t k => (atTy T0 Te t, k) ∈ X) (fun b s args k => (b, s, args, k) ∈ Y) (fun t k => (atTy T0 Te t, k) ∈ G)
        (fun s args k => (s, args, k) ∈ F) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [posTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (fnTyCheck_sound h hp _ (Nat.lt_succ_self _) hc.1.1) hc.1.2 hc.2
    · split at hc
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨s', args', k'⟩, hm, ⟨rfl, ha⟩, hk⟩ := hc
        cases tysEq_eq ha
        cases kindEq_eq hk
        exact .sort hm
      · next ts u ks k =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨t', k'⟩, hm, ht, hk⟩, h1⟩, h4⟩, h3⟩ := hc
        cases tyEq_eq ht
        cases kindEq_eq hk
        rcases h3 with ⟨h3, h5⟩ | h3
        · exact .fn hm (fnTyCheck_sound h hp _ (Nat.lt_succ_self _) h1) h4
            (posTyCheck_sound h hp n (by simp at hn; omega) h3) h5
        · split at h3
          · next B i =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h3
            obtain ⟨⟨⟨⟨⟨h6, h7⟩, ⟨j, T⟩, hj, rfl, hT⟩, h8⟩, h9⟩, h10⟩ := h3
            cases tyEq_eq hT
            rcases h9 with h9 | h9
            · exact .drop hm (fnTyCheck_sound h hp _ (Nat.lt_succ_self _) h1) h4
                (fnTyCheck_sound h hp _ (Nat.lt_succ_self _) h6) h7 hj
                (argTyCheck_sound _ (Nat.lt_succ_self _) h9) ⟨.inl rfl, h10⟩ h8
            · exact .drop hm (fnTyCheck_sound h hp _ (Nat.lt_succ_self _) h1) h4
                (fnTyCheck_sound h hp _ (Nat.lt_succ_self _) h6) h7 hj
                (argTyCheck_sound _ (Nat.lt_succ_self _) h9) ⟨.inr rfl, h10⟩ h8
          · cases h3
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (posTyCheck_sound h hp n (by simp at hn; omega) hc.1)
          (posTyCheck_sound h hp n (by simp at hn ⊢; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .set (posTyCheck_sound h hp n (by simp at hn; omega) hc.2) hc.1.1 hc.1.2
      · simp only [Bool.and_eq_true] at hc
        exact .map (posTyCheck_sound h hp n (by simp at hn; omega) hc.1.1.2)
          (posTyCheck_sound h hp n (by simp at hn; omega) hc.1.2) hc.1.1.1.1.1.1 hc.1.1.1.1.1.2 hc.1.1.1.1.2 hc.1.1.1.2
          (keyTyB_sound hc.2)
      · cases hc

/-- `PosTy` at a signature with more elements. -/
theorem _root_.Inox.Encoded.PosTy.move {S : Sig} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hE : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {N : Names} {Te : Nat → Ty → Prop}
    {ok : Ty → Prop} {F : Kind → Prop} {X G : Ty → Kind → Prop} {Y : Bool → Id → List Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    {t : Ty} {k : Kind} (h : PosTy S N Te ok F X Y G D t k) :
    PosTy (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te ok F X Y G D t k := by
  induction h with
  | base h hF ht => exact .base (h.move hE) hF ht
  | sort h => exact .sort h
  | fn hg hts hF _ htd ih => exact .fn hg (hts.move hE) hF ih htd
  | drop hg hts hF hu hFu hi ha hb hd => exact .drop hg (hts.move hE) hF (hu.move hE) hFu hi (ha.move hE) (hE.bag _ _ hb) hd
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | set _ hn ht ih => exact .set ih hn ht
  | map _ _ hn hn' ht ht' hkk ih ihv => exact .map ih ihv hn hn' ht ht' (hE.keys _ _ _ hkk)

/-- What an environment makes of a type of `PosTy`, from what it makes of the types of elements
(`atTy_eq`), where the types of the sorts of `D` have no type parameters. -/
theorem atTy_pos {O : Oracle} {N : Names} {Q : Nat → Bool} {T0 : Nat → Ty} {Te : Types}
    {tys tys' : List TypeBinding}
    (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N Q (TeOf Te) T0 tys tys') {S : Sig}
    {ok : Ty → Prop} {F : Kind → Prop} {X G : Ty → Kind → Prop} {Y : Bool → Id → List Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hY : ∀ b s args k, Y b s args k → O.resolve tys (.ADTType s args) = .ADTType s args)
    (hD : ∀ s args k, D s args k → O.resolve tys (.ADTType s args) = .ADTType s args) {t : Ty} {k : Kind}
    (h : PosTy S N (TeOf Te) ok F X Y G D t k) (hx : erase (O.resolve tys t) = O.resolve tys t) :
    O.resolve tys t = atTy T0 Te t := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  induction h with
  | base h _ _ => exact atTy_eq hO hr hT hY h hx
  | sort h =>
    rw [atTy]
    case _ => exact getD_eq hO hT hx (hD _ _ _ h)
    all_goals simp
  | @fn ts u _ _ _ hts _ _ _ ihu =>
    have hx' := hx
    rw [hO.resolve] at hx'
    simp only [erase, Ty.FunctionType.injEq] at hx'
    have h1 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.1]
    rw [atTy]
    refine getD_eq hO hT hx ?_
    rw [← atTy_eq hO hr hT hY hts h1, ← ihu hx'.2]
    rw [e, hO.resolve]
    rfl
  | @drop ts A _ _ _ _ hts _ hu _ _ _ _ _ =>
    have hx' := hx
    rw [hO.resolve] at hx'
    simp only [erase, Ty.FunctionType.injEq] at hx'
    have h1 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.1]
    rw [atTy]
    refine getD_eq hO hT hx ?_
    rw [← atTy_eq hO hr hT hY hts h1, ← atTy_eq hO hr hT hY hu hx'.2]
    rw [e, hO.resolve]
    rfl
  | @tupleCons t ts _ _ _ _ ih ihr =>
    have hx' := hx
    rw [e, hO.resolve_all] at hx'
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at hx'
    have h2 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.2]
    rw [atTy]; exact getD_eq hO hT hx (by rw [consTy_eq hO, ih hx'.1, ihr h2])
  | @set t _ _ _ _ ih =>
    have e : O.resolve tys (.SetType t) = .SetType (O.resolve tys t) := by rw [hO.resolve]
    have hx1 := hx
    rw [e] at hx1
    simp only [erase, Ty.SetType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [e, ih hx1])
  | @map t u _ _ _ _ _ _ _ _ _ ih ihv =>
    have e : O.resolve tys (.MapType t u) = .MapType (O.resolve tys t) (O.resolve tys u) := by rw [hO.resolve]
    have hx1 := hx
    rw [e] at hx1
    simp only [erase, Ty.MapType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [e, ih hx1.1, ihv hx1.2])

/-- The sorts whose fields hold functions that functions of the types of `foPosTyCheck` may take: those of the
coverage, where the encoded program admits only encodings at some types of functions (`exactFns`), each with whether
functions may give its values too (`Coverage.fullSorts`). -/
def argSorts (C : Coverage) : List (Bool × Id × List Ty × Kind) :=
  if (exactFns C).isEmpty then [] else
    C.fnSorts.map fun e => (C.fullSorts.any fun r => r.1 == e.1 && tysEq r.2.1 e.2.1 && kindEq r.2.2 e.2.2, e)

theorem argSorts_fnSorts {C : Coverage} {b : Bool} {e : Id × List Ty × Kind} (h : (b, e) ∈ argSorts C) : e ∈ C.fnSorts := by
  unfold argSorts at h
  split at h
  · cases h
  · obtain ⟨e', hm, he⟩ := List.mem_map.1 h
    cases he
    exact hm

/-- Whether the type `t` of the kind `k` is a type of functions of the coverage, of `FnsTyAt` at `b` with the sorts
`Y`, of a kind whose arguments have no functions but in types of functions. -/
def argFnTyCheck (C : Coverage) (b : Bool) (Y : List (Bool × Id × List Ty × Kind)) (t : Ty) (k : Kind) : Bool :=
  fnTyCheck C.names C.sig (elemTy C.elems) C.elems C.own C.pairs (exactFns C) Y b t k && argFo (foOf C.sig) k

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of the coverage, the
sorts without functions of the coverage, and the sorts `F`, whose values hold functions. The functions take
values of the sorts `argSorts`. -/
def foPosTyCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (Te : Types) (t : Ty) (k : Kind) : Bool :=
  posTyCheck C.names C.sig (elemTy C.elems) Te C.own C.pairs (foOf C.sig) (exactFns C) (argSorts C) C.fnKinds F t k

/-- The sorts of the coverage whose fields hold functions in types of `foPosTyCheck` with these sorts, or in
types that refine such types (`DataSortsInv`), where no function of the fields drops keys (`noDrops`) and the
type arguments have no bags whose encodings need to be tidy (`tidyFree`). -/
def dataSorts (C : Coverage) (Ps P : Program) : List (Id × List Ty × Kind) :=
  keepAll (fun F e => sortInvCheck C (fnRefs C Ps P)
      (fun t k => foPosTyCheck C F C.elems t k && noDrops C.names C.sig.sig t) Ps P F e &&
    tidyFrees (keptAt C.names C.sig.sig) e.2.1) (C.fnSorts.length + 1) C.fnSorts

/-- Whether the types of elements `Te` are below the elements that the solution adds, and equal to
themselves. -/
def typesBelow (C : Coverage) (Te : Types) : Bool :=
  Te.all fun p => tyEq p.2 p.2 && decide (p.1 < top C)

/-- The types of functions at which the encoded program admits only encodings are types of functions of types that
quantifiers may range over, without refinements, which may take values of the sorts `argSorts`, and, where bodies
may assume propositions, of functions whose parameters have no functions. -/
def exactFnsCheck (C : Coverage) : Bool :=
  C.elems.all (fun p => tyEq p.2 p.2) && (exactFns C).all fun p =>
    tyEq (erase p.1) p.1 && tyEq (atTy (elemTy C.elems) C.elems p.1) p.1 &&
      match p with
      | (.FunctionType ts u, .fn ks k) =>
        argFnTyCheck C true (argSorts C) (.FunctionType ts u) (.fn ks k) &&
          (!C.sig.asms || argTyCheck C.names C.sig C.elems (.TupleType ts) (.tuple ks))
      | _ => false

mutual
/-- Whether the type `t` of the kind `k` is encoded as `t'` and is a type of `RefTy`, where `pos`, `pred`, `fn` and
`pi` check its parts and the variables `Γ` are in scope, and `bag` does for the elements of bags, which, but where
`a`, are refined types whose values are compared as they are (`baseRef`), and `key` the types of the keys of maps. -/
def refTyOf (N : Names) (pos : Bool → Ty → Kind → Bool) (pred : List (Id × Kind) → Kind → Id → Expr → Expr → Bool)
    (fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Bool)
    (pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Bool) (bag : Ty → Ty → Nat → Bool)
    (srt : Id → Option (List Id)) (inst : Bool → Bool → Id → List Ty → List Ty → Kind → Bool) (key : Kind → Ty → Bool) : Bool → Bool → List (Id × Kind) → Ty → Ty → Kind → Bool
  | a, d, Γ, t, t', k =>
    (tyEq (erase t) t && tyEq (encTy N t) t' && pos a t k) ||
    match t, t', k with
    | .RefinementType x t p, .RefinementType x' t' p', k =>
      x == x' && refTyOf N pos pred fn pi bag srt inst key a d Γ t t' k && pred Γ k x p p'
    | .FunctionType ts u, .FunctionType ts' u', .fn ks k =>
      fn Γ ts ts' u ks k && refTyOf N pos pred fn pi bag srt inst key false true Γ u u' k
    | .PiType ps u, .PiType ps' u', .fn ks k =>
      pi Γ ps ps' u ks k && refTyOf N pos pred fn pi bag srt inst key false true ((param_ids ps).zip ks ++ Γ) u u' k
    | .TupleType (t :: ts), .TupleType (t' :: ts'), .tuple (k :: ks) =>
      refTyOf N pos pred fn pi bag srt inst key a d Γ t t' k &&
        refTyOf N pos pred fn pi bag srt inst key a d Γ (.TupleType ts) (.TupleType ts') (.tuple ks)
    | .BagType A, .ADTType s [A'], .bag i => s == N.wbag && bag A A' i && (a || !tyEq (erase A) A && baseRef A')
    | .SetType A, .SetType A', .set k => refTyOf N pos pred fn pi bag srt inst key a d Γ A A' k && noBag N (erase A)
    | .MapType A B, .MapType A' B', .map kk kv =>
      refTyOf N pos pred fn pi bag srt inst key a d Γ A A' kk && refTyOf N pos pred fn pi bag srt inst key a d Γ B B' kv &&
        noBag N (erase A) && noBag N (erase B) && key kk (erase A)
    | .SigmaType [] U, .SigmaType [] U', .tuple [k] => refTyOf N pos pred fn pi bag srt inst key a d Γ U U' k
    | .SigmaType (.Param x A :: ps) U, .SigmaType (.Param x' A' :: ps') U', .tuple (k :: ks) =>
      x == x' && refTyOf N pos pred fn pi bag srt inst key a d Γ A A' k &&
        refTyOf N pos pred fn pi bag srt inst key a d ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)
    | .ADTType s args, .ADTType s' args', k => s' == s && (inst a d s args args' k || match k with
      | .app s'' ks => s'' == s && args'.length == args.length && ks.length == args.length && noBags N (erase_all args) &&
        refTysOf N pos pred fn pi bag srt inst key a args args' ks && match srt s with
          | some tps => args.length == tps.length
          | none => false
      | _ => false)
    | _, _, _ => false
termination_by _ _ _ t => sizeOf t

/-- `refTyOf` of type arguments, one by one, which mention no variables in scope. -/
def refTysOf (N : Names) (pos : Bool → Ty → Kind → Bool) (pred : List (Id × Kind) → Kind → Id → Expr → Expr → Bool)
    (fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Bool)
    (pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Bool) (bag : Ty → Ty → Nat → Bool)
    (srt : Id → Option (List Id)) (inst : Bool → Bool → Id → List Ty → List Ty → Kind → Bool) (key : Kind → Ty → Bool) : Bool → List Ty → List Ty → List Kind → Bool
  | a, A :: as, A' :: as', k :: ks => refTyOf N pos pred fn pi bag srt inst key a true [] A A' k &&
      refTysOf N pos pred fn pi bag srt inst key a as as' ks
  | _, _, _, _ => true
termination_by _ as => sizeOf as
end

theorem refTyOf_sound {N : Names} {pos : Bool → Ty → Kind → Bool} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Bool}
    {fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Bool}
    {pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Bool} {bag : Ty → Ty → Nat → Bool}
    {srt : Id → Option (List Id)} {inst : Bool → Bool → Id → List Ty → List Ty → Kind → Bool} {key : Kind → Ty → Bool} : ∀ (n : Nat) {a d : Bool} {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}, sizeOf t < n →
      refTyOf N pos pred fn pi bag srt inst key a d Γ t t' k = true →
      RefTy N (fun a t k => erase t = t ∧ pos a t k = true) (fun Γ k x p p' => pred Γ k x p p' = true)
        (fun Γ ts ts' u ks k => fn Γ ts ts' u ks k = true) (fun Γ ps ps' u ks k => pi Γ ps ps' u ks k = true)
        (fun A A' i => bag A A' i = true) (fun s tps => srt s = some tps)
        (fun a d s args args' k => inst a d s args args' k = true) (fun k t => key k t = true) a d Γ t t' k
  | 0, _, _, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, d, Γ, t, t', k, hn, hc => by
    rw [refTyOf.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      cases tyEq_eq hc.1.2
      exact .base ⟨tyEq_eq hc.1.1, hc.2⟩
    · split at hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, h1⟩, h2⟩ := hc
        exact .refine (refTyOf_sound n (by simp at hn; omega) h1) h2
      · simp only [Bool.and_eq_true] at hc
        exact .fn hc.1 (refTyOf_sound n (by simp at hn; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .pi hc.1 (refTyOf_sound n (by simp at hn; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (refTyOf_sound n (by simp at hn; omega) hc.1)
          (refTyOf_sound n (by simp at hn ⊢; omega) hc.2)
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨rfl, h⟩, rfl | ⟨h1, h2⟩⟩ := hc
        · exact .bag h
        · cases a
          · exact .resBag h h1 h2
          · exact .bag h
      · simp only [Bool.and_eq_true] at hc
        exact .set (refTyOf_sound n (by simp at hn; omega) hc.1) hc.2
      · simp only [Bool.and_eq_true] at hc
        exact .map (refTyOf_sound n (by simp at hn; omega) hc.1.1.1.1) (refTyOf_sound n (by simp at hn; omega) hc.1.1.1.2)
          hc.1.1.2 hc.1.2 hc.2
      · exact .sigmaLast (refTyOf_sound n (by simp at hn; omega) hc)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, h1⟩, h2⟩ := hc
        exact .sigmaCons (refTyOf_sound n (by simp at hn; omega) h1) (refTyOf_sound n (by simp at hn ⊢; omega) h2)
      · rename_i k s args s' args'
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
        obtain ⟨rfl, hc | hc⟩ := hc
        · exact .inst hc
        split at hc
        swap
        · cases hc
        rename_i s'' ks
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨rfl, hl'⟩, hk⟩, hnb⟩, ha⟩, hs⟩ := hc
        split at hs
        swap
        · cases hs
        · next tps hs' =>
        have hl : args.length = tps.length := by simpa using hs
        have hsz : ∀ A ∈ args, sizeOf A < n := fun A hA => by
          have := List.sizeOf_lt_of_mem hA
          simp at hn
          omega
        refine .sort hs' hl (hl'.trans hl) (hk.trans hl) hnb ?_
        clear hl hl' hk hnb hs hs' hn
        induction args generalizing args' ks with
        | nil => intro j A; simp
        | cons B as ih =>
          intro j A A' k h1 h2 h3
          cases args' with
          | nil => simp at h2
          | cons B' as' =>
          cases ks with
          | nil => simp at h3
          | cons k0 ks =>
          rw [refTysOf, Bool.and_eq_true] at ha
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3
            subst h1 h2 h3
            exact refTyOf_sound n (hsz _ List.mem_cons_self) ha.1
          | succ j =>
            simp only [List.getElem?_cons_succ] at h1 h2 h3
            exact ih _ _ ha.2 (fun A hA => hsz A (List.mem_cons_of_mem _ hA)) j A A' k h1 h2 h3
      · cases hc

/-- Whether a predicate of a type that a quantifier ranges over, on the variable `x` of the kind `k` and the
variables `Γ`, is encoded and has the same truth where these relate: one of the signature, or, where bodies assume
no propositions, one whose quantifiers don't range over functions. -/
def quantPredCheck (C : Coverage) (Γ : List (Id × Kind)) (k : Kind) (x : Id) (p p' : Expr) : Bool :=
  predCheck C.sig C.elems Γ k x p p' ||
    !C.sig.asms && encodesCheck C.names C.sig C.elems (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) true ((x, k) :: Γ)
      p p' .bool false

/-- Whether the bags of elements `A` are encoded as the trees of elements `A'`, where `A` may refine a type that has
no functions (`RefArg`), with the sorts `I` at type arguments with refinements: bags of `Te`, once refinements are erased. -/
def refBagCheck (C : Coverage) (Te : Types) (I : Insts) (A A' : Ty) (i : Nat) : Bool :=
  (refArgCheck C.names C.sig Te I.all [] A A' (.elem i) ||
      refArgCheck C.names C.sig Te I.all [] A A' (C.sig.sig.elemKind i)) && C.sig.sig.foElem i &&
    Te.any fun p => p.1 == i && tyEq p.2 (erase A)

theorem refBagCheck_sound {C : Coverage} {Te : Types} {I : Insts} {A A' : Ty} {i : Nat} (h : refBagCheck C Te I A A' i = true) :
    ∃ k, RefArg C.sig.sig C.names (TeOf Te) (InstOf I.all) [] A A' k ∧ BagKind C.sig.sig i k ∧ TeOf Te i (erase A) := by
  simp only [refBagCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨h1, hfo⟩, ⟨j, T⟩, hm, hj, hT⟩ := h
  cases hj
  cases tyEq_eq hT
  exact h1.elim (fun h => ⟨_, refArgCheck_sound _ (Nat.lt_succ_self _) h, ⟨.inl rfl, hfo⟩, hm⟩)
    fun h => ⟨_, refArgCheck_sound _ (Nat.lt_succ_self _) h, ⟨.inr rfl, hfo⟩, hm⟩

/-- Whether the sort `s` at the type arguments `args`, encoded as `args'`, is one of `I`, as an argument (`a`), or also
in the results of functions, where it has no bags of refined elements, whose trees would have to be tidy. -/
def refInstCheck (C : Coverage) (Te : Types) (I : Insts) (a : Bool) (s : Id) (args args' : List Ty)
    (k : Kind) : Bool :=
  refArgCheck C.names C.sig Te I.all [] (.ADTType s args) (.ADTType s args') k &&
    (a || hasInst I.same (s, args, args', k))

/-- The type of the tuples of arguments of the parameters: a type of dependent tuples (`teleTy`), but for parameters
without refinements. -/
def argTuple (ps : List Param) : Ty :=
  if tysEq (erase_params ps) (param_types ps) then .TupleType (param_types ps) else teleTy ps

theorem erase_argTuple (ps : List Param) : erase (argTuple ps) = .TupleType (erase_params ps) := by
  unfold argTuple
  split
  · next h => rw [← tysEq_eq h]; simp only [erase, erase_all_erase_params]
  · exact erase_teleTy ps

theorem argTuple_plain {ps : List Param} (h : erase (argTuple ps) = argTuple ps) :
    erase_params ps = param_types ps := by
  unfold argTuple at h
  split at h
  · next h' => exact tysEq_eq h'
  · rw [erase_teleTy] at h
    cases ps with
    | nil => rfl
    | cons p ps => cases p; cases h

theorem teleQ_argTuple {O : Oracle} (hO : O.Sound) (hT : O.Answered) {Q : Program} (ps : List Param) :
    TeleQ O Q (argTuple ps) (ParamsQ Q ps) := by
  unfold argTuple
  split
  · next h => exact teleQ_plain hO hT (tysEq_eq h)
  · exact teleQ_params hO hT ps

/-- Whether the arguments that the type of tuples `t` describes, of `t'` in the encoding, correspond to theirs
(`ArgsEnc`): `t` has no refinements, or bodies assume no propositions, and it has no functions or is as `args` says. -/
def argsCheck (C : Coverage) (Te : Types) (I : Insts) (args : List (Id × Kind) → Ty → Ty → Kind → Bool) (Γ : List (Id × Kind))
    (t t' : Ty) (ks : List Kind) : Bool :=
  tyEq (erase t) t && tyEq (encTy C.names t) t' ||
    !C.sig.asms && (refArgCheck C.names C.sig Te I.all [] t t' (.tuple ks) || args Γ t t' (.tuple ks))

/-- Whether quantifiers may range over the functions of a type of the parameters `As`, without refinements, and the
result `u`, whose arguments are the tuples of `t`, and of `t'` in the encoding (`FnDet`): without refinements it is a
type of functions that quantifiers may range over, which may take values of the sorts of `J.args`, the arguments are
as `argsCheck` says, and every encoding is tidy at `u`: `u` has no bags of refined elements (`tidyFree`), or it is a
bag and the encoder drops the keys of multiplicity 0 from the bags that functions give (`dropsAt`). -/
def fnDetCheck (C : Coverage) (J : Insts) (args : List (Id × Kind) → Ty → Ty → Kind → Bool)
    (Γ : List (Id × Kind)) (As : List Ty) (t t' : Ty) (u : Ty) (ks : List Kind) (k : Kind) : Bool :=
  argFnTyCheck C true J.args (.FunctionType As (erase u)) (.fn ks k) && argsCheck C C.elems J args Γ t t' ks &&
    (tidyFree (keptAt C.names C.sig.sig) u || dropsAt C.names C.sig.sig (.FunctionType As (erase u)))

/-- Whether quantifiers may range over the bags of elements `A`, encoded as the trees of elements `A'`, where `A` may
refine a type that has no functions. -/
def quantBagCheck (C : Coverage) (J : Insts) (A A' : Ty) (i : Nat) : Bool :=
  refBagCheck C C.elems J A A' i &&
    argFnTyCheck C true J.args (.BagType (erase A)) (.bag i)

/-- Whether quantifiers may range over the values of the sort `s` at the type arguments `args`, encoded as `args'`, as
`refInstCheck` says. -/
def quantInstCheck (C : Coverage) (J : Insts) (a : Bool) (s : Id) (args args' : List Ty) (k : Kind) : Bool :=
  refInstCheck C C.elems J a s args args' k &&
    argFnTyCheck C true J.args (erase (.ADTType s args)) k

/-- Whether the values of the type `t` of the kind `k`, without refinements, and those of their encodings correspond in
both directions, where, as the argument of a function (`a`), others may relate to them too. -/
def quantPosCheck (C : Coverage) (J : Insts) (a : Bool) (t : Ty) (k : Kind) : Bool :=
  argFnTyCheck C true J.args t k || a && argFnTyCheck C false J.args t k

/-- Whether `t` is a type of keys of the kind `k` in the signature of the coverage, at the types of its elements
(`keyC_sound`). -/
def keyC (C : Coverage) (k : Kind) (t : Ty) : Bool :=
  keyTyB C.sig.arity C.sig.paramKind C.sig.sig.elemKind C.sig.sig.foElem
    ((List.range (top C)).map fun i => (i, elemTy C.elems i)) k t

theorem keyC_sound {C : Coverage} {k : Kind} {t : Ty} (h : keyC C k t = true) :
    (sigOf C).keyTy (fun i T => T = elemsAt C i) k t :=
  keyTy_sigOf_map (fun i T hT hf => by
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hT
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact (elemsAt_lt (foElem_lt hf)).symm) (keyTyB_sound h)

/-- Whether the values of the type `t` of the kind `k` and those of `t'` correspond in both directions, where the
variables `Γ` are in scope and `args` checks the parameters of functions: `t` may refine types that quantifiers may range over, the results and parameters of
functions of these, dependent or not, their components, and, where `a`, the elements of
bags (`RefTy`), and sorts of `J` or, but in the results of functions, of `D`. -/
def refDetOf (C : Coverage) (J : Insts) (args : List (Id × Kind) → Ty → Ty → Kind → Bool) (D : List (Bool × SortInst)) :
    Bool → Bool → List (Id × Kind) → Ty → Ty → Kind → Bool :=
  refTyOf C.names (quantPosCheck C J) (quantPredCheck C)
    (fun Γ ts ts' => fnDetCheck C J args Γ (erase_all ts) (.TupleType ts) (.TupleType ts'))
    (fun Γ ps ps' u ks k => param_ids ps' == param_ids ps &&
      fnDetCheck C J args Γ (erase_params ps) (argTuple ps) (argTuple ps') u ks k)
    (quantBagCheck C J) (fieldSort C.sig C.names (argFnTyCheck C true J.args)) (fun a d s args args' k => quantInstCheck C J a s args args' k ||
        hasFnInst J.fns D a d (s, args, args', k)) (keyC C)

/-- `refDetOf` where functions may take functions of the types that it checks, of any order up to `n`. -/
def refDetCheck (C : Coverage) (J : Insts) : Nat → Bool → List (Id × Kind) → Ty → Ty → Kind → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, a, Γ, t, t', k => refDetOf C J (refDetCheck C J n true) [] a false Γ t t' k

/-- The order of the functions in types that `refDetCheck` goes to. -/
def refFuel : Nat := 100

/-- Whether the arguments that the type of tuples `t` describes, of `t'` in the encoding, may be functions of types with
refinements, whose values and their encodings correspond in both directions. -/
def refParamsCheck (C : Coverage) (J : Insts) (Γ : List (Id × Kind)) (t t' : Ty) (k : Kind) : Bool :=
  exactFnsCheck C && refDetCheck C J refFuel true Γ t t' k

/-- Whether the results `u` of the functions with the parameters `As` are bags of elements that functions may take,
where the encoder drops the keys of multiplicity 0 from them, as `PosTy.drop` says. -/
def dropResCheck (C : Coverage) (Te : Types) (As : List Ty) (u : Ty) (k : Kind) : Bool :=
  match u, k with
  | .BagType B, .bag i =>
    fnTyCheck C.names C.sig (elemTy C.elems) Te C.own C.pairs (exactFns C) (argSorts C) false (.BagType B) (.bag i) &&
      argFo (foOf C.sig) (.bag i) && Te.any (fun p => p.1 == i && tyEq p.2 B) &&
      dropsAt C.names C.sig.sig (.FunctionType As (.BagType B)) &&
      (argTyCheck C.names C.sig Te B (.elem i) || argTyCheck C.names C.sig Te B (C.sig.sig.elemKind i)) &&
      C.sig.sig.foElem i
  | _, _ => false

theorem dropResCheck_sound {C : Coverage} {Te : Types} {As : List Ty} {u : Ty} {k : Kind}
    (h : dropResCheck C Te As u k = true) : ∃ B i k', u = .BagType B ∧ k = .bag i ∧
      fnTyCheck C.names C.sig (elemTy C.elems) Te C.own C.pairs (exactFns C) (argSorts C) false (.BagType B) (.bag i) = true ∧
      argFo (foOf C.sig) (.bag i) = true ∧ TeOf Te i B ∧
      dropsAt C.names C.sig.sig (.FunctionType As (.BagType B)) = true ∧ ArgTy C.sig.sig C.names (TeOf Te) B k' ∧
      BagKind C.sig.sig i k' := by
  unfold dropResCheck at h
  split at h
  · next B i =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h6, h7⟩, ⟨j, T⟩, hj, rfl, hT⟩, h8⟩, h9⟩, h10⟩ := h
    cases tyEq_eq hT
    rcases h9 with h9 | h9
    · exact ⟨_, _, _, rfl, rfl, h6, h7, hj, h8, argTyCheck_sound _ (Nat.lt_succ_self _) h9, .inl rfl, h10⟩
    · exact ⟨_, _, _, rfl, rfl, h6, h7, hj, h8, argTyCheck_sound _ (Nat.lt_succ_self _) h9, .inr rfl, h10⟩
  · cases h

/-- Whether the functions of a type of the parameters `As`, without refinements, and the result `u`, whose arguments
are the tuples of `t`, and of `t'` in the encoding, are those of a type of functions of the coverage once refinements
are erased, their arguments are as `argsCheck` says, or functions as `refParamsCheck` does, and every encoding is
tidy at `u` (`FnEnc`): `u` has no bags of refined elements (`tidyFree`), or it is a bag and the encoder drops the keys
of multiplicity 0 of the results of the functions (`dropsAt`). -/
def fnEncCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (I J : Insts) (Te : Types) (Γ : List (Id × Kind)) (As : List Ty)
    (t t' : Ty) (u : Ty) (ks : List Kind) (k : Kind) : Bool :=
  C.fnKinds.any (fun p => tyEq p.1 (atTy (elemTy C.elems) Te (.FunctionType As (erase u))) &&
      kindEq p.2 (.fn ks k)) &&
    fnTyCheck C.names C.sig (elemTy C.elems) Te C.own C.pairs (exactFns C) (argSorts C) false (.TupleType As) (.tuple ks) &&
    argFo (foOf C.sig) (.tuple ks) && (foPosTyCheck C F Te (erase u) k || dropResCheck C Te As (erase u) k) &&
    argsCheck C Te I (refParamsCheck C J) Γ t t' ks &&
    (tidyFree (keptAt C.names C.sig.sig) u || dropsAt C.names C.sig.sig (.FunctionType As (erase u)))

/-- Whether the functions of the dependent type `ps → u`, of parameters `ps'` in the encoding, are as `fnEncCheck` says,
where the encoder keeps the names of the parameters. Where bodies may assume propositions and the encoded program
admits only encodings, the parameters have no functions. -/
def piEncCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (I J : Insts) (Te : Types) (Γ : List (Id × Kind))
    (ps ps' : List Param) (u : Ty) (ks : List Kind) (k : Kind) : Bool :=
  param_ids ps' == param_ids ps && fnEncCheck C F I J Te Γ (erase_params ps) (argTuple ps) (argTuple ps') u ks k &&
    (!C.sig.asms || (exactFns C).isEmpty || argTyCheck C.names C.sig Te (.TupleType (erase_params ps)) (.tuple ks))

/-- Whether the type `t` of the kind `k` is encoded as `t'` and holds functions as `foPosTyCheck` says, with the
sorts `F`, once refinements are erased, where the predicates of these, which may mention the variables `Γ`, are
encoded (`RefTy`), and with sorts of `I` or, but in the results of functions, of `D`. The result of a dependent type of
functions may mention its parameters. -/
def refTyCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (I J : Insts) (Te : Types)
    (D : List (Bool × SortInst)) : Bool → Bool → List (Id × Kind) → Ty → Ty → Kind → Bool :=
  refTyOf C.names (fun _ => foPosTyCheck C F Te) (fun Γ k x p p' => termsCheck C Te ((x, k) :: Γ) p p')
    (fun Γ ts ts' => fnEncCheck C F I J Te Γ (erase_all ts) (.TupleType ts) (.TupleType ts')) (piEncCheck C F I J Te)
    (refBagCheck C Te I) (fieldSort C.sig C.names (foPosTyCheck C F Te))
    (fun a d s args args' k =>
      refInstCheck C Te I a s args args' k && (a || foPosTyCheck C F Te (erase (.ADTType s args)) k) ||
        hasFnInst I.fns D a d (s, args, args', k)) (keyC C)

/-- Whether the types of the variables that hold functions are encoded, and hold functions as
`refTyCheck` says, with the sorts `F`, and those of `I` at type arguments with refinements, or of `J` in parameters of functions. -/
def varFnsCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (I : Types → Insts)
    (J : Insts) : Bool :=
  C.varFns.all fun (Te, Γ, k, t, t') => typesBelow C Te && refTyCheck C F (I Te) J Te [] true false Γ t t' k

/-- Whether the invariants of the sorts of the coverage whose fields hold functions, and the predicates that
refine the types of these fields, are encoded. -/
def varSortsCheck (C : Coverage) (Ps P : Program) : Bool :=
  C.fnSorts.isEmpty || typesBelow C C.elems && invsFwdCheck C && refsFwdCheck C (fnRefs C Ps P)

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- What `solution_vars` takes of the encoded program, besides the checks: evaluation keeps closures
admissible (`Keeps`), at the encodings of the types of functions of the variables. -/
structure VarKeeps (O : Oracle) (C : Coverage) (R0 Re : InputRead) (plain : Ty → Prop) : Prop where
  keeps : Keeps O Re.program plain
  plainA : ∀ Te tys tys', TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
    FnsTyAt (sigOf C) C.names (TeOf Te) (PartsC O R0.program Re.program C.names (relAt O C R0 Re) (elemsAt C)
        (sigOf C) (TeOf Te))
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C)
      false t k → erase t = t → plain (encTy C.names (O.resolve tys t))
  plain : ∀ Te tys tys', TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
    PosTy (sigOf C) C.names (TeOf Te) (PartsC O R0.program Re.program C.names (relAt O C R0 Re) (elemsAt C)
        (sigOf C) (TeOf Te)) (fun _ => True)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) (fun s args k => (s, args, k) ∈ C.fnSorts)
      t k → erase t = t → plain (encTy C.names (O.resolve tys t))

/-- The sorts `F`, whose values hold functions, are sorts of the coverage at type arguments without type
parameters, whose values have encodings and are the same where these are. -/
def SortsPos (O : Oracle) (C : Coverage) (R0 Re : InputRead) (F : List (Id × List Ty × Kind)) : Prop :=
  ∀ s args k, (s, args, k) ∈ F → (s, args, k) ∈ C.fnSorts ∧
    (∀ tys, O.resolve tys (.ADTType s args) = .ADTType s args) ∧
    EncPos O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k ∧
    SameTy O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k

/-- The sorts `Y`, whose values hold functions that functions take, are sorts at type arguments without type
parameters, whose values and those of their encodings correspond as `Y` tells (`SortsAlike`), with the same answers, and
whose typing in the input is determined where bodies assume no propositions. -/
def SortsArg (O : Oracle) (C : Coverage) (R0 Re : InputRead) (Y : List (Bool × Id × List Ty × Kind)) : Prop :=
  ∀ b s args k, (b, s, args, k) ∈ Y → (∀ tys, O.resolve tys (.ADTType s args) = .ADTType s args) ∧
    ((b = true → EncAlike O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k) ∧
    ArgAlike O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k ∧
    SameTy O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k) ∧
    (((sigOf C).asms = false → TypeDet O R0.program (.ADTType s args)) ∧
    SameAns O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k) ∧
    (b = true → ∀ r r', RelE O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) k r r' →
      admissible O R0.program (O.lambdas R0.program) (.ADTType s args) r = true →
      O.has_type Re.program (.Env [] []) r' (encTy C.names (.ADTType s args)) = true →
      O.has_type R0.program (.Env [] []) r (.ADTType s args) = true)

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Y : List (Bool × Id × List Ty × Kind)} (h : SortsArg O C R0 Re Y)
include h

theorem SortsArg.alike : SortsAlike O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
    (sigOf C) fun b s args k => (b, s, args, k) ∈ Y := fun b s args k hm => ⟨(h b s args k hm).1, (h b s args k hm).2.1⟩

theorem SortsArg.det (b : Bool) (s : Id) (args : List Ty) (k : Kind) (hm : (b, s, args, k) ∈ Y) :
    ((sigOf C).asms = false → TypeDet O R0.program (.ADTType s args)) ∧ SameAns O R0.program Re.program C.names
      (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) (.ADTType s args) k :=
  (h b s args k hm).2.2.1

theorem SortsArg.back (s : Id) (args : List Ty) (k : Kind) (hm : (true, s, args, k) ∈ Y) (r r' : Value)
    (hr : RelE O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) k r r')
    (ha : admissible O R0.program (O.lambdas R0.program) (.ADTType s args) r = true)
    (ht : O.has_type Re.program (.Env [] []) r' (encTy C.names (.ADTType s args)) = true) :
    O.has_type R0.program (.Env [] []) r (.ADTType s args) = true :=
  (h true s args k hm).2.2.2 rfl r r' hr ha ht

end

theorem paramFo_of {C : Coverage} (h : paramFo C.sig = true) : (sigOf C).ParamFo (foOf C.sig) := by
  simp only [paramFo, Bool.and_eq_true] at h
  exact ⟨h.1, fun s d hs => List.all_eq_true.1 h.2 (s, d) (Inox.Input.mem_of_lookup hs)⟩

/-- The checks of the signature of a coverage that the functions of its variables take: functions of the
signature are total, the kinds of the type parameters of sorts have no functions, and, where there are values
that are functions and bodies may assume propositions, the input has total functions. With partial functions, an
assumption may be one that nothing determines, such as one of a function about itself. Two encodings of a bag may then
have different answers, and a function that is congruent has an encoding that isn't. Sorts with an
equality (`CSig.eqs`) are refused on this path by `sigOfCheck`: the theorems on applications take that no
sort has one (`sigOf_noEqs`), as the stuck instances of the input would have to be those of the encoded
input with the same fuel (`endsBack`, in `EndsBack.lean`), which doesn't hold where quotients compare their
values with their own equality. -/
def varSigCheck (C : Coverage) (P0 : Program) : Bool :=
  C.sig.sig.totalFns && paramFo C.sig && (C.fnKinds.isEmpty || !C.sig.asms || totalProg P0)

/-- `varSigCheck` on types of functions with the kinds of the coverage. -/
theorem varAsms {P0 : Program} {G : Ty → Kind → Prop}
    (h : (C.fnKinds.isEmpty = true ∨ C.sig.asms = false) ∨ totalProg P0 = true)
    (hG : ∀ t k, G t k → ∃ t', (t', k) ∈ C.fnKinds) : AsmsFns (sigOf C) P0 G := fun ⟨ts, u, k, hg⟩ => by
  obtain ⟨t', hm⟩ := hG _ _ hg
  rcases h with (h | h) | h
  · rw [List.isEmpty_iff.1 h] at hm; cases hm
  · exact .inl h
  · exact .inr (totalProg_sound h)

/-- `varOracle` admits the encodings of the functions of the types of `foPosTyCheck`, and these have
encodings, in environments of the types of elements. -/
theorem admitsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.AdmitsAll Re.program)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {Te : Types}
    {tys tys' : List TypeBinding} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys') {S : Sig} {ok : Ty → Prop}
    {K : Kind → Prop} {X : Ty → Kind → Prop} {Y : Bool → Id → List Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop} (hY : ∀ b s args k, Y b s args k →
      (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args) (hD : ∀ s args k, D s args k →
      (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hpt : PosTy S C.names (TeOf Te) ok K X Y (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) D
      (.FunctionType ts u) (.fn ks k))
    (hg : (atTy (elemTy C.elems) Te (.FunctionType ts u), .fn ks k) ∈ C.fnKinds)
    (ee : erase ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) =
      (varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u))
    (htd : tidyFree (keptAt C.names (sigOf C)) ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) = true ∨
      dropsAt C.names (sigOf C) ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) = true) :
    AdmitsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) (.fn ks k) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have ha := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hl : (varOracle O C R0 Re Ls).lambdas Re.program = Ls := encOracle_lambdas
  simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTe
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemTy C.elems) tys tys' :=
    ⟨fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.1 i T h,
      fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.1 i T h, hT.2.2.1,
      fun i T h hq => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.2.2 i T h hq⟩
  have er : (varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u) = atTy (elemTy C.elems) Te (.FunctionType ts u) :=
    atTy_pos hO1 (fun p hp => (hTe p hp).1) hT0 hY hD hpt ee
  refine ⟨fun f f' ha1 hf1 hr hc => ?_, fun f hf1 => ?_⟩
  · rw [hO1.resolve] at er ee ha1 hf1 hc ⊢
    rw [← er] at hg
    rw [had1] at ha1
    rw [← hrel, ← hveq] at hr
    exact varOracle_adm hO hTW hR hTWF hok hng hne hg ee ha1 (encOracle_fits.1 hf1) hr hc
  · rw [er] at hf1 ee htd ⊢
    rw [had1] at hf1
    obtain ⟨w, f', q, h1, h2, h3⟩ := hf _ _ hg ee f (.inr hf1)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1, by rw [← ha, hl]; exact h2,
      htd.elim (fun h => .free h) fun hd => (h3 hd _ hO1).tidy _ ee⟩

/-- `FnsForward` under `varOracle`: the functions that the input admits at a type of functions of the coverage have
encodings that the encoded program admits, which give their bags positive multiplicities where the encoder drops keys
(`dropsAt`). -/
theorem fnsFwdVar_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hne : R0.program ≠ Re.program)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {t : Ty} {k : Kind} (hg : (t, k) ∈ C.fnKinds)
    (he : erase t = t) {f : Value} (hv : admitted (varOracle O C R0 Re Ls) R0.program t f = true) :
    ∃ w f', equiv_value f w = true ∧
      Rel (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) k w f' ∧
      admissible (varOracle O C R0 Re Ls) Re.program ((varOracle O C R0 Re Ls).lambdas Re.program)
        (encTy C.names t) f' = true ∧
      (dropsAt C.names (sigOf C) t = true → Sums (varOracle O C R0 Re Ls) Re.program C.names t f') := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  rw [had1] at hv
  obtain ⟨w, f', q, h1, h2, h3⟩ := hf _ _ hg he f (.inr hv)
  rw [hro, hrel, hveq] at h1
  exact ⟨w, f', q, h1, by
    rw [← hae, show (varOracle O C R0 Re Ls).lambdas Re.program = Ls from encOracle_lambdas]; exact h2,
    fun hd => h3 hd _ hO1⟩

/-- `admitsFwd_of`'s encodings, with `Sums` where the encoder drops keys (`fnsFwdVar_of`). -/
theorem admitsFwdS_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {Te : Types}
    {tys tys' : List TypeBinding} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys') {S : Sig} {ok : Ty → Prop}
    {K : Kind → Prop} {X : Ty → Kind → Prop} {Y : Bool → Id → List Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop} (hY : ∀ b s args k, Y b s args k →
      (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args) (hD : ∀ s args k, D s args k →
      (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hpt : PosTy S C.names (TeOf Te) ok K X Y (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) D
      (.FunctionType ts u) (.fn ks k))
    (hg : (atTy (elemTy C.elems) Te (.FunctionType ts u), .fn ks k) ∈ C.fnKinds)
    (ee : erase ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) =
      (varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) :
    ∀ f, admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧
        Rel (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (.fn ks k) w f' ∧
        admissible (varOracle O C R0 Re Ls) Re.program ((varOracle O C R0 Re Ls).lambdas Re.program)
          (encTy C.names ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u))) f' = true ∧
        (dropsAt C.names (sigOf C) ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) = true →
          Sums (varOracle O C R0 Re Ls) Re.program C.names
            ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) f') := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTe
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemTy C.elems) tys tys' :=
    ⟨fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.1 i T h,
      fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.1 i T h, hT.2.2.1,
      fun i T h hq => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.2.2 i T h hq⟩
  have er : (varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u) = atTy (elemTy C.elems) Te (.FunctionType ts u) :=
    atTy_pos hO1 (fun p hp => (hTe p hp).1) hT0 hY hD hpt ee
  intro f hf1
  rw [er] at hf1 ee ⊢
  exact fnsFwdVar_of hO hTW hR hne hf hg ee hf1

/-- The functions of the encoded program are the encodings of those of the input, at the types of functions of the
coverage where `varOracle` admits only encodings. -/
def ExactAdmits (O : Oracle) (C : Coverage) (R0 Re : InputRead) (Ls : List LambdaEntry) : Prop :=
  exactFns C ≠ [] → ∀ t k, C.FnsAt (varOracle O C R0 Re Ls) (elemsAt C) (sigOf C) t k →
    Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k

/-- `varOracle` admits the encodings of the functions that the input admits at the types of functions of `exactFns`,
and no others. -/
theorem admitsEnc_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry}
    (hf : FnsForward O C R0 Re Ls) (hx : exactFns C ≠ []) {t : Ty} {k : Kind}
    (hfa : C.FnsAt (varOracle O C R0 Re Ls) (elemsAt C) (sigOf C) t k) :
    AdmitsEnc (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨-, -, -, -, hki⟩ := sigOfCheck_sound hc
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO1 hT1 hR1 hok h hi hc
  have ex := (exactFns_or C).resolve_left hx
  have := C.admits hok hO hTW hR hne (fun O' hO' => KeysK.at keysK_sigOf hO' C.names (elemsAt C)) hB.erased (fun t k hm he f h => let ⟨w, f', q, h1, h2, _⟩ := hf t k hm he f (.inl h); ⟨w, f', q, h1, h2⟩)
    (fun i ⟨_, _, _, hm⟩ _ _ h => ⟨1, by
      simp only [stage]
      rw [κOf_lt (hki _ _ _ hm)]
      exact const_rel h⟩) (S := sigOf C) (L := Ls) (t := t) (k := k)
  rw [← hrel, ← hveq]
  unfold varOracle at hfa ⊢
  rw [exactSet_of_nil hng, ex] at hfa ⊢
  exact this hfa

/-- The functions of the encoded program are the encodings of those of the input (`ExactAdmits`), at the types of
functions of `exactFns` in environments of the types of elements. -/
theorem admitsExact_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry}
    (hEx : ExactAdmits O C R0 Re Ls) {Te : Types} {tys tys' : List TypeBinding} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
    {ok : Ty → Prop} {X : Ty → Kind → Prop} {Y : Bool → Id → List Ty → Kind → Prop}
    (hY : ∀ b s args k, Y b s args k → ∀ tys, (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    {b : Bool} (hft : FnsTyAt (sigOf C) C.names (TeOf Te) ok X Y b (.FunctionType ts u) (.fn ks k))
    (hg : (atTy (elemTy C.elems) Te (.FunctionType ts u), .fn ks k) ∈ exactFns C)
    (hcmp : (sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf Te) (.TupleType ts) (.tuple ks))
    (he : erase (.FunctionType ts u) = .FunctionType ts u) :
    Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) (.fn ks k) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO1 hT1 hR1 hok h hi hc
  simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTe
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemTy C.elems) tys tys' :=
    ⟨fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.1 i T h,
      fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.1 i T h, hT.2.2.1,
      fun i T h hq => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.2.2 i T h hq⟩
  have ee := fnTy_erase hB.toBaseCore hT (fun b s args k h => hY b s args k h tys) hft he
  have hx : exactFns C ≠ [] := fun e => by rw [e] at hg; cases hg
  have hfa : C.FnsAt (varOracle O C R0 Re Ls) (elemsAt C) (sigOf C)
      ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) (.fn ks k) :=
    ⟨by rw [atTy_eq hO1 (fun p hp => (hTe p hp).1) hT0 (fun b s args k h => hY b s args k h tys) hft ee]; exact exactFns_sub _ hg, ee,
      Te, tys, tys', ts, u, ks, k, hT, rfl, rfl, hcmp⟩
  exact hEx hx _ _ hfa

/-- A type of `exactW` that isn't exact is of the encoder's bags, of elements of a type of `exactW`. -/
theorem exactW_wbag {N : Inox.Bags.Names} {P : Program} {n : Nat} {T : Ty} (h : exactW N P n T = true)
    (hx : Inox.Encoded.exactTy P n T = false) : ∃ Y, T = .ADTType N.wbag [Y] ∧ exactW N P n Y = true := by
  unfold exactW at h
  split at h
  · rename_i s Y
    simp only [hx, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨Y, by rw [h.1], h.2⟩
  · rw [hx] at h; cases h

/-- The keys of the encodings of bags of the elements that quantifiers range over, whose keys of multiplicity 0 are
dropped, are typed: their types are exact, or bags of elements that quantifiers range over (`dropKeysCheck`). -/
theorem keysTyped_quant {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2)
    (hdk : dropKeysCheck C.plain (elemTy C.elems) Re = true) {d : Id} (hd : (sigOf C).drop = some d) :
    ∀ n j, sizeOf (encTy C.names (elemsAt C j)) < n → (sigOf C).quant j = true →
      (sigOf C).dropTys (encTy C.names (elemsAt C j)) = true →
      ∀ gt, KeysTyped O Re.program C.names gt (Cod (R j)) (encTy C.names (elemsAt C j)) := by
  have hds : C.plain.sig.sig.drop.isSome = true := by
    rw [show C.plain.sig.sig.drop = some d from hd]; rfl
  intro n
  induction n with
  | zero => intro j h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro j hs hq hdt gt
    have hty := hB.typed j hq
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names (elemsAt C j))
    · obtain ⟨Y, hY, -⟩ := exactW_wbag (exact_of_drop (C := C.plain) hdk hds hdt) hx
      have hlt : j < top C := by
        by_contra hlt
        obtain ⟨a, ea, -⟩ := sigOf_quant_ge hlt hq
        rw [ea] at hY; simp [encTy] at hY
      have hYd : (sigOf C).dropTys Y = true :=
        dropTys_inner (C := C.plain) hdk hds (Y := Y) (by rw [← hY]; exact hdt)
      have hin : Inox.Bags.innerOf C.names d (sigOf C).dropTys (encTy C.names (elemsAt C j)) = some (d, Y) := by
        rw [hY]; simp only [Inox.Bags.innerOf, hYd, and_true]; exact ite_eq_left rfl
      have hfo := (hB.quantFo j hq).1
      obtain ⟨j', hkj, eY⟩ := hB.dropKey d hd j hfo Y hin
      have hq' : C.sig.sig.quant j = true := by rw [← sigOf_quant_lt hlt]; exact hq
      rw [elemsAt_lt hlt] at hin
      obtain ⟨j'', hkj', hq''⟩ := quant_inner (C := C.plain) hdk hd hq' hin
      have e : Kind.bag j'' = .bag j' := hkj'.symm.trans ((sigOf_elemKind_lt hlt).symm.trans hkj)
      cases e
      have hlt' : j' < top C := by
        by_contra h'
        rw [show C.plain.sig.sig.quant j' = C.sig.sig.quant j' from rfl, sig_quant_ge h'] at hq''
        cases hq''
      have hq3 : (sigOf C).quant j' = true := by rw [sigOf_quant_lt hlt']; exact hq''
      have hs' : sizeOf (encTy C.names (elemsAt C j')) < n := by
        rw [eY]; rw [hY] at hs; simp only [Ty.ADTType.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hs; omega
      have hd' : (sigOf C).dropTys (encTy C.names (elemsAt C j')) = true := by rw [eY]; exact hYd
      have hYe : erase Y = Y := by
        have h1 : erase (encTy C.names (elemsAt C j)) = encTy C.names (elemsAt C j) := by
          rw [erase_enc, hB.erased j]
        rw [hY] at h1
        simpa [erase] using h1
      rw [hY]
      have := ih j' hs' hq3 hd' gt
      rw [eY] at this
      exact keysTyped_bag hB.toBaseCore hfo hkj hYe this
    · exact keysTyped_exact hB.toBaseCore hx (fun x => hty.tyP.wf [] [] _ x hty.tyP.nil) gt _

/-- **The keys of the encodings of bags whose keys of multiplicity 0 are dropped are typed**: the elements of the bags
are of exact types, or bags of elements whose keys are typed (`dropKeysCheck`), where quantifiers don't range over
bags whose keys are dropped. -/
theorem keysTyped_of {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) (hSo : (sigOf C).Ok)
    (hC : Inox.CallPred.Same (sigOf C).calls R0.program Re.program)
    (hdk : dropKeysCheck C.plain (elemTy C.elems) Re = true)
    {Te : Nat → Ty → Prop} (hT : TysAt O C.names (sigOf C).quant Te (elemsAt C) [] [])
    (hd : (sigOf C).drop.isSome = true) {A : Ty} {k : Kind} (ha : ArgTy (sigOf C) C.names Te A k) :
    ∀ {i : Nat}, Te i A → BagKind (sigOf C) i k → erase A = A → (sigOf C).dropTys (encTy C.names A) = true →
      ∀ gt, KeysTyped O Re.program C.names gt (Cod (R i)) (encTy C.names A) := by
  have hO := hB.sound
  have ex : ∀ {t k'} (_ : ArgTy (sigOf C) C.names Te t k'), erase t = t →
      Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names t) = true →
      ∀ i gt, KeysTyped O Re.program C.names gt (Cod (R i)) (encTy C.names t) := by
    intro t k' h he hx i gt
    have hA' : erase (encTy C.names t) = encTy C.names t := by rw [erase_enc, he]
    have al' := arg_alike hB hSo hC hT h
    simp only [Inox.Bridge.resolve_empty hO, he, hA'] at al'
    exact keysTyped_exact hB.toBaseCore hx (al'.wfP []) gt _
  have nb : ∀ {i t}, Te i t → erase t = t → noBag C.names t = true := fun {i t} h he => by
    have := hT.1 i t h
    rw [Inox.Bridge.resolve_empty hO, he] at this
    rw [this]; exact hB.noBag i
  have wb : ∀ {t}, (sigOf C).dropTys (encTy C.names t) = true →
      Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names t) = false →
      ∃ Y, encTy C.names t = .ADTType C.names.wbag [Y] := fun {t} hdt hx =>
    let ⟨Y, hY, _⟩ := exactW_wbag (exact_of_drop (C := C.plain) hdk hd hdt) hx
    ⟨Y, hY⟩
  induction ha with
  | @elem i' t k' h hq hk' =>
    intro i hi hbk he hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names t)
    · have e := hT.2.2.2 i' t h hq
      rw [Inox.Bridge.resolve_empty hO] at e
      subst e
      obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.1 hd
      have hK := keysTyped_quant hB hdk hdd _ i' (Nat.lt_succ_self _) hq hdt gt
      have mv : ∀ {w y}, R i w y → R i' w y := fun {w y} hw => by
        refine rel_bagKind hB.toBaseCore hk' ?_
        rcases hbk with ⟨rfl | rfl, hfo⟩
        · exact .elem _ _ _ hw
        · exact hB.relK i hfo _ _ hw
      intro fuel x y hx' hy he' hW ⟨w, hw⟩ ⟨w', hw'⟩
      exact hK fuel x y hx' hy he' hW ⟨w, mv hw⟩ ⟨w', mv hw'⟩
    · exact ex (.elem h hq hk') he hx i gt
  | @refine x t p k' h _ =>
    intro i hi _ he hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names (.RefinementType x t p))
    · obtain ⟨Y, hY⟩ := wb hdt hx
      obtain ⟨B, hB', -⟩ := enc_wbag (nb hi he) hY
      cases hB'
    · exact ex (.refine h) he hx i gt
  | @pure t h hc he' =>
    intro i hi _ he hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names t)
    · obtain ⟨Y, hY⟩ := wb hdt hx
      obtain ⟨B, rfl, -⟩ := enc_wbag (nb hi he) hY
      simp [encTy] at he'
    · exact ex (.pure h hc he') he hx i gt
  | @bag i' t k' h hk hT' ih =>
    intro i hi hbk he hdt gt
    have hkj : (sigOf C).elemKind i = .bag i' := by
      rcases hbk.1 with e | e
      · cases e
      · exact e.symm
    have het : erase t = t := by simpa [erase] using he
    have hdt' : (sigOf C).dropTys (encTy C.names t) = true :=
      dropTys_inner (C := C.plain) hdk hd (Y := encTy C.names t) hdt
    have hY : erase (encTy C.names t) = encTy C.names t := by rw [erase_enc, het]
    exact keysTyped_bag hB.toBaseCore hbk.2 hkj hY (ih hT' hk het hdt' gt)
  | @set t k' h hk hn _ =>
    intro i hi _ he hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names (.SetType t))
    · obtain ⟨Y, hY⟩ := wb hdt hx
      obtain ⟨B, hB', -⟩ := enc_wbag (nb hi he) hY
      cases hB'
    · exact ex (.set h hk hn) he hx i gt
  | @map t u kk kv h hv hk hn hm hkk _ _ =>
    intro i hi _ he hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names (.MapType t u))
    · obtain ⟨Y, hY⟩ := wb hdt hx
      obtain ⟨B, hB', -⟩ := enc_wbag (nb hi he) hY
      cases hB'
    · exact ex (.map h hv hk hn hm hkk) he hx i gt
  | inst h hc he hPc hw =>
    intro i hi _ he' hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names _)
    · obtain ⟨Y, hY⟩ := wb hdt hx
      rw [he] at hY
      subst hY
      have hp := inst_pure h
      simp only [erase] at hp
      cases hp with
      | adt hs _ _ _ => exact absurd hs (hw _)
      | prim hpr => cases hpr
    · exact ex (.inst h hc he hPc hw) he' hx i gt
  | tupleNil =>
    intro i hi _ he hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names (.TupleType []))
    · obtain ⟨Y, hY⟩ := wb hdt hx
      simp [encTy] at hY
    · exact ex .tupleNil he hx i gt
  | @tupleCons t ts k' ks hk hr _ _ =>
    intro i hi _ he hdt gt
    cases hx : Inox.Encoded.exactTy Re.program (Re.sorts.length + 1) (encTy C.names (.TupleType (t :: ts)))
    · obtain ⟨Y, hY⟩ := wb hdt hx
      simp [encTy] at hY
    · exact ex (.tupleCons hk hr) he hx i gt

/-- **The tidy encodings of the bags that functions give, and whose keys of multiplicity 0 they drop, are typed**
where they relate to typed bags: `dropCheck` asks that the encoded types of their elements be exact
(`dropTyped_exact`). -/
theorem dropTyped_of {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) (hSo : (sigOf C).Ok)
    (hC : Inox.CallPred.Same (sigOf C).calls R0.program Re.program)
    (hdk : dropKeysCheck C.plain (elemTy C.elems) Re = true)
    {Te : Nat → Ty → Prop} (hT : TysAt O C.names (sigOf C).quant Te (elemsAt C) [] []) {A : Ty} {i : Nat}
    (hd : (sigOf C).drop.isSome = true) (hdt : (sigOf C).dropTys (encTy C.names A) = true)
    (hi : Te i A) {k : Kind} (ha : ArgTy (sigOf C) C.names Te A k) (hbk : BagKind (sigOf C) i k) (he : erase A = A) :
    DropTyped O R0.program Re.program C.names R E (elemsAt C) (sigOf C) A i := by
  have hO := hB.sound
  have al := arg_alike hB hSo hC hT (.bag ha hbk hi)
  have hA' : erase (encTy C.names A) = encTy C.names A := by rw [erase_enc, he]
  simp only [Inox.Bridge.resolve_empty hO, erase, erase_all, encTy, he, hA'] at al
  exact dropTyped_exact hB.toBaseCore al hA' (keysTyped_of hB hSo hC hdk hT hd ha hi hbk he hdt) hdt

/-- The values of the types of `foPosTyCheck` have encodings under `varOracle`, in environments of the
types of elements, and what relates to a value of such a type and is admitted is of the encoded type. -/
theorem foPos_enc (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.AdmitsAll Re.program)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {Te : Types} {tys tys' : List TypeBinding}
    (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    {F : List (Id × List Ty × Kind)} (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F)
    (hr0 : ∀ t, (varOracle O C R0 Re Ls).resolve tys t = t)
    {t : Ty} {k : Kind} (hc' : foPosTyCheck C F Te t k = true) (ht : erase t = t) :
    erase ((varOracle O C R0 Re Ls).resolve tys t) = (varOracle O C R0 Re Ls).resolve tys t ∧
      EncPos (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve tys t) k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve tys t) k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hadm := fun {S ok K X Y D} => @admitsFwd_of O C R0 Re hO hTW hR hTWF hok hng hne _ hf _ _ _ hTe hT S ok K X Y D
  have hex := fun {ok X Y} hY {ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hT ok X Y hY ts u ks k
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := fun {G} => varAsms (G := G) hna
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) [] [] :=
    TysAt.of hO1 (fun i T h => by rw [Inox.Bridge.resolve_empty hO1, ← hr0 T]; exact hT.1 i T h)
      (fun i T h hq => by rw [Inox.Bridge.resolve_empty hO1, ← hr0 T]; exact hT.2.2.2 i T h hq) (TysRel.nil _)
  have hdk : dropKeysCheck C.plain (elemTy C.elems) Re = true := by
    have h1 : programsCheck C.plain (elemTy C.elems) R0 Re = true := by
      simp only [coverCheck, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2
    simp only [programsCheck, Bool.and_eq_true] at h1
    exact h1.2.2.1
  generalize varOracle O C R0 Re Ls = O1 at *
  have hpos := (posTyCheck_sound ownd elems _ (Nat.lt_succ_self _) hc').move (sigOf_extends hfa)
  exact posTy_enc hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
    (hna fun _ _ h => by exact h.elim (fun h => ⟨_, exactFns_sub _ h⟩) fun h => ⟨_, h⟩)
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hT
    (fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 hr)
    hY.alike hpos
    (fun t k h => hk.plain Te tys tys' hT t k (h.mono id id fun hs => (hD _ _ _ hs).1))
    (hk.plainA Te tys tys' hT)
    (fun _ _ _ _ h1 h2 h3 h4 => hex (fun b s args k hs => (hY b s args k hs).1) h1 h2 h3 h4)
    (fun _ _ _ _ hpt hg ee => hadm (fun b s args k hs => (hY b s args k hs).1 tys)
      (fun s args k hs => (hD s args k hs).2.1 tys) hpt hg ee (by rw [hr0]; exact hpt.fn_tidy))
    (fun s args k hs => ⟨(hD s args k hs).2.1 tys, (hD s args k hs).2.2⟩)
    (fun t ht => by rw [hr0]; exact ht)
    (fun A i hi hs hd k ha hbk he => by
      rw [hr0]
      exact dropTyped_of hB hSo hFn.2.2.2 hdk hT0 hs hd hi ha hbk he) ht

/-- The values of the sorts `dataSorts` have encodings under `varOracle`. -/
theorem dataSorts_sound (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.AdmitsAll Re.program)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    (hvs : varSortsCheck C R0.program Re.program = true) {n : Nat} (hbl : belowCheck C = true)
    (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)) :
    SortsPos (varOracle O C R0 Re Ls) C R0 Re (dataSorts C R0.program Re.program) := by
  have hsub : ∀ {e}, e ∈ dataSorts C R0.program Re.program → e ∈ C.fnSorts := keepAll_sub _
  simp only [varSortsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at hvs
  rcases hvs with hvs | ⟨⟨hTe, hin⟩, href⟩
  · intro s args k hs
    have := hsub hs
    rw [hvs] at this; cases this
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc'
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc'
  have hna := fun {G} => varAsms (G := G) hna
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel
  have hadm := fun {S ok K X Y D} => @admitsFwd_of O C R0 Re hO hTW hR hTWF hok hng hne _ hf _ _ _ hTe hcov S ok K X Y D
  have hex := fun {ok X Y} hY {ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hcov ok X Y hY ts u ks k
  generalize varOracle O C R0 Re Ls = O1 at *
  have hall := keepAll_all (p := fun F e => sortInvCheck C (fnRefs C R0.program Re.program)
      (fun t k => foPosTyCheck C F C.elems t k && noDrops C.names C.sig.sig t) R0.program Re.program F e &&
    tidyFrees (keptAt C.names C.sig.sig) e.2.1) (C.fnSorts.length + 1) C.fnSorts
  simp only [Bool.and_eq_true] at hall
  have sorts : DataSortsInv O1 R0.program Re.program (sigOf C) C.names _ _ _ := (sortInvCheck_sound hO1 (C := C)
    (refs := fnRefs C R0.program Re.program)
    (B := fun t k => PosTy (sigOf C) C.names (TeOf C.elems) (PartOk (TeOf C.elems) _ _) (argFo (foOf C.sig) · = true)
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ argSorts C)
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ C.fnKinds)
        (fun s args k => (s, args, k) ∈ dataSorts C R0.program Re.program) t k ∧
      noDrops C.names (sigOf C) t = true)
    (fun t k h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨(posTyCheck_sound ownd elems _ (Nat.lt_succ_self _) h.1).move (sigOf_extends hfa),
        (noDrops_congr (S := sigOf C) (S' := C.sig.sig) rfl rfl t).trans h.2⟩)
    (F := dataSorts C R0.program Re.program) fun e he => (hall e he).1).move
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  intro s args k hd
  have r0 := Inox.Bridge.resolve_empty hO1
  exact ⟨hsub hd, (sorts s args k hd).2.1, dataSorts_pos hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
    (hna fun _ _ h => by exact h.elim (fun h => ⟨_, exactFns_sub _ h⟩) fun h => ⟨_, h⟩)
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov
    (fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 hr)
    hY.alike
    (fun t k h ht => by
      have := hk.plain C.elems [] [] hcov t k (h.mono id id hsub) ht
      rwa [r0] at this)
    (fun t k h ht => by
      have := hk.plainA C.elems [] [] hcov t k h ht
      rwa [r0] at this)
    (fun ts u ks k h1 h2 h3 h4 => by
      have := hex (fun b s args k hs => (hY b s args k hs).1) h1 h2 h3 h4; rwa [r0] at this)
    (fun ts u ks k hpt hg ht => by
      have := hadm (fun b s args k hs => (hY b s args k hs).1 []) (fun s args k hs => (sorts s args k hs).2.1 []) hpt hg
        (by rw [r0]; exact ht) (by rw [r0]; exact hpt.fn_tidy)
      rwa [r0] at this) sorts (fun _ _ h => h.1) (fun _ _ h => h.2) (fun s args k hs => (hall _ hs).2)
    (fun s args k hs tps _ => predsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 href (tysAt_cover hO1 hT1 hok h hi hc))
    (fun s args k hs => invsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 hin hcov (hsub hs)) hd⟩

end

end Inox.BagInput
