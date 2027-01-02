/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmBodies
public import Inox.Joined.GtOf
public import Inox.Joined.GenericCheck
import all Inox.Semantics

@[expose] public section

/-!
# A check of what a program assumes

`BodiesOk` asks for the type check of the bodies of a program and of what they assume. `bodyB` decides it of one body:
it computes the instances that the body and its assumptions call (`asmTable`, `bodyTable`), and checks that they are
consistent. The instances of uninterpreted functions are of the types that the input declares, and their interpretations type check at
these.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable (P : Program)

/-- Whether `ok` holds of what `e` assumes in its well-typed parts, in its context, where `e` isn't too deep for the number. -/
def asmsAll (GT : List TInst) (σ : List (Id × Ty)) (ok : List (Id × Ty) → Expr → Bool) : Nat → List (Id × Ty) → Expr → Bool
  | 0, _, _ => false
  | n + 1, Γ, e => ((valKids e).all (asmsAll GT σ ok n Γ)) && match e with
    | .PropAssume p _ => ok Γ p
    | .Let y a c => asmsAll GT σ ok n Γ a && match tcE (pCs P) (pSs P) GT σ Γ a with
      | some U => asmsAll GT σ ok n ((y, U) :: Γ) c
      | none => true
    | .Lambda ps b => asmsAll GT σ ok n ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b
    | _ => true

/-- What an expression assumes depends on the constructors and sorts of the program only. -/
theorem AsmOf.reP {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P') {GT : List TInst} {σ Γ Δ : List (Id × Ty)}
    {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) : AsmOf P' GT σ Γ e Δ p := by
  induction h with
  | here => exact .here
  | kid ha _ ih => exact .kid ha ih
  | letV ha _ ih => exact .letV (hc ▸ hs ▸ ha) ih
  | letA _ ih => exact .letA ih
  | lam _ ih => exact .lam ih

/-- `opT` depends on the constructors and sorts of the program only. -/
theorem opT_reP {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P') {GT : List TInst} {σ : List (Id × Ty)} :
    ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ {Γ : List (Id × Ty)}, opT P GT σ Γ e = opT P' GT σ Γ e
  | 0, _, h => by omega
  | s + 1, e, hz => by
    rename_i Γ
    have ih : ∀ a : Expr, sizeOf a < s → ∀ {Γ : List (Id × Ty)},
        operT P GT σ (fun _ _ => true) Γ a = operT P' GT σ (fun _ _ => true) Γ a := fun a ha _ => opT_reP hc hs s a ha
    have ihL : ∀ es : List Expr, sizeOf es < s → opersT P GT σ (fun _ _ => true) Γ es = opersT P' GT σ (fun _ _ => true) Γ es := by
      intro es hes
      rw [Bool.eq_iff_iff, opersT_iff, opersT_iff]
      exact forall₂_congr fun a ha => by rw [ih a (by have := List.sizeOf_lt_of_mem ha; omega)]
    unfold opT
    cases e <;> simp only [operT, hc, hs] <;> simp at hz <;>
      first
        | exact ihL _ (by omega)
        | exact ih _ (by omega)
        | rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
        | rw [ih _ (by omega), ih _ (by omega)]

theorem asmsAll_ok {P : Program} {GT : List TInst} {σ : List (Id × Ty)} {ok : List (Id × Ty) → Expr → Bool}
    {Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) :
    ∀ {n : Nat}, asmsAll P GT σ ok n Γ e = true → ok Δ p = true := by
  induction h with
  | here =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact h.2
  | kid ha _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact ih (List.all_eq_true.1 h.1 _ ha)
  | letV ha _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true, ha] at h; exact ih h.2.2
  | letA _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact ih h.2.1
  | lam _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact ih h.2

/-! ## The table of an assumption -/

/-- Whether `e` names only the type parameters `X`. -/
def onlyB (X : List Id) (e : Expr) : Bool :=
  Inox.Input.exprEq (Inox.TypeSubst.esubst (Inox.TypeSubst.outS fun x => X.contains x) e) e

/-- Whether the instance `q` is what `TabOk` asks of an instance, with the instances `GT`. -/
def instB (GT : List TInst) (q : TInst) : Bool :=
  match q.1 with
  | .UninterpretedFun f => declared_types (pSs P) q.2.1 && (q.2.1.all fun T => (tyParsIn (erase T)).isEmpty) &&
      (q.2.2.1.all fun T => (tyParsIn (erase T)).isEmpty) && (tyParsIn (erase q.2.2.2)).isEmpty &&
      match Inox.TypeCheck.lookupInterpC (pIs P) f (erase_all q.2.1) with
      | .Ok (.Interpretation _ _ ps pts r body) => ps.length == q.2.2.1.length && ebeqs (erase_all q.2.2.1) (erase_all pts) && ebeq (erase q.2.2.2) (erase r) &&
          onlyB [] body && mmE false body && match tcE (pCs P) (pSs P) GT [] (ps.zip q.2.2.1) body with
          | some U => ebeq U (erase q.2.2.2)
          | none => false
      | _ => false
  | .Assumption p σ Γ => q.2.1.isEmpty && q.2.2.1.isEmpty && ebeq q.2.2.2 .BooleanType &&
      mmE false p && !eqVarsE (pCs P) (pSs P) Γ p && !eqVars (pCs P) (pSs P) Γ p && fnsAssume (progFuns P) p &&
      propTc (pCs P) (pSs P) GT σ Γ p
  | .DefinedFun g => tcGtOne (progFuns P) (pCs P) (pSs P) GT q && match lookup_fun (progFuns P) g with
    | .Ok (.FunDef _ tparams _ pts r body) => onlyB tparams body && mmE false body &&
        (pts.all fun T => (tyParsIn (erase T)).all tparams.contains) && (tyParsIn (erase r)).all tparams.contains
    | _ => false

end

section
variable {P : Program}

/-- **A table whose instances are checked is consistent.** -/
theorem tabOk_of_inst {G : List TInst} (h : G.all (instB P G) = true) : TabOk P G := by
  have hg : ∀ q ∈ G, instB P G q = true := List.all_eq_true.1 h
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have := hg q hq
    obtain ⟨k, tps, Ts, V⟩ := q
    cases k with
    | UninterpretedFun f =>
      simp only [instB, Bool.and_eq_true] at this
      obtain ⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, h⟩ := this
      split at h
      · next f' us ps pts r body hl =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, h6⟩ := h
        refine ⟨h0, f', us, ps, pts, r, body, (Inox.TypeCheck.lookupInterpC_eq _ _ _).symm.trans hl, h1, ⟨ebeqs_sound h2, ebeq_sound h3⟩, ?_⟩
        split at h6
        · next U' hU => rw [← ebeq_sound h6]; exact hU
        · cases h6
      · cases h
    | Assumption p σ Γ =>
      simp only [instB, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at this
      exact ⟨⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2, ebeq_sound this.1.1.1.1.1.2⟩, .base this.1.1.2 this.1.2 this.2⟩
    | DefinedFun g =>
      simp only [instB, tcGtOne, Bool.and_eq_true] at this
      replace this := this.1
      split at this
      · next nm tparams ids pts r body hl =>
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
        refine ⟨nm, tparams, ids, pts, r, body, hl, h1, ⟨ebeqs_sound h2, ebeq_sound h3, h4, h5⟩, ?_⟩
        split at h6
        · next U' hU => rw [← ebeq_sound h6]; exact hU
        · cases h6
      · cases this
  · intro g hk nm tparams ids pts r body hl
    have := hg q hq
    simp only [instB, hk, hl, Bool.and_eq_true] at this
    obtain ⟨-, ⟨⟨h1, h4⟩, h2⟩, h3⟩ := this
    exact ⟨⟨Inox.Input.exprEq_eq h1, h4⟩, fun T hT x hx => List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 T hT) x hx),
      fun x hx => List.contains_iff_mem.1 (List.all_eq_true.1 h3 x hx)⟩
  · intro f hk
    have := hg q hq
    simp only [instB, hk, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at this
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h⟩ := this
    refine ⟨h1, h2, h3, fun f' us ps pts r body hl => ?_⟩
    simp only [Inox.TypeCheck.lookupInterpC_eq, hl, Bool.and_eq_true] at h
    exact ⟨Inox.Input.exprEq_eq h.1.1.2, h.1.2⟩
  · intro p s1 Γ1 hk
    have := hg q hq
    simp only [instB, hk, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1.1.2, this.1.1.1.2, this.1.2, this.2⟩

/-! ## The instances of an assumption and of a body -/

/-- The Boolean expressions of the proposition `p`, up to the depth `n`. -/
def propOps : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall _ b | .PropNot b => propOps n b
    | .PropAnd es | .PropOr es => es.flatMap (propOps n)
    | .PropImplies a b | .PropEquals a b => propOps n a ++ propOps n b
    | .PropIf c a b => propOps n c ++ propOps n a ++ propOps n b
    | e => [e]

/-- The body of the instance `q` in `P`, with its type parameters and its context. -/
def instBody (P : Program) (q : TInst) : Option (List (Id × Ty) × List (Id × Ty) × Expr) :=
  match q.1 with
  | .DefinedFun g => match lookup_fun (progFuns P) g with
    | .Ok (.FunDef _ tparams ids _ _ body) => some (tparams.zip q.2.1, ids.zip q.2.2.1, body)
    | _ => none
  | .UninterpretedFun f => match Inox.TypeCheck.lookupInterpC (pIs P) f (erase_all q.2.1) with
    | .Ok (.Interpretation _ _ ps _ _ body) => some ([], ps.zip q.2.2.1, body)
    | _ => none
  | .Assumption .. => none

/-- The instances of the assumptions that the bodies of the instances `G` come to, in which those of `GT` are known. -/
def asmInsts (P : Program) (G GT : List TInst) : List TInst :=
  (G.filterMap (instBody P)).flatMap fun (σ, Γ, body) =>
    ((asmsIn (pCs P) (pSs P) GT σ 1000 Γ body).filter fun a => !eqVarsE (pCs P) (pSs P) a.1 a.2).map fun a =>
      (.Assumption a.2 σ (a.1.map fun x => (x.1, erase x.2)), [], [], .BooleanType)

/-- `asmInsts`, `n` times: the assumptions that the earlier rounds find let the next ones read the types of more variables. -/
def asmRounds (P : Program) (G : List TInst) : Nat → List TInst
  | 0 => []
  | n + 1 => asmInsts P G (G ++ asmRounds P G n)

/-- The instances `G` of functions, and those that their bodies and the interpretations of the uninterpreted functions `own` call,
directly or in the bodies of others, where the interpretations call others up to the depth `n`. -/
def unintRounds (R : InputRead) (own : List (Id × List Ty)) : Nat → List TInst → List TInst
  | 0, G => G
  | n + 1, G =>
    let P := R.program
    let inner := (G.filterMap (instBody P)).flatMap fun (σ, _, body) =>
      let at_ := fun e : Expr => (unintCallsE e).map fun c => (c.1, c.2.map (esubst fun x => σ.lookup x))
      at_ body ++ (asmsIn (pCs P) (pSs P) [] [] 1000 [] body).flatMap fun a => (propOps 1000 a.2).flatMap at_
    let U := (own ++ inner).foldl (fun U c =>
      if (G ++ U).any fun q => q.1 == .UninterpretedFun c.1 && Inox.Lowered.tysEqB q.2.1 c.2 then U
      else U ++ (sigUnint R c.1 c.2).toList) []
    if U.isEmpty then G
    else
      unintRounds R [] n (tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) (G ++ U)
        ((U.filterMap (instBody P)).flatMap fun (_, _, body) => tcCallsE R.ctors R.sorts [] body))

/-- The instances of functions and assumptions that the proposition `p` calls, directly or in the bodies of others. -/
def asmTable (R : InputRead) (p : Expr) : List TInst :=
  let es := propOps 1000 p
  let G := unintRounds R (es.flatMap unintCallsE) (R.unintTys.length + 1)
    (tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] (es.flatMap (tcCallsE R.ctors R.sorts [])))
  G ++ asmRounds R.program G 4

/-- Whether `p`, assumed in the context `Δ`, is about values that evaluation doesn't tell apart only if it type checks once. -/
def asmB (R : InputRead) (Δ : List (Id × Ty)) (p : Expr) : Bool :=
  !eqVarsE R.ctors R.sorts Δ p ||
    let G := asmTable R p
    G.all (instB R.program G) && opT R.program G [] (fvCtx Δ p) p && onlyB (varTps Δ p) p &&
      mmE false p && (varTps Δ p).all (boundTps R.program).contains

/-- Whether the body `e` type checks with its type parameters for themselves, and so does what it assumes. -/
def bodyB (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  let GT := bodyTable R Γ e 4
  (tcE R.ctors R.sorts GT [] Γ e).isSome && asmsAll R.program GT [] (asmB R) 1000 Γ e

/-- Whether `e` assumes nothing, and isn't too deep for the number. -/
def noAsmIn : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (valKids e).all (noAsmIn n) && match e with
    | .PropAssume _ _ => false
    | .Let _ a c => noAsmIn n a && noAsmIn n c
    | .Lambda _ b => noAsmIn n b
    | _ => true

/-- Whether the lambdas of `e` assume nothing, and isn't too deep for the number. -/
def noLamAsm : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (valKids e).all (noLamAsm n) && match e with
    | .Let _ a c => noLamAsm n a && noLamAsm n c
    | .Lambda _ b => noAsmIn n b
    | _ => true

/-- **Whether a body that assumes something, and what it assumes, type check once with its type parameters**. The uninterpreted
functions that it calls are of `okF` where its lambdas assume something, or it is an `interp`retation, which is a lambda itself. -/
def asmBodyB (R : InputRead) (okF : Id → Bool) (interp : Bool) (Γ : List (Id × Ty)) (body : Expr) : Bool :=
  noAsmIn 1000 body || bodyB R Γ body &&
    (!interp && noLamAsm 1000 body || opsE (fnFits R.program) (fun f => okF f && sigFits R.declSig f) (selFits R.program) body &&
      (unintCallsE body).all fun c => okF c.1)

/-- **`asmBodyB` of the functions of the input and of its interpretations.** -/
def bodiesB (R : InputRead) (okF : Id → Bool) : Bool :=
  (R.funs.all fun | .FunDef _ _ ids pts _ body => asmBodyB R okF false (ids.zip (erase_all pts)) body) &&
    R.interps.all fun | .Interpretation _ _ qs pts _ body => asmBodyB R okF true (qs.zip (erase_all pts)) body

theorem noAsmIn_ok {p e : Expr} (h : Assumed p e) : ∀ {n : Nat}, noAsmIn n e = false := by
  induction h with
  | here => intro n; cases n <;> simp [noAsmIn]
  | kid ha _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [Bool.eq_false_iff]; intro h
      simp only [noAsmIn, Bool.and_eq_true] at h
      have := List.all_eq_true.1 h.1 _ ha
      rw [ih] at this; cases this
  | letA _ ih | letB _ ih | lam _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [noAsmIn, ih]

theorem noLamAsm_ok {p e : Expr} (h : LamAssumed p e) : ∀ {n : Nat}, noLamAsm n e = false := by
  induction h with
  | kid ha _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [noLamAsm, Bool.and_eq_false_iff]
      exact .inl (List.all_eq_false.2 ⟨_, ha, by simp [ih]⟩)
  | lam h =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [noLamAsm, noAsmIn_ok h]
  | letA _ ih | letB _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [noLamAsm, ih]

/-- **What `bodyB` accepts type checks once, and so does what it assumes.** -/
theorem bodyB_ok {R : InputRead} {S : USig} {Γ : List (Id × Ty)} {e : Expr}
    (hT : GTSig R.program S (sigTable R e)) (h : bodyB R Γ e = true) : BodyOk R.program S Γ e := by
  simp only [bodyB, Bool.and_eq_true] at h
  obtain ⟨T, hT'⟩ := Option.isSome_iff_exists.1 h.1
  refine ⟨_, T, bodyTable_sig Γ hT 4, hT', fun Δ p hp => ?_⟩
  have := asmsAll_ok hp h.2
  simp only [asmB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.imp id fun ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ =>
    ⟨_, tabOk_of_inst h2, h3, Inox.Input.exprEq_eq h4, h5, fun x hx => List.all_eq_true.1 h6 x hx⟩

/-! ## The types of the uninterpreted functions -/

/-- `S` gives the uninterpreted functions of `f` the types that the input declares, in the instances at their type arguments. -/
def SigLike (R : InputRead) (S : USig) (f : Id) : Prop :=
  (sigFits R.declSig f = true → sigFits S f = true) ∧ ∀ us : List Ty, (R.declSig f).1.length = us.length →
    (S f).1.length = us.length ∧
      erase_all ((R.declSig f).2.1.map (esubst fun x => ((R.declSig f).1.zip us).lookup x)) =
        erase_all ((S f).2.1.map (esubst fun x => ((S f).1.zip us).lookup x)) ∧
      erase (esubst (fun x => ((R.declSig f).1.zip us).lookup x) (R.declSig f).2.2) =
        erase (esubst (fun x => ((S f).1.zip us).lookup x) (S f).2.2)

/-- The declared types are the declared types. -/
theorem sigLike_of_eq {R : InputRead} {S : USig} {f : Id} (h : S f = R.declSig f) : SigLike R S f :=
  ⟨fun hf => by simpa only [sigFits, h] using hf, fun _ hl => by rw [h]; exact ⟨hl, rfl, rfl⟩⟩

/-- **The interpretations of a function without type parameters have the types that it is given**, so all that are consistent
with them give it the same ones. -/
theorem sigLike_of_interp {R : InputRead} {P : Program} {S S' : USig} (hS : SigsOk P S) (hS' : SigsOk P S') {f : Id}
    (hd : S' f = R.declSig f) {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hm : Interpretation.Interpretation f [] qs pts r body ∈ pIs P) : SigLike R S f := by
  obtain ⟨l1, a1, r1⟩ := hS.2 f [] qs pts r body hm
  obtain ⟨l2, a2, r2⟩ := hS'.2 f [] qs pts r body hm
  have n1 := List.eq_nil_of_length_eq_zero l1
  have n2 := List.eq_nil_of_length_eq_zero l2
  rw [hd] at n2 a2 r2
  rw [n1] at a1 r1
  rw [n2] at a2 r2
  rw [List.zip_nil_left, esubsts_nil] at a1 a2
  rw [List.zip_nil_left, esubst_nil, erase_erase] at r1 r2
  refine ⟨fun h => ?_, fun us hl => ?_⟩
  · simp only [sigFits, n1, n2] at h ⊢
    rwa [← r1, r2]
  · rw [n2] at hl
    obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
    rw [n1, n2, List.zip_nil_left, esubsts_nil, esubsts_nil, esubst_nil, esubst_nil, erase_erase, erase_erase]
    exact ⟨rfl, a2.symm.trans a1, r2.symm.trans r1⟩

/-- The table of a body has the types of `S`, where the uninterpreted functions that it calls have. -/
theorem sigTable_like {R : InputRead} {S : USig} {e : Expr} (h : ∀ c ∈ unintCallsE e, R.unintTys.any (·.1 == c.1) = true → SigLike R S c.1) :
    GTSig R.program S (sigTable R e) := by
  intro q hq
  rcases List.mem_append.1 hq with hq' | hq'
  · exact sigTable_ok (S := R.declSig) (.of_eq fun _ _ => rfl) e q hq |> fun h => by
      obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hq'
      unfold sigFn at hc
      split at hc
      · split at hc
        · cases hc; exact h
        · cases hc
      · cases hc
  · obtain ⟨c, hm, hc⟩ := List.mem_filterMap.1 hq'
    unfold sigUnint at hc
    split at hc
    · next hlen =>
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
      exact (h c hm hlen.1).2 _ hlen.2
    · cases hc

/-- **The check of the bodies of an input gives what is asked of its program.** -/
theorem bodiesB_ok {R : InputRead} {okF : Id → Bool} (h : bodiesB R okF = true) {S0 S : USig}
    (hS0 : SigsOk R.program S0) (hR0 : ∀ f, R.unintTys.any (·.1 == f) = true → SigLike R S0 f)
    (hS : SigsOk R.program S) (hR : ∀ f, okF f = true → SigLike R S f) (hc : closedTC R.program = true) :
    BodiesOk R.program S0 S := by
  simp only [bodiesB, Bool.and_eq_true, List.all_eq_true] at h
  have h0 : ∀ {b : Bool} {Γ : List (Id × Ty)} {body : Expr}, asmBodyB R okF b Γ body = true → (∃ p, Assumed p body) →
      BodyOk R.program S0 Γ body := fun h ⟨p, ha⟩ => by
    simp only [asmBodyB, noAsmIn_ok ha, Bool.false_or, Bool.and_eq_true] at h
    exact bodyB_ok (sigTable_like fun c _ hc => hR0 _ hc) h.1
  have h1 : ∀ {b : Bool} {Γ : List (Id × Ty)} {body : Expr}, asmBodyB R okF b Γ body = true → (∃ p, Assumed p body) →
      (b = false → ∃ p, LamAssumed p body) →
      opsE (fnFits R.program) (sigFits S) (selFits R.program) body = true ∧ BodyOk R.program S Γ body := fun {b _ body} h ⟨p, ha⟩ hl => by
    have hl : ∀ n, (!b && noLamAsm n body) = false := fun n => by
      cases b with
      | true => rfl
      | false => obtain ⟨p, hl⟩ := hl rfl; simp only [noLamAsm_ok hl, Bool.and_false]
    simp only [asmBodyB, noAsmIn_ok ha, hl, Bool.false_or, Bool.and_eq_true] at h
    refine ⟨opsE_mono (fun _ h => h) (fun f hf => ?_) (fun _ h => h) _ h.2.1,
      bodyB_ok (sigTable_like fun c hc _ => hR _ (List.all_eq_true.1 h.2.2 c hc)) h.1⟩
    rw [Bool.and_eq_true] at hf
    exact (hR f hf.1).1 hf.2
  exact {
    sigs0 := hS0
    sigs := hS
    closed := hc
    it := fun _ _ _ _ _ _ hm ha => ⟨h0 (h.2 _ hm) ha, h1 (h.2 _ hm) ha (fun h => by cases h)⟩
    fn := fun _ _ _ _ _ _ hm ha => h0 (h.1 _ hm) ha
    fnLam := fun _ _ _ _ _ _ hm ⟨p, ha⟩ => h1 (h.1 _ hm) ⟨p, ha.assumed⟩ fun _ => ⟨p, ha⟩ }
end

end Inox.Joined
