/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.ExtFo
public import Inox.Joined.LetVals
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Expressions that take functions with the same results to the same results

`sameB P GT Γ e` checks that where the classes of the codes go by results, the values of `e` in
environments of values of one class are of one class (`evalSame_of_check`): evaluation keeps the
relation of functions by their results (`per_eval`), given what `Levels` asks of the lambdas and of
the functions that the evaluation comes to. The check finds both: the functions of a level are the
largest set whose bodies call only functions of the set, and have only lambdas of the level
(`callsFix`), and a lambda is of a level if its body is of the level below, and has a value wherever
its variables do (`valued`), which applies function values to functions where the evaluation of both,
by the level below, keeps the relation (`keepsIn`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-! ## The levels of a program -/

section
variable (P : Program) (GT : List (Id × List Ty × List Ty × Ty))

/-- The evaluation of `e` by the parts `Q` keeps the relation of functions by their results, at a type
that it speaks of. -/
def keepsIn (Q : List (Id × Ty) → Parts) (σ Γ : List (Id × Ty)) (e : Expr) : Bool :=
  partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ e && match tcE (pCs P) (pSs P) GT σ Γ e with
    | some T => perTy P T
    | none => false

/-- The parts of a level whose functions are `S`, and whose lambdas have bodies of the parts
`below`. -/
def mkParts (S : List Id) (below : Option (List (Id × Ty) → Parts)) (σ : List (Id × Ty)) : Parts where
  call g := S.contains g
  ctor c := match ctorInv P c with
    | some g => S.contains g
    | none => true
  lam Γ ps b := match below with
    | none => false
    | some Q =>
      let Γ' := (param_ids ps).zip (lamTys σ ps) ++ Γ
      match tcE (pCs P) (pSs P) GT σ Γ' b with
      | some U => perTys P (lamTys σ ps) && perTy P (erase U) &&
          partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ' b &&
          valued (pFs P) (pCs P) (pSs P) GT (keepsIn P GT Q) 1000 true σ [] Γ' b
      | none => false
  prop := false

/-- The bodies of the instances of the function `g` are of the parts `Q`. -/
def bodiesOk (Q : List (Id × Ty) → Parts) (g : Id) : Bool :=
  GT.all fun q => q.1 != g || match lookup_fun (progFuns P) g with
    | .Ok (.FunDef _ tps ids _ _ body) =>
      partsOk (Q (tps.zip q.2.1)) (tcE (pCs P) (pSs P) GT (tps.zip q.2.1)) (ids.zip q.2.2.1) body
    | _ => true

/-- The functions of `S` that are left once those whose bodies aren't of the parts that `S` gives
are taken away, until there are none; no function after `n` steps. -/
def callsFix (below : Option (List (Id × Ty) → Parts)) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, S => if S.all (bodiesOk P GT (mkParts P GT S below)) then S
      else callsFix below n (S.filter (bodiesOk P GT (mkParts P GT S below)))

/-- The functions of each of the levels, from the level `k` down to `0`. -/
def levelFns : Nat → List (List Id)
  | 0 => [callsFix P GT none (GT.length + 1) (GT.map (·.1))]
  | k + 1 =>
    let L := levelFns k
    callsFix P GT (some (partsAt L)) (GT.length + 1) (GT.map (·.1)) :: L
where
  /-- The parts of the first level of `L`. -/
  partsAt : List (List Id) → List (Id × Ty) → Parts
    | [] => mkParts P GT [] none
    | [S] => mkParts P GT S none
    | S :: L => mkParts P GT S (some (partsAt L))

/-- The parts of the evaluations of the level `k`. -/
def levelParts (k : Nat) : List (Id × Ty) → Parts := levelFns.partsAt P GT (levelFns P GT k)

/-- The number of the lambdas, nested through calls, that `sameB` follows. -/
def sameLevels : Nat := 10

/-- `e` has the same results in environments that bind functions with the same results
(`evalSame_of_check`). -/
def sameB (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  partsOk (levelParts P GT sameLevels []) (tcE (pCs P) (pSs P) GT []) Γ e &&
    match tcE (pCs P) (pSs P) GT [] Γ e with
    | some U => perTy P (erase U)
    | none => false

end

/-! ## The checks read the definitions of a program only -/

/-- A program of the functions `fs` and the datatypes `cs` and `ss`. -/
abbrev defsProg (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Program :=
  .Program fs cs ss [] .NoFunctionEquality .TotalFunctions

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}

mutual
theorem perTy_defs {fs' : List FunDef} :
    ∀ T, perTy (.Program fs' cs ss is fe ft) T = perTy (defsProg fs cs ss) T
  | .FunctionType Ts U => by simp only [perTy, perTys_defs (fs' := fs') Ts, perTy_defs (fs' := fs') U]
  | .TupleType Ts => by simp only [perTy, perTys_defs (fs' := fs') Ts]
  | .ADTType _ tps => by simp only [perTy, pCs, pSs, perTys_defs (fs' := fs') tps]; rfl
  | .MapType _ V => by simp only [perTy, pCs, pSs, perTy_defs (fs' := fs') V]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _
  | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by
    simp only [perTy, pCs, pSs]
theorem perTys_defs {fs' : List FunDef} :
    ∀ Ts, perTys (.Program fs' cs ss is fe ft) Ts = perTys (defsProg fs cs ss) Ts
  | [] => by simp only [perTys]
  | T :: Ts => by simp only [perTys, perTy_defs (fs' := fs') T, perTys_defs (fs' := fs') Ts]
end

variable {GT : List (Id × List Ty × List Ty × Ty)}

theorem mkParts_defs (S : List Id) (below : Option (List (Id × Ty) → Parts)) :
    mkParts (.Program fs cs ss is fe ft) GT S below = mkParts (defsProg fs cs ss) GT S below := by
  funext σ
  have h1 : perTy (.Program fs cs ss is fe ft) = perTy (defsProg fs cs ss) := funext perTy_defs
  have h2 : perTys (.Program fs cs ss is fe ft) = perTys (defsProg fs cs ss) := funext perTys_defs
  have h3 : keepsIn (.Program fs cs ss is fe ft) GT = keepsIn (defsProg fs cs ss) GT := by
    unfold keepsIn; rw [h1]; rfl
  unfold mkParts
  rw [h1, h2, h3]
  rfl

theorem callsFix_defs (below : Option (List (Id × Ty) → Parts)) : ∀ (n : Nat) (S : List Id),
    callsFix (.Program fs cs ss is fe ft) GT below n S = callsFix (defsProg fs cs ss) GT below n S
  | 0, _ => rfl
  | n + 1, S => by
    have h : bodiesOk (.Program fs cs ss is fe ft) GT = bodiesOk (defsProg fs cs ss) GT := rfl
    simp only [callsFix, mkParts_defs, h, callsFix_defs below n]

theorem partsAt_defs : ∀ L : List (List Id),
    levelFns.partsAt (.Program fs cs ss is fe ft) GT L = levelFns.partsAt (defsProg fs cs ss) GT L
  | [] => by simp only [levelFns.partsAt, mkParts_defs]
  | [S] => by simp only [levelFns.partsAt, mkParts_defs]
  | S :: S' :: L => by simp only [levelFns.partsAt, mkParts_defs, partsAt_defs (S' :: L)]

theorem levelFns_defs : ∀ k : Nat,
    levelFns (.Program fs cs ss is fe ft) GT k = levelFns (defsProg fs cs ss) GT k
  | 0 => by simp only [levelFns, callsFix_defs]
  | k + 1 => by simp only [levelFns, callsFix_defs, levelFns_defs k, partsAt_defs]

theorem sameB_defs (Γ : List (Id × Ty)) (e : Expr) :
    sameB (.Program fs cs ss is fe ft) GT Γ e = sameB (defsProg fs cs ss) GT Γ e := by
  have h1 : perTy (.Program fs cs ss is fe ft) = perTy (defsProg fs cs ss) := funext perTy_defs
  unfold sameB
  rw [h1, levelParts, levelParts, partsAt_defs, levelFns_defs]
  rfl

end

variable {O : Oracle} {P : Program} {GT : List (Id × List Ty × List Ty × Ty)}

theorem callsFix_ok {below : Option (List (Id × Ty) → Parts)} : ∀ (n : Nat) (S : List Id),
    (callsFix P GT below n S).all
      (bodiesOk P GT (mkParts P GT (callsFix P GT below n S) below)) = true
  | 0, _ => rfl
  | n + 1, S => by
    unfold callsFix
    split
    · assumption
    · exact callsFix_ok n _

theorem levelParts_zero : levelParts P GT 0 =
    mkParts P GT (callsFix P GT none (GT.length + 1) (GT.map (·.1))) none := rfl

theorem levelParts_succ (k : Nat) : levelParts P GT (k + 1) =
    mkParts P GT (callsFix P GT (some (levelParts P GT k)) (GT.length + 1) (GT.map (·.1)))
      (some (levelParts P GT k)) := by
  have : ∃ S L, levelFns P GT k = S :: L := by cases k <;> exact ⟨_, _, rfl⟩
  obtain ⟨S, L, h⟩ := this
  simp only [levelParts, levelFns, h, levelFns.partsAt]

/-! ## What the lambdas of a level give -/

/-- The oracle admits the closures of the lambdas of the levels, in environments of values of the
types of their variables, and closures equivalent to ones that it admits. -/
structure AdmitsSame (O : Oracle) (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) : Prop where
  lam : ∀ k σ Γ ps b U, (levelParts P GT k σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ∀ tys vs vs', TyAgree σ tys → TEnvp (fnSpec O P) Γ vs vs' → CtxBound Γ vs (.Lambda ps b) →
      O.admits P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs)) = true
  ev : ∀ T a ps b E, Inox.Equivalent.EV a (.ClosureV ps b E) →
    admissible O P T (.ClosureV ps b E) = true → admitted O P T a = true →
    admitted O P T (.ClosureV ps b E) = true

/-- An oracle that admits every closure is one. -/
theorem admitsSame_of (h : ∀ T v, O.admits P T v = true) : AdmitsSame O P GT where
  lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ := h _ _
  ev T a ps b E _ hb _ := by simp only [admitted, hb, h, Bool.or_true, Bool.and_self]

/-- What the classes by results need of the oracle: the semantics gives the types that the link
tells the values of exactly to the values of a class (`ResTold`), and the oracle admits the closures
of `AdmitsSame`. -/
structure ResultsOk [ByResults] (O : Oracle) (P : Program) : Prop where
  told : ResTold O P
  adm : ∀ GT, AdmitsSame O P GT

theorem ctxV_of_tenvp {S : FnSpec O P} {Γ : List (Id × Ty)} {vs vs' : List Binding}
    (h : TEnvp S Γ vs vs') : CtxV O P Γ vs := fun x T a hx ha => by
  rcases Inox.Canon.lookup_cases vs' x with ⟨a', h1⟩ | h1
  · exact (trp_tcv (h.2.1 x T a a' hx ha h1)).1
  · exact absurd h1 (h.1 x T a hx ha)

/-- Environments related to one that binds the variables of an expression as `Γ` types them have such
environments among them. -/
theorem tenvp_bound {S : FnSpec O P} {Γ : List (Id × Ty)} {vs vs' : List Binding} {e : Expr}
    (h : TEnvp S Γ vs vs') (hB : CtxBound Γ vs e) :
    ∃ vs'', TEnvp S Γ vs vs'' ∧ CtxBound Γ vs'' e := by
  have key : ∀ (bs : List Binding) (x : Id),
      lookup_var (bs.filter fun | .Binding y _ => (ibVarTy Γ y).isSome) x =
        if (ibVarTy Γ x).isSome then lookup_var bs x else .Stuck := by
    intro bs x
    induction bs with
    | nil => simp [lookup_var]
    | cons b bs ih =>
      obtain ⟨y, a⟩ := b
      by_cases hy : (ibVarTy Γ y).isSome = true
      · simp only [List.filter_cons, hy, ite_true, lookup_var, ih]
        by_cases hxy : x = y
        · subst hxy; simp [hy]
        · simp [hxy]
      · simp only [List.filter_cons, hy, Bool.false_eq_true, ite_false, lookup_var, ih]
        by_cases hxy : x = y
        · subst hxy; simp [hy]
        · simp [hxy]
  have some : ∀ {x T}, ibVarTy Γ x = some T →
      lookup_var (vs'.filter fun | .Binding y _ => (ibVarTy Γ y).isSome) x = lookup_var vs' x :=
    fun hx => by rw [key, hx]; rfl
  refine ⟨vs'.filter fun | .Binding y _ => (ibVarTy Γ y).isSome,
    ⟨fun x T a hx ha => by rw [some hx]; exact h.1 x T a hx ha,
    fun x T a a' hx ha ha' => h.2.1 x T a a' hx ha (by rwa [some hx] at ha'),
    fun x T hx hs => by rw [some hx]; exact h.2.2 x T hx hs⟩, fun x hx => ⟨fun hs => ?_, fun ha => ?_⟩⟩
  · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨a, ha⟩ := (hB x hx).1 hs
    rw [some hT]
    rcases Inox.Canon.lookup_cases vs' x with h1 | h1
    · exact h1
    · exact absurd h1 (h.1 x T a hT ha)
  · obtain ⟨a, ha⟩ := ha
    rw [key] at ha
    split at ha
    · assumption
    · cases ha

theorem perL_self_of {S : FnSpec O P} : ∀ {Ts : List Ty} {xs : List Value},
    List.Forall₂ (fun T v => PerT S T v v) Ts xs → PerL S Ts xs xs
  | _, _, .nil => by simp only [PerL]
  | _, _, .cons h t => by simp only [PerL]; exact ⟨h, perL_self_of t⟩

/-- Where functions are total and the evaluation by the parts `Q` keeps the relation, the values that
are related to themselves are rich. -/
theorem rich_per {Q : List (Id × Ty) → Parts} (htot : (fnSpec O P).tot)
    (hQ : ∀ n, PerEval (fnSpec O P) GT Q n) :
    Rich O P GT (keepsIn P GT Q) (fun T v => PerS O P T v v)
      fun Γ vs => ∃ vs', TEnvp (fnSpec O P) Γ vs vs' where
  fo _ _ hT hv := perT_self_fo hT hv
  nil := ⟨[], tenv_nil _ _⟩
  bind Γ vs ids Ts xs bs hE hx hb := by
    obtain ⟨vs', hE⟩ := hE
    have hT : perTys P (erase_all Ts) = true := perTys_iff.2 fun T hT => by
      clear hb
      generalize erase_all Ts = Us at hx hT
      induction hx with
      | nil => cases hT
      | cons h _ ih =>
        rcases List.mem_cons.mp hT with rfl | hT
        · exact perS_perTy _ _ _ h
        · exact ih hT
    obtain ⟨bs', -, h⟩ := tenv_bind hE ((trlq_iff_per hT _ _).2 (perL_self_of hx)) hb
    exact ⟨_, h⟩
  trim Γ vs e hE := let ⟨_, h⟩ := hE; ⟨_, tenv_trim h e⟩
  eval σ Γ e T tys vs m v hA hT hag hV hB hE hv := by
    obtain ⟨vs', hE⟩ := hE
    obtain ⟨vs'', hE, hB'⟩ := tenvp_bound hE hB
    simp only [keepsIn, hT, Bool.and_eq_true] at hA
    obtain ⟨_, w, h, -⟩ := hQ m σ Γ e T tys vs vs'' hT hE hag ⟨hB, hB'⟩ hA.1 v hv
    rw [tcE_erased' hT] at h
    exact perT_left ((trq_iff_per T hA.2 _ _).1 h)
  app Ts U w xs hw hx := by
    have hw := perT_fn hw
    obtain ⟨n, r, hr⟩ := (hw.2.2 xs xs (perL_self_of hx)).1 htot
    exact ⟨r, n, hr⟩

section
variable (hO : O.Sound) (hGT : GTOk P GT)
include hO hGT

/-- The closures of a lambda whose body always has a value have values at arguments that are related. -/
theorem clo_valued {Q : List (Id × Ty) → Parts} (htot : (fnSpec O P).tot)
    (hQ : ∀ n, PerEval (fnSpec O P) GT Q n) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (hTs : perTys P (lamTys σ ps) = true)
    (hv : valued (pFs P) (pCs P) (pSs P) GT (keepsIn P GT Q) 1000 true σ []
      ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true)
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs vs' : List Binding}
    (hE : TEnvp (fnSpec O P) Γ vs vs') (hB : CtxBound Γ vs (.Lambda ps b)) {xs ys : List Value}
    (hxy : PerL (fnSpec O P) (lamTys σ ps) xs ys) :
    ∃ n r, apply O P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r := by
  have hlen : (param_ids ps).length = (lamTys σ ps).length := by
    simp [lamTys, erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
  have hR : TRLp (fnSpec O P) (erase_all (lamTys σ ps)) xs ys := by
    rw [lamTys, erase_all_erase_all]; exact (trlq_iff_per hTs _ _).2 hxy
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hlen.trans (tcvl_length (perL_tcvl hxy)))
  obtain ⟨bs', -, hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE hR hbs
  obtain ⟨v, ⟨m, hm⟩, -⟩ := valued_sound (evalOk_of_sound hO) hGT (rich_per htot hQ) _ _ hag _ _ b _ hv
    (ctxV_of_tenvp hE')
    (.bind hlen hbs fun x hx hxb => hB x (by simp [occurs_free, hx, hxb]))
    (fun _ _ _ hf => by simp at hf) fun _ => ⟨_, hE'⟩
  refine ⟨max m 0 + 1, v, ?_⟩
  rw [apply, dite_eq_right (by omega), hbs]
  exact eval_up (evalOk_of_sound hO) (by omega) hm

/-- The parts of the levels up to `N`, and none above. -/
def cutParts (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (N k : Nat) :
    List (Id × Ty) → Parts :=
  if k ≤ N then levelParts P GT k else fun _ => ⟨fun _ => false, fun _ => false, fun _ _ _ => false, false, false⟩

/-- The levels up to `N` are levels, if evaluation by those below keeps the relation. -/
theorem levels_cut (hA : AdmitsSame O P GT) {N : Nat}
    (hN : ∀ k < N, ∀ n, PerEval (fnSpec O P) GT (levelParts P GT k) n) :
    Levels (fnSpec O P) GT (cutParts P GT N) := by
  have hlam : ∀ {k σ Γ ps b U}, (levelParts P GT (k + 1) σ).lam Γ ps b = true →
      tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
      ((perTys P (lamTys σ ps) = true ∧ perTy P (erase U) = true) ∧
        partsOk (levelParts P GT k σ) (tcE (pCs P) (pSs P) GT σ)
          ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true) ∧
        valued (pFs P) (pCs P) (pSs P) GT (keepsIn P GT (levelParts P GT k)) 1000 true σ []
          ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true := by
    intro k σ Γ ps b U h hU
    rw [levelParts_succ] at h
    simpa only [mkParts, hU, Bool.and_eq_true] using h
  have hform : ∀ k, ∃ below n S, levelParts P GT k =
      mkParts P GT (callsFix P GT below n S) below := by
    intro k
    cases k with
    | zero => exact ⟨_, _, _, levelParts_zero⟩
    | succ k => exact ⟨_, _, _, levelParts_succ k⟩
  have hc : ∀ k, (k ≤ N ∧ cutParts P GT N k = levelParts P GT k) ∨
      cutParts P GT N k = fun _ => ⟨fun _ => false, fun _ => false, fun _ _ _ => false, false, false⟩ := by
    intro k
    by_cases h : k ≤ N
    · exact .inl ⟨h, by simp only [cutParts, h, ite_true]⟩
    · exact .inr (by simp only [cutParts, h, ite_false])
  -- a lambda of a level is one of `levelParts`, whose level below is not cut
  have hl : ∀ {k σ Γ ps b}, (cutParts P GT N (k + 1) σ).lam Γ ps b = true →
      k < N ∧ (levelParts P GT (k + 1) σ).lam Γ ps b = true := by
    intro k σ Γ ps b h
    rcases hc (k + 1) with ⟨hk, e⟩ | e
    · exact ⟨hk, by rwa [e] at h⟩
    · rw [e] at h; cases h
  refine ⟨fun k σ => ?_, fun k σ c g h hg => ?_, fun k σ g hg q hq he nm tps ids pts r body hl => ?_,
    fun σ Γ ps b => ?_, fun k σ Γ ps b U h hU => ?_,
    fun k σ Γ ps b U h hU tys vs vs' hag hE hB => ?_,
    fun ht k σ Γ ps b U h hU tys vs vs' hag hE hB xs ys hxy => ?_⟩
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e]
    obtain ⟨_, _, _, h⟩ := hform k; rw [h]; rfl
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at h ⊢
    · obtain ⟨_, _, _, h'⟩ := hform k
      rw [h'] at h ⊢
      simpa only [mkParts, hg] using h
    · cases h
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at hg ⊢
    · obtain ⟨_, _, _, h⟩ := hform k
      rw [h] at hg ⊢
      have := List.all_eq_true.mp (callsFix_ok _ _) g (List.contains_iff_mem.mp hg)
      have := List.all_eq_true.mp this q hq
      simpa [he, hl] using this
    · cases hg
  · rcases hc 0 with ⟨-, e⟩ | e <;> rw [e]
    rw [levelParts_zero]; rfl
  · obtain ⟨hk, h⟩ := hl h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hlam h hU
    refine ⟨h1, h2, ?_⟩
    rcases hc k with ⟨-, e⟩ | e
    · rw [e]; exact h3
    · simp only [cutParts, Nat.le_of_lt hk, ite_true]; exact h3
  · obtain ⟨-, h⟩ := hl h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := hlam h hU
    have he : erase (.FunctionType (lamTys σ ps) (erase U)) = .FunctionType (lamTys σ ps) (erase U) := by
      simp only [lamTys, erase, erase_all_erase_all, erase_erase]
    have ht : TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs)) :=
      .clo GT hGT σ Γ hU hB (ctxV_of_tenvp hE) hag
    refine ⟨he, by simp only [perTy, h1, h2, Bool.and_self], ?_, ht⟩
    have := (admissible_iff_tcv hO.toSoundRest (T := .FunctionType (lamTys σ ps) (erase U))).2
      (by rw [he]; exact ht)
    simp [admitted, this, he, hA.lam (k + 1) σ Γ ps b U h hU tys vs vs' hag hE hB]
  · obtain ⟨hk, h⟩ := hl h
    obtain ⟨⟨⟨h1, -⟩, -⟩, h4⟩ := hlam h hU
    exact clo_valued hO hGT ht (hN k hk) h1 h4 hag hE hB hxy

/-- Evaluation by a level keeps the relation. -/
theorem per_levels (hM : CallMono O P) (hA : AdmitsSame O P GT) : ∀ (N k : Nat), k ≤ N → ∀ n,
    PerEval (fnSpec O P) GT (levelParts P GT k) n := by
  have step : ∀ N, (∀ k < N, ∀ n, PerEval (fnSpec O P) GT (levelParts P GT k) n) → ∀ k ≤ N, ∀ n,
      PerEval (fnSpec O P) GT (levelParts P GT k) n := by
    intro N hN k hk n
    have := per_eval hO.toSoundRest hM (applyMono_withAnswers (P := P) hO O.answer) hGT
      (levels_cut hO hGT hA hN) k n
    rwa [show cutParts P GT N k = levelParts P GT k by simp only [cutParts, hk, ite_true]] at this
  intro N
  induction N with
  | zero => exact step 0 fun k hk => by omega
  | succ N ih => exact step (N + 1) fun k hk => ih k (by omega)

end

/-! ## Values equivalent to related ones -/

/-- Values of a type that are equivalent to related ones are related. -/
theorem per_ev_ends (hO : Runs O P) (hR : AdmitsSame O P GT) (T : Ty) {a a' b b' : Value}
    (h : PerS O P T b b') (e : Inox.Equivalent.EV a b) (e' : Inox.Equivalent.EV a' b')
    (ha : TCV O P T a) (ha' : TCV O P T a') : PerS O P T a a' := by
  refine perT_coind (fun T a a' => ∃ b b', PerS O P T b b' ∧ Inox.Equivalent.EV a b ∧
    Inox.Equivalent.EV a' b' ∧ TCV O P T a ∧ TCV O P T a') (fun T a a' hc => ?_)
    ⟨b, b', h, e, e', ha, ha'⟩
  obtain ⟨b, b', h, e, e', ha, ha'⟩ := hc
  refine ⟨h.1, ?_⟩
  have key : ∀ {Us : List Ty} {as as' bs bs' : List Value},
      PerL (fnSpec O P) Us bs bs' → equiv_values as bs = true → equiv_values as' bs' = true →
      TCVL O P Us as → TCVL O P Us as' →
      RelL (fun T a a' => ∃ b b', PerS O P T b b' ∧ Inox.Equivalent.EV a b ∧
        Inox.Equivalent.EV a' b' ∧ TCV O P T a ∧ TCV O P T a') Us as as' := by
    intro Us
    induction Us with
    | nil => intro as as' bs bs' _ _ _ ha ha'; cases ha; cases ha'; trivial
    | cons U Us ih =>
      intro as as' bs bs' h e e' ha ha'
      cases ha with | cons ha ta =>
      cases ha' with | cons ha' ta' =>
      cases bs <;> cases bs' <;> simp only [PerL] at h
      unfold equiv_values at e e'
      simp only [Bool.and_eq_true] at e e'
      exact ⟨⟨_, _, h.1, e.1, e'.1, ha, ha'⟩, ih h.2 e.2 e'.2 ta ta'⟩
  cases T
  case FunctionType Ts U =>
    have h' := perT_fn h
    have adm : ∀ {f g : Value}, (fnSpec O P).adm (.FunctionType Ts U) g → Inox.Equivalent.EV f g →
        TCV O P (.FunctionType Ts U) f → (fnSpec O P).adm (.FunctionType Ts U) f := by
      intro f g hg e hf
      refine ⟨hg.1, hg.2.1, ?_, hf⟩
      obtain ⟨ps, b, E, rfl⟩ := tcv_closure hf
      exact hR.ev _ _ _ _ _ (Inox.Equivalent.eqv_symm e)
        ((admissible_iff_tcv hO.rest).2 (by rw [hg.1]; exact hf)) hg.2.2.1
    simp only [PerF]
    refine ⟨adm h'.1 e ha, adm h'.2.1 e' ha', fun xs ys hxy => ?_⟩
    have hxy := perL_iff_relL.2 hxy
    have h1 := h'.2.2 xs ys hxy
    have up : ∀ {f g : Value} {xs : List Value} {n : Int} {r : Value}, Inox.Equivalent.EV f g →
        apply O P true n f xs = .Ok r → ∃ s, apply O P true n g xs = .Ok s ∧ Inox.Equivalent.EV r s :=
      fun e hr => (hO.ev e (Inox.Equivalent.values_refl' _)).ok hr
    have ty : ∀ {f : Value} {xs : List Value} {n : Int} {r : Value}, TCV O P (.FunctionType Ts U) f →
        TCVL O P Ts xs → apply O P true n f xs = .Ok r → TCV O P U r := fun hf hx hr =>
      tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) hf hx hr
    have hx := perL_tcvl hxy
    have hy := perL_tcvl (perL_symm hxy)
    refine ⟨fun ht => ?_, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨n, r, hr⟩ := h1.1 ht
      obtain ⟨s, hs, -⟩ := up (Inox.Equivalent.eqv_symm e) hr
      exact ⟨n, s, hs⟩
    · obtain ⟨r1, hr1, e1⟩ := up e hr
      obtain ⟨m, s1, hs1, hrs⟩ := h1.2.1 n r1 hr1
      obtain ⟨s, hs, e2⟩ := up (Inox.Equivalent.eqv_symm e') hs1
      exact ⟨m, s, hs, _, _, hrs, e1, Inox.Equivalent.eqv_symm e2, ty ha hx hr, ty ha' hy hs⟩
    · obtain ⟨s1, hs1, e1⟩ := up e' hs
      obtain ⟨n, r1, hr1, hrs⟩ := h1.2.2 m s1 hs1
      obtain ⟨r, hr, e2⟩ := up (Inox.Equivalent.eqv_symm e) hr1
      exact ⟨n, r, hr, _, _, hrs, Inox.Equivalent.eqv_symm e2, e1, ty ha hx hr, ty ha' hy hs⟩
  case TupleType Ts =>
    obtain ⟨bs, bs', rfl, rfl, hl⟩ := perT_tuple.1 h
    obtain ⟨as, rfl, ta⟩ := tcv_tuple ha
    obtain ⟨as', rfl, ta'⟩ := tcv_tuple ha'
    obtain ⟨_, h1, e⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
    cases h1
    obtain ⟨_, h1, e'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
    cases h1
    simp only [PerF]
    exact ⟨as, as', rfl, rfl, key hl e e' ta ta'⟩
  case ADTType s tps =>
    simp only [PerF]
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
    · obtain ⟨-, c, bs, bs', Fs, rfl, rfl, hF, hl⟩ := (perT_adt hf).1 h
      obtain ⟨c1, as, Fs1, rfl, hF1, ta⟩ := tcv_adt ha
      obtain ⟨c2, as', Fs2, rfl, hF2, ta'⟩ := tcv_adt ha'
      obtain ⟨_, h1, e⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      simp only [Value.ADTV.injEq, true_and] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨_, h2, e'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      simp only [Value.ADTV.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [hF] at hF1 hF2
      cases hF1; cases hF2
      exact .inr ⟨rfl, _, _, _, _, rfl, rfl, hF, key hl e e' ta ta'⟩
    · have h := (perT_fo_iff hf (fun _ h => by cases h)).1 h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf) e).trans
        h.2.2).trans (canonD_ev (foVal_of_tcv ha' hf) e').symm⟩
  case MapType K V =>
    simp only [PerF]
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V)
    · obtain ⟨-, hK, kb, tb, bs, db, kb', tb', bs', db', rfl, rfl, hd, -, hc⟩ := (perT_map hf).1 h
      obtain ⟨ka, ta, as, da, rfl, hxa, hda, hoa⟩ := tcv_map ha
      obtain ⟨ka', ta', as', da', rfl, hxa', hda', hoa'⟩ := tcv_map ha'
      obtain ⟨_, _, _, _, e1, hxb, hdb, -⟩ := tcv_map (perT_tcv _ _ _ h)
      cases e1
      obtain ⟨_, _, _, _, e1, hxb', hdb', -⟩ := tcv_map (perT_tcv _ _ _ (perT_symm _ _ _ h))
      cases e1
      obtain ⟨_, _, _, _, e1, -, -, hm, hed⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      cases e1
      obtain ⟨_, _, _, _, e1, -, -, hm', hed'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      cases e1
      exact .inr ⟨rfl, hK, ka, ta, as, da, ka', ta', as', da', rfl, rfl,
        ⟨db, db', hd, hed, hed', hda, hda'⟩, ⟨⟨hoa.1, hoa'.1⟩, hoa.2, hoa'.2⟩, fun κ =>
        relC_comp (R1 := fun T x y => ∃ b, (TCV O P T x ∧ TCV O P T b ∧ Inox.Equivalent.EV x b) ∧
            PerS O P T b y)
          (R2 := fun T y z => TCV O P T z ∧ TCV O P T y ∧ Inox.Equivalent.EV z y)
          (fun _ y _ ⟨b, e1, p⟩ e2 => ⟨b, y, p, e1.2.2, e2.2.2, e1.1, e2.1⟩)
          ⟨db, ⟨hda, hdb, hed⟩, hd⟩ ⟨hda', hdb', hed'⟩
          (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hK
          (relC_comp (R1 := fun T x y => TCV O P T x ∧ TCV O P T y ∧ Inox.Equivalent.EV x y)
            (R2 := PerS O P) (fun _ b _ e1 p => ⟨b, e1, p⟩) ⟨hda, hdb, hed⟩ hd
            (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hK
            (.inl (relM_cls κ (em_rel hK hxa hxb hm))) (hc κ))
          (relC_symm (fun _ _ h => h) (.inl (relM_cls κ (em_rel hK hxa' hxb' hm'))))⟩
    · have h := (perT_fo_iff hf (fun _ h => by cases h)).1 h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf) e).trans
        h.2.2).trans (canonD_ev (foVal_of_tcv ha' hf) e').symm⟩
  all_goals
    have h := (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)).1 h
    simp only [PerF]
    exact ⟨h.1, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha h.1) e).trans h.2.2.2).trans
      (canonD_ev (foVal_of_tcv ha' h.1) e').symm⟩

/-! ## The check -/

/-- An expression of `sameB` has values of one class in environments of one class. -/
theorem evalSame_of_check [ByResults] (on : ByResults.on) (hO : O.Sound) (hTW : O.TypingWF P)
    (hA : AdmitsSame O P GT) (hGT : GTOk P GT) {Γ : List (Id × Ty)} {e : Expr} {U : Ty}
    (hT : tcE (pCs P) (pSs P) GT [] Γ e = some U) (h : sameB P GT Γ e = true) : EvalSame O P Γ e U := by
  simp only [sameB, hT, Bool.and_eq_true] at h
  obtain ⟨h, hU⟩ := h
  have hRuns := runs_of_sound (P := P) hO hTW
  have hB' : ∀ {vs e}, CtxBound Γ vs (.Lambda [] e) → CtxBound Γ vs e := fun h x hx =>
    h x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hev : ∀ {tys tys' : List TypeBinding} {vs : List Binding} {e e' : Expr} {n : Int} {v : Value},
      Inox.Equivalent.EV (.ClosureV [] e (.Env tys vs)) (.ClosureV [] e' (.Env tys' vs)) →
      eval O P true n (.Env tys vs) e = .Ok v →
      ∃ m v', eval O P true m (.Env tys' vs) e' = .Ok v' ∧ Inox.Equivalent.EV v v' := by
    intro tys tys' vs e e' n v hc hv
    have h1 : apply O P true (max n 0 + 1) (.ClosureV [] e (.Env tys vs)) [] = .Ok v := by
      rw [apply.eq_def]
      simp only [param_ids, bind_all, append_env]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      exact eval_up (evalOk_of_sound hO) (by omega) hv
    obtain ⟨v', h2, he⟩ := (hRuns.ev hc (Inox.Equivalent.values_refl' [])).ok h1
    rw [apply.eq_def] at h2
    simp only [param_ids, bind_all, append_env] at h2
    split at h2
    · cases h2
    · exact ⟨_, v', h2, he⟩
  -- the values of the expression itself, which binds no types
  have hS : ∀ {vs1 vs2 : List Binding}, CtxBound Γ vs1 (.Lambda [] e) → CtxBound Γ vs2 (.Lambda [] e) →
      EnvRel (PerS O P) Γ vs1 vs2 → ∀ {n v}, eval O P true n (.Env [] vs1) e = .Ok v →
      ∃ m v', eval O P true m (.Env [] vs2) e = .Ok v' ∧ PerS O P (erase U) v v' := by
    intro vs1 vs2 b1 b2 hP n v hv
    obtain ⟨N, v1, hr, hN⟩ := per_levels hO hGT hRuns.mono hA sameLevels sameLevels (Nat.le_refl _) n []
      Γ e U [] vs1 vs2 hT (tenv_of_vals (hP.mono fun T a b h => trq_of_perS h)) tyAgree_nil
      ⟨hB' b1, hB' b2⟩ h v hv
    exact ⟨N, v1, hN N (Int.le_refl _), (trq_iff_per _ hU _ _).1 hr⟩
  intro GT1 σ tys e1 vs1 vs2 hGT1 hag hT1 hc b0 b1 b2 hE
  have hP : EnvRel (PerS O P) Γ vs1 vs2 := hE.mono fun T a b h => (csame_iff_per on hO hTW).1 h
  have hTE : TEnvp (fnSpec O P) Γ vs1 vs2 := tenv_of_vals (hP.mono fun T a b h => trq_of_perS h)
  refine ⟨fun n v hv => ?_, fun n v hv => ?_⟩
  · obtain ⟨n0, v0, h0, e0⟩ := hev hc hv
    obtain ⟨m, v', hv', hr⟩ := hS b1 b2 hP h0
    refine ⟨m, v', hv', (csame_iff_per on hO hTW).2 (per_ev_ends hRuns hA _ hr e0
      (Inox.Equivalent.eqv_refl _) ?_ (perT_tcv _ _ _ (perT_symm _ _ _ hr)))⟩
    exact eval_with_tcv hO O.answer hGT1 hT1 (ctxV_of_tenvp hTE) (hB' b0) hag
      (by rw [eval_with_answer]; exact hv)
  · obtain ⟨n0, v0, h0, -⟩ := hS b2 b1 (fun x T hx => (hP x T hx).imp
      (fun ⟨a, a', h1, h2, h3⟩ => ⟨a', a, h2, h1, perT_symm _ _ _ h3⟩) And.symm) hv
    obtain ⟨m, v', hv', -⟩ := hev (Inox.Equivalent.eqv_symm hc) h0
    exact ⟨m, v', hv'⟩

end Inox.Joined
