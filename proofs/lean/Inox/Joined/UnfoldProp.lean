/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LevelsMatch
public import Inox.Alpha
public import Inox.InstSubst
public import Inox.Joined.Never
public import Inox.PairTrans
public import Inox.Joined.DeepSteps
public import Inox.Steps.Apply
import all Inox.FEval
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
# Unfolding calls of propositions

A proposition may call a function whose body is a proposition, at type arguments. Its closures keep the
type arguments apart from the body, so the value of the call is not that of the body at the type
arguments, but both hold and fail alike (`unfoldAt_tr`), since they match (`pair_expr`). So do
propositions that differ in the names of the variables that they bind, and in names that lets give to
variables (`alphaLets_tr`). This is so at each level of the truth of quantifiers (`FMono.Lv`), so that
these are steps of the propositions in bodies too (`matchCheckIn_sim`).
-/

namespace Inox.TypeSubst

open Inox.Semantics Inox.Equivalent

/-- What a call at the types `Us` binds a type parameter to. -/
theorem lookup_bind_types_zip {env : List TypeBinding} : ∀ (ids : List Id) (Us : List Ty) {x : Id} {U : Ty},
    (ids.zip Us).lookup x = some U →
      ∃ a, lookup_type (bind_types ids Us env) x = some (.TypeBinding a U env) ∧ U ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ids, V :: Us, x, U, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    simp only [bind_types, lookup_type]
    by_cases hxy : x = y
    · subst hxy
      simp only [BEq.rfl, Option.some.injEq] at h
      subst h
      exact ⟨x, by simp, List.mem_cons_self⟩
    · have : (x == y) = false := by simpa using hxy
      rw [this] at h
      obtain ⟨a, h1, h2⟩ := lookup_bind_types_zip ids Us h
      exact ⟨a, by simp only [hxy, dite_false]; exact h1, List.mem_cons_of_mem _ h2⟩

/-- The type parameters `ids` of a function called at the types `Us`, which read no variable and
aren't themselves type parameters that the caller binds, are these types in the environment of the
caller. -/
theorem tsubOn_bind {env : List TypeBinding} (ids : List Id) (Us : List Ty)
    (hc : ∀ U ∈ Us, pair_type env env [] U U = some []) (hb : ∀ U ∈ Us, bound env U = false) :
    TSubOn (fun a => ((ids.zip Us).lookup a).isSome) (fun a => (ids.zip Us).lookup a) (bind_types ids Us env) env := by
  intro x hx
  cases hz : (ids.zip Us).lookup x with
  | none => simp [hz] at hx
  | some U =>
    obtain ⟨a, hl, hU⟩ := lookup_bind_types_zip (env := env) ids Us hz
    rw [Equivalent.pair_type_bound _ hl hl, hc U hU]
    simp only [dsubst, hz]
    rw [Equivalent.pair_type_unfold, ite_eq_left (Equivalent.bound_iff.2 ⟨_, _, _, hl⟩), hb U hU]
    simp only [Bool.false_eq_true, ite_false]
    rw [Equivalent.unfold_left_eq, hl]
    dsimp only
    rw [hc U hU]
    rfl

end Inox.TypeSubst

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Equivalent Inox.QEquiv Inox.FMono Inox.Lowered

/-- The variable that the names `ρ` stand for. -/
def nameOf (ρ : List (Id × Id)) (x : Id) : Id := (ρ.lookup x).getD x

/-- Whether `t'` is `t` up to the names of the variables that they bind, and up to the lets of variables
around `t`, whose names are in `ρ`. -/
def alphaLets (ρ : List (Id × Id)) (t t' : Expr) : Bool :=
  (match Inox.Alpha.pairE 1000 [] t t' with
    | some prs => prs.all fun | .IdPair x y => nameOf ρ x == y
    | none => false) ||
  match t with
  | .Let x (.Variable y) e => alphaLets ((x, nameOf ρ y) :: ρ) e t'
  | _ => false

/-- The call `t` as the body of its function, at the type arguments and under lets of the parameters. -/
def unfoldAt (fns : List FunDef) (t : Expr) : Option Expr :=
  match t with
  | .FunctionInvocation f tps args =>
    match lookup_fun fns f with
    | .Ok (.FunDef _ tparams ids _ _ body) =>
      let q := Inox.TypeSubst.esubst (fun a => (tparams.zip tps).lookup a) body
      if (tps.all fun T => match Inox.Alpha.pairT 1000 [] T T with | some [] => true | _ => false) &&
          argsApart ids args && (fvE q).all (fun x => ids.contains x) then some (letArgs ids args q)
      else none
    | _ => none
  | _ => none

/-- Whether the call `t` is at types that aren't type parameters themselves, of a function whose body
mentions no other type parameters than its own: it is then the body at these types where the caller
binds type parameters too. -/
def closedCall (fns : List FunDef) (t : Expr) : Bool :=
  match t with
  | .FunctionInvocation f tps _ =>
    match lookup_fun fns f with
    | .Ok (.FunDef _ tparams _ _ _ body) =>
      tps.all (fun T => match T with | .TypeParameter _ => false | _ => true) &&
        exprEq 1000 (Inox.TypeSubst.esubst (Inox.TypeSubst.outS fun a => ((tparams.zip tps).lookup a).isSome) body) body
    | _ => false
  | _ => false

/-- Whether the lets of variables around `t` are of variables that have values: those of `B`, or that
such a let binds. -/
def letsBound (B : List Id) (t : Expr) : Bool :=
  match t with
  | .Let x (.Variable y) e => B.contains y && letsBound (x :: B) e
  | _ => true

section
variable {A : Asm} {O : Oracle} {P : Program}

/-- Expressions that match, with each free variable matched with itself, hold or fail alike. -/
theorem tr_match (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {ta tb : List TypeBinding} {bs : List Binding} {p q : Expr} {prs : List IdPair}
    (h : pair_expr ta tb [] p q = some prs) (hd : ∀ x y, IdPair.IdPair x y ∈ prs → x = y) {r : Bool} :
    Tr A O P (.Env ta bs) p r ↔ Tr A O P (.Env tb bs) q r := by
  have key : ∀ {ta tb : List TypeBinding} {p q : Expr} {prs : List IdPair},
      pair_expr ta tb [] p q = some prs → (∀ x y, IdPair.IdPair x y ∈ prs → x = y) →
      Tr A O P (.Env ta bs) p r → Tr A O P (.Env tb bs) q r := fun h hd ⟨m, hm⟩ => by
    refine ⟨m, ?_⟩
    obtain ⟨_, hs, rfl⟩ := (hL.matching hO hR hTW (v1 := bs) (v2 := bs) ⟨_, h, fun x y qs hq hm => by
      simp only [pair_var, Option.some.injEq] at hq
      subst hq
      obtain rfl := hd _ _ (hm _ (List.mem_singleton.mpr rfl))
      exact Equivalent.lookup_refl _ _ fun v _ => Equivalent.eqv_refl v⟩ m).2.ok hm
    exact hs
  refine ⟨key h hd, fun hq => ?_⟩
  obtain ⟨prs', hp, hs⟩ := Inox.PairTrans.sw_expr [] p q prs h
  exact key hp (fun x y hm => (hd _ _ (hs x y hm)).symm) hq

/-- A let of a variable that has a value holds or fails as its body does with the value. -/
theorem tr_let_var (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {tys : List TypeBinding} {bs : List Binding}
    {x y : Id} {e : Expr} {w : Value} (hy : lookup_var bs y = .Ok w) {r : Bool} :
    Tr A O P (.Env tys bs) (.Let x (.Variable y) e) r ↔ Tr A O P (.Env tys (.Binding x w :: bs)) e r :=
  ⟨tr_of_vals hO hA fun n v hv => ⟨n, by simpa only [fevalA, env_vars, hy, env_bind] using hv⟩,
    tr_of_vals hO hA fun n v hv => ⟨n, by simpa only [fevalA, env_vars, hy, env_bind] using hv⟩⟩

/-- Propositions that match up to the lets of variables hold or fail alike, the first one where the
second one does if the lets are of variables that have values. -/
theorem alphaLets_tr (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {tys : List TypeBinding} {vs : List Binding} {t' : Expr} {r : Bool} :
    ∀ (t : Expr) (ρ : List (Id × Id)) (bs : List Binding),
      alphaLets ρ t t' = true → (∀ x, lookup_var bs x = lookup_var vs (nameOf ρ x)) →
      (Tr A O P (.Env tys bs) t r → Tr A O P (.Env tys vs) t' r) ∧
      ∀ B, letsBound B t = true → (∀ y ∈ B, ∃ w, lookup_var bs y = .Ok w) →
        Tr A O P (.Env tys vs) t' r → Tr A O P (.Env tys bs) t r
  | t, ρ, bs, h, hb => by
    have hA := hL.local hO
    unfold alphaLets at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · split at h
      · next prs hprs =>
        have hp := (Inox.Alpha.pair_ok (tys := tys) 1000).1 _ _ _ _ hprs
        have hn : ∀ x y, IdPair.IdPair x y ∈ prs → nameOf ρ x = y := fun x y hm => by
          simpa using List.all_eq_true.mp h _ hm
        have hl : ∀ x, equiv_lookup x bs (nameOf ρ x) vs = true ∧ equiv_lookup (nameOf ρ x) vs x bs = true :=
          fun x => by
            have := Equivalent.lookup_refl vs (nameOf ρ x) fun v _ => Equivalent.eqv_refl v
            rw [lookup_eq] at this ⊢
            rw [lookup_eq, hb x]
            exact ⟨this, this⟩
        refine ⟨fun ⟨m, hm⟩ => ⟨m, ?_⟩, fun _ _ _ ⟨m, hm⟩ => ⟨m, ?_⟩⟩
        · obtain ⟨_, hs, rfl⟩ := (hL.matching hO hR hTW (v1 := bs) (v2 := vs) ⟨_, hp, fun x y qs hq hm => by
            simp only [pair_var, Option.some.injEq] at hq
            subst hq
            obtain rfl := hn _ _ (hm _ (List.mem_singleton.mpr rfl))
            exact (hl x).1⟩ m).2.ok hm
          exact hs
        · obtain ⟨prs', hp', hs'⟩ := Inox.PairTrans.sw_expr [] t t' prs hp
          change pair_expr tys tys [] t' t = some prs' at hp'
          obtain ⟨_, hs, rfl⟩ := (hL.matching hO hR hTW (v1 := vs) (v2 := bs) ⟨_, hp', fun x y qs hq hm => by
            simp only [pair_var, Option.some.injEq] at hq
            subst hq
            obtain rfl := hn _ _ (hs' _ _ (hm _ (List.mem_singleton.mpr rfl)))
            exact (hl y).2⟩ m).2.ok hm
          exact hs
      · cases h
    · split at h
      · next x y e _ =>
        have step : ∀ w, lookup_var bs y = .Ok w → ∀ z,
            lookup_var (.Binding x w :: bs) z = lookup_var vs (nameOf ((x, nameOf ρ y) :: ρ) z) := by
          intro w hy z
          by_cases hz : z = x
          · subst hz
            simp only [nameOf, List.lookup_cons, BEq.rfl, Option.getD_some, lookup_var, dite_true]
            rw [← hy]; exact hb y
          · simp only [nameOf, List.lookup_cons, show (z == x) = false by simpa using hz, lookup_var, hz,
              dite_false]
            exact hb z
        constructor
        · intro ht
          obtain ⟨n, v, hv⟩ := tr_val ht
          cases hy : lookup_var bs y with
          | Ok w => exact (alphaLets_tr hO hR hTW hL e _ _ h (step w hy)).1 ((tr_let_var hO hA hy).1 ht)
          | Stuck => simp [fevalA, env_vars, hy] at hv
          | OutOfFuel => simp [fevalA, env_vars, hy] at hv
        · intro B hB hBv ht
          rw [letsBound, Bool.and_eq_true] at hB
          obtain ⟨w, hy⟩ := hBv y (by simpa using hB.1)
          refine (tr_let_var hO hA hy).2 ((alphaLets_tr hO hR hTW hL e _ _ h (step w hy)).2 _ hB.2 ?_ ht)
          intro z hz
          by_cases hzx : z = x
          · subst hzx; exact ⟨w, by simp [lookup_var]⟩
          · obtain ⟨u, hu⟩ := hBv z ((List.mem_cons.mp hz).resolve_left hzx)
            exact ⟨u, by simpa [lookup_var, hzx] using hu⟩
      · cases h

/-- What `unfoldAt` has read, of a call in an environment of no type parameters or of `closedCall`. -/
theorem unfoldAt_spec {tys : List TypeBinding} {t q' : Expr} (h : unfoldAt (pFs P) t = some q')
    (hcl : tys = [] ∨ closedCall (pFs P) t = true) :
    ∃ f tps args g tparams ids pts U body q, t = .FunctionInvocation f tps args ∧
      lookup_fun (pFs P) f = .Ok (.FunDef g tparams ids pts U body) ∧ q' = letArgs ids args q ∧
      argsApart ids args = true ∧ ((fvE q).all fun x => ids.contains x) = true ∧
      ∃ prs, pair_expr (bind_types tparams tps tys) tys [] body q = some prs ∧
        ∀ x y, IdPair.IdPair x y ∈ prs → x = y := by
  unfold unfoldAt at h
  split at h
  · next f tps args =>
    split at h
    · next g tparams ids pts U body hf =>
      dsimp only at h
      split at h
      · next hc =>
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        obtain ⟨⟨hc, ha⟩, hb⟩ := hc
        cases h
        refine ⟨f, tps, args, g, tparams, ids, pts, U, body, _, rfl, hf, rfl, ha, hb, ?_⟩
        have hc' : ∀ tys, ∀ U ∈ tps, pair_type tys tys [] U U = some [] := fun tys U hU => by
          have := List.all_eq_true.mp hc U hU
          split at this
          · next hp => exact (Inox.Alpha.pair_ok 1000).2 _ _ _ _ hp
          · cases this
        obtain ⟨prs, hx, dx⟩ := Equivalent.refl_expr (Equivalent.TEq.self (bind_types tparams tps tys))
          Equivalent.Diag.nil body
        refine ⟨prs, ?_, dx⟩
        rcases hcl with rfl | hcl
        · have hS := Inox.TypeSubst.tsub_of_erc
            (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps (hc' []))
          rw [show Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) =
            fun a => (tparams.zip tps).lookup a from
              funext (Inox.TypeSubst.bindS_bind_types_lookup tparams tps)] at hS
          exact (Inox.TypeSubst.pair_esubst hS [] body).trans hx
        · simp only [closedCall, hf, Bool.and_eq_true, List.all_eq_true] at hcl
          refine ((Inox.TypeSubst.inst_all (Inox.TypeSubst.tsubOn_bind tparams tps (hc' tys) fun U hU => ?_) _).1 body
            (Nat.lt_succ_self _) (exprEq_eq _ _ _ hcl.2) []).trans hx
          have := hcl.1 U hU
          cases U <;> first | (cases this; done) | exact Equivalent.not_bound (by simp)
      · cases h
    · cases h
  · cases h

/-- **A call holds or fails as the body of its function does.** -/
theorem unfoldAt_tr (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A) {t q' : Expr}
    (h : unfoldAt (pFs P) t = some q') {tys : List TypeBinding} (hcl : tys = [] ∨ closedCall (pFs P) t = true)
    {vs : List Binding} {r : Bool} : Tr A O P (.Env tys vs) t r ↔ Tr A O P (.Env tys vs) q' r := by
  have hA := hL.local hO
  obtain ⟨f, tps, args, g, tparams, ids, pts, U, body, q, rfl, hf, rfl, ha, hb, prs, hp, hd⟩ :=
    unfoldAt_spec h hcl
  have hl := fun k => letArgs_eval (As := A) (O := O) (P := P) (k := k) (tys := tys)
    (vs := vs) (b := q) (vs' := vs) hA ha fun _ _ _ _ => rfl
  have up : ∀ {n m : Int} {e : Expr} {env : Env} {v : Value}, n ≤ m → fevalA A noGraph O P n env e = .Ok v →
      fevalA A noGraph O P m env e = .Ok v := fun hnm h =>
    (feval_mono_allA hO (Asm.Le.refl A) hnm _ _).ok h
  have upL : ∀ {n m : Int} {xs : List Value}, n ≤ m → feval_listA A noGraph O P n (.Env tys vs) args = .Ok xs →
      feval_listA A noGraph O P m (.Env tys vs) args = .Ok xs := fun hnm h =>
    (le_list fun e _ => feval_mono_allA hO (Asm.Le.refl A) hnm e _).ok h
  have call : ∀ k, fevalA A noGraph O P k (.Env tys vs) (.FunctionInvocation f tps args) =
      match feval_listA A noGraph O P k (.Env tys vs) args with
      | .Ok xs => if k ≤ 0 then .OutOfFuel else match bind_all ids xs with
        | .Ok bs => fevalA A noGraph O P (k - 1) (.Env (bind_types tparams tps tys) bs) body
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := fun k => by
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    simp only [pFs] at hf
    simp only [fevalA, env_types]
    cases feval_listA A noGraph O (.Program fs cs ss is eqs ft) k (.Env tys vs) args with
    | Ok xs => dsimp only; unfold fcallA; simp only [hf]; rfl
    | Stuck => rfl
    | OutOfFuel => rfl
  -- Where the arguments have values, the call, the body and the lets hold or fail alike.
  have key : ∀ n xs bs, feval_listA A noGraph O P n (.Env tys vs) args = .Ok xs → bind_all ids xs = .Ok bs →
      (Tr A O P (.Env tys vs) (.FunctionInvocation f tps args) r ↔
        Tr A O P (.Env tys vs) (letArgs ids args q) r) := fun n xs bs hxs hbs => by
    have h1 : Tr A O P (.Env tys vs) (.FunctionInvocation f tps args) r ↔
        Tr A O P (.Env (bind_types tparams tps tys) bs) body r := by
      refine ⟨tr_of_vals hO hA fun m v hv => ⟨max n m - 1, ?_⟩,
        tr_of_vals hO hA fun m v hv => ⟨max (max n (m + 1)) 1, ?_⟩⟩
      · have hv := up (Int.le_max_right n m) hv
        rw [call, upL (Int.le_max_left n m) hxs] at hv
        dsimp only at hv
        split at hv
        · cases hv
        · rwa [hbs] at hv
      · rw [call, upL (by omega) hxs]
        dsimp only
        rw [ite_eq_right (by omega), hbs]
        exact up (by omega) hv
    have h2 : ∀ k, n ≤ k → fevalA A noGraph O P k (.Env tys vs) (letArgs ids args q) =
        fevalA A noGraph O P k (.Env tys bs) q := fun k hk => by
      have := hl k
      rw [upL hk hxs] at this
      obtain ⟨bs', vs'', hbs', hz, hl⟩ := this
      rw [hbs] at hbs'
      cases hbs'
      rw [hl, unfold_env hA hbs hz hb]
    rw [h1, tr_match hO hR hTW hL hp hd]
    exact ⟨tr_of_vals hO hA fun m v hv => ⟨max n m, by rw [h2 _ (Int.le_max_left _ _)]; exact up (Int.le_max_right _ _) hv⟩,
      tr_of_vals hO hA fun m v hv => ⟨max n m, by rw [← h2 _ (Int.le_max_left _ _)]; exact up (Int.le_max_right _ _) hv⟩⟩
  constructor
  · intro ht
    obtain ⟨n, v, hv⟩ := tr_val ht
    have hv' := hv
    rw [call] at hv'
    split at hv'
    · next xs hxs =>
      split at hv'
      · cases hv'
      · split at hv'
        · next bs hbs => exact (key n xs bs hxs hbs).1 ht
        · cases hv'
        · cases hv'
    · cases hv'
    · cases hv'
  · intro ht
    obtain ⟨n, v, hv⟩ := tr_val ht
    have := hl n
    cases hxs : feval_listA A noGraph O P n (.Env tys vs) args with
    | Stuck => rw [hxs] at this; rw [this] at hv; cases hv
    | OutOfFuel => rw [hxs] at this; rw [this] at hv; cases hv
    | Ok xs =>
      rw [hxs] at this
      obtain ⟨bs, _, hbs, -, -⟩ := this
      exact (key n xs bs hxs hbs).2 ht

end

/-- Whether `t` and `t'` match, or one does with what the other unfolds to: up to the names of variables
and to lets of variables around `t`. -/
def matchCheck (fns : List FunDef) (t t' : Expr) : Bool :=
  alphaLets [] t t' || ((unfoldAt fns t).any fun q => alphaLets [] q t') ||
    (unfoldAt fns t').any fun q => alphaLets [] t q

/-- Whether `matchCheck` holds in environments that bind type parameters too, and both ways if `part`,
where the variables `B` have values. -/
def matchCheckIn (fns : List FunDef) (B : List Id) (part : Bool) (t t' : Expr) : Bool :=
  alphaLets [] t t' && (!part || letsBound B t) ||
  ((unfoldAt fns t).any fun q => closedCall fns t && alphaLets [] q t' && (!part || letsBound B q)) ||
    (unfoldAt fns t').any fun q => closedCall fns t' && alphaLets [] t q && (!part || letsBound B t)

section
variable {A : Asm} {O : Oracle} {P : Program}

/-- The result of `matchCheck` holds and fails where the proposition does. -/
theorem matchCheck_truth (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P)
    {t t' : Expr} (h : matchCheck (pFs P) t t' = true) {vs : List Binding} {n : Int} {r : Bool}
    (ht : ftruth noGraph O P n (.Env [] vs) t = .Ok r) : ∃ m, ftruth noGraph O P m (.Env [] vs) t' = .Ok r := by
  have hL : Lv noGraph O P (asmC noGraph O P) := Lv.asmC hO
  have al := fun t t' (h : alphaLets [] t t' = true) =>
    (alphaLets_tr hO hR hTW.toAnswered hL (tys := []) (vs := vs) (r := r) t [] vs h fun _ => rfl).1
  have un := fun t q (h : unfoldAt (pFs P) t = some q) =>
    unfoldAt_tr hO hR hTW.toAnswered hL (r := r) (vs := vs) h (.inl rfl)
  replace ht : Tr (asmC noGraph O P) O P (.Env [] vs) t r := ⟨n, ht⟩
  show Tr (asmC noGraph O P) O P (.Env [] vs) t' r
  simp only [matchCheck, Bool.or_eq_true, Option.any_eq_true] at h
  rcases h with (h | ⟨q, hq, h⟩) | ⟨q, hq, h⟩
  · exact al _ _ h ht
  · exact al _ _ h ((un _ _ hq).1 ht)
  · exact (un _ _ hq).2 (al _ _ h ht)

/-- **The result of `matchCheckIn` holds and fails where the proposition does, at each level**, and
only there if `part`. -/
theorem matchCheckIn_sim (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {B : List Id} {part : Bool} {Fs : List Inox.Simplified.Fact} {t t' : Expr}
    (h : matchCheckIn (pFs P) B part t t' = true)
    (hB : ∀ y ∈ B, ∀ env, FHolds A O P Fs env → ∃ w, lookup_var (env_vars env) y = .Ok w) :
    Sim A O P part Fs t t' := by
  intro ⟨tys, vs⟩ hF r
  have al := fun t t' (h : alphaLets [] t t' = true) =>
    alphaLets_tr hO hR hTW hL (tys := tys) (vs := vs) (r := r) t [] vs h fun _ => rfl
  have bk := fun t t' (h : alphaLets [] t t' = true) (hp : part = true) (h2 : (!part || letsBound B t) = true) =>
    (al t t' h).2 B (by simpa [hp] using h2) fun y hy => hB y hy _ hF
  have un := fun t q (h : unfoldAt (pFs P) t = some q) hc =>
    unfoldAt_tr hO hR hTW hL (r := r) (tys := tys) (vs := vs) h (.inr hc)
  simp only [matchCheckIn, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h, h2⟩ | ⟨q, hq, ⟨hc, h⟩, h2⟩) | ⟨q, hq, ⟨hc, h⟩, h2⟩
  · exact ⟨(al _ _ h).1, fun hp => bk _ _ h hp (by simpa using h2)⟩
  · exact ⟨fun ht => (al _ _ h).1 ((un _ _ hq hc).1 ht),
      fun hp ht => (un _ _ hq hc).2 (bk _ _ h hp (by simpa using h2) ht)⟩
  · exact ⟨fun ht => (un _ _ hq hc).2 ((al _ _ h).1 ht),
      fun hp ht => bk _ _ h hp (by simpa using h2) ((un _ _ hq hc).1 ht)⟩

end

end Inox.Joined
