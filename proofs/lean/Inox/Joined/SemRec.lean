/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.RecValued
public import Inox.Joined.HasTypeTcv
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
# Recursive functions that always have a value at arguments that the semantics types

`recCallees` finds functions that have values at all arguments of their types, whose function values the checker
says nothing of. Where functions are total, a function value of a type of the semantics has a value at the
arguments of its type, so a recursive function that applies its parameters, or function values that these hold, has a value where the
semantics types its arguments. `semCallees` finds these functions, by the same induction: a recursive call is at an argument
that is below the parameter and at arguments that the semantics types too (`recS`). It also finds which have a value of the type
of their result for the semantics.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The type of the value of `e` for the semantics: that of the checker, `T`, where it is of `sh`, and `o` otherwise. -/
def tyOr (sh : Ty → Bool) (T o : Option Ty) : Option Ty :=
  match T with
  | some T => if sh T then some T else o
  | none => o

/-- The type of both. -/
def bothSame : Option Ty → Option Ty → Option Ty
  | some T, some U => if ebeq T U then some T else none
  | _, _ => none

/-- What is known where `R` says so of the expressions that the evaluation of `e` comes to first. -/
def Known.kids (K : Known) (sh : Ty → Bool) (ty : Expr → Option Ty) (R : Expr → Bool × Option Ty) (e : Expr) : Known :=
  let rs := (valKids e).map fun a => (a, R a)
  { K with
    vals := (rs.filter (·.2.1)).map (·.1) ++ K.vals
    tvals := (rs.filterMap fun r => (tyOr sh (if r.2.1 then ty r.1 else none) r.2.2).map (r.1, ·)) ++ K.tvals }

/-- Whether the expression has a value, and the type of this value for the semantics if one is found, where the
calls of `f` at the type arguments `θ` have values, of the type `u`, at arguments of the types `As` for the checker and the semantics
of which that of index `k` is `belowParam` the parameter. -/
def recS (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id) (θ As : List Ty) (u : Option Ty) (k : Nat) (i : Bool) (σ : List (Id × Ty)) :
    Nat → List (Id × Ty) → Known → List (Id × Bool) → List (Id × Ty) → Expr → Bool × Option Ty
  | 0, _, _, _, _, _ => (false, none)
  | n + 1, S, K, Ps, Γ, e =>
    let ty := tcE cs ss GT σ Γ
    let sh := shTy ss (shSorts cs ss) true fun _ => true
    let V := fun K a => recS fs cs ss GT f θ As u k i σ n S K Ps Γ a
    let B := fun K a => isTy .BooleanType (ty a) && (V K a).1
    match e with
    | .Let y v b =>
      let r := V K v
      match ty v with
      | some T => if r.1 then recS fs cs ss GT f θ As u k i σ n (letS y (tyOr sh (some T) r.2) S) (K.keep (· != y))
          (((belowParam i K Ps v).map (y, ·)).toList ++ Ps.filter (·.1 != y)) ((y, T) :: Γ) b else (false, none)
      | none => (false, none)
    | .IfExpr c a b =>
      if B K c then
        let r := V (K.assume true c) a
        let r' := V (K.assume false c) b
        (r.1 && r'.1, bothSame r.2 r'.2)
      else (false, none)
    | .And es => (inTurn B true K es, none)
    | .Or es => (inTurn B false K es, none)
    | .Implies a b => (B K a && B (K.assume true a) b, none)
    | e =>
      let self := match e with
        | .FunctionInvocation g tps es => g == f && ebeqs (erase_all (tps.map (esubst fun x => σ.lookup x))) θ &&
          es.all (fun a => (V K a).1) && (tcL cs ss GT σ Γ es).any (ebeqs As) &&
          allTys (semArgs sh (fun a => (V K a).2) es As) As &&
          (es[k]?).any (fun a => belowParam i K Ps a == some true)
        | _ => false
      if self then (true, u) else
        let K' := K.kids sh ty (V K) e
        (valuedS fs cs ss GT 1000 σ S K' Γ e, hasTyE fs cs ss GT 1000 σ S K' Γ e)

/-- The functions of the program, at the type arguments of `GT`, that aren't of `K` and have values at all arguments of
their types for the semantics where those of `K` do, by induction on one of these. -/
def semStep (K : Known) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : List ValuedCall :=
  GT.filterMap fun q => match q.1 with
    | .DefinedFun f => match lookup_fun fs f, findInst GT f q.2.1 with
      | .Ok (.FunDef _ tparams xs _ _ b), some (Ts, U) =>
        let Ts := erase_all Ts
        if !K.calls.any (fun w => w.fn == .DefinedFun f && ebeqs w.θ q.2.1) && xs.length == Ts.length && decide xs.Nodup then
          [some (erase U), none].findSome? fun u => if (List.range xs.length).any fun k => [false, true].any fun i =>
              let r := recS fs cs ss GT f q.2.1 Ts u k i (tparams.zip q.2.1) 1000 (xs.zip Ts) (K.inBody f tparams)
                ((xs[k]?).map (·, false)).toList (xs.zip Ts) b
              r.1 && u.all fun U => r.2.any (ebeq U)
            then some ⟨.DefinedFun f, q.2.1, Ts, u⟩ else none
        else none
      | _, _ => none
    | _ => none

/-- `K` with the functions of the program that have values at all arguments of their types for the semantics where those
of `K` do, by induction on one of these, those that others call first, `n` deep. -/
def semCallees (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : Nat → Known → Known
  | 0, K => K
  | n + 1, K =>
    let N := semStep K fs cs ss GT
    if N.isEmpty then K else semCallees fs cs ss GT n { K with calls := K.calls ++ N }

section
variable {O : Oracle} {P : Program}

theorem tyOr_ok {sh : Ty → Bool} {T o : Option Ty} {R : Ty → Prop} (h1 : ∀ U, T = some U → sh U = true → R U)
    (h2 : ∀ U, o = some U → R U) : ∀ U, tyOr sh T o = some U → R U := by
  intro U h
  unfold tyOr at h
  split at h
  · split at h
    · next hs => cases h; exact h1 _ rfl hs
    · exact h2 U h
  · exact h2 U h

theorem bothSame_some {T U : Option Ty} {V : Ty} (h : bothSame T U = some V) : T = some V ∧ U = some V := by
  unfold bothSame at h
  split at h
  · split at h
    · next hb => cases h; exact ⟨rfl, by rw [ebeq_sound hb]⟩
    · cases h
  · cases h

/-- Parameters bound to values of the types `Ts` for the semantics. -/
theorem semParams_typed : ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding}, bind_all ids xs = .Ok bs →
    List.Forall₂ (fun x T => O.has_type P (.Env [] []) x T = true) xs Ts → ∀ x T, (ids.zip Ts).lookup x = some T →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type P (.Env [] []) v T = true
  | [], _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, _, _, _, _, .nil, _, _, h => by simp at h
  | y :: ids, _, _, _, hb, .cons hv hx, x, T, h => by
    simp only [bind_all] at hb
    split at hb
    rotate_left
    · cases hb
    · cases hb
    next bs' hbs =>
    cases hb
    rw [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · next hxy => cases h; exact ⟨_, by simp [lookup_var, beq_iff_eq.mp hxy], hv⟩
    · next hxy =>
      obtain ⟨w, hw, hT⟩ := semParams_typed hbs hx x T h
      exact ⟨w, by simp [lookup_var, show x ≠ y by simpa using hxy, hw], hT⟩

/-- What `recS` finds: that the expression has a value, and one of the type for the semantics. -/
def RecSOk (O : Oracle) (P : Program) (env : Env) (e : Expr) (r : Bool × Option Ty) : Prop :=
  (r.1 = true → ∃ v m, eval O P true m env e = .Ok v) ∧
    ∀ T, r.2 = some T → ∃ v m, eval O P true m env e = .Ok v ∧ O.has_type P (.Env [] []) v T = true

theorem recOk_res {env : Env} {e : Expr} {r : Bool × Option Ty} (h : RecSOk O P env e r) (h1 : r.1 = true) {u : Option Ty}
    (hu : (u.all fun U => r.2.any (ebeq U)) = true) :
    ∃ v m, eval O P true m env e = .Ok v ∧ ∀ U, u = some U → O.has_type P (.Env [] []) v U = true := by
  cases u with
  | none =>
    obtain ⟨v, m, hm⟩ := h.1 h1
    exact ⟨v, m, hm, fun _ h => by cases h⟩
  | some U' =>
    simp only [Option.all_some, Option.any_eq_true] at hu
    obtain ⟨U'', hU, hb⟩ := hu
    obtain rfl := ebeq_sound hb
    obtain ⟨v, m, hm, hT⟩ := h.2 _ hU
    exact ⟨v, m, hm, fun _ h => by cases h; exact hT⟩

theorem recS_sound (hO : EvalOk O P) (hS0 : O.Sound ∧ O.TypingWF P ∧ TotalFns P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {f : Id} {θ As : List Ty} {u : Option Ty} {k : Nat} {i : Bool}
    {r : Nat} {σ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    (hf : ∀ (tps : List Ty) (xs : List Value), erase_all (tps.map (esubst fun x => σ.lookup x)) = θ → TCVLA (.none O) P As xs →
      List.Forall₂ (fun x T => O.has_type P (.Env [] []) x T = true) xs As → (∃ v, xs[k]? = some v ∧ rank i v < r) →
      ∃ n w, call O P true n f tps tys xs = .Ok w ∧ ∀ U, u = some U → O.has_type P (.Env [] []) w U = true) :
    ∀ (n : Nat) (S : List (Id × Ty)) (K : Known) (Ps : List (Id × Bool)) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding),
      CtxVA (.none O) P Γ vs → CtxBound Γ vs e →
      KnownV (.none O) O P tys K vs → TysV O P S vs → PartsV i r Ps vs →
      RecSOk O P (.Env tys vs) e (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ e) := by
  intro n
  induction n with
  | zero => intro S K Ps Γ e vs _ _ _ _ _; exact ⟨fun h => by simp [recS] at h, fun _ h => by simp [recS] at h⟩
  | succ n ih =>
    intro S K Ps Γ e vs hV hB hK hS hP
    have hTI : TysInv (.none O) P σ tys := .inl fun _ _ _ => trivial
    have hty : ∀ {a : Expr} {T : Ty} {v : Value} {m : Int}, CtxBound Γ vs a → tcE (pCs P) (pSs P) GT σ Γ a = some T →
        eval O P true m (.Env tys vs) a = .Ok v → TCVA (.none O) P T v := fun {a T v m} hB hT hv => by
      have := tcva_eval_sub hO.rest hO.call m hGT hT (lamsOk_none.root (Γ0 := []) (vs0 := vs) hTI) rooted_self hV hB hag v hv
      rwa [tcE_erased' hT] at this
    have hsh : ∀ {T : Ty} {v : Value}, shTy (pSs P) (shSorts (pCs P) (pSs P)) true (fun _ => true) T = true →
        TCVA (.none O) P T v → O.has_type P (.Env [] []) v T = true := fun {T v} hT hv =>
      (has_type_sh hS0.1 hS0.2.1 hS0.2.1 _ T v [] (Nat.lt_succ_self _) hT).mpr (tcv_valTy hv)
    have IH : ∀ {K : Known} {a : Expr}, KnownV (.none O) O P tys K vs → a ∈ valKids e →
        RecSOk O P (.Env tys vs) a (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ a) :=
      fun hK hk => ih _ _ _ _ _ _ hV (fun x hx => hB x (occurs_kid hk hx)) hK hS hP
    have IB : ∀ {K : Known} {a : Expr}, KnownV (.none O) O P tys K vs → a ∈ valKids e →
        (isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
          (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ a).1) = true →
        ∃ b m, eval O P true m (.Env tys vs) a = .Ok (.BoolV b) := fun {K a} hK hk h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, m, hv⟩ := (IH hK hk).1 h2
      exact val_bool (A := .none O) (P := P) (GT := GT) (σ := σ) (Γ := Γ) h1
        ⟨v, ⟨m, hv⟩, fun T hT => hty (fun x hx => hB x (occurs_kid hk hx)) hT hv⟩
    have hK' : KnownV (.none O) O P tys (K.kids (shTy (pSs P) (shSorts (pCs P) (pSs P)) true fun _ => true)
        (tcE (pCs P) (pSs P) GT σ Γ) (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ) e) vs :=
        ⟨hK.funs, fun a ha => (List.mem_append.mp ha).elim (fun ha => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            obtain ⟨hp, h⟩ := List.mem_filter.mp hp
            obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hp
            exact (IH hK ha').1 h) (hK.vals a), hK.trues, hK.lams, hK.calls,
          fun p hp => (List.mem_append.mp hp).elim (fun hp => by
            obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
            obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp he
            refine tyOr_ok (R := fun U => ∃ v m, eval O P true m (.Env tys vs) a = .Ok v ∧
              O.has_type P (.Env [] []) v U = true) (fun U h hs => ?_) (IH hK ha).2 T hT
            split at h
            · next hr =>
              obtain ⟨v, m, hv⟩ := (IH hK ha).1 hr
              exact ⟨v, m, hv, hsh hs (hty (fun x hx => hB x (occurs_kid ha hx)) h hv)⟩
            · cases h) (hK.tvals p)⟩
    have fin : RecSOk O P (.Env tys vs) e
        (valuedS (pFs P) (pCs P) (pSs P) GT 1000 σ S (K.kids (shTy (pSs P) (shSorts (pCs P) (pSs P)) true fun _ => true)
          (tcE (pCs P) (pSs P) GT σ Γ) (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ) e) Γ e,
        hasTyE (pFs P) (pCs P) (pSs P) GT 1000 σ S (K.kids (shTy (pSs P) (shSorts (pCs P) (pSs P)) true fun _ => true)
          (tcE (pCs P) (pSs P) GT σ Γ) (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ) e) Γ e) := by
      refine ⟨fun h => ?_, fun T h => ?_⟩
      · obtain ⟨v, ⟨m, hm⟩, -⟩ := valuedS_sound (A := .none O) hO hGT 1000 hag hTI _ _ Γ _ vs h
          (lamsOk_none.root (Γ0 := []) (vs0 := vs) hTI) rooted_self hV hB hK' hS
        exact ⟨v, m, hm⟩
      · exact hasTyE_sound (A := .none O) hO hGT 1000 hag hTI _ _ Γ _ vs h
          (lamsOk_none.root (Γ0 := []) (vs0 := vs) hTI) rooted_self hV hB hK' hS
    unfold recS
    dsimp only
    split
    · next y v b =>
      split
      rotate_left
      · exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
      next T hT =>
      split
      rotate_left
      · exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
      next hr =>
      have hBv : CtxBound Γ vs v := fun x hx => hB x (by simp [occurs_free, hx])
      obtain ⟨h1, h2⟩ := ih S K Ps Γ v vs hV hBv hK hS hP
      obtain ⟨w, m, hm⟩ := h1 hr
      have hw := hty hBv hT hm
      obtain ⟨h3, h4⟩ := ih (letS y (tyOr (shTy (pSs P) (shSorts (pCs P) (pSs P)) true fun _ => true) (some T)
          (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ v).2) S) (K.keep (· != y))
        (((belowParam i K Ps v).map (y, ·)).toList ++ Ps.filter (·.1 != y)) ((y, T) :: Γ) b (.Binding y w :: vs)
        (ctxV_cons hV y (by rw [tcE_erased' hT]; exact hw))
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w)
        (knownV_keep hK fun x hx => by
          have hxy : x ≠ y := by simpa using hx
          simp [lookup_var, hxy])
        (by
          unfold letS
          split
          · next U hU =>
            have hwT : O.has_type P (.Env [] []) w U = true :=
              tyOr_ok (R := fun U => O.has_type P (.Env [] []) w U = true) (fun U h hs => by cases h; exact hsh hs hw)
                (fun U h => by
                  obtain ⟨w', m', hm', hw'⟩ := h2 U h
                  have h1 := eval_up hO (le_max_left m m') hm
                  rw [eval_up hO (le_max_right m m') hm'] at h1
                  cases h1; exact hw') U hU
            refine ⟨fun _ => hS0, fun x U' hx => ?_⟩
            by_cases hxy : x = y
            · subst hxy
              simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hx
              subst hx
              exact ⟨w, by simp [lookup_var], hwT⟩
            · have hb : (x == y) = false := by simpa using hxy
              rw [List.lookup_cons, hb] at hx
              obtain ⟨-, h2⟩ := lookup_filter_some (q := fun z => z != y) hx
              obtain ⟨v, hv, ht⟩ := hS.2 x U' h2
              exact ⟨v, by simp [lookup_var, hxy, hv], ht⟩
          · exact tysV_filter (q := fun x => x != y) hS fun x hx => by
              have hxy : x ≠ y := by simpa using hx
              simp [lookup_var, hxy])
        (partsV_let hK hP hm)
      have hl : ∀ {l : Int} {r' : Value}, eval O P true l (.Env tys (.Binding y w :: vs)) b = .Ok r' →
          eval O P true (max m l) (.Env tys vs) (.Let y v b) = .Ok r' := fun {l r'} hl => by
        rw [eval, eval_up hO (le_max_left m l) hm]
        exact eval_up hO (le_max_right m l) hl
      exact ⟨fun h => by obtain ⟨r', l, h⟩ := h3 h; exact ⟨r', _, hl h⟩,
        fun U h => by obtain ⟨r', l, h, hT⟩ := h4 U h; exact ⟨r', _, hl h, hT⟩⟩
    · next c t f' =>
      split
      rotate_left
      · exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
      next hc =>
      obtain ⟨b, m, hm⟩ := IB hK (by simp [valKids]) hc
      have h1 := IH (a := t) (knownV_assume hK hm) (by simp [valKids])
      have h2 := IH (a := f') (knownV_assume hK hm) (by simp [valKids])
      have hl : ∀ {l : Int} {r' : Value}, eval O P true l (.Env tys vs) (if b then t else f') = .Ok r' →
          eval O P true (max m l) (.Env tys vs) (.IfExpr c t f') = .Ok r' := fun {l r'} hl => by
        rw [eval]
        cases b
        · simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
          exact eval_up hO (le_max_right m l) hl
        · simp only [eval_bool, eval_up hO (le_max_left m l) hm, dite_true]
          exact eval_up hO (le_max_right m l) hl
      constructor
      · intro h
        obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h
        cases b
        · obtain ⟨v, l, h⟩ := h2.1 h4; exact ⟨v, _, hl h⟩
        · obtain ⟨v, l, h⟩ := h1.1 h3; exact ⟨v, _, hl h⟩
      · intro T h
        obtain ⟨h3, h4⟩ := bothSame_some h
        cases b
        · obtain ⟨v, l, h, hT⟩ := h2.2 T h4; exact ⟨v, _, hl h, hT⟩
        · obtain ⟨v, l, h, hT⟩ := h1.2 T h3; exact ⟨v, _, hl h, hT⟩
    · next es =>
      refine ⟨fun h => ?_, fun _ h => by simp at h⟩
      have H : ∀ (l : List Expr) (K : Known), KnownV (.none O) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun K a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ a).1) true K l = true →
          ∃ v m, eval_and O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_and]⟩
        | cons a l ih =>
          intro K hK hl h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨b, m, hm⟩ := IB hK (by simpa [valKids] using hl a (.head _)) h1
          cases b
          · exact ⟨.BoolV false, m, by rw [eval_and]; simp [eval_bool, hm]⟩
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h2
            refine ⟨v, max m k, ?_⟩
            rw [eval_and]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
            exact (up_and hO (le_max_right m k) l) hk
      obtain ⟨v, m, hm⟩ := H es K hK (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    · next es =>
      refine ⟨fun h => ?_, fun _ h => by simp at h⟩
      have H : ∀ (l : List Expr) (K : Known), KnownV (.none O) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun K a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            (recS (pFs P) (pCs P) (pSs P) GT f θ As u k i σ n S K Ps Γ a).1) false K l = true →
          ∃ v m, eval_or O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_or]⟩
        | cons a l ih =>
          intro K hK hl h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨b, m, hm⟩ := IB hK (by simpa [valKids] using hl a (.head _)) h1
          cases b
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h2
            refine ⟨v, max m k, ?_⟩
            rw [eval_or]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, Bool.false_eq_true, dite_false]
            exact (up_or hO (le_max_right m k) l) hk
          · exact ⟨.BoolV true, m, by rw [eval_or]; simp [eval_bool, hm]⟩
      obtain ⟨v, m, hm⟩ := H es K hK (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    · next a b =>
      refine ⟨fun h => ?_, fun _ h => by simp at h⟩
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨c, m, hm⟩ := IB hK (by simp [valKids]) h1
      cases c
      · exact ⟨_, m, by rw [eval]; simp [eval_bool, hm]; rfl⟩
      · obtain ⟨d, k, hk⟩ := IB (knownV_assume hK hm) (by simp [valKids]) h2
        refine ⟨.BoolV d, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk, dite_true]
    · split
      rotate_left
      · rw [ite_eq_right Bool.false_ne_true]; exact fin
      next g tps es _ _ _ _ _ =>
      split
      · next h =>
        -- a recursive call
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true] at h
        obtain ⟨⟨⟨⟨⟨rfl, hθ⟩, hes⟩, As', hAs, hA⟩, hT⟩, a, ha, hb⟩ := h
        obtain rfl := ebeqs_sound hA
        have hk : ∀ a ∈ es, a ∈ valKids (.FunctionInvocation g tps es) := fun a ha => by simpa [valKids] using ha
        obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list (A := .none O) hO (fun a ha => by
          obtain ⟨v, m, hv⟩ := (IH hK (hk a ha)).1 (hes a ha)
          exact ⟨v, ⟨m, hv⟩, fun T hT => hty (fun x hx => hB x (occurs_kid (hk a ha) hx)) hT hv⟩) hAs
        obtain ⟨v, hv, hav⟩ := recArg_at hm ha
        obtain ⟨l, w, hl, hw⟩ := hf tps xs (ebeqs_sound hθ) hx
          (allTys_ok hT (semArgs_ok hO hsh (fun a ha T hT => (IH hK (hk a ha)).2 T hT) hm hx))
          ⟨v, hv, (belowParam_ok hK hP hb hav).2 rfl⟩
        have he : eval O P true (max m l) (.Env tys vs) (.FunctionInvocation g tps es) = .Ok w := by
          rw [eval, up_list hO (le_max_left _ _) es hm]
          exact (hO.call _ _ _ (le_max_right _ _) _ _ _ _).ok hl
        exact ⟨fun _ => ⟨w, _, he⟩, fun U hU => ⟨w, _, he, hw U hU⟩⟩
      · exact fin

/-- The functions of `semStep` have values at all arguments of their types for the semantics. -/
theorem semStep_ok (hO : EvalOk O P) (hS0 : O.Sound ∧ O.TypingWF P ∧ TotalFns P) {K : Known} {vs0 : List Binding}
    (hK : KnownV (.none O) O P [] K vs0) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) :
    ValuedCalls O P (semStep K (pFs P) (pCs P) (pSs P) GT) := by
  intro q hq tps tys xs hθ hxs hxT
  obtain ⟨p, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  rotate_left
  · cases hq
  next f hpf =>
  split at hq
  rotate_left
  · cases hq
  next nm tparams ids ptys res b Ts U hg hfi =>
  dsimp only at hq
  split at hq
  rotate_left
  · cases hq
  next hc =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hl⟩, hnd⟩ := hc
  obtain ⟨u, -, hq⟩ := List.exists_of_findSome?_eq_some hq
  obtain ⟨hc, hq⟩ := Option.ite_none_right_eq_some.mp hq
  cases hq
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨k, hk, i, -, hr, hu⟩ := hc
  dsimp only at hθ hxs hxT ⊢
  have hkx : ids[k]? = some ids[k] := List.getElem?_eq_getElem hk
  rw [hkx] at hr hu
  have H : ∀ (N : Nat) (tys : List TypeBinding) (tps : List Ty) (xs : List Value),
      erase_all (Intended.resolveA tys tps) = p.2.1 → TCVLA (.none O) P (erase_all Ts) xs →
      List.Forall₂ (fun x T => O.has_type P (.Env [] []) x T = true) xs (erase_all Ts) →
      (∃ v, xs[k]? = some v ∧ rank i v < N) → ∃ n w, call O P true n f tps tys xs = .Ok w ∧
        ∀ U, u = some U → O.has_type P (.Env [] []) w U = true := by
    intro N
    induction N with
    | zero => exact fun _ _ _ _ _ _ h => by obtain ⟨v, -, h⟩ := h; omega
    | succ N ihN =>
      intro tys tps xs hp hx hxT ⟨v, hv, hvN⟩
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (ids := ids) (vs := xs) (hl.trans (tcvl_length hx))
      have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
      have hag : TyAgree (tparams.zip p.2.1) (bind_types tparams tps tys) := by
        have := tyAgree_bind_resolve tys tparams tps
        rwa [hp] at this
      have h1 := recS_sound hO hS0 hGT (r := rank i v) hag (u := u) (k := k) (i := i)
        (fun tps' xs' h1 h2 h3 ⟨v', h4, h5⟩ => ihN _ tps' xs' ((tyAgree_map hag tps').trans h1) h2 h3 ⟨v', h4, by omega⟩)
        1000 (ids.zip (erase_all Ts)) (K.inBody f tparams) [(ids[k], false)] (ids.zip (erase_all Ts)) b bs
        (by
          have := ctxV_bind (A := .none O) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := erase_all Ts)
            (by rw [erase_all_erase_all]; exact hx) hbs
          rwa [List.append_nil, hap] at this)
        (by
          have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs fun x _ _ => by
            simp [ibVarTy, lookup_var]
          rwa [List.append_nil, hap] at this)
        (knownV_inBody hK (f := f))
        ⟨fun _ => hS0, semParams_typed hbs hxT⟩
        (fun y s hy w hw => by
          simp only [List.lookup_cons, List.lookup_nil] at hy
          split at hy
          · next hy' =>
            cases hy
            rw [beq_iff_eq.mp hy'] at hw
            obtain ⟨v', h1, h2⟩ := lookup_param_at hnd hbs hkx
            cases hv.symm.trans h1
            cases hw.symm.trans h2
            exact ⟨le_refl _, fun h => by cases h⟩
          · cases hy)
      have hcall : ∀ {m : Int} {r : Value}, eval O P true m (.Env (bind_types tparams tps tys) bs) b = .Ok r →
          call O P true (max m 0 + 1) f tps tys xs = .Ok r := fun {m r} hm => by
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        simp only [pFs] at hg
        have hn : ¬ (max m 0 + 1 ≤ 0) := by omega
        simp only [call, hn, hg, hbs, dite_false]
        exact eval_up hO (by omega) hm
      obtain ⟨r, m, hm, hT⟩ := recOk_res h1 hr hu
      exact ⟨_, r, hcall hm, hT⟩
  obtain ⟨v, hv⟩ : ∃ v, xs[k]? = some v := ⟨_, List.getElem?_eq_getElem (by rw [← tcvl_length hxs, ← hl]; exact hk)⟩
  exact H _ tys tps xs hθ hxs hxT ⟨v, hv, Nat.lt_succ_self _⟩

/-- What is known with the functions of `semCallees`. -/
theorem semCallees_ok (hO : EvalOk O P) (hS0 : O.Sound ∧ O.TypingWF P ∧ TotalFns P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {vs : List Binding} : ∀ (n : Nat) {K : Known},
    KnownV (.none O) O P [] K vs → KnownV (.none O) O P [] (semCallees (pFs P) (pCs P) (pSs P) GT n K) vs
  | 0, _, hK => hK
  | n + 1, K, hK => by
    unfold semCallees
    dsimp only
    split
    · exact hK
    · exact semCallees_ok hO hS0 hGT n ⟨hK.funs, hK.vals, hK.trues, hK.lams,
        fun q hq => (List.mem_append.mp hq).elim (hK.calls q) (semStep_ok hO hS0 hK hGT q), hK.tvals⟩

end

end Inox.Joined
