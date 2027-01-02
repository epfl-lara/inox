/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.DetParams
public import Inox.Joined.LamResults
public import Inox.Joined.NoAsmTyped
public import Inox.Joined.BoolRes
public import Inox.Refined
public import Inox.Joined.RankTy
import all Inox.Semantics

@[expose] public section

/-!
# Data of sorts with invariants, as Inox types it

Evaluation builds the data of a sort with an invariant only where the latter holds of it. So a value that a
constructor gives is of its sort as Inox types it, where its fields are of their types (`typed_ctor`).
So is what is read from the fields and the components of values that Inox types (`partTyOf`).
The arguments of a function are of such a type where its typing is decided (`parTyped`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- `semCtorTys`, also of the constructors of sorts with an invariant. -/
def ctorArgTys (cs : List Constructor) (ss : List ADTSort) (c : Id) (As : List Ty) : Option (Id × List Ty) :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s fs) => match lookup_sort ss s with
    | .Ok (.Sort _ tps _ _) =>
      if Inox.Local.tysGround As && As.all (closedIn 1000 []) && (param_types fs).all (closedIn 1000 []) then
        some (s, (param_types fs).map (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tps As []))))
      else none
    | _ => none
  | _ => none

/-- The invariant of the sort of the constructor `c`, if it has one, gives Booleans. -/
def ctorInvBool (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ inv _) => inv.all (boolInv fs)
    | _ => false
  | _ => false

/-- The parameters `ids`, of the types `Ts`, whose values Inox gives these types: those of data whose typing
the program decides (`detParamTy`). `typed_of_tcv` shows it of the types of `totalTy`, and those of
functions are left out. -/
def parTyped (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : List Id → List Ty → List (Id × Ty)
  | x :: ids, T :: Ts =>
    (if !isFnTy T && !totalTy cs ss T &&
        detParamTy (.Program fs cs ss [] .ExtensionalEquality .TotalFunctions) T then [(x, T)] else []) ++
      (parTyped fs cs ss ids Ts).filter fun p => p.1 != x
  | _, _ => []

/-- The type of what the expression reads from a variable of `D`, of its type there: the components of tuples and the
fields of data. -/
def partTyOf (cs : List Constructor) (ss : List ADTSort) (D : List (Id × Ty)) : Expr → Option Ty
  | .Variable x => D.lookup x
  | .TupleSelect a i => match partTyOf cs ss D a with
    | some (.TupleType Ts) => Ts[(i - 1).toNat]?
    | _ => none
  | .ADTSelector a f => match partTyOf cs ss D a with
    | some (.ADTType s As) => semFieldTy cs ss s As f
    | _ => none
  | _ => none

section
variable {O : Oracle} {P : Program}

/-- The data that evaluation builds of values of the types of the fields is of its sort as Inox types it. -/
theorem typed_ctor (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF P) {c s : Id} {As Ts : List Ty} {es : List Expr}
    (h : ctorArgTys (pCs P) (pSs P) c As = some (s, Ts)) (hi : ctorInvBool (pFs P) (pCs P) (pSs P) c = true) {vars : List Binding} {m : Int} {vs : List Value} {r : Value}
    (hv : eval_list O P true m (.Env [] vars) es = .Ok vs) (hr : eval O P true m (.Env [] vars) (.ADT c As es) = .Ok r)
    (ht : List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) vs Ts) :
    O.has_type P (.Env [] []) r (.ADTType s As) = true := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  simp only [pCs, pSs, ctorArgTys] at h
  split at h
  swap
  · cases h
  next k s' fs hk =>
  split at h
  swap
  · cases h
  next s0 tps inv e hs =>
  split at h
  swap
  · cases h
  next hb =>
  cases h
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  rw [eval, hv] at hr
  simp only [construct, hk, hs, env_types] at hr
  have hp := paramsTyped_dsubst hTW.toAnswered (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tps As fun U hU =>
        pair_closedIn (List.all_eq_true.mp h2 U hU)) fs [] h3 ht
  refine (Inox.Lowered.has_type_adt hO hTW.toAnswered).mpr ?_
  cases inv with
  | none =>
    cases hr
    exact ⟨c, _, vs, k, fs, s0, tps, none, e, rfl, hk, hs, rfl, hp, fun _ h => by cases h⟩
  | some g =>
    dsimp only at hr
    split at hr
    · next w hw =>
      simp only [ctorInvBool, pFs, pCs, pSs, hk, hs, Option.all_some] at hi
      obtain ⟨b, rfl⟩ := boolInv_call_with (qa := O.answer) hi (by rw [Inox.QEquiv.call_with_eq, withAnswers_self]; exact hw)
      cases b
      · cases hr
      cases hr
      refine ⟨c, _, vs, k, fs, s0, tps, some g, e, rfl, hk, hs, rfl, hp, fun _ h => ?_⟩
      cases h
      have hc : eval O (.Program fns cs ss is eqs ft) true m
          (.Env [] [.Binding "x" (.ADTV c (erase_all (O.resolve_all [] As)) vs)]) (Inox.Encoded.invCall g As "x") =
            .Ok (.BoolV true) := by
        simp only [Inox.Encoded.invCall, eval, eval_list, env_vars, env_types, lookup_var, dite_true]
        exact hw
      have hh := (Inox.Truth.ftruth_holds hO hTW.toAnswered
        (Inox.FMono.ftruth_of_bool (Inox.Complete.feval_of_eval hO hRsp hTW.toAnswered hc))).2
      exact hTW.toAnswered.detC _ _ ((hTW.toAnswered.true_detC (.holds _ (.Env [] [.Binding "x" _]) (Inox.Encoded.invCall g As "x"))
        (by simp [Question.IsExt]) hh).of_rhs fun qa => Inox.Encoded.rhs_inv _ g As [] _ "x" qa)
    all_goals cases hr

/-- The data that evaluation builds has the constructor and the fields that it is given. -/
theorem construct_shape {g : Bool} {m : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {v : Value}
    (h : construct O P g m env c tps vs = .Ok v) : ∃ ts, v = .ADTV c ts vs := by
  unfold construct at h
  repeat' (first | (split at h) | (cases h; exact ⟨_, rfl⟩) | cases h)

/-- The values of parameters that Inox may type are of the types of `parTyped`. -/
theorem parTyped_ok (hO : O.Sound) (hTW : O.Answered) {E : List Binding} : ∀ {ids : List Id} {Ts : List Ty} {vs : List Value}
    {bs vars : List Binding}, openAns O (.have_types P (.Env [] E) vs Ts) = true → bind_all ids vs = .Ok bs →
      ∀ x T w, (parTyped (pFs P) (pCs P) (pSs P) ids Ts).lookup x = some T → lookup_var (append_env bs vars) x = .Ok w →
        TypedV O P T w
  | [], _, _, _, _, _, _ => fun _ _ _ h => by simp [parTyped] at h
  | _ :: _, [], _, _, _, _, _ => fun _ _ _ h => by simp [parTyped] at h
  | y :: ids, T :: Ts, vs, bs, vars, ho, hb => fun x U w hx hw => by
    have ho := open_types hTW ho
    cases vs with
    | nil => simp [bind_all] at hb
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at ho
      simp only [bind_all] at hb
      split at hb
      · next bs' hb' =>
        cases hb
        simp only [append_env, lookup_var] at hw
        have ih := parTyped_ok (vars := vars) hO hTW ho.2 hb'
        simp only [parTyped, List.lookup_append] at hx
        by_cases hxy : x = y
        · subst hxy
          rw [dite_eq_left rfl] at hw
          obtain rfl := (Result.Ok.inj hw)
          split at hx
          · next hc =>
            simp only [List.lookup_cons_self, Option.some_or, Option.some.injEq] at hx
            subst hx
            simp only [Bool.and_eq_true] at hc
            obtain ⟨he, hd⟩ := detAt_detParamTy hO hTW (P := P) (T := T) (by obtain ⟨_, _, _, _, _, _⟩ := P; exact hc.2)
            obtain ⟨β, hβ⟩ := hd E _
            obtain rfl : β = true := ((openAns_consistent hTW).2 _ _ hβ).symm.trans ho.1
            exact fun E' => hTW.detC_congr (sq_erased he E E' _) hβ
          · simp only [List.lookup_nil, Option.none_or] at hx
            exact absurd (lookup_filter_some (q := fun z => z != x) hx).1 (by simp)
        · rw [dite_eq_right hxy] at hw
          refine ih x U w ?_ hw
          have h1 : List.lookup x (if !isFnTy T && !totalTy (pCs P) (pSs P) T && detParamTy (.Program (pFs P) (pCs P) (pSs P) []
              .ExtensionalEquality .TotalFunctions) T then [(y, T)] else []) = none := by
            split
            · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hxy]; rfl
            · rfl
          rw [h1, Option.none_or] at hx
          exact (lookup_filter_some (q := fun z => z != y) hx).2
      all_goals cases hb

theorem forall2_get {R : Value → Ty → Prop} : ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ R xs Ts → ∀ (k : Nat) {T : Ty} {x : Value},
    Ts[k]? = some T → xs[k]? = some x → R x T
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons h1 _, 0, _, _, h, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h hx; subst h hx; exact h1
  | _, _, .cons _ hs, k + 1, _, _, h, hx => forall2_get hs k (by simpa using h) (by simpa using hx)

/-- What an expression of `partTyOf` reads from variables of their types is of its type. -/
theorem partTyOf_ok (hO : O.Sound) (hTW : O.TypingWF P) {D : List (Id × Ty)} {vars : List Binding}
    (hD : ∀ x T w, D.lookup x = some T → lookup_var vars x = .Ok w → TypedV O P T w) {m : Int} :
    ∀ {e : Expr} {T : Ty} {r : Value}, partTyOf (pCs P) (pSs P) D e = some T → eval O P true m (.Env [] vars) e = .Ok r →
      O.has_type P (.Env [] []) r T = true := by
  intro e
  induction e using partTyOf.induct (pCs P) (pSs P) D with
  | case1 x =>
    intro T r h hr
    rw [eval] at hr
    exact hTW.toAnswered.detC _ _ (hD x T r h hr [])
  | case2 a i Ts ha ih =>
    intro T r h hr
    simp only [partTyOf, ha] at h
    rw [eval] at hr
    split at hr
    · next w hw =>
      obtain ⟨xs, rfl, hx⟩ := (has_type_tuple hO hTW.toAnswered).mp (ih ha hw)
      obtain ⟨-, hr⟩ := nth_spec _ _ _ hr
      exact forall2_get hx _ h hr
    all_goals cases hr
  | case4 a f s As ha ih =>
    intro T r h hr
    simp only [partTyOf, ha] at h
    rw [eval] at hr
    split at hr
    · next w hw =>
      refine semFieldTy_sound hO hTW h (ih ha hw) ?_
      split at hr
      · next c ts xs =>
        obtain ⟨_, _, _, _, _, _⟩ := P
        dsimp only at hr
        split at hr
        · next k hk => obtain ⟨k0, s0, fs⟩ := k; exact ⟨c, ts, xs, k0, s0, fs, rfl, hk, hr⟩
        all_goals cases hr
      · cases hr
    all_goals cases hr
  | case3 a i h0 _ | case5 a i h0 _ =>
    intro T r h hr
    simp only [partTyOf] at h
    cases h
  | case6 e h1 h2 h3 =>
    intro T r h _
    unfold partTyOf at h
    split at h
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _ _)
    · exact absurd rfl (h3 _ _)
    · cases h

/-- The value of `e`, if it has one, is of the type `U` as Inox types it: a literal, what it reads from a variable of `D`
(`partTyOf`), and data that it builds of such values, also in the branches of a conditional. -/
def builtOfTy (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (D : List (Id × Ty)) : Nat → Expr → Ty → Bool
  | 0, _, _ => false
  | n + 1, e, U => (partTyOf cs ss D e).any (tyBeq · U) || match e with
    | .IntegerLiteral _ => tyBeq .IntegerType U
    | .BooleanLiteral _ => tyBeq .BooleanType U
    | .IfExpr _ a b => builtOfTy fs cs ss D n a U && builtOfTy fs cs ss D n b U
    | .ADT c As es => ctorInvBool fs cs ss c && match ctorArgTys cs ss c As with
      | some (s, Ts) => tyBeq (.ADTType s As) U && es.length == Ts.length &&
          (es.zip Ts).all fun p => builtOfTy fs cs ss D n p.1 p.2
      | none => false
    | _ => false

/-- The type at which `builtOfTy` may accept `e`. -/
def builtCand (cs : List Constructor) (ss : List ADTSort) (D : List (Id × Ty)) : Nat → Expr → Option Ty
  | 0, _ => none
  | n + 1, e => (partTyOf cs ss D e).or <| match e with
    | .IfExpr _ a b => (builtCand cs ss D n a).or (builtCand cs ss D n b)
    | .ADT c As _ => (ctorArgTys cs ss c As).map fun p => .ADTType p.1 As
    | _ => none

/-- The values of the expressions that `builtOfTy` accepts are of the types that it accepts them at. -/
theorem builtOfTy_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF P) {D : List (Id × Ty)} {vars : List Binding}
    (hD : ∀ x T w, D.lookup x = some T → lookup_var vars x = .Ok w → TypedV O P T w) {m : Int} :
    ∀ {n : Nat} {e : Expr} {U : Ty} {r : Value}, builtOfTy (pFs P) (pCs P) (pSs P) D n e U = true →
      eval O P true m (.Env [] vars) e = .Ok r → O.has_type P (.Env [] []) r U = true := by
  intro n
  induction n with
  | zero => intro e U r h; cases h
  | succ n ih =>
    intro e U r h hr
    unfold builtOfTy at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨T, hT, he⟩ := (Option.any_eq_true _ _).mp h
      cases tyBeq_eq _ _ he
      exact partTyOf_ok hO hTW hD hT hr
    split at h
    · cases tyBeq_eq _ _ h
      rw [eval] at hr; cases hr
      (rw [(hTW.toAnswered.so hO).has_type] <;> try twf)
      simp [prim_has_type]
    · cases tyBeq_eq _ _ h
      rw [eval] at hr; cases hr
      (rw [(hTW.toAnswered.so hO).has_type] <;> try twf)
      simp [prim_has_type]
    · rw [Bool.and_eq_true] at h
      rw [eval] at hr
      split at hr
      · split at hr
        · exact ih h.1 hr
        · exact ih h.2 hr
      all_goals cases hr
    · next c As es =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hi, h⟩ := h
      split at h
      swap
      · cases h
      next s Ts hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hU, hl⟩, h⟩ := h
      cases tyBeq_eq _ _ hU
      have hr0 := hr
      rw [eval] at hr
      split at hr
      swap
      · cases hr
      swap
      · cases hr
      next xs hxs =>
      refine typed_ctor hO hRsp hTW hc hi hxs hr0 ?_
      clear hr hr0 hc hi
      induction es generalizing Ts xs with
      | nil =>
        cases Ts with
        | nil => rw [eval_list] at hxs; cases hxs; exact .nil
        | cons _ _ => simp at hl
      | cons a es ihl =>
        cases Ts with
        | nil => simp at hl
        | cons T Ts =>
          rw [eval_list] at hxs
          split at hxs
          · next v hv =>
            split at hxs
            · next vs hvs =>
              cases hxs
              exact .cons (ih (h (a, T) (by simp)) hv) (ihl Ts (fun p hp => h p (by simp [hp]))
                (by simpa using hl) vs hvs)
            all_goals cases hxs
          all_goals cases hxs
    · cases h

/-- The fields of data that the typings need are values that they need. -/
theorem admitNeed_adt {c : Id} {ts : List Ty} {xs : List Value} (h : O.AdmitNeed P (.ADTV c ts xs)) :
    ∀ x ∈ xs, O.AdmitNeed P x := fun x hx => by
  by_cases hN : O.AdmitsAny P ∨ progPartial P = true
  · exact hN.elim .inl fun h => .inr (.inl h)
  have := admitNeed_or h hN
  simp only [noAsmV] at this
  exact .inr (.inr (noAsmVs_iff.1 this x hx))

end

end Inox.Joined
