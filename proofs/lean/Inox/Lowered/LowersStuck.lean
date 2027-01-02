/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.LowersBoth
public import Inox.Lowered.Total
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}


/-- What `lowers_stuck` says gets stuck: the lowered expression without the signed views of
bit-vectors at its head and at the head of its branches, since the rules that strip those views
(`Lowers.toUnsigned`, `Lowers.eqSigned`, `Lowers.sbvOf`) need the bits to get stuck. -/
def peel : Expr → Expr
  | .BVUnsignedToSigned a => peel a
  | .IfExpr c a b => .IfExpr c (peel a) (peel b)
  | e => e

/-- `peel`, at any kind. -/
def peelK (_ : LK) (e : Expr) : Expr := peel e

theorem peel_junct (j : Bool) (es : List Expr) : peel (junct j es) = junct j es := by cases j <;> rfl

theorem peel_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env (peel e) = .Stuck) : fevalA A G O P fuel env e = .Stuck := by
  cases e with
  | BVUnsignedToSigned a =>
    simp only [peel] at h
    rw [fevalA, peel_stuck h]
  | IfExpr c a b =>
    simp only [peel] at h
    rw [fevalA] at h ⊢
    cases hr : feval_boolA A G O P fuel env c with
    | Ok r =>
      simp only [hr] at h ⊢
      cases r
      · simp only [Bool.false_eq_true, dite_false] at h ⊢; exact peel_stuck h
      · simp only [dite_true] at h ⊢; exact peel_stuck h
    | Stuck => rfl
    | OutOfFuel => simp only [hr] at h; cases h
  | _ => exact h

theorem peel_lets {b : Expr} (hb : peel b = b) :
    ∀ (xs : List Id) (es : List Expr), peel (lets xs es b) = lets xs es b
  | _ :: _, _ :: _ => by simp only [lets, peel]
  | [], _ => by simpa [lets] using hb
  | _ :: _, [] => by simpa [lets] using hb

theorem peelK_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {k : LK} {e : Expr} (h : fevalA A G O P fuel env (peelK k e) = .Stuck) :
    fevalA A G O P fuel env e = .Stuck := peel_stuck h

theorem has_isPrim_opK {S : LSig} {Θ : List (Id × Ty)} (hSP : S.isPartial = true)
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {v : Value}
    (h : Has T Cd (opK (S.at Θ)) v) : IsPrim v = true := by
  have he : opK (S.at Θ) = .prim := by simp [opK, LSig.at, hSP]
  rw [he] at h; cases h; assumption

theorem peel_bin (o : BvBin) (a b : Expr) : peel (o.e a b) = o.e a b := by cases o <;> rfl

theorem peel_un (o : BvUn) (a : Expr) : peel (o.e a) = o.e a := by cases o <;> rfl

/-- A Boolean read of an operand lowered at `.any` has the result of that of the input, where its
value relates to the lowered one and it gets stuck where the input does: the value of a type
other than the Booleans relates only to values of types other than the Booleans. -/
theorem bool_same {A : Asm} {G : Graph} {O : Oracle} {Ps P : Program} {K : CMap}
    {C : Codes} {CT : DCodes} {fuel : Int} {env env' : Env} {c c' : Expr}
    (hok : ∀ v, fevalA A Gs O Ps fuel env c = .Ok v →
      ∃ v', VK K C .any v v' CT ∧ ∃ B, ∀ f, B ≤ f → feval G O P f env' c' = .Ok v')
    (hst : fevalA A Gs O Ps fuel env c = .Stuck →
      ∃ m, ∀ f, m ≤ f → feval G O P f env' c' = .Stuck)
    {r : Result Bool} (h : feval_boolA A Gs O Ps fuel env c = r) (hr : r ≠ .OutOfFuel) :
    ∃ m, ∀ f, m ≤ f → feval_bool G O P f env' c' = r := by
  rw [feval_boolA] at h
  cases hc : fevalA A Gs O Ps fuel env c with
  | Ok v =>
    rw [hc] at h
    obtain ⟨v', hv, B, e⟩ := hok v hc
    refine ⟨B, fun f hf => ?_⟩
    rw [feval_boolA, e f hf, ← h]
    cases vk_any.mp hv with
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases vk_data.mp h; rfl
      all_goals (cases v <;> cases v' <;> first | rfl | exact h.elim)
    | _ => rfl
  | Stuck =>
    rw [hc] at h; subst h
    obtain ⟨m, hm⟩ := hst hc
    exact ⟨m, fun f hf => by rw [feval_boolA, hm f hf]⟩
  | OutOfFuel => rw [hc] at h; exact absurd h.symm hr

theorem peelK_plain {k : LK} {e : Expr} (h1 : ∀ a, e ≠ .BVUnsignedToSigned a)
    (h2 : ∀ c a b, e ≠ .IfExpr c a b) : peelK k e = e := by
  simp only [peelK]; cases e <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _ _)

theorem peelK_ite {k : LK} {c a b : Expr} :
    peelK k (.IfExpr c a b) = .IfExpr c (peelK k a) (peelK k b) := by
  cases k <;> rfl

theorem st_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env} {k : LK} {e : Expr}
    (h : ∃ m, ∀ f, m ≤ f → fevalA A G O P f env (peelK k e) = .Stuck) :
    ∃ m, ∀ f, m ≤ f → fevalA A G O P f env e = .Stuck :=
  let ⟨m, hm⟩ := h; ⟨m, fun f hf => peelK_stuck (hm f hf)⟩

theorem not_stuck_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env (.Not e) = .Stuck)
    (hb : ∀ v, fevalA A G O P fuel env e = .Ok v → ∃ b, v = .BoolV b) :
    fevalA A G O P fuel env e = .Stuck := by
  rw [fevalA, feval_boolA] at h
  cases he : fevalA A G O P fuel env e with
  | Ok v => obtain ⟨b, rfl⟩ := hb v he; simp [he] at h
  | Stuck => rfl
  | OutOfFuel => simp [he] at h

theorem cmp_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} :
    (fevalA A G O P fuel env (.GreaterThan a b) = .Ok v ∨
      fevalA A G O P fuel env (.GreaterEquals a b) = .Ok v ∨
      fevalA A G O P fuel env (.LessThan a b) = .Ok v ∨
      fevalA A G O P fuel env (.LessEquals a b) = .Ok v) → ∃ c, v = .BoolV c := by
  intro h
  rcases h with h | h | h | h <;> simp only [fevalA] at h <;>
    repeat' (first | (split at h) | (cases h; exact ⟨_, rfl⟩) | cases h)

theorem and_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {l : List Expr} {v : Value}, feval_andA A G O P fuel env l = .Ok v → ∃ c, v = .BoolV c
  | [], v, h => by simp [feval_andA] at h; exact ⟨_, h.symm⟩
  | e :: l, v, h => by
    rw [feval_andA] at h
    split at h
    · next c _ =>
      cases c
      · simp at h; exact ⟨_, h.symm⟩
      · simp only [dite_true] at h; exact and_bool h
    · cases h
    · cases h

theorem impl_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} (h : fevalA A G O P fuel env (.Implies a b) = .Ok v) :
    ∃ c, v = .BoolV c := by
  simp only [fevalA] at h
  repeat' (first | (split at h) | (cases h; exact ⟨_, rfl⟩) | cases h)

theorem bool_of_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {b : Bool} (h : fevalA A G O P fuel env e = .Ok (.BoolV b)) :
    feval_boolA A G O P fuel env e = .Ok b := by
  rw [feval_boolA, h]

theorem bool_of_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env e = .Stuck) : feval_boolA A G O P fuel env e = .Stuck := by
  rw [feval_boolA, h]

theorem bin_signed_stuck {o : BvBin} {w x w' y : Int}
    (h : o.f (.BVV true w x) (.BVV true w' y) = .Stuck) :
    o.f (.BVV false w x) (.BVV false w' y) = .Stuck := by
  cases o <;> simp_all [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv]

theorem un_bvv (o : BvUn) (s : Bool) (w x : Int) : o.f (.BVV s w x) ≠ .Stuck := by
  cases o <;> simp [BvUn.f, bvNotV, arith_neg, bv_cast]

theorem int_of_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env e = .Stuck) : feval_intA A G O P fuel env e = .Stuck := by
  rw [feval_intA, h]

theorem list_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, feval_listA A G O P fuel env es = .OutOfFuel →
      ∃ a ∈ es, fevalA A G O P fuel env a = .OutOfFuel
  | [], h => by simp [feval_listA] at h
  | e :: es, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · cases h
      · cases h
      · next hr => obtain ⟨a, ha, h⟩ := list_oof hr; exact ⟨a, .tail _ ha, h⟩
    · cases h
    · next hr => exact ⟨e, .head _, hr⟩

theorem list_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, feval_listA A G O P fuel env es = .Stuck →
      ∃ a ∈ es, fevalA A G O P fuel env a = .Stuck
  | [], h => by simp [feval_listA] at h
  | e :: es, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · cases h
      · next hr => obtain ⟨a, ha, h⟩ := list_stuck hr; exact ⟨a, .tail _ ha, h⟩
      · cases h
    · next he => exact ⟨e, .head _, he⟩
    · cases h

/-- Where `a` gets stuck, so does an expression that always evaluates what `a` can get stuck on. -/
theorem drop_stuck {A : Asm} {G : Graph} [G.SelFuel] {O : Oracle} (hO : O.Sound) {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {ni : Id → List Ty → Bool} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas T Cd Γ env)
    {fuel : Int}
    (hni : ∀ c tps vs, ni c tps = true → ∃ v, fconstructA A G O P fuel env c tps vs = .Ok v)
    {e : Expr} : ∀ (n : Nat) (a : Expr), dropB ni n Γ a e = true →
      fevalA A G O P fuel env a = .Stuck → fevalA A G O P fuel env e = .Stuck
  | 0, _, h, _ => by simp [dropB] at h
  | n + 1, a, h, ha => by
    unfold dropB at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact strict_stuck hO hΓ (fun c tps vs hc h' => by
        obtain ⟨v, hv⟩ := hni c tps vs hc; rw [hv] at h'; cases h') ha _ _ h
    · split at h
      · next c tps es h =>
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
        obtain ⟨x, hx, hxs⟩ : ∃ x ∈ es, fevalA A G O P fuel env x = .Stuck := by
          rw [fevalA] at ha
          split at ha
          · next vs _ => obtain ⟨v, hv⟩ := hni c tps vs h.1; rw [hv] at ha; cases ha
          · next hs => exact list_stuck hs
          · cases ha
        rcases h.2 x hx with ht | hd
        · obtain ⟨v, hv, -⟩ := total_ok hO (A := A) (G := G) (O := O) (P := P) hΓ
            (totalB_sound ht) fuel
          rw [hv] at hxs; cases hxs
        · exact drop_stuck hO hΓ hni n x hd hxs
      · cases h

theorem nth_ok_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value} {i : Int} {e : Expr},
      feval_listA A G O P fuel env es = .Ok vs → nthE es i = some e → nth vs i ≠ .Stuck
  | [], _, _, _, _, h => by simp [nthE] at h
  | e :: es, vs, i, e0, hl, h => by
    rw [feval_listA] at hl
    split at hl
    · split at hl
      · next v hv vs' hvs =>
        cases hl
        rw [nth]
        simp only [nthE] at h
        split
        · simp
        · next hi => simp only [hi, ↓reduceIte] at h; exact nth_ok_of hvs h
      · cases hl
      · cases hl
    · cases hl
    · cases hl

theorem tuple_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {es : List Expr} : fevalA A G O P fuel env (.Tuple es) = .Stuck ↔
      feval_listA A G O P fuel env es = .Stuck := by
  rw [fevalA]; split <;> simp_all

theorem nth_stuck_len : ∀ {vs vs' : List Value} {i : Int}, vs.length = vs'.length →
    nth vs i = .Stuck → nth vs' i = .Stuck
  | [], [], _, _, h => h
  | _ :: _, _ :: _, i, hl, h => by
    rw [nth] at h ⊢
    split
    · next hi => simp [hi] at h
    · next hi =>
      simp only [hi, dite_false] at h
      exact nth_stuck_len (by simpa using hl) h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h

theorem anyRs_length {K : CMap} {C : Codes} {R : LK → Value → Value → Prop} :
    ∀ {vs vs' : List Value}, AnyRs K C R vs vs' → vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [anyRs_length hs]

theorem nth_has_ok {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value} {i : Int} {k : LK},
      Has T Cd (.tuple ks) (.TupleV vs) → nthK ks i = some k → nth vs i ≠ .Stuck
  | [], _, _, _, _, hk => by simp [nthK] at hk
  | _ :: _, _ :: _, i, _, hh, hk => by
    cases hh with
    | tupleCons _ hr =>
    simp only [nthK] at hk
    rw [nth]
    by_cases hi : i = 1
    · simp [hi]
    · simp only [hi, ↓reduceIte, ↓reduceDIte] at hk ⊢; exact nth_has_ok hr hk
  | _ :: _, [], _, _, hh, _ => by cases hh

theorem nth_vks_stuck {K : CMap} {C : Codes} {CT : DCodes} {ks : List LK} {vs vs' : List Value}
    {i : Int} (h : VKs K C ks vs vs' CT) : nth vs i = .Stuck → nth vs' i = .Stuck :=
  nth_stuck_len (vks_length h).1

theorem peelK_sub {k k' : LK} (_ : Sub k k' = true) (e : Expr) : peelK k' e = peelK k e := rfl

theorem kprim {K : CMap} {C : Codes} {CT : DCodes} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} (v v' : Value) (_ : Has T Cd .prim v) (r : VK K C .prim v v' CT) :
    v' = v := r.2

theorem kint {K : CMap} {C : Codes} {CT : DCodes} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} (v v' : Value) (_ : Has T Cd .int v) (r : VK K C .int v v' CT) :
    v' = v := r.2

theorem signed_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {x : Expr} {v : Value} (h : fevalA A G O P fuel env (.BVUnsignedToSigned x) = .Ok v) :
    ∃ w y, fevalA A G O P fuel env x = .Ok (.BVV false w y) ∧ v = .BVV true w y := by
  rw [fevalA] at h
  split at h
  · next u hu =>
    split at h
    · cases h; exact ⟨_, _, hu, rfl⟩
    · cases h
  · cases h
  · cases h

theorem prim_value_eq {O : Oracle} (hO : O.Sound) (P Q : Program) (fuel : Int) {va : Value}
    (hp : IsPrim va = true) (vb : Value) :
    O.value_eq P fuel va vb = O.value_eq Q fuel va vb := by
  rw [hO.value_eq, hO.value_eq (P := Q)]
  cases va <;> simp_all [IsPrim]

theorem any_nonBv {K : CMap} {C : Codes} {CT : DCodes} {v v' : Value} (r : VK K C .any v v' CT)
    (F : Bool → Int → Int → Result Value)
    (h : (match v with
      | .BVV s w x => F s w x
      | _ => Result.Stuck) = Result.Stuck) :
    (match v' with
      | .BVV s w x => F s w x
      | _ => Result.Stuck) = Result.Stuck := by
  cases vk_any.mp r with
  | prim hp => exact h
  | @kind k _ _ hk _ r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    · cases vk_data.mp r; rfl
    all_goals (cases v <;> cases v' <;> first | rfl | exact r.elim)
  | _ => rfl

/-- A set is lowered to a set. -/
theorem mset_low {K : CMap} {C : Codes} {CT : DCodes} {A : Option Ty} {e : LK} {v v' : Value}
    (r : VK K C (.mset A e) v v' CT) : ∃ B xs, v' = .SetV B xs := by
  cases v <;> cases v' <;> first | exact ⟨_, _, rfl⟩ | exact r.elim

theorem isCtor_stuck {K : CMap} {C : Codes} {CT : DCodes} {v v' : Value}
    (r : VK K C .any v v' CT) (c c' : Id)
    (h : (match v with
      | .ADTV d _ _ => Result.Ok (Value.BoolV (decide (c = d)))
      | _ => Result.Stuck) = Result.Stuck) :
    (match v' with
      | .ADTV d _ _ => Result.Ok (Value.BoolV (decide (c' = d)))
      | _ => Result.Stuck) = Result.Stuck := by
  cases vk_any.mp r with
  | prim hp => cases v <;> simp_all [IsPrim]
  | adt => simp at h
  | @kind k _ _ hk _ r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    · cases vk_data.mp r; simp at h
    all_goals (cases v <;> cases v' <;> first | rfl | exact r.elim)
  | _ => rfl

theorem select_lowered_stuck {F : Id → Option Id} :
    ∀ {fs fs' : List Param} {vs vs' : List Value}, FieldsOk F (fieldNames fs) (fieldNames fs') →
    vs.length = vs'.length → ∀ {sel sel' : Id}, (∀ g, F g = some sel' → g = sel) →
      select_field fs vs sel = .Stuck → select_field fs' vs' sel' = .Stuck
  | [], [], _, _, _, _, _, _, _, _ => by simp [select_field]
  | .Param f _ :: fs, .Param f' _ :: fs', v :: vs, v' :: vs', hf, hl, sel, sel', hs, h => by
    simp only [fieldNames, FieldsOk] at hf
    obtain ⟨hff, hr⟩ := hf
    by_cases hfs : f = sel
    · subst hfs
      simp [select_field] at h
    · have hne : f' ≠ sel' := fun e => hfs (hs _ (e ▸ hff))
      simp only [select_field, hfs, dite_false] at h
      simp only [select_field, hne, dite_false]
      exact select_lowered_stuck hr (by simpa using hl) hs h
  | .Param _ _ :: _, .Param _ _ :: _, [], [], _, _, _, _, _, _ => by simp [select_field]
  | .Param _ _ :: _, .Param _ _ :: _, [], _ :: _, _, hl, _, _, _, _
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | [], .Param _ _ :: _, _, _, hf, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf
  | .Param _ _ :: _, [], _, _, hf, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf

theorem fcall_stuck_inv {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {f : Id}
    {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value}
    (hc : fcallA Am G O Q fuel f tps tenv vs = .Stuck) :
    0 < fuel ∧ (bind_all params vs = .Stuck ∨ ∃ bs, bind_all params vs = .Ok bs ∧
      fevalA Am G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Stuck) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf), hG] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, .inr ⟨bs, hbs, hc⟩⟩
    · next hbs => exact ⟨by omega, .inl hbs⟩
    · cases hc

theorem assume_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {J e : Expr} {h : Value} (hJ : fevalA A G O P fuel env J = .Ok h)
    (hn : ∀ b, h = .BoolV b → b = false) : fevalA A G O P fuel env (.Assume J e) = .Stuck := by
  rw [fevalA, feval_boolA, hJ]
  cases h with
  | BoolV b => rw [hn b rfl]; rfl
  | _ => rfl


section FpStuck
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}

theorem rm_stuck {r : Expr} (h : feval_rmA A G O P fuel env r = .Stuck) :
    fevalA A G O P fuel env r = .Stuck ∨ ∃ v, fevalA A G O P fuel env r = .Ok v ∧
      ∀ m, v = .RoundingModeV m → False := by
  rw [feval_rmA] at h
  split at h
  · next v hv =>
    split at h
    · cases h
    · next hn => exact .inr ⟨v, hv, hn⟩
  · next hv => exact .inl hv
  · cases h

theorem un_stuck {u : FpU} {a : Expr} (h : fevalA A G O P fuel env (u.expr a) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ ∃ v, fevalA A G O P fuel env a = .Ok v ∧
      ∀ e s x, v = .FPV e s x → False := by
  cases u <;> simp only [FpU.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr ⟨?_, ?_, ?_⟩; rotate_left 1; all_goals assumption)

theorem bin_stuck {o : FpB} {a b : Expr} (h : fevalA A G O P fuel env (o.expr a b) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ (∃ va, fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Stuck) ∨ ∃ va vb, fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fp_binary o.op .RNE va vb = .Stuck := by
  cases o <;> simp only [FpB.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem run_stuck {u : FpRU} {r a : Expr} (h : fevalA A G O P fuel env (u.expr r a) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ ∃ m v, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok v ∧ ∀ e s x, v = .FPV e s x → False := by
  cases u <;> simp only [FpRU.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem rbin_stuck {o : FpRB} {r a b : Expr}
    (h : fevalA A G O P fuel env (o.expr r a b) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ (∃ m va, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Stuck) ∨
      ∃ m va vb, feval_rmA A G O P fuel env r = .Ok m ∧ fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fp_binary o.op m va vb = .Stuck := by
  cases o <;> simp only [FpRB.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr (.inl ⟨?_, ?_, ?_, ?_, ?_⟩)); rotate_left 2; all_goals assumption)
    | (refine .inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)); rotate_left 3; all_goals assumption)

theorem cast_stuck {e s : Int} {r a : Expr}
    (h : fevalA A G O P fuel env (.FPCast e s r a) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ ∃ m v, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok v ∧ fp_cast m e s v = .Stuck := by
  simp only [fevalA] at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem toBv_stuck {w : Int} {sg : Bool} {r a : Expr}
    (h : fevalA A G O P fuel env (.FPToBV w sg r a) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ ∃ m v, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok v ∧ ∀ e s x, v = .FPV e s x → False := by
  simp only [fevalA] at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem toReal_stuck {a : Expr} (h : fevalA A G O P fuel env (.FPToReal a) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ (∃ v, fevalA A G O P fuel env a = .Ok v ∧
      ∀ e s x, v = .FPV e s x → False) ∨ ∃ e s x, fevalA A G O P fuel env a = .Ok (.FPV e s x) ∧
      fpToReal e s x = .Stuck := by
  simp only [fevalA] at h
  split at h
  · next v hv =>
    split at h
    · next e s x =>
      refine .inr (.inr ⟨e, s, x, hv, ?_⟩)
      unfold fpToReal
      split at h
      · next hc => rw [ite_eq_left hc]
      · next hc => rw [ite_eq_right hc]; exact h
    · next hn => exact .inr (.inl ⟨v, hv, hn⟩)
  · next hv => exact .inl hv
  · cases h

theorem fromBits_stuck {e s : Int} {a : Expr}
    (h : fevalA A G O P fuel env (.FPFromBinary e s a) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ ∃ v, fevalA A G O P fuel env a = .Ok v ∧
      ∀ sg x, v = .BVV sg (e + s) x → False := by
  simp only [fevalA] at h
  split at h
  · next v hv =>
    split at h
    · next sg w x =>
      split at h
      · cases h
      · next hw => exact .inr ⟨_, hv, fun sg' x' he => by cases he; exact hw rfl⟩
    · next hn => exact .inr ⟨v, hv, fun sg x he => hn sg _ x he⟩
  · next hv => exact .inl hv
  · cases h

theorem fma_stuck {r a b c : Expr} (h : fevalA A G O P fuel env (.FPFMA r a b c) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ (∃ m va, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Stuck) ∨
      (∃ m va vb, feval_rmA A G O P fuel env r = .Ok m ∧ fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fevalA A G O P fuel env c = .Stuck) ∨
      ∃ m va vb vc, feval_rmA A G O P fuel env r = .Ok m ∧ fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fevalA A G O P fuel env c = .Ok vc ∧
      ¬ ∃ e s x y z, va = .FPV e s x ∧ vb = .FPV e s y ∧ vc = .FPV e s z := by
  simp only [fevalA] at h
  split at h
  · next m hm =>
    split at h
    · next va ha =>
      split at h
      · next vb hb =>
        split at h
        · next vc hc =>
          refine .inr (.inr (.inr (.inr ⟨m, va, vb, vc, hm, ha, hb, hc, ?_⟩)))
          rintro ⟨e, s, x, y, z, rfl, rfl, rfl⟩
          simp at h
        · next hc => exact .inr (.inr (.inr (.inl ⟨m, va, vb, hm, ha, hb, hc⟩)))
        · cases h
      · next hb => exact .inr (.inr (.inl ⟨m, va, hm, ha, hb⟩))
      · cases h
    · next ha => exact .inr (.inl ⟨m, hm, ha⟩)
    · cases h
  · next hm => exact .inl hm
  · cases h

end FpStuck

theorem str_lift_ok {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    {cs : List Int} (h : feval_stringA A G O P fuel env e = .Ok cs) :
    ∃ N : Int, ∀ f, N ≤ f → feval_stringA A' G' O P' f env' e' = .Ok cs := by
  obtain ⟨N, hN⟩ := hok _ (fstr_of h)
  exact ⟨N, fun f hf => by rw [feval_stringA, hN f hf]⟩

theorem int_lift_ok {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    {i : Int} (h : feval_intA A G O P fuel env e = .Ok i) :
    ∃ N : Int, ∀ f, N ≤ f → feval_intA A' G' O P' f env' e' = .Ok i := by
  obtain ⟨N, hN⟩ := hok _ (fint_of h)
  exact ⟨N, fun f hf => by rw [feval_intA, hN f hf]⟩

theorem str_lift_stuck {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    (hst : fevalA A G O P fuel env e = .Stuck →
      ∃ m : Int, ∀ f, m ≤ f → fevalA A' G' O P' f env' e' = .Stuck)
    (h : feval_stringA A G O P fuel env e = .Stuck) :
    ∃ m : Int, ∀ f, m ≤ f → feval_stringA A' G' O P' f env' e' = .Stuck := by
  rw [feval_stringA] at h
  cases he : fevalA A G O P fuel env e with
  | Ok v =>
    rw [he] at h
    obtain ⟨N, hN⟩ := hok v he
    exact ⟨N, fun f hf => by rw [feval_stringA, hN f hf]; exact h⟩
  | Stuck =>
    obtain ⟨m, hm⟩ := hst he
    exact ⟨m, fun f hf => by rw [feval_stringA, hm f hf]⟩
  | OutOfFuel => rw [he] at h; cases h

theorem int_lift_stuck {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    (hst : fevalA A G O P fuel env e = .Stuck →
      ∃ m : Int, ∀ f, m ≤ f → fevalA A' G' O P' f env' e' = .Stuck)
    (h : feval_intA A G O P fuel env e = .Stuck) :
    ∃ m : Int, ∀ f, m ≤ f → feval_intA A' G' O P' f env' e' = .Stuck := by
  rw [feval_intA] at h
  cases he : fevalA A G O P fuel env e with
  | Ok v =>
    rw [he] at h
    obtain ⟨N, hN⟩ := hok v he
    exact ⟨N, fun f hf => by rw [feval_intA, hN f hf]; exact h⟩
  | Stuck =>
    obtain ⟨m, hm⟩ := hst he
    exact ⟨m, fun f hf => by rw [feval_intA, hm f hf]⟩
  | OutOfFuel => rw [he] at h; cases h

theorem pids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, pids_length ps]

theorem envOk_beta {A : Asm} {C : Codes} {Cd : Vals} {Bf : Int}
    {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {es : List Expr}
    {tys : List TypeBinding} {vars : List Binding} {env' : Env} {fuel : Int} {vs : List Value}
    {bs : List Binding}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd Bf Γ (.Env tys vars) env' CT)
    (hvs : feval_listA A Gs O Ps fuel (.Env tys vars) es = .Ok vs)
    (hbs : bind_all (param_ids ps) vs = .Ok bs) :
    EnvOk G O P S.cmap C S.kinds Cd Bf (betaCtx Γ (param_ids ps) es (.Lambda ps b))
      (Env.Env tys (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vars)))) env' CT := by
  intro p y k' hp
  unfold betaCtx at hp
  split at hp
  · next hmem =>
    unfold inlineCtx at hp
    split at hp
    · next x hx =>
      obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
      obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
      simp only [fevalA, h1, Result.Ok.injEq] at hw2
      subst hw2
      exact ⟨_, by simpa [env_vars] using lookup_append_of _ hw1, h2, u', h3, h4⟩
    · next i hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
      simp only [fevalA, Result.Ok.injEq] at hw2
      subst hw2
      exact ⟨_, by simpa [env_vars] using lookup_append_of _ hw1, .int i, _,
        ⟨⟨_, rfl⟩, rfl⟩, fun _ _ => by simp only [fevalA]⟩
    · cases hp
  · next hmem =>
    split at hp
    · next hfr =>
      obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ p y k' hp
      refine ⟨u, ?_, h2, u', h3, h4⟩
      simp only [env_vars] at h1 ⊢
      rw [lookup_append_not _ hbs hmem, Inox.Canon.lookup_sort_trim hfr]
      exact h1
    · cases hp

theorem envOk_betaInl {A : Asm} {C : Codes} {Cd : Vals} {Bf : Int}
    {Γ : Id → Option (Expr × LK)} {ps : List Param} {es : List Expr}
    {tys : List TypeBinding} {env env' : Env} {fuel : Int} {vs : List Value}
    {bs : List Binding}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd Bf Γ env env' CT)
    (hvs : feval_listA A Gs O Ps fuel env es = .Ok vs)
    (hbs : bind_all (param_ids ps) vs = .Ok bs) :
    EnvOk G O P S.cmap C S.kinds Cd Bf (inlineCtx Γ (param_ids ps) es)
      (Env.Env tys (append_env bs [])) env' CT := by
  intro p y k' hp
  unfold inlineCtx at hp
  split at hp
  · next x hx =>
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
    obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
    simp only [fevalA, h1, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, h2, u', h3, h4⟩
  · next i hx =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
    simp only [fevalA, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, .int i, _,
      ⟨⟨_, rfl⟩, rfl⟩, fun _ _ => by simp only [fevalA]⟩
  · cases hp

/-! ### Operations on sets and maps that don't get stuck

The operations on the elements of sets and the entries of maps compare values with `value_eq`
only. Where it doesn't get stuck on the values compared (`D`), they don't either, so a set or map
operation of the input gets stuck only where an operand does. An insertion only compares values
without function values inside. -/

section SetOk

theorem so_contains {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {v : Value} (hv : D v) : ∀ {xs : List Value}, (∀ x ∈ xs, D x) →
    Ran (O.set_contains P fuel xs v) fun _ => True
  | [], _ => .ok (by rw [hO.set_contains]) trivial
  | x :: xs, hx => by
    rw [hO.set_contains]
    rcases hD (hx x (.head _)) hv with hb | ⟨b, hb, -⟩
    · exact .inl (by simp only [hb])
    · cases b
      · simp only [hb, Bool.false_eq_true, dite_false]
        exact so_contains hO hD hv fun y hy => hx y (.tail _ hy)
      · exact .ok (by simp only [hb]; rfl) trivial

theorem so_insert {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, contains_function a = false → contains_function b = false →
      D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, D x) (hv : D v) :
    Ran (set_insert O P fuel xs v) fun ys => ∀ y ∈ ys, D y := by
  have hc : ∀ y ∈ v :: xs, D y := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact hx y hy
  unfold set_insert
  split
  · exact .ok rfl hc
  · next hn =>
    rcases so_contains hO (D := fun x => contains_function x = false ∧ D x)
      (fun ha hb => hD ha.1 hb.1 ha.2 hb.2) ⟨by simpa using hn, hv⟩
      (fun x hm => ⟨(mem_without_functions.mp hm).2, hx x (mem_without_functions.mp hm).1⟩)
      with hb | ⟨b, hb, -⟩ <;> rw [hb]
    · exact .inl rfl
    simp only []
    split
    · exact .ok rfl hx
    · exact .ok rfl hc

theorem so_insert_all {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, contains_function a = false → contains_function b = false →
      D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {vs xs : List Value} (hx : ∀ x ∈ xs, D x) (hv : ∀ v ∈ vs, D v) :
    Ran (set_insert_all O P fuel xs vs) fun ys => ∀ y ∈ ys, D y :=
  insert_all_D (fun _ _ => so_insert hO hD) hx hv

theorem so_filter {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {ys : List Value} {keep : Bool} (hy : ∀ y ∈ ys, D y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) → Ran (set_filter O P fuel xs ys keep) fun _ => True
  | [], _ => .ok (by simp only [set_filter]; rfl) trivial
  | x :: xs, hx => by
    rcases so_contains hO hD (hx x (.head _)) hy with hb | ⟨b, hb, -⟩
    · exact .inl (by simp only [set_filter, hb])
    rcases so_filter hO hD (keep := keep) hy (xs := xs) (fun w hw => hx w (.tail _ hw)) with
      hz | ⟨zs, hz, -⟩
    · exact .inl (by simp only [set_filter, hb, hz])
    by_cases hk : b = keep
    · exact .ok (by simp only [set_filter, hb, hz, hk, dite_true]; rfl) trivial
    · exact .ok (by simp only [set_filter, hb, hz, hk, dite_false]; rfl) trivial

theorem so_map_get {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {k d : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      Ran (O.map_get P fuel xs k d) fun _ => True
  | [], _ => .ok (by rw [hO.map_get]) trivial
  | .MapEntry x y :: xs, hx => by
    rw [hO.map_get]
    rcases hD (hx x y (.head _)) hk with hb | ⟨b, hb, -⟩ <;> simp only [hb]
    · exact .inl rfl
    split
    · exact .ok rfl trivial
    · exact so_map_get hO hD hk (fun a c hm => hx a c (.tail _ hm))

theorem so_map_remove {O : Oracle} {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {k : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      Ran (map_remove O P fuel xs k) fun ys => ∀ a b, MapEntry.MapEntry a b ∈ ys → D a
  | [], _ => .ok (by simp only [map_remove]; rfl) (by simp)
  | .MapEntry x y :: xs, hx => by
    rw [map_remove]
    rcases hD (hx x y (.head _)) hk with hb | ⟨b, hb, -⟩ <;> simp only [hb]
    · exact .inl rfl
    split
    · exact so_map_remove hD hk (xs := xs) (fun a c hm => hx a c (.tail _ hm))
    rcases so_map_remove hD hk (xs := xs) (fun a c hm => hx a c (.tail _ hm)) with h1 | ⟨ys, h1, h2⟩ <;>
      simp only [h1]
    · exact .inl rfl
    refine .ok rfl fun a c hm => ?_
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact hx _ _ (.head _)
    · exact h2 a c h

theorem so_map_put {O : Oracle} {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {k v : Value} (hk : D k) {xs : List MapEntry} (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → D a) :
    Ran (map_put O P fuel xs k v) fun ys => ∀ a b, MapEntry.MapEntry a b ∈ ys → D a := by
  rcases so_map_remove hD hk hx with h1 | ⟨ys, h1, h2⟩
  · exact .inl (by simp only [map_put, h1])
  refine .ok (by simp only [map_put, h1]; rfl) fun a c hm => ?_
  rcases List.mem_cons.mp hm with h | h
  · cases h; exact hk
  · exact h2 a c h

theorem so_map_without {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {ks : List Value} (hks : ∀ k ∈ ks, D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      Ran (map_without O P fuel xs ks) fun ys => ∀ a b, MapEntry.MapEntry a b ∈ ys → D a
  | [], _ => .ok (by simp only [map_without]; rfl) (by simp)
  | .MapEntry x y :: xs, hx => by
    rw [map_without]
    rcases so_contains hO hD (hx x y (.head _)) hks with hb | ⟨b, hb, -⟩ <;> simp only [hb]
    · exact .inl rfl
    rcases so_map_without hO hD hks (xs := xs) (fun a c hm => hx a c (.tail _ hm)) with
      h1 | ⟨ys, h1, h2⟩ <;> simp only [h1]
    · exact .inl rfl
    split
    · exact .ok rfl h2
    refine .ok rfl fun a c hm => ?_
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact hx _ _ (.head _)
    · exact h2 a c h

theorem so_map_take {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {xs : List MapEntry} {d : Value} (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → D a) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, D k) →
      (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) → Ran (map_take O P fuel acc ks xs d) fun _ => True
  | [], acc, _, _ => .ok (by simp only [map_take]; rfl) trivial
  | k :: ks, acc, hks, hacc => by
    rw [map_take]
    rcases so_map_get hO hD (d := d) (hks k (.head _)) hx with hr | ⟨r, hr, -⟩ <;> simp only [hr]
    · exact .inl rfl
    rcases so_map_put hD (v := r) (hks k (.head _)) hacc with h1 | ⟨ys, h1, h2⟩ <;> simp only [h1]
    · exact .inl rfl
    exact so_map_take hO hD hx (fun w hw => hks w (.tail _ hw)) h2

theorem so_subset {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → Ran (O.value_eq P fuel a b) fun _ => True)
    {ys : List Value} (hy : ∀ y ∈ ys, D y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) → Ran (O.subset P fuel xs ys) fun _ => True
  | [], _ => .ok (by rw [hO.subset]) trivial
  | x :: xs, hx => by
    rw [hO.subset]
    rcases so_contains hO hD (hx x (.head _)) hy with hb | ⟨b, hb, -⟩ <;> simp only [hb]
    · exact .inl rfl
    split
    · exact so_subset hO hD hy (fun w hw => hx w (.tail _ hw))
    · exact .ok rfl trivial

/-- The entries of a finite map with one more pair get stuck on the entries before it, on its
key, on its value, or on putting it. -/
theorem map_entries_append_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} :
    ∀ {ps : List ExprPair} {x y : Expr} {acc : List MapEntry},
      feval_map_entriesA A G O P fuel env acc (ps ++ [.ExprPair x y]) = .Stuck →
      feval_map_entriesA A G O P fuel env acc ps = .Stuck ∨
      ∃ xs, feval_map_entriesA A G O P fuel env acc ps = .Ok xs ∧
        (fevalA A G O P fuel env x = .Stuck ∨ ∃ xv, fevalA A G O P fuel env x = .Ok xv ∧
          (fevalA A G O P fuel env y = .Stuck ∨ ∃ yv, fevalA A G O P fuel env y = .Ok yv ∧
            map_put O P fuel xs xv yv = .Stuck))
  | [], x, y, acc, h => by
    simp only [List.nil_append, feval_map_entriesA] at h
    refine .inr ⟨acc, by simp only [feval_map_entriesA], ?_⟩
    split at h
    · next xv hx =>
      refine .inr ⟨xv, hx, ?_⟩
      split at h
      · next yv hy =>
        refine .inr ⟨yv, hy, ?_⟩
        split at h
        · simp [] at h
        · assumption
        · cases h
      · next hy => exact .inl hy
      · cases h
    · next hx => exact .inl hx
    · cases h
  | .ExprPair a b :: ps, x, y, acc, h => by
    simp only [List.cons_append, feval_map_entriesA] at h ⊢
    split at h
    · next av ha =>
      split at h
      · next bv hb =>
        split at h
        · next acc2 hp =>
          exact map_entries_append_stuck h
        · exact .inl (by simp)
        · cases h
      · exact .inl (by simp)
      · cases h
    · exact .inl (by simp)
    · cases h

end SetOk

/-- An operand of a set operation that gets stuck as a set gets stuck, where it has a set value
whenever it has one. -/
theorem setA_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {t : Expr} (h : feval_setA A G O P fuel env t = .Stuck)
    (hs : ∀ w, fevalA A G O P fuel env t = .Ok w → ∃ B xs, w = .SetV B xs) :
    fevalA A G O P fuel env t = .Stuck := by
  simp only [feval_setA] at h
  split at h
  · next w hw =>
    obtain ⟨B, xs, rfl⟩ := hs w hw
    cases h
  · assumption
  · cases h

theorem setA_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {t : Expr} {v : Value} (h : feval_setA A G O P fuel env t = .Ok v) :
    fevalA A G O P fuel env t = .Ok v := by
  simp only [feval_setA] at h
  split at h
  · next w hw =>
    split at h
    · cases h; exact hw
    · cases h
  all_goals cases h

theorem has_setV {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {A : Option Ty}
    {e : LK} {w : Value} (h : Has T Cd (.mset A e) w) : ∃ B xs, w = .SetV B xs := by
  cases h; exact ⟨_, _, rfl⟩

/-- What `lowers_stuck` needs under partial functions: where the input has partial functions and
the signature lowers under partial functions, the graphs of the lowered applications,
the codes of the uninterpreted functions and the free functions that calls are lowered to calls
of get stuck where the applications, the uninterpreted calls and the calls of the input do. -/
def PartialOk (Gs G : Graph) (O : Oracle) (Ps _P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes := DCodes.all) : Prop :=
  partialFns Ps = true → S.isPartial = true →
    (∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B,
        codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel, fapply Gs O Ps fuel w vs = .Stuck →
          ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Stuck) ∧
    (∀ f c g, S.unints f = some (c, g) → ∃ gc w', G c = some gc ∧ gc [] = .Ok w' ∧
      (∀ t, S.utyp f [] = some t → ∃ gt, G t = some gt ∧ gt [w'] = .Ok (.BoolV true)) ∧
      ∀ fuel vs, unintEval Gs O Ps fuel f vs = .Stuck → ∀ ks k vs', S.apps g = some (ks, k) →
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
          ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck) ∧
    (∀ f θ c g, S.unintsT f θ = some (c, g) → ∃ gc w', G c = some gc ∧
      gc [] = .Ok w' ∧
      (∀ t, S.utyp f θ = some t → ∃ gt b, G t = some gt ∧ gt [w'] = .Ok (.BoolV b)) ∧
      ∀ fuel vs, unintEvalAt Gs O Ps fuel f θ vs = .Stuck →
        ∀ ks k vs', S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
            ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck) ∧
    GfStuck Gs G O Ps S C Cd CT

/-- A comparison that doesn't get stuck has a result, or runs out of fuel. -/
theorem ran_of_ne {α : Type} {r : Result α} (h : r ≠ .Stuck) : Ran r fun _ => True := by
  cases r with
  | Ok v => exact .ok rfl trivial
  | Stuck => exact absurd rfl h
  | OutOfFuel => exact .inl rfl

/-- The selection of a field that the constructor doesn't have gets stuck in what its values are
lowered to. -/
theorem select_other_stuck {F : Id → Option Id} : ∀ {fs fs' : List Param} {vs' : List Value},
    FieldsOk F (fieldNames fs) (fieldNames fs') → ∀ {sel sel' : Id},
      (∀ g, F g = some sel' → g = sel) → sel ∉ fieldNames fs → select_field fs' vs' sel' = .Stuck
  | [], [], _, _, _, _, _, _ => by simp [select_field]
  | .Param f _ :: fs, .Param f' _ :: fs', v' :: vs', hf, sel, sel', hs, h => by
    simp only [fieldNames, FieldsOk] at hf
    obtain ⟨hff, hr⟩ := hf
    have hne : f' ≠ sel' := fun e => h (hs _ (e ▸ hff) ▸ .head _)
    simp only [select_field, hne, dite_false]
    exact select_other_stuck hr hs fun hm => h (.tail _ hm)
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, _ => by simp [select_field]
  | [], .Param _ _ :: _, _, hf, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf
  | .Param _ _ :: _, [], _, hf, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf

/-- Under partial functions, a construction whose value the invariant of the sort holds of
(`LSig.invTrue`) isn't stuck where its arguments have values. -/
theorem construct_unstuck {C : Codes} {Cd : Vals} {CT : DCodes} [S.Selects Gs] {A : Asm}
    (hO : O.Sound) (hC : Ctors Ps P S) (hSrc : Source Gs G O Ps P S C Cd CT) (hSP : S.isPartial = true)
    {c c' : Id} {θ : List Ty} {es : List Expr} (hc : S.ctors c θ = some c')
    (hT : S.invTrue c es = true) {fuel : Int} {env : Env} {vs : List Value}
    (hvs : feval_listA A Gs O Ps fuel env es = .Ok vs) (tps : List Ty) :
    fconstructA A Gs O Ps fuel env c tps vs ≠ .Stuck := by
  by_cases hH : S.invHead c = true
  · exact (hC.construct_ok hSP hc (.inr hH) (hSrc.inv c) fuel env tps vs).1
  intro hs
  cases hv0 : S.invs c with
  | none =>
    obtain ⟨fs, hcf⟩ := hC.noInv hSP c _ c' hc hv0
    rw [construct_of hcf] at hs; cases hs
  | some q =>
    obtain ⟨p, fields, B⟩ := q
    simp only [LSig.invTrue, hv0, Option.all_some, Bool.or_eq_true, hH, false_or, Bool.and_eq_true, beq_iff_eq,
      Bool.false_eq_true] at hT
    obtain ⟨hq, hI⟩ := hT
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    subst hPs
    rw [fconstructA] at hs
    simp only [hcs, hss] at hs
    have hI0 : fevalA A Gs O (.Program fns cs ss is eqm ft) fuel (Env.Env (bind_types tparams tps (env_types env))
          [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) B = .Ok (.BoolV true) :=
      invVal_eval (tps := erase_all (O.resolve_all (env_types env) tps))
        (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs
          (fun _ _ h => LSig.Selects.none (Gs := Gs) _ (LSig.plainFields_pick hq h)) 1000 B true hI
    split at hs
    · next holds hcall =>
      obtain ⟨_, bs, hbs, hB⟩ := fcall_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
      simp only [bind_all, Result.Ok.injEq] at hbs
      subst hbs
      replace hB := (Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB
      rw [hI0] at hB
      cases hB
      simp at hs
    · next hcall =>
      obtain ⟨_, hb | ⟨bs, hbs, hB⟩⟩ := fcall_stuck_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
      · simp [bind_all] at hb
      simp only [bind_all, Result.Ok.injEq] at hbs
      subst hbs
      replace hB := (Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).stuck hB
      rw [hI0] at hB
      cases hB
    · cases hs

set_option maxHeartbeats 1000000 in
/-- A lowered expression gets stuck where the expression does, with enough fuel, under partial
functions: the instances that the quantifiers of the input skip are skipped by the lowered ones
too. The graphs of the lowered applications get stuck where the applications that they answer
do. -/
theorem lowers_stuck [S.Selects Gs] [G.Reads] [S.Applies Gs] [G.Unfolds] {A : Asm}
    (hO : O.Sound) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hLv : Inox.FMono.Lv Gs O Ps A)
    (hA : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {gs : List (Option Id)} {b b' : Expr}, S.loose = false →
      QuantPs S.qtys Θ ps ps' ks gs → S.quants = true →
      (guardsE (param_ids ps') gs = [] ∨ (param_ids ps').Nodup) →
      Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A env ps b = some r →
          asmC G O P env' ps' (quantBody (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b') = some r)
    (hAs : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A.as env p = some r →
          (asmC G O P).as env' p' = some r)
    (hpf : ∀ f o g ks k, S.funs f o = some (g, ks, k) → partialFns Ps = true) (hSP : S.isPartial = true) (hSL : S.loose = false)
    (hAppS : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B,
        codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel, fapply Gs O Ps fuel w vs = .Stuck →
          ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Stuck)
    (hUnS : ∀ f c g, S.unints f = some (c, g) → ∃ gc w', G c = some gc ∧ gc [] = .Ok w' ∧
      (∀ t, S.utyp f [] = some t → ∃ gt, G t = some gt ∧ gt [w'] = .Ok (.BoolV true)) ∧
      ∀ fuel vs, unintEval Gs O Ps fuel f vs = .Stuck → ∀ ks k vs', S.apps g = some (ks, k) →
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
          ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck)
    (hUnTS : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∃ gc w', G c = some gc ∧
      gc [] = .Ok w' ∧
      (∀ t, S.utyp f θ = some t → ∃ gt b, G t = some gt ∧ gt [w'] = .Ok (.BoolV b)) ∧
      ∀ fuel vs, unintEvalAt Gs O Ps fuel f θ vs = .Stuck →
        ∀ ks k vs', S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
            ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck)
    (hGFS : GfStuck Gs G O Ps S C Cd CT) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n →
          fevalA A Gs O Ps fuel env e = .Stuck →
            ∃ m : Int, ∀ f, m ≤ f → feval G O P f env' (peelK k e') = .Stuck := by
  have hAle := hLv.le hO
  have hAl := hLv.local hO
  have both := lowers_both (A := A) hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
    hLv hA hAs
  have hSt : S.strict = true := LSig.strict_of hSP hSL
  have hDom : ∀ {e : LK}, elK S.eqSorts e = true → ∀ {fuel : Int} {a b : Value},
      Has S.kinds Cd e a → Has S.kinds Cd e b → Ran (O.value_eq Ps fuel a b) fun _ => True :=
    fun hok _ _ _ ha hb => ran_of_ne (hSrc.keeps.ns hok ha hb)
  have hDomF : ∀ {e : LK}, S.insOk e = true → ∀ {fuel : Int} {a b : Value},
      contains_function a = false → contains_function b = false →
        Has S.kinds Cd e a → Has S.kinds Cd e b → Ran (O.value_eq Ps fuel a b) fun _ => True :=
    fun hok _ _ _ ca cb ha hb => ran_of_ne (hSrc.keeps.nsFree hok ca cb ha hb)
  replace both := fun (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
      (h : LowersAt (S.at []) Θ Γ e e' k) => both n (Θ := Θ) h
  have hUnSA : ∀ f θ c g, S.UnintAt f θ c g → ∃ gc w', G c = some gc ∧ gc [] = .Ok w' ∧
      (∀ t, S.utyp f θ = some t → ∃ gt b, G t = some gt ∧ gt [w'] = .Ok (.BoolV b)) ∧
      ∀ fuel vs, unintEvalAt Gs O Ps fuel f θ vs = .Stuck → ∀ ks k vs', S.apps g = some (ks, k) →
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
          ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck := by
    rintro f θ c g (⟨rfl, hu⟩ | hu)
    · obtain ⟨gc, w', h1, h2, h3, h4⟩ := hUnS f c g hu
      exact ⟨gc, w', h1, h2, fun t ht => ⟨_, true, (h3 t ht).choose_spec⟩, h4⟩
    · exact hUnTS f θ c g hu
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  replace ihn := fun (m : Nat) (hm : m < n) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
      (h : LowersAt (S.at []) Θ Γ e e' k) => ihn m hm (Θ := Θ) h
  intro Θ Γ e e' k h
  change LowersAt (S.at []) Θ Γ e e' k at h
  have okAny : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {c c' : Expr}, LowersAt (S.at []) Θ Γ c c' .any →
      ∀ (Bf : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd Bf Γ env env' CT →
      TyOk O Θ env → ∀ fuel : Int, fuel ≤ n → ∀ v,
        fevalA A Gs O Ps fuel env c = .Ok v →
          ∃ v', VK S.cmap C .any v v' CT ∧ ∃ B, ∀ f, B ≤ f → feval G O P f env' c' = .Ok v' := by
    intro Θ Γ c c' hc Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨_, v', r, Ne, -, ev⟩ := (both n hc).1 Bf env env' hΓ hTy fuel hfn v hv
    exact ⟨v', r, max fuel Ne, fun f hf => ev f (by omega)⟩
  have okPrim : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {c c' : Expr} {k : LK},
      LowersAt (S.at []) Θ Γ c c' k →
      (∀ v v', Has S.kinds Cd k v → VK S.cmap C k v v' CT → v' = v) →
      ∀ (Bf : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd Bf Γ env env' CT →
      TyOk O Θ env → ∀ fuel : Int, fuel ≤ n → ∀ v,
        fevalA A Gs O Ps fuel env c = .Ok v →
          ∃ B : Int, ∀ f, B ≤ f → feval G O P f env' c' = .Ok v := by
    intro Θ Γ c c' k hc hk Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hh, v', r, Ne, -, ev⟩ := (both n hc).1 Bf env env' hΓ hTy fuel hfn v hv
    rw [hk v v' hh r] at ev
    exact ⟨max fuel Ne, fun f hf => ev f (by omega)⟩
  induction h
  case letSib x f g s y y' b b' e' k m n0 hs hy hfg hst hb ihy ihb =>
    intro Bf env env' hΓ hTy fuel hfn hst'
    have hya : ∀ v, fevalA A Gs O Ps fuel env y = .Ok v → Has S.kinds Cd (.data s) v :=
      fun v hv => ((both n hy).1 Bf env env' hΓ hTy fuel hfn v hv).1
    cases ha : fevalA A Gs O Ps fuel env (.ADTSelector y f) with
    | Ok w =>
      generalize Expr.ADTSelector y f = a at hs ha hst'
      simp only [fevalA, ha] at hst'
      rw [Inox.Simplified.substL_evalA hAl ha _ _ _ hs] at hst'
      exact ihb Bf env env' hΓ hTy fuel hfn hst'
    | Stuck =>
      have hg : fevalA A Gs O Ps fuel env (.ADTSelector y g) = .Stuck := by
        cases hv : fevalA A Gs O Ps fuel env y with
        | Ok v =>
          have hq := (Bool.and_eq_true_iff.mp hfg).1
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          rw [feval_selectS hq.1 hv] at ha
          rw [feval_selectS hq.2 hv]
          exact selectOf_sib (hC.dataSig []) (hya v hv) hfg ha
        | Stuck => simp only [fevalA, hv]
        | OutOfFuel => simp only [fevalA, hv] at ha; cases ha
      have : Gs.SelFuel := LSig.Selects.selFuel (S := S) inferInstance
      exact ihb Bf env env' hΓ hTy fuel hfn
        (strict_stuck hO (envOk_all hΓ).has (hC.noInv_nof hSP) hg n0 b' hst)
    | OutOfFuel =>
      generalize Expr.ADTSelector y f = a at hs ha hst'
      simp [fevalA, ha] at hst'
  case iteJunct e c a c' a' j ka es fs hf hk hs hs' hc ha ihc iha =>
    intro Bf env env' hΓ hTy fuel hfn hst
    rw [iteFold_eval hf] at hst
    simp only [peelK, peel_junct, spread_append hs hs']
    split at hst
    · next b hb =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) hb (by simp)
      split at hst
      · next hbj =>
        obtain ⟨m1, hm1⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hst)
        exact ⟨max m0 m1, fun f hf => by
          simp only [hm0 f (by omega), hbj, ite_true, bool_of_stuck (hm1 f (by omega))]⟩
      · cases hst
    · next hb =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) hb (by simp)
      exact ⟨m0, fun f hf => by simp only [hm0 f hf]⟩
    · cases hst
  case selCtor c tps as f a e' k hs ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hst
    exact iha Bf env env' hΓ hTy fuel hfn
      ((selAt_eq hO hC hSP (envOk_all hΓ).has hs fuel).symm.trans hst)
  case impTrue a b e' m ha hb ihb =>
    intro Bf env env' hΓ hTy fuel hfn hst
    obtain ⟨h1, -, h3⟩ := trueB_ok (A := A) (G := Gs) (Ps := Ps) hO hC (envOk_all hΓ).has (at_trueB.symm.trans ha)
    refine ihb Bf env env' hΓ hTy fuel hfn (implies_stuck (h1 fuel) (h3 hSP fuel) (fun v hv => ?_) hst)
    have hk := ((both n hb).1 Bf env env' hΓ hTy fuel hfn v hv).1
    cases hk
    exact ⟨_, rfl⟩
  case letSubst x a b b' e' k m hs hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn hst
    simp only [fevalA] at hst
    split at hst
    · next w hw =>
      rw [Inox.Simplified.substL_evalA hAl hw _ _ _ hs] at hst
      exact ihb Bf env env' hΓ hTy fuel hfn hst
    · next hsa =>
      rcases ht hSt with ht | ⟨m, ht⟩
      · exact absurd hsa (total_not_stuck hO (envOk_all hΓ) ht fuel)
      · exact ihb Bf env env' hΓ hTy fuel hfn
          (by have : Gs.SelFuel := LSig.Selects.selFuel (S := S) inferInstance
              exact drop_stuck hO (envOk_all hΓ).has (hC.noInv_ok hSP) m _ ht hsa)
    · cases hst
  case lamLet a b0 x c k hl args hvar hfr ht =>
    intro Bf env env' hΓ hTy fuel hfn hst
    obtain ⟨ps, b, hd⟩ := LSig.NamesLam.lets hl
    exact absurd (hd ▸ hst) (lets_not_stuck hO fuel hΓ.has (ht hSt))
  case minusZeroNeg a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      cases hka
      simp only [arith_minus] at hs; cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eqKept a a' b b' k hk ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        split at hs
        · cases hs
        · next hr =>
          have h' := eq_kept_stuck hO hC.eqCl hSrc.keeps (LSig.eqOk_t hk hSP) ⟨hka, ra⟩
            ⟨hkb, rb⟩ hr
          exact ⟨max fuel (max Ne1 Ne2), fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
              Inox.Bridge.value_eq_fuel hO hC.noEq f fuel, h']⟩
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case andGuard a a' c' b b' ha hc hb iha ihc ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_andA] at hs
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨mc, hmc⟩ := bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
          (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
        cases hb1 : feval_boolA A Gs O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs; cases cb <;> simp [] at hs
        | Stuck =>
          obtain ⟨m1, hm1⟩ := bool_same (okAny hb Bf env env' hΓ hTy fuel hfn)
            (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hb1 (by simp)
          refine ⟨max m0 (max mc m1), fun f hf => ?_⟩
          have hIf : feval_bool G O P f env' (.IfExpr c' b' (.BooleanLiteral false)) = .Stuck := by
            have h2 := hm1 f (by omega)
            rw [feval_boolA] at h2 ⊢
            rw [fevalA, hmc f (by omega)]
            simpa using h2
          simp only [peelK, peel, fevalA, feval_andA, hm0 f (by omega), dite_true, hIf]
        | OutOfFuel => simp only [hb1] at hs; cases hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_andA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case callG f g ks k tps tps' es es' hf ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hcall : fcall Gs O Ps fuel f tps (env_types env) vs = .Stuck := by
        simp only [fevalA, hvsC] at hsC; exact hsC
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hGFS f g ks k hf fuel tps (env_types env) vs vs' hHas hvrs hcall
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [peelK, peel, fevalA, es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      refine ⟨max m 1, fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f' (by omega)))]
    · cases hs
  case lemmaAssume f g ks tps tps' es es' a a' k hpa hf hfr ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    have hlem := hSrc.lem f g ks hf
    simp only [fevalA] at hs
    split at hs
    · next hc =>
      obtain ⟨m, vs, hvs, hleaf⟩ := lemma_leaf hO (hAle.2 _ _ _ hc)
      have hvsA : fevalA A Gs O Ps fuel env (.Tuple es) = .Ok (.TupleV vs) := by
        rw [Inox.FMono.fevalA_tuple_fuelFree (A' := asmC Gs O Ps) hO fuel m hfr]; exact hvs
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hvsA
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      have hq := hlem vs vs' hHas hvrs tps tps' (env_types env) (env_types env') m true hleaf
      obtain ⟨m', hm'⟩ := st_of (ihb Bf env env' hΓ hTy fuel hfn hs)
      exact ⟨max (max 1 (max fuel Ne1)) m', fun f' hf' => by
        simp only [fevalA, feval_boolA, eval_tuple_inv (e1 f' (by omega)), hq f' (by omega),
          ↓reduceIte, dite_true]
        exact hm' f' (by omega)⟩
    · next hc =>
      obtain ⟨m, vs, hvs, hleaf⟩ := lemma_leaf hO (hAle.2 _ _ _ hc)
      have hvsA : fevalA A Gs O Ps fuel env (.Tuple es) = .Ok (.TupleV vs) := by
        rw [Inox.FMono.fevalA_tuple_fuelFree (A' := asmC Gs O Ps) hO fuel m hfr]; exact hvs
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hvsA
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      have hq := hlem vs vs' hHas hvrs tps tps' (env_types env) (env_types env') m false hleaf
      exact ⟨max 1 (max fuel Ne1), fun f' hf' => by
        simp only [fevalA, feval_boolA, eval_tuple_inv (e1 f' (by omega)), hq f' (by omega),
          Bool.false_eq_true, ↓reduceIte]⟩
    · cases hs
  case dropAssume p a a' k hnp ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs; simp [LSig.at, hSP] at hnp
  case dropPropAssume p a a' k hnp ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases hnp with hnp | hnp
    · simp [LSig.at, hSP] at hnp
    obtain ⟨m, hm⟩ := hSrc.holds p (by simpa [LSig.at] using hnp.2) env
    have hT := (Inox.FMono.asmC_as_iff hO).2 ⟨m, hm⟩
    simp only [fevalA] at hs
    split at hs
    · exact iha Bf env env' hΓ hTy fuel hfn hs
    · next hc => rw [hAle.2 _ _ _ hc] at hT; cases hT
    · cases hs
  case letLet x x' a a' b b' ka k hfr ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := st_of (ihb Bf _ _ (envOk_letLet hΓ hfr hka ra)
        (tyOk_types hTy (by cases env; rfl)) fuel hfn hs)
      exact ⟨max m (max fuel Ne1), fun f hf => by
        simp only [fevalA, e1 f (by omega)]; exact hm f (by omega)⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hsa)
      exact ⟨m, fun f hf => by simp only [fevalA, hm f hf]⟩
    · cases hs
  case valTyp t kk k tpt e x' e' hp ht hx h ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := st_of (ihx Bf env env' hΓ hTy fuel hfn hs)
    exact ⟨m, fun f hf => by
      rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
      simp [fevalA, feval_boolA, feval_listA, hm f hf]⟩
  case guardTyp k ts ks as as' p e e' hpf hts ha hat h hp iha ih ihp =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    have hpt : (S.at []).isPartial = true := by simp [LSig.at, hSP]
    rcases hat with hat | ⟨hnp, -⟩
    swap
    · rw [hpt] at hnp; cases hnp
    obtain ⟨vs, hvs⟩ := total_tuple (A := A) (G := Gs) (O := O) (P := Ps) hO (envOk_all hΓ).has hat fuel
    obtain ⟨-, t', rt, Ne, -, e3⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hvs
    obtain ⟨vs', rfl, -⟩ := vk_tuple_inv rt
    obtain ⟨m1, h1⟩ := st_of (ih Bf env env' hΓ hTy fuel hfn hs)
    obtain ⟨m2, h2⟩ := st_of (ihp Bf env env' hΓ hTy fuel hfn hs)
    refine ⟨max 1 (max (max fuel Ne) (max m1 m2)), fun f' hf' => ?_⟩
    obtain ⟨b, hb⟩ := guard_ok (P := P) (O := O) (fuel := f') (by omega)
      (fun t ht => hLamC.bool t (hts t ht)) (eval_tuple_inv (e3 f' (by omega)))
    have hg : feval_bool G O P f' env' (andE (guardCalls ts as')) = .Ok b := by
      rw [feval_boolA, hb]
    cases b with
    | false =>
      have hi : feval_bool G O P f' env' (.Implies (andE (guardCalls ts as')) p) = .Ok true := by
        rw [feval_boolA]; simp [fevalA, hg]
      rw [fevalA, hi]
      exact h1 f' (by omega)
    | true =>
      have h2' := h2 f' (by omega)
      simp only [fevalA] at h2'
      rw [fevalA, feval_boolA]
      simp only [fevalA, hg]
      cases hp' : feval_bool G O P f' env' p with
      | Ok c =>
        rw [hp'] at h2'
        cases c with
        | false => simp
        | true => simpa using h2'
      | Stuck => simp
      | OutOfFuel => rw [hp'] at h2'; simp at h2'
  case varTyp t y kk k tpt e x' e' hp hy ht h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    obtain ⟨w, -, hk2, w', rw', e2⟩ := hΓ y x' kk hy
    obtain ⟨gt, hgt, hgtv⟩ := hLamC.typ t kk ht
    obtain ⟨m, hm⟩ := st_of (ih Bf env env' hΓ hTy fuel hfn hs)
    refine ⟨max 1 (max m Bf), fun f' hf' => ?_⟩
    have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [x']) = .Ok (.BoolV true) := by
      simp only [fevalA, feval_listA, e2 f' (by omega)]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
      exact hgtv w w' hk2 rw'
    simp [fevalA, feval_boolA, ecnd, hm f' (by omega)]
  case appTyp t kk k tpt f x' e' es ht hx h ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    have hs0 := hs
    simp only [fevalA] at hs0
    split at hs0
    · next w hw =>
      obtain ⟨hk2, w', rw', Ne2, -, e2⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn w hw
      obtain ⟨gt, hgt, hgtv⟩ := hLamC.typ t kk ht
      obtain ⟨m, hm⟩ := st_of (ih Bf env env' hΓ hTy fuel hfn hs)
      refine ⟨max 1 (max m (max fuel Ne2)), fun f' hf' => ?_⟩
      have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [x']) = .Ok (.BoolV true) := by
        simp only [fevalA, feval_listA, e2 f' (by omega)]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
        exact hgtv w w' hk2 rw'
      simp [fevalA, feval_boolA, ecnd, hm f' (by omega)]
    · next hsf =>
      obtain ⟨m, hm⟩ := st_of (ihx Bf env env' hΓ hTy fuel hfn hsf)
      exact ⟨m, fun f' hf' => by simp [fevalA, feval_boolA, feval_listA, hm f' hf']⟩
    · cases hs0
  case appResTyp t g ks k0 k tpt f f' x' e' es es' hg ht hf ha hx h ihf iha ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := st_of (ihx Bf env env' hΓ hTy fuel hfn hs)
    exact ⟨m, fun f hf => by
      rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
      simp [fevalA, feval_boolA, feval_listA, hm f hf]⟩
  case unintRes Θ Γ f c g t ks k k' tps θ tpt tps' tpc es es2 e' hu htt hte hg ht ha h hts hgn hgl hgt iha ih _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    obtain ⟨m0, h0⟩ := st_of (ih Bf env env' hΓ hTy fuel hfn hs)
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnSA f θ c g hu
    have ey : ∀ f', 0 < f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    have hkey : ∃ m, ∀ f', m ≤ f' → feval_list G O P f' env' es2 ≠ .OutOfFuel ∧
        feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es2)) = .Stuck := by
      split at hs
      · next vs hvs =>
        have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
          Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
        have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Stuck := by
          rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hsC
        have hUS' := hUS fuel vs hu'
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨gg, hgg, hggs⟩ := hUS' ks k' vs' hg hHas hvrs
        refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
        have hes := eval_tuple_inv (e1 f' (by omega))
        refine ⟨by rw [hes]; simp, ?_⟩
        simp only [fevalA, feval_listA, ey f' (by omega), hes]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
        refine ⟨max m 1, fun f' hf' => ?_⟩
        have hes := tuple_stuck.mp (peelK_stuck (hm f' (by omega)))
        refine ⟨by rw [hes]; simp, ?_⟩
        simp only [fevalA, feval_listA, ey f' (by omega), hes]
      · cases hs
    obtain ⟨m1, h1⟩ := hkey
    have hfree : ∀ ps : List (Expr × Expr), (∀ p ∈ ps, LowersAt (S.at []) Θ Γ p.1 p.2 .any) →
        (∀ p ∈ ps, TotalK Γ p.1 .any) →
        ∃ m, ∀ f', m ≤ f' → ∀ p ∈ ps, ∃ v, feval G O P f' env' p.2 = .Ok v := by
      intro ps
      induction ps with
      | nil => exact fun _ _ => ⟨0, fun _ _ p hp => by cases hp⟩
      | cons p ps ih =>
        intro hL hT
        obtain ⟨m, hm⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
          (fun q hq => hT q (List.mem_cons_of_mem _ hq))
        obtain ⟨v, hv, -⟩ := total_ok hO (A := A) (G := Gs) (O := O) (P := Ps)
          (envOk_all hΓ).has (hT p List.mem_cons_self) fuel
        obtain ⟨-, v', -, Ne, -, e⟩ :=
          (both n (hL p List.mem_cons_self)).1 Bf env env' hΓ hTy fuel hfn v hv
        refine ⟨max m (max fuel Ne), fun f' hf' q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨v', e f' (by omega)⟩
        · exact hm f' (by omega) q hq
    have hpt : (S.at []).isPartial = true := by simp [LSig.at, hSP]
    obtain ⟨m2, h2⟩ : ∃ m, ∀ ts, (S.at []).uguard f θ = some ts →
        ∀ f', m ≤ f' → ∀ p ∈ guardFree ts es es2, ∃ v, feval G O P f' env' p.2 = .Ok v := by
      cases hug : (S.at []).uguard f θ with
      | none => exact ⟨0, fun _ h => by cases h⟩
      | some ts =>
        obtain ⟨m, hm⟩ := hfree _ (hgl ts hug hpt) (hgt ts hug hpt)
        exact ⟨m, fun ts' h => by cases h; exact hm⟩
    refine ⟨max (max m0 m1) (max m2 1), fun f' hf' => ?_⟩
    refine assume_guarded_stuck (fun ts hug => ?_) ?_ (h0 f' (by omega))
    · exact guard_settles (by omega) (fun u hu' => hLamC.bool u (hts ts hug u hu'))
        (hgn ts hug hpt) (h2 ts hug f' (by omega)) (h1 f' (by omega)).1
    · rw [feval_boolA]
      simp [fevalA, feval_listA, (h1 f' (by omega)).2]
  case tdSel e e' i c f' fs ks k he hc hf hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next t ht =>
      obtain ⟨hh, t', rt, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn t ht
      cases hh with
      | tupd hh =>
      simp only at hs
      exact absurd hs (nth_has_ok hh hk)
    · next hse =>
      obtain ⟨m, hm⟩ := st_of (ihe Bf env env' hΓ hTy fuel hfn hse)
      exact ⟨m, fun f hf => by simp only [fevalA, hm f hf]⟩
    · cases hs
  case tdMk c fs ks es es' tps' ha hc iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by
      simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
  case unintRefTyp Θ Γ f c g r t xs ks k0 tps θ tps' tpc tps2 tpc2 tpt es es' es2 ps' pred m hu htt hte hg hr hpq ht
      ha ha2 hp hgn hgl hgt iha iha2 _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnSA f θ c g hu
    have ey : ∀ tpc, ∀ f', 0 < f' →
        feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro tpc f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    -- the call gets stuck, whichever lowering of the arguments it is at
    have key : ∀ tps' tpc es'', LowersAt (S.at []) Θ Γ (.Tuple es) (.Tuple es'') (.tuple ks) →
        (feval_listA A Gs O Ps fuel env es = .Stuck → ∃ m, ∀ f', m ≤ f' →
          feval G O P f' env' (peelK (.tuple ks) (.Tuple es'')) = .Stuck) →
        ∃ m, ∀ f', m ≤ f' → feval_list G O P f' env' es'' ≠ .OutOfFuel ∧ feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'')) = .Stuck := by
      intro tps' tpc es'' ha iha
      split at hs
      · next vs hvs =>
        have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
          Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
        have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Stuck := by
          rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hsC
        have hUS' := hUS fuel vs hu'
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
        refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
        have es := eval_tuple_inv (e1 f' (by omega))
        refine ⟨by rw [es]; simp, ?_⟩
        simp only [fevalA, feval_listA, ey _ f' (by omega), es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha hsl
        refine ⟨max m 1, fun f' hf' => ?_⟩
        have es := tuple_stuck.mp (peelK_stuck (hm f' (by omega)))
        refine ⟨by rw [es]; simp, ?_⟩
        simp only [fevalA, feval_listA, ey _ f' (by omega), es]
      · cases hs
    obtain ⟨m1, h1⟩ := key tps' tpc es' ha fun h =>
      iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr h)
    obtain ⟨m2, h2⟩ := key tps2 tpc2 es2 ha2 fun h =>
      iha2 Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr h)
    -- the arguments that the calls of the typing symbols pass over have values
    have hfree : ∀ ps : List (Expr × Expr), (∀ p ∈ ps, LowersAt (S.at []) Θ Γ p.1 p.2 .any) →
        (∀ p ∈ ps, TotalK Γ p.1 .any) →
        ∃ m, ∀ f', m ≤ f' → ∀ p ∈ ps, ∃ v, feval G O P f' env' p.2 = .Ok v := by
      intro ps
      induction ps with
      | nil => exact fun _ _ => ⟨0, fun _ _ p hp => by cases hp⟩
      | cons p ps ih =>
        intro hL hT
        obtain ⟨m, hm⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
          (fun q hq => hT q (List.mem_cons_of_mem _ hq))
        obtain ⟨v, hv, -⟩ := total_ok hO (A := A) (G := Gs) (O := O) (P := Ps)
          (envOk_all hΓ).has (hT p List.mem_cons_self) fuel
        obtain ⟨-, v', -, Ne, -, e⟩ :=
          (both n (hL p List.mem_cons_self)).1 Bf env env' hΓ hTy fuel hfn v hv
        refine ⟨max m (max fuel Ne), fun f' hf' q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨v', e f' (by omega)⟩
        · exact hm f' (by omega) q hq
    have hpt : (S.at []).isPartial = true := by simp [LSig.at, hSP]
    obtain ⟨m3, h3⟩ := hfree _ (hgl hpt) (hgt hpt)
    refine ⟨max (max m1 m2) (max m3 1), fun f' hf' => ?_⟩
    simp only [peelK, peel]
    refine assume_guarded_stuck (fun ts hts => ?_) ?_ (h1 f' (by omega)).2
    · refine guard_settles (by omega) ((hRef.1 f θ xs r pred hr c g ks k0 hu hg).1 ts hts) (hgn hpt)
        (fun p hp => h3 f' (by omega) p ?_) (h1 f' (by omega)).1
      rw [hts]; exact hp
    · rw [feval_boolA]
      simp only [fevalA]
      rw [feval_andA, feval_boolA]
      simp only [fevalA, feval_listA] at h2 ⊢
      simp only [(h2 f' (by omega)).2]
  case unintTyp f c g t k0 tps θ tpt tpc es e' hu htt hte ht h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, hty, -⟩ := hUnSA f θ c g hu
    obtain ⟨gt, b, hgt, hgtv⟩ := hty t ht
    refine ⟨max m 1, fun f' hf' => ?_⟩
    have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [.FunctionInvocation c tpc []]) =
        .Ok (.BoolV b) := by
      simp only [fevalA, feval_listA, ey]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
      exact hgtv
    cases b <;> simp [peelK, peel, fevalA, feval_boolA, ecnd, peelK_stuck (hm f' (by omega))]
  case int _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bool _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvLit _ _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvSignedLit _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case charLit _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case unitLit =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvLitW _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvSignedLitW _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case strLit _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case strLitS _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case strConcatS h _ _ ih _ _ => exact ih
  case substrS h _ ih _ => exact ih
  case fpLit _ _ _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case rmLit m =>
    intro Bf env env' hΓ hTy fuel hfn hs
    cases m <;> simp only [rmExpr, fevalA] at hs
    all_goals cases hs
  case notAndNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_boolA, feval_andA] at hs
  case andNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_andA] at hs
  case orNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_orA] at hs
  case tupleNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_listA] at hs
  case var x y k hx =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨w, h1, -⟩ := hΓ _ _ _ hx
    simp only [fevalA, h1] at hs
    cases hs
  case frac n d =>
    intro Bf env env' hΓ hTy fuel hfn hs
    exact ⟨0, fun f _ => by simp only [peelK, peel]; simp only [fevalA] at hs ⊢; exact hs⟩
  case error e' k he =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨x, rfl⟩ := he (by simpa [LSig.at] using hSP)
    exact ⟨0, fun f _ => by cases k <;> simp [peelK, peel, fevalA, feval_boolA]⟩
  case weaken e e' k k' _ hsk ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_sub hsk]
    exact ih Bf env env' hΓ hTy fuel hfn hs
  case plus a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case minus a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case times a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case div a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case rem a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case mod a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case cmpChar o o' e a a' b b' ho he ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    subst he
    rcases cmpE_stuck ho hs with hsa | ⟨va, hva, hsb⟩ | ⟨va, vb, hva, hvb⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        cases ho <;> simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
      exact ⟨max (max fuel Ne1) m, fun f hf => by
        cases ho <;>
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨-, va', ⟨x, rfl, -⟩, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨-, vb', ⟨y, rfl, -⟩, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      cases ho <;> simp [fevalA, feval_boolA, hva, hvb, arith_lt, arith_le] at hs
  case lt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case gt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case le a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case ge a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case plusInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case minusInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case timesInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case divInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case modInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case remInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case bin a a' b b' o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_bin, feval_bin, peelK_stuck (hm f hf)]⟩
    · cases hs
  case uminus a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel, fevalA, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case uminusInt a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel, fevalA, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case ratNeg a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel, fevalA, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case un a a' o ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel_un, feval_un, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_un, feval_un, peelK_stuck (hm f hf)]⟩
    · cases hs
  case letIn x a a' b e' ka k ha hb ht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      exact ihb (max (max fuel Bf) (max fuel Ne1)) _ env'
        (envOk_letIn (envOk_mono hΓ (by omega)) hka ra (fun f hf => e1 f (by omega)))
        (tyOk_types hTy (by cases env; rfl)) fuel hfn hs
    · next hsa => exact absurd hsa (total_not_stuck hO (envOk_all hΓ) (ht hSt) fuel)
    · cases hs
  case letSeq x x' a a' b e' ka k hx ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := st_of (ihb (max (max fuel Bf) (max fuel Ne1)) _ env'
        (envOk_letIn (envOk_mono hΓ (by omega)) hka ra (fun f hf => e1 f (by omega)))
        (tyOk_types hTy (by cases env; rfl)) fuel hfn hs)
      exact ⟨max m (max fuel Ne1), fun f hf => by
        simp only [fevalA, e1 f (by omega)]
        cases env'
        exact (fevalA_bind_off Inox.FLocal.asmC_local hx _ _ _ _).trans (hm f (by omega))⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hsa)
      exact ⟨m, fun f hf => by simp only [fevalA, hm f hf]⟩
    · cases hs
  case letDrop x a b e' k hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · exact ihb Bf _ env' (envOk_letDrop hΓ) (tyOk_types hTy (by cases env; rfl)) fuel hfn hs
    · next hsa => exact absurd hsa (total_not_stuck hO (envOk_all hΓ) (ht hSt) fuel)
    · cases hs
  case ite c c' a a' b b' k hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_ite]
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A Gs O Ps fuel env c = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A Gs O Ps fuel env c with
    | Ok cb =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), Bool.false_eq_true, dite_false]; exact hm f (by omega)⟩
      · simp only [dite_true] at hs
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), dite_true]; exact hm f (by omega)⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case assume p p' a a' k hp ha ihp iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A Gs O Ps fuel env p = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hp Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihp Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A Gs O Ps fuel env p with
    | Ok cb =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cb
      · exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf, Bool.false_eq_true, dite_false]⟩
      · simp only [dite_true] at hs
        obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hs)
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), dite_true]; exact hm f (by omega)⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case not a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok cb => simp only [hb0] at hs; cases hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case implies a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        cases hb1 : feval_boolA A Gs O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs; cases hs
        | Stuck =>
          obtain ⟨m1, hm1⟩ := bool_same (okAny hb Bf env env' hΓ hTy fuel hfn)
            (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hb1 (by simp)
          exact ⟨max m0 m1, fun f hf => by
            simp only [peelK, peel, fevalA, hm0 f (by omega), hm1 f (by omega), dite_true]⟩
        | OutOfFuel => simp only [hb1] at hs; cases hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case notNot a a' hh ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have h1 := not_stuck_of hs (fun v hv => by obtain ⟨b, _, rfl⟩ := not_ok hv; exact ⟨_, rfl⟩)
    exact iha Bf env env' hΓ hTy fuel hfn (not_stuck_of h1 (fun _ hv => boolHead_bool hh hv))
  case notTrue a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
      (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h))
      (r := .Stuck) (by rw [feval_boolA, hs]) (by simp)
    exact ⟨m0, fun f hf => by simp [peelK, peel, fevalA, feval_boolA, hm0 f hf]⟩
  case implTrue a b e' h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m0, hm0⟩ := bool_same (okAny h Bf env env' hΓ hTy fuel hfn)
      (fun h => st_of (ih Bf env env' hΓ hTy fuel hfn h))
      (r := .Stuck) (by rw [feval_boolA, hs]) (by simp)
    exact ⟨m0, fun f hf => by simp [peelK, peel, fevalA, feval_boolA, hm0 f hf]⟩

  case andCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_andA] at hs
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (by simp only [fevalA]; exact hs)
        exact ⟨max m0 m, fun f hf => by
          have h1 := hm f (by omega)
          simp only [peelK, peel, fevalA] at h1
          simp only [peelK, peel, fevalA, feval_andA, hm0 f (by omega), dite_true]; exact h1⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_andA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case orCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_orA] at hs
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (by simp only [fevalA]; exact hs)
        exact ⟨max m0 m, fun f hf => by
          have h1 := hm f (by omega)
          simp only [peelK, peel, fevalA] at h1
          simp only [peelK, peel, fevalA, feval_orA, hm0 f (by omega), Bool.false_eq_true,
            dite_false]; exact h1⟩
      · simp at hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_orA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case orGuardLet x C f s y y' b b' e' k m hy hf hs h ihy ih =>
    intro Bf env env' hΓ hTy fuel hfn hst
    rw [feval_orGuardLet hAl (hC.dataSig [])
      (fun v hv => ((both n hy).1 Bf env env' hΓ hTy fuel hfn v hv).1) hf hs] at hst
    exact ih Bf env env' hΓ hTy fuel hfn hst
  case orGroup es e' k j h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    exact ih Bf env env' hΓ hTy fuel hfn (by rw [feval_or_group]; exact hs)
  case andGroup es e' k j h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    exact ih Bf env env' hΓ hTy fuel hfn (by rw [feval_and_group]; exact hs)
  case known e e' k hp h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    exact ih Bf env env' hΓ hTy fuel hfn (by rw [LSig.at_at, known_same hC hAl hΓ]; exact hs)
  case notAndCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => and_bool (by simpa only [fevalA] using hv))
    simp only [fevalA, feval_andA] at hs'
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok ca =>
      simp only [hb0] at hs'
      cases ca
      · simp at hs'
      · simp only [dite_true] at hs'
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, feval_boolA, hs'])
        obtain ⟨v', hv', B, e1⟩ := okAny ha Bf env env' hΓ hTy fuel hfn (.BoolV false)
          (by simp [fevalA, hb0])
        rw [any_prim hv' rfl] at e1
        exact ⟨max m B, fun f hf => by
          have h1 := hm f (by omega)
          simp only [peelK, peel, fevalA] at h1
          simp only [peelK, peel, fevalA, feval_orA, bool_of_ok (e1 f (by omega)),
            Bool.false_eq_true, dite_false]; exact h1⟩
    | Stuck =>
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb0]))
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_orA, bool_of_stuck (hm f hf)]⟩
    | OutOfFuel => simp only [hb0] at hs'; cases hs'
  case implOr a b na b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok ca =>
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨v', hv', B, e1⟩ := okAny ha Bf env env' hΓ hTy fuel hfn (.BoolV false)
          (by simp [fevalA, hb0])
        rw [any_prim hv' rfl] at e1
        cases hb1 : feval_boolA A Gs O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs; cases hs
        | Stuck =>
          obtain ⟨m1, hm1⟩ := bool_same (okAny hb Bf env env' hΓ hTy fuel hfn) (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hb1 (by simp)
          exact ⟨max B m1, fun f hf => by
            simp only [peelK, peel, fevalA, feval_orA, bool_of_ok (e1 f (by omega)),
              Bool.false_eq_true, dite_false, hm1 f (by omega)]⟩
        | OutOfFuel => simp only [hb1] at hs; cases hs
    | Stuck =>
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb0]))
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_orA, bool_of_stuck (hm f hf)]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case iteOr c a nc a' hh hc ha ihc iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A Gs O Ps fuel env c with
    | Ok cc =>
      simp only [hb0] at hs
      cases cc
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨v', hv', B, e1⟩ := okAny hc Bf env env' hΓ hTy fuel hfn (.BoolV false)
          (by simp [fevalA, hb0])
        rw [any_prim hv' rfl] at e1
        obtain ⟨m1, hm1⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hs)
        exact ⟨max B m1, fun f hf => by
          simp only [peelK, peel, fevalA, feval_orA, bool_of_ok (e1 f (by omega)),
            Bool.false_eq_true, dite_false, bool_of_stuck (hm1 f (by omega))]⟩
    | Stuck =>
      obtain ⟨m, hm⟩ := st_of (ihc Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb0]))
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_orA, bool_of_stuck (hm f hf)]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case iteOrElse c b c' b' hh hc hb ihc ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A Gs O Ps fuel env c = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A Gs O Ps fuel env c with
    | Ok cc =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cc
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m1, hm1⟩ := st_of (ihb Bf env env' hΓ hTy fuel hfn hs)
        exact ⟨max m0 m1, fun f hf => by
          simp only [peelK, peel, fevalA, feval_orA, hm0 f (by omega),
            Bool.false_eq_true, dite_false, bool_of_stuck (hm1 f (by omega))]⟩
      · simp at hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_orA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case notImpl a b a' nb ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => impl_bool hv)
    simp only [fevalA] at hs'
    cases hb0 : feval_boolA A Gs O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs'
      cases ca
      · simp at hs'
      · simp only [dite_true] at hs'
        cases hb1 : feval_boolA A Gs O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs'; cases hs'
        | Stuck =>
          obtain ⟨m1, hm1⟩ := st_of (ihb Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb1]))
          exact ⟨max m0 m1, fun f hf => by
            simp only [peelK, peel, fevalA, feval_andA, hm0 f (by omega), dite_true,
              bool_of_stuck (hm1 f (by omega))]⟩
        | OutOfFuel => simp only [hb1] at hs'; cases hs'
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_andA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs'; cases hs'
  case notGt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inl hv))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case notGe a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inr (.inl hv)))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case notLt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inr (.inr (.inl hv))))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case notLe a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inr (.inr (.inr hv))))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [any_prim (vk_opK _ ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [any_prim (vk_opK _ rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case binSigned a a' b b' o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
        have eb := unsigned_of e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega), eb f (by omega)]
          exact bin_signed_stuck hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega),
            peel_stuck (e := b') (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_bin, feval_bin, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case binSignedW a a' b b' w o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
        have eb := unsigned_of e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega), eb f (by omega)]
          exact bin_signed_stuck hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega),
            peel_stuck (e := b') (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_bin, feval_bin, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case unSigned a a' o ho ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_un]
        rw [feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case unSignedW a a' u o ho ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_un]
        rw [feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case narrowSigned a a' u v ha hw hv iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [show Expr.BVNarrowingCast a v = (BvUn.narrow v).e a from rfl, feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel]
        rw [show Expr.BVNarrowingCast a' v = (BvUn.narrow v).e a' from rfl, feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case narrowSignedW a a' u v ha hv hvu iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [show Expr.BVNarrowingCast a v = (BvUn.narrow v).e a from rfl, feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel]
        rw [show Expr.BVNarrowingCast a' v = (BvUn.narrow v).e a' from rfl, feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case binW a a' b b' w o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [rb.2] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_bin, feval_bin, peelK_stuck (hm f hf)]⟩
    · cases hs
  case unW a a' u v o hv ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      cases hka
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_un, feval_un, peelK_stuck (hm f hf)]⟩
    · cases hs
  case neutral e e' w n o hn h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by simp only [peelK, peel_bin, feval_bin, peelK_stuck (hm f hf)]⟩
  case neutralSigned e e' w n o hn h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by
      simp only [peelK, peel, peel_bin, feval_bin, peel_stuck (e := e') (hm f hf)]⟩
  case pullIte e c' a' b' k h ih => exact ih
  case sbvOf a a' w ha iha => exact iha
  case shape e e' k ha hs iha => exact iha
  case opBv e e' a a' o s w h ho ha ih iha => exact ih
  case ofSbv a a' w ha iha => exact iha
  case bvTyped e e' s w h ht ih => exact ih
  case resign e e' h hso ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
  case toUnsigned a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [ra.2] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      cases hs
    · next hsa => exact iha Bf env env' hΓ hTy fuel hfn hsa
    · cases hs
  case toSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      have he : sK (S.at []) w = .bv false w := by simp [sK, LSig.at, hSP]
      rw [he] at hka
      cases hka
      cases hs
    · next hsa => exact iha Bf env env' hΓ hTy fuel hfn hsa
    · cases hs
  case int2bv a a' w s ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · cases hs
    · next hsi =>
      rw [feval_intA] at hsi
      split at hsi
      · next va hva =>
        obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
        cases hka; cases hsi
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, int_of_stuck (peelK_stuck (hm f hf))]⟩
      · cases hsi
    · cases hs
  case int2bvSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · cases hs
    · next hsi =>
      rw [feval_intA] at hsi
      split at hsi
      · next va hva =>
        obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
        cases hka; cases hsi
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, int_of_stuck (peelK_stuck (hm f hf))]⟩
      · cases hsi
    · cases hs
  case bv2int a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨v', hv', B, e1⟩ := okAny ha Bf env env' hΓ hTy fuel hfn va hva
      refine ⟨B, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, e1 f hf]
      exact any_nonBv hv' _ hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case bv2intSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      cases hka; cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        rw [show peelK .int (signedInt a' w) = signedInt a' w from rfl]
        exact signedInt_stuck (peelK_stuck (hm f hf))⟩
    · cases hs
  case forallQ ps ps' ks gs b b' hl hT hqt hn hb ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propNot a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propImplies a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propEquals a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propIf c c' a a' b b' hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propAndNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propOrNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propAndCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propOrCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propAssume Θ Γ p p' a a' k hpa hp ha ihp iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next hc =>
      have hc' := hAs (Θ := Θ) hp Bf env env' hΓ hTy true hc
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hs)
      exact ⟨m, fun f hf => by simp only [fevalA, hc', hm f hf]⟩
    · next hc =>
      have hc' := hAs (Θ := Θ) hp Bf env env' hΓ hTy false hc
      exact ⟨0, fun f hf => by simp only [fevalA, hc']⟩
    · cases hs
  case iteVar x c' a a' b b' k hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_ite]
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A Gs O Ps fuel env (.Variable x) = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A Gs O Ps fuel env (.Variable x) with
    | Ok cb =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), Bool.false_eq_true, dite_false]; exact hm f (by omega)⟩
      · simp only [dite_true] at hs
        have hx := eval_bool_ok hb0
        simp only [fevalA] at hx
        obtain ⟨m, hm⟩ := iha Bf env env' (by
          intro z y k' hz
          unfold trueCtx at hz
          split at hz
          · next hzx =>
            subst hzx
            simp only [Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, rfl⟩ := hz
            exact ⟨_, hx, .bool true, _, ⟨⟨_, rfl⟩, rfl⟩, fun f _ => by simp [fevalA]⟩
          · exact hΓ z y k' hz) hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), dite_true]; exact hm f (by omega)⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case plusZero a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka; cases hkb; simp [arith_plus] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case timesOne a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka; cases hkb; simp [arith_times] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case plusZeroId a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      have he : zeroK (S.at []) = .int := by simp [zeroK, LSig.at, hSP]
      rw [he] at hka
      cases hka; simp [arith_plus] at hs
    · next hsa => exact iha Bf env env' hΓ hTy fuel hfn hsa
    · cases hs
  case ratBin e e' a a' b b' h ho ha hb ih iha ihb => exact ih
  case tupSel e e' i he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next t ht =>
      obtain ⟨t', rt, B, e1⟩ := okAny he Bf env env' hΓ hTy fuel hfn t ht
      refine ⟨B, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, e1 f hf]
      cases vk_any.mp rt with
      | tuple hs' => exact nth_stuck_len (anyRs_length hs') hs
      | prim hp => exact hs
      | @kind k _ _ hk _ r =>
        cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
        · cases vk_data.mp r; rfl
        all_goals (cases t <;> cases t' <;> first | rfl | exact r.elim)
      | _ => rfl
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case tupSelK e e' i ks k he hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next t ht =>
      obtain ⟨hh, t', rt, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn t ht
      obtain ⟨vs, rfl⟩ : ∃ vs, t = .TupleV vs := by cases hh <;> exact ⟨_, rfl⟩
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      simp only at hs
      refine ⟨max fuel Ne1, fun f hf => ?_⟩
      simp only [fevalA, e1 f (by omega)]
      exact nth_vks_stuck (vks_all hvks) hs
    · next hsa =>
      obtain ⟨m, hm⟩ := st_of (ihe Bf env env' hΓ hTy fuel hfn hsa)
      exact ⟨m, fun f hf => by simp only [fevalA, hm f hf]⟩
    · cases hs
  case tupAny ks es es' ha hp iha => exact iha
  case tupleCons e e' es es' k ks he hr ihe ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hl := tuple_stuck.mp hs
    rw [feval_listA] at hl
    split at hl
    · next v hv =>
      obtain ⟨-, v', rv, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn v hv
      split at hl
      · cases hl
      · next hr' =>
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hr')
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          have h1 := tuple_stuck.mp (hm f (by omega))
          simp only [peelK, peel]
          rw [tuple_stuck, feval_listA, e1 f (by omega)]
          simp only [h1]⟩
      · cases hl
    · next hsa =>
      obtain ⟨m, hm⟩ := st_of (ihe Bf env env' hΓ hTy fuel hfn hsa)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel]
        rw [tuple_stuck, feval_listA, hm f hf]⟩
    · cases hl
  case tupleSel es i e e' k hi h ht ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hl : feval_listA A Gs O Ps fuel env es with
    | Ok vs' =>
      simp only [hl] at hs
      exact absurd hs (nth_ok_of hl hi)
    | Stuck =>
      obtain ⟨a, ha, has⟩ := list_stuck hl
      rcases ht hSt a ha with rfl | hT
      · exact ih Bf env env' hΓ hTy fuel hfn has
      · exact absurd has (total_not_stuck hO (envOk_all hΓ) hT fuel)
    | OutOfFuel => simp only [hl] at hs; cases hs
  case strConcat a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next x hx =>
      obtain ⟨N1, h1⟩ := str_lift_ok oa hx
      split at hs
      · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := str_lift_stuck ob
          (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hsb
        exact ⟨max N1 m, fun f hf => by
          simp only [peelK, peel, fevalA, h1 f (by omega), hm f (by omega)]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, hm f hf]⟩
    · cases hs
  case concatNil a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next x hx =>
      obtain ⟨N1, h1⟩ := str_lift_ok oa hx
      split at hs
      · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := str_lift_stuck ob
          (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hsb
        exact ⟨max N1 m, fun f hf => by
          simp only [peelK, peel]
          rw [fevalA, h1 f (by omega)]
          simp only []
          rw [feval_stringA, fevalA, hm f (by omega)]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel]; rw [fevalA, hm f hf]⟩
    · cases hs
  case strLen a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, hm f hf]⟩
    · cases hs
  case substr a a' b b' c c' ha hb hc iha ihb ihc =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kint Bf env env' hΓ hTy fuel hfn
    have oc := okPrim hc kint Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next x hx =>
      obtain ⟨N1, h1⟩ := str_lift_ok oa hx
      split at hs
      · next i hi =>
        obtain ⟨N2, h2⟩ := int_lift_ok ob hi
        split at hs
        · split at hs <;> cases hs
        · next hsc =>
          obtain ⟨m, hm⟩ := int_lift_stuck oc
            (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) hsc
          exact ⟨max (max N1 N2) m, fun f hf => by
            simp only [peelK, peel, fevalA, h1 f (by omega), h2 f (by omega), hm f (by omega)]⟩
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := int_lift_stuck ob
          (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hsb
        exact ⟨max N1 m, fun f hf => by
          simp only [peelK, peel, fevalA, h1 f (by omega), hm f (by omega)]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, hm f hf]⟩
    · cases hs
  case plusZeroReal a a' b b' d hd ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka with | real h1 => cases hkb with | real h2 =>
        simp [arith_plus, real, Int.ne_of_gt (Int.mul_pos h1.1 h2.1)] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case timesOneReal a a' b b' d hd ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka with | real h1 => cases hkb with | real h2 =>
        simp [arith_times, real, Int.ne_of_gt (Int.mul_pos h1.1 h2.1)] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eqSigned a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨N1, h1⟩ := oa va hva
      have ha1 : ∀ f, N1 ≤ f → ∃ u, feval G O P f env' a' = .Ok u := fun f hf =>
        let ⟨_, _, hu, _⟩ := signed_ok (h1 f hf); ⟨_, hu⟩
      split at hs
      · next vb hvb =>
        obtain ⟨N2, h2⟩ := ob vb hvb
        split at hs
        · cases hs
        · next hr =>
          obtain ⟨_, _, -, rfl⟩ := signed_ok (h1 N1 (Int.le_refl _))
          obtain ⟨_, _, -, rfl⟩ := signed_ok (h2 N2 (Int.le_refl _))
          rw [hO.value_eq] at hr
          simp at hr
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max N1 m, fun f hf => by
          obtain ⟨u, hu⟩ := ha1 f (by omega)
          have hb' := peel_stuck (by simpa only [peelK, peel] using hm f (by omega))
          simp only [peelK, peel, fevalA, hu, hb']⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        have ha' := peel_stuck (by simpa only [peelK, peel] using hm f hf)
        simp only [peelK, peel, fevalA, ha']⟩
    · cases hs
  case adt c c' ks tps tps' es es' hc ha hp hni iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next hvs => exact absurd hs (construct_unstuck hO hC hSrc hSP (ctorAt_val hO hC hTy hc) (hni hSP) hvs _)
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    · cases hs
  case adtData c c' s ks tps tps' es es' hc hk htp ha hni iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next hvs => exact absurd hs (construct_unstuck hO hC hSrc hSP (ctorAt_val hO hC hTy hc) (hni hSP) hvs _)
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    · cases hs
  case adtInv c c' p fields B I J n0 ks k0 tps tps' es es' hc hv0 hq hI hi ha hk0 ht ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      subst hPs
      rw [fconstructA] at hs
      simp only [hcs, hss] at hs
      have hI0 := fun (r : Result Value) (hB : fevalA A Gs O
          (.Program fns cs ss is eqm ft) fuel (Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) B = r) =>
        (instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env) tps))
          (env1 := Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
          (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs rfl
            (fun _ _ h => LSig.Selects.none (Gs := Gs) _ (LSig.plainFields_pick hq h)) n0 B I
            hI).symm.trans hB
      split at hs
      · next holds hcall =>
        obtain ⟨_, bs, hbs, hB⟩ := fcall_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB)
        obtain ⟨hkI, w', r1, Ne1, -, e1⟩ := (both n hi).1 Bf env env' hΓ hTy fuel hfn _ hB
        rw [vk_primLike_eq rfl r1] at e1
        exact ⟨max fuel Ne1, fun f hf => by
          simp only [peelK, peel]
          exact assume_stuck (e1 f (by omega)) (fun b hb => by
            subst hb; cases b
            · rfl
            · simp at hs)⟩
      · next hcall =>
        obtain ⟨_, hb | ⟨bs, hbs, hB⟩⟩ := fcall_stuck_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
        · simp [bind_all] at hb
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).stuck hB)
        obtain ⟨m, hm⟩ := ihi Bf env env' hΓ hTy fuel hfn hB
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_boolA, peelK_stuck (hm f hf)]⟩
      · cases hs
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      exact absurd hsa (total_not_stuck hO (envOk_all hΓ) (ht hSt a ha') fuel)
    · cases hs
  case isCtor e e' c c' hc he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨v', r, B1, e1⟩ := okAny he Bf env env' hΓ hTy fuel hfn va hva
      exact ⟨B1, fun f hf => by
        simp only [peelK, peel, fevalA, e1 f hf]; exact isCtor_stuck r c c' hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case isCtorData e e' c c' s0 hc he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨-, v', r, B1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn va hva
      exact ⟨max fuel B1, fun f hf => by
        simp only [peelK, peel, fevalA, e1 f hf]; exact isCtor_stuck (vk_sub (k' := .any) rfl r) c c' hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case sel e e' f0 f0' hf hqf he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, LSig.Selects.none (Gs := Gs) _ hqf] at hs
    split at hs
    · next va hva =>
      obtain ⟨v', r, B1, e1⟩ := okAny he Bf env env' hΓ hTy fuel hfn va hva
      refine ⟨B1, fun f hf' => ?_⟩
      simp only [peelK, peel, fevalA, e1 f hf', Graph.Reads.sel]
      have hA : ∀ {c c' : Id} {tps tps' : List Ty} {ws ws' : List Value} {θ : List Ty},
          S.ctors c θ = some c' →
          (C.rep c tps ws).length = ws'.length → va = .ADTV c tps ws → v' = .ADTV c' tps' ws' →
          (match v' with
            | .ADTV c tps vs => match P with
              | .Program _ cs _ _ _ _ => match lookup_ctor cs c with
                | .Ok k => match k with
                  | .Constructor _ _ fs => select_field fs vs f0'
                | .Stuck => .Stuck
                | .OutOfFuel => .OutOfFuel
            | _ => .Stuck) = Result.Stuck := by
        intro c c' tps tps' ws ws' θ hc hl hv hv'
        subst hv hv'
        obtain ⟨s1, fs, fs', hS, hP, hfs, -⟩ := hC.ctor c _ c' hc
        have hS0 := hS
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [hcs] at hs
        simp only [hcs']
        cases hq : S.quots c with
        | false =>
          rw [hSrc.own c hq] at hl
          exact select_lowered_stuck hfs hl (hC.field1 _ _ hf s1).2 hs
        | true =>
          exact select_other_stuck hfs (hC.field1 _ _ hf s1).2 fun hm => by
            exact Bool.noConfusion ((hC.quotF c fs hS0 hq f0 hm).symm.trans hqf)
      cases vk_any.mp r with
      | prim hp => cases va <;> simp [IsPrim] at hp ⊢
      | adt hc hws => exact hA hc (anyRs_length hws) rfl rfl
      | @kind k _ _ hk _ r =>
        cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
        · cases vk_data.mp r with
          | mk hc _ hws => exact hA hc (vks_length (vks_rels.mpr hws)).1 rfl rfl
        all_goals (cases va <;> cases v' <;> first | rfl | exact r.elim)
      | _ => rfl
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf' => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf')]⟩
    · cases hs
  case selData e e' f0 f0' s0 k0 hf hk hqf he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, LSig.Selects.none (Gs := Gs) _ hqf] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, v', r, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn va hva
      refine ⟨max fuel Ne1, fun f hf' => ?_⟩
      simp only [peelK, peel, fevalA, e1 f (by omega), Graph.Reads.sel]
      cases vk_data.mp r with
      | @mk c c' tps tps' _ _ ws ws' hc hck0 hws =>
        cases hka with
        | @data _ _ _ ks _ hck hks _ =>
        obtain rfl := hC.kindsFn hck hck0
        obtain ⟨s1, fs, fs', hS, hP, hfs, hs1⟩ := hC.ctor c _ c' hc
        obtain rfl := hs1 _ _ hck
        have hS0 := hS
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [hcs] at hs
        simp only [hcs']
        cases hq : S.quots c with
        | false =>
          rw [hSrc.own c hq] at hws
          exact select_lowered_stuck hfs (vks_length (vks_rels.mpr hws)).1 (fun g hg => hC.fieldInj _ _ _ _ hg hf) hs
        | true =>
          exact select_other_stuck hfs (fun g hg => hC.fieldInj _ _ _ _ hg hf) fun hm => by
            exact Bool.noConfusion ((hC.quotF c fs hS0 hq f0 hm).symm.trans hqf)
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf' => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf')]⟩
    · cases hs
  case selRead f f' s k0 a a' hr ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gs, hGs, hrd⟩ := hSrc.selRead f s f' k0 hr
    rw [fevalA_select] at hs
    split at hs
    · next x hx =>
      exfalso
      obtain ⟨hkx, x', rx, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn x hx
      obtain ⟨r, r', h1, -⟩ := hrd x x' hkx rx
      simp only [Graph.select, hGs, h1] at hs
      cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf' => by
        have ha' := peelK_stuck (hm f hf')
        cases k0 <;> simp only [peelK, peel, fevalA, ha']⟩
    · cases hs
  case quot c c' g s k0 tps tps' tps0 a a' hq htp hc' ha hni iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      rcases hni hSP with hni | hp
      · exact absurd hs (construct_unstuck hO hC hSrc hSP hc' hni hvs _)
      generalize hθ : erase_all (tps.map (tyAt _)) = θ at hq hc'
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      simp only [fevalA, hvsC] at hsC
      simp only [feval_listA] at hvs
      split at hvs
      · next x hx =>
        cases hvs
        obtain ⟨hkx, x', rx, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn x hx
        obtain ⟨_, _, _, -, hP, -⟩ := hC.ctor c _ c' hc'
        obtain ⟨gg, hgg, hst⟩ := hSrc.part c _ g s k0 hq hp
        have hd : ¬ Cd.data (.ADTV c θ [x]) := fun hd => by
          obtain ⟨N, hN⟩ := hSrc.partOk c _ g s k0 hq hp _ hd env tps (by rw [resolve_all_tyAt hO hTy htp]; exact hθ)
          have h2 := construct_mono (A := asmC Gs O Ps) (G := Gs) (P := Ps) hO
            (Int.le_max_left fuel N) env c tps [x]
          rw [hN _ (Int.le_max_right _ _)] at h2
          cases h2.stuck hsC
        refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
        simp only [peelK, peel]
        exact classCall_stuck hP hgg (fun tps' => (hst x x' hkx rx c' tps' hc').resolve_left hd) (by omega)
          (e1 f' (by omega)) _ _
      · cases hvs
      · cases hvs
    · next hsl =>
      simp only [feval_listA] at hsl
      split at hsl
      · cases hsl
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · cases hsl
    · cases hs
  case quotInv c c' f g q s k0 tps tps' tps0 a a' b' J xs es' hnp hq htp hc' hf hb hi ha ihi iha =>
    obtain ⟨hp, hJ⟩ := hnp hSP
    generalize hθ : erase_all (tps.map (tyAt _)) = θ at hq hc'
    intro Bf env env' hΓ hTy fuel hfn hs
    have hpl : ∀ J r, peel (lets xs es' (.Assume J r)) = lets xs es' (.Assume J r) := fun J r => peel_lets rfl _ _
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      simp only [fevalA, hvsC] at hsC
      simp only [feval_listA] at hvs
      split at hvs
      · next x hx =>
        cases hvs
        obtain ⟨hkx, x', rx, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn x hx
        obtain ⟨_, _, _, -, hP, -⟩ := hC.ctor c _ c' hc'
        obtain ⟨gg, hgg, hst⟩ := hSrc.part c _ g s k0 hq hp
        obtain ⟨env1, hlow, eb⟩ := repEnv_ok hb e1
        have hd : ¬ Cd.data (.ADTV c θ [x]) := fun hd => by
          obtain ⟨N, hN⟩ := hSrc.partOk c _ g s k0 hq hp _ hd env tps (by rw [resolve_all_tyAt hO hTy htp]; exact hθ)
          have h2 := construct_mono (A := asmC Gs O Ps) (G := Gs) (P := Ps) hO
            (Int.le_max_left fuel N) env c tps [x]
          rw [hN _ (Int.le_max_right _ _)] at h2
          cases h2.stuck hsC
        refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
        simp only [peelK, hpl]
        rw [hlow _ f' (by omega)]
        exact invJ_stuck hJ hP hgg (fun tps' => (hst x x' hkx rx c' tps' hc').resolve_left hd) (by omega)
          (eb f' (by omega)) _
      · cases hvs
      · cases hvs
    · next hsl =>
      simp only [feval_listA] at hsl
      split at hsl
      · cases hsl
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        refine ⟨m, fun f hf => ?_⟩
        simp only [peelK, hpl]
        have ha' := peelK_stuck (hm f hf)
        rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨y, rfl, rfl, rfl, hfr⟩
        · exact invJ_stuck_arg hJ ha' _
        · cases env' with
          | Env tys' l' =>
          refine lets_stuck (fun z hz => ?_) rfl ?_
          · cases List.mem_singleton.mp hz; exact hfr
          · simp only [feval_listA, ha']
      · cases hsl
    · cases hs
  case read f f' s k0 tps a a' hr ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gs, hGs, hrd⟩ := hSrc.read f s f' k0 hr
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      exfalso
      simp only [feval_listA] at hvs
      split at hvs
      · next x hx =>
        cases hvs
        obtain ⟨hkx, x', rx, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn x hx
        obtain ⟨r, r', h1, -⟩ := hrd x x' hkx rx
        rw [fcallA] at hs
        split at hs
        · cases hs
        · rw [hGs] at hs
          dsimp only at hs
          rw [h1] at hs
          cases hs
      · cases hvs
      · cases hvs
    · next hsl =>
      simp only [feval_listA] at hsl
      split at hsl
      · cases hsl
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨m, fun f hf => by
          have ha' := peelK_stuck (hm f hf)
          cases k0 <;> simp only [peelK, peel, fevalA, ha']⟩
      · cases hsl
    · cases hs
  case lam ps b c k hl args hvar hfreeA =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case call Θ Γ f g ks k0 tps tps' es es' o hf hi ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases hGf : Gs f with _ | gs
    swap
    · obtain ⟨gg, hgg, hans⟩ := hSrc.ans f _ g ks k0 gs hf hGf
      simp only [fevalA] at hs
      split at hs
      · next vs hvs =>
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        have hpos : ¬ fuel ≤ 0 := by
          intro h0; rw [fcallA, dite_eq_left h0] at hs; cases hs
        rw [fcallA, dite_eq_right_of_eq_false (eq_false hpos), hGf] at hs
        refine ⟨max fuel Ne1, fun f' hf' => ?_⟩
        simp only [peelK, peel, fevalA, eval_tuple_inv (e1 f' (by omega))]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact (hans vs vs' hHas hvrs).2 hs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
      · cases hs
    rcases hG f o g ks k0 hf hGf with hGn | ⟨gg, hgg, hans⟩
    swap
    · simp only [fevalA] at hs
      split at hs
      · next vs hvs =>
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        refine ⟨max 1 (max fuel Ne1), fun f' hf' => ?_⟩
        simp only [peelK, peel, fevalA, eval_tuple_inv (e1 f' (by omega))]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact (hans Θ tps (env_types env) vs vs' hTy hi hHas hvrs fuel).2 (hpf f o g ks k0 hf) hSP ((Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl fuel) _ _ _ _).stuck hs)
      · next hsl =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
      · cases hs
    obtain ⟨tparams, params, params', body, body1, body', hFS, hFP, hnd, hl1, hl2, hTo, hlow⟩ :=
      hF f o g ks k0 hf hGf
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hpos, hb | ⟨bs, hbs, hbody⟩⟩ := fcall_stuck_inv hGf hFS hs
      · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := params) (vs := vs)
          (by rw [hl1, (vks_length hvrs).2])
        rw [hbs] at hb; cases hb
      obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
      cases n with
      | zero => omega
      | succ m =>
      have hTyf : TyOk O ((S.at Θ).scope o tparams).tenv
          (Env.Env (bind_types tparams tps (env_types env)) bs) := tyOk_scope hO hTy hi
      obtain ⟨m2, hm2⟩ := ihn m (Nat.lt_succ_self m) hlow 0
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types [] tps' (env_types env')) bs') (envOk_params hl 0)
        hTyf (fuel - 1) (by omega)
        (((hTo A hLv (hLv.local hO) hC.kindsIn Cd hLamC.pred (bind_types tparams tps (env_types env)) vs bs hHas hbs hTyf
          (fuel - 1)).2 hSP).1
          hbody)
      refine ⟨max (max fuel Ne1) (m2 + 1), fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [fcall_fun hGn hFP (by omega) _ _ hbs']
      exact peelK_stuck (hm2 (f' - 1) (by omega))
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    · cases hs
  case inline f tps es e' k0 ps body hf hl hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨tparams, hFS, hFT⟩ := hInl f ps body hf
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hpos, hb0 | ⟨bs, hbs, hbody⟩⟩ := fcall_stuck_inv (hSrc.inl _ _ _ hf) hFS hs
      · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by rw [hl, list_length hvs])
        rw [hbs] at hb0; cases hb0
      have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
      have hTy0 := tyOk_inlEnv hO S (hFT · ·) hTy tps bs
      exact ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) hbody
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      exact absurd hsa (total_not_stuck hO (envOk_all hΓ) (ht hSt a ha') fuel)
    · cases hs
  case inlineArgs ω f tps es e' k0 ps body E st b0 hf hl hz ha hb hs0 ht _ ihb ihs =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨tparams, hFS, hFT⟩ := hInl f ps body hf
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hpos, hb0 | ⟨bs, hbs, hbody⟩⟩ := fcall_stuck_inv (hSrc.inl _ _ _ hf) hFS hs
      · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by rw [hl, list_length hvs])
        rw [hbs] at hb0; cases hb0
      obtain ⟨B1, -, -, hE⟩ := envOk_args (tys := bind_types tparams tps (env_types env)) hΓ hvs
        hbs hz fun p a k hp => (both n (ha p a k hp)).1 Bf env env' hΓ hTy fuel hfn
      have hTy0 := tyOk_inlEnv hO S (hFT · ·) hTy tps bs
      exact ihb B1 _ env' hE hTy0 (fuel - 1) (by omega) hbody
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      rcases ht hSt a ha' with ht | ⟨hst, m, ht⟩
      · exact absurd hsa (total_not_stuck hO (envOk_all hΓ) ht fuel)
      · exact ihs hst Bf env env' hΓ hTy fuel hfn
          (by have : Gs.SelFuel := LSig.Selects.selFuel (S := S) inferInstance
              exact drop_stuck hO (envOk_all hΓ).has (hC.noInv_ok hSP) m _ ht hsa)
    · cases hs
  case beta ps b es e' k0 hβ hb ht hl ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    cases env with
    | Env tys vars =>
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      simp only [capture, (LSig.Applies.beta (S := S) ps b _ hβ).2,
        fapplyA_unfold (LSig.Applies.beta (S := S) ps b _ hβ).1] at hs
      split at hs
      · cases hs
      · next hpos =>
        split at hs
        · next bs hbs =>
          have hE := envOk_beta (b := b) hΓ hvs hbs
          exact ihb Bf _ env' hE hTy (fuel - 1) (by omega) hs
        · next hbs =>
          obtain ⟨bs, hb2⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
            (by rw [list_length hvs, ← hl (by simpa [LSig.at] using hSP), pids_length])
          rw [hb2] at hbs; cases hbs
        · cases hs
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      exact absurd hsa (total_not_stuck hO (envOk_all hΓ) (ht hSt a ha') fuel)
    · cases hs
  case betaInl f tps ps b es e' k0 hf hβ hb ht hl ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨tparams, hFS, hFT⟩ := hInl f [] (.Lambda ps b) hf
    simp only [fevalA] at hs
    split at hs
    · next cl hcl =>
      split at hs
      · next vs hvs =>
        split at hcl
        · next ws hws =>
          obtain ⟨_, bs0, hbs0, hbody⟩ := fcall_inv (hSrc.inl _ _ _ hf) hFS hcl
          simp only [bind_all] at hbs0
          cases ws with
          | cons _ _ => simp at hbs0
          | nil =>
          simp only [Result.Ok.injEq] at hbs0
          subst hbs0
          simp only [fevalA, Result.Ok.injEq] at hbody
          subst hbody
          simp only [capture, (LSig.Applies.beta (S := S) ps b _ hβ).2,
        fapplyA_unfold (LSig.Applies.beta (S := S) ps b _ hβ).1] at hs
          split at hs
          · cases hs
          · next hpos =>
            split at hs
            · next bs hbs =>
              have hE := envOk_betaInl (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
              have hTy0 := tyOk_inlEnv hO S (hFT · ·) hTy tps (append_env bs [])
              exact ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) hs
            · next hbs =>
              obtain ⟨bs, hb2⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
                (by rw [list_length hvs, ← hl (by simpa [LSig.at] using hSP), pids_length])
              rw [hb2] at hbs; cases hbs
            · cases hs
        · cases hcl
        · cases hcl
      · next hsl =>
        obtain ⟨a, ha', hsa⟩ := list_stuck hsl
        exact absurd hsa (total_not_stuck hO (envOk_all hΓ) (ht hSt a ha') fuel)
      · cases hs
    · next hscl =>
      split at hscl
      · next ws hws =>
        simp only [feval_listA, Result.Ok.injEq] at hws
        subst hws
        obtain ⟨_, hb0 | ⟨bs, hbs, hB⟩⟩ := fcall_stuck_inv (hSrc.inl _ _ _ hf) hFS hscl
        · simp [bind_all] at hb0
        · simp only [fevalA] at hB
          cases hB
      · simp [feval_listA] at *
      · cases hscl
    · cases hs
  case unintRef f c g r xs ks k0 tps θ tps' tpc es es' pred p' m
      hu htt hte hg hr hpq ha hp hnp hug iha =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case unintRefGuard f c g r xs ks k0 tps θ tps' tpc es es' pred p' m ts
      hu htt hte hg hr hpq ha hp hnp hug iha =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case unintRefProp f c g r xs ks k0 tps θ tps' tpc es es' pred p' m
      hu htt hte hg hr hpq ha hp hnp iha =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case app f f' g ks k0 tps' es es' hf hg ha ihf iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next w hw =>
      obtain ⟨hk, w', hr, Nf, -, h2⟩ := (both n hf).1 Bf env env' hΓ hTy fuel hfn w hw
      cases hk with
      | code hcd =>
      split at hs
      · next vs hvs =>
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        have hsC := (Inox.FMono.fapply_mono_allA hO hAle (Int.le_refl _) _ _).stuck hs
        obtain ⟨_, _, _, j, B, hc, rfl, hj, hB⟩ := vk_code_clo hr
        rw [← hc] at hB
        obtain ⟨gg, hgg, hggs⟩ := hAppS g ks k0 hg w hcd j B hj hB vs vs' hHas hvrs fuel hsC
        refine ⟨max (max fuel (max Nf Ne1)) 1, fun f2 hf2 => ?_⟩
        have ey := h2 f2 (by omega)
        have es := eval_tuple_inv (e1 f2 (by omega))
        simp only [peelK, peel, fevalA, feval_listA, ey, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
        refine ⟨max (max fuel Nf) m, fun f2 hf2 => ?_⟩
        simp only [peelK, peel, fevalA, feval_listA, h2 f2 (by omega),
          tuple_stuck.mp (peelK_stuck (hm f2 (by omega)))]
      · cases hs
    · next hsf =>
      obtain ⟨m, hm⟩ := ihf Bf env env' hΓ hTy fuel hfn hsf
      exact ⟨m, fun f2 hf2 => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f2 hf2)]⟩
    · cases hs
  case appFn f f' h0 n0 ks k0 es es' hf hg hn ha ihf iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next w hw =>
      obtain ⟨hk, w', hr, Nf, -, h2⟩ := (both n hf).1 Bf env env' hΓ hTy fuel hfn w hw
      cases hk with
      | fn hcd =>
      split at hs
      · next vs hvs =>
        obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hr
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        have hsC := (Inox.FMono.fapply_mono_allA hO hAle (Int.le_refl _) _ _).stuck hs
        cases hr with
        | mk hj hB =>
        obtain ⟨gg, hgg, hggs⟩ := hAppS h0 ks k0 hg _ hcd j _ hj hB vs vs' hHas hvrs fuel hsC
        have hl := vks_length hvrs
        refine ⟨max (max fuel (max Nf Ne1)) 2, fun f2 hf2 => ?_⟩
        have ey := h2 f2 (by omega)
        have es := eval_tuple_inv (e1 f2 (by omega))
        simp only [peelK, peel, fevalA, ey, es]
        rw [fapply_mkClo hgg hnd j (by omega) (by omega)]
        exact hggs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
        refine ⟨max (max fuel Nf) m, fun f2 hf2 => ?_⟩
        simp only [peelK, peel, fevalA, h2 f2 (by omega),
          tuple_stuck.mp (peelK_stuck (hm f2 (by omega)))]
      · cases hs
    · next hsf =>
      obtain ⟨m, hm⟩ := ihf Bf env env' hΓ hTy fuel hfn hsf
      exact ⟨m, fun f2 hf2 => by
        simp only [peelK, peel, fevalA, peelK_stuck (hm f2 hf2)]⟩
    · cases hs
  case unint f c g ks k0 tps' tpc es es' hu hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnS f c g hu
    have ey : ∀ f', 0 < f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval Gs O Ps fuel f vs = .Stuck := by
        rw [← feval_unint hO hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega), es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      refine ⟨max m 1, fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega),
        tuple_stuck.mp (peelK_stuck (hm f' (by omega)))]
    · cases hs
  case unintT f c g ks k0 tps θ tps' tpc es es' hu ht hte hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnTS f θ c g hu
    have ey : ∀ f', 0 < f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Stuck := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy ht, hte]) hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega), es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      refine ⟨max m 1, fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega),
        tuple_stuck.mp (peelK_stuck (hm f' (by omega)))]
    · cases hs
  case uconst f c g k0 tps θ tpc hu ht hte hg =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    have hu' : unintEvalAt Gs O Ps fuel f θ [] = .Stuck := by
      rw [← feval_unintAt (es := []) (vs := []) (by rw [tysAt_resolve hO hTy ht, hte])
          (by simp only [feval_listA])]
      exact hsC
    obtain ⟨gc, hgc, -, hst, -⟩ := hSrc.uconst f θ c g k0 hu hg
    refine ⟨1, fun f' hf' => ?_⟩
    simp only [peelK, peel, fevalA, feval_listA]
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
    exact hst fuel hu'
  case uconstRef f c g r xs k0 tps θ tpc pred p' m m2 hu ht hte hg hr hpq hp hstr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    have hu' : unintEvalAt Gs O Ps fuel f θ [] = .Stuck := by
      rw [← feval_unintAt (es := []) (vs := []) (by rw [tysAt_resolve hO hTy ht, hte])
          (by simp only [feval_listA])]
      exact hsC
    obtain ⟨gc, hgc, -, hst, -⟩ := hSrc.uconst f θ c g k0 hu hg
    refine ⟨1, fun f' hf' => ?_⟩
    have hcs : feval G O P f' env' (.FunctionInvocation c tpc []) = .Stuck := by
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hst fuel hu'
    have hps := strict_stuck (T := S.kinds) (Cd := Cd) (Γ := fun _ => none) (ni := fun _ _ => false) hO
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hcs _ p'
      (hstr (by simp [LSig.at, hSP]))
    simp only [peelK, peel, fevalA, feval_boolA, hps]
  case uconstRefProp f c g r xs k0 tps θ tpc pred p' m hu ht hte hg hr hpq hp hnp =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case fpCmp c e s g tps a a' b b' hg ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [fevalA_cmp] at hs
    split at hs
    · next va hva =>
      obtain ⟨-, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨x, rfl, rfl, -⟩ := ra
      split at hs
      · next vb hvb =>
        obtain ⟨-, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        obtain ⟨y, rfl, rfl, -⟩ := rb
        refine ⟨max (max fuel (max Ne1 Ne2)) 2, fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega), e2 f (by omega)]
        rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
        exact hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega),
            peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case fpCls c e s g tps a a' hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [fevalA_cls] at hs
    split at hs
    · next va hva =>
      obtain ⟨-, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨x, rfl, rfl, -⟩ := ra
      refine ⟨max (max fuel Ne1) 2, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega)]
      rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
      exact hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case fpUn u e s g tps a a' hg hes ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases un_stuck hs with hsa | ⟨v, hv, hn⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpBin o e s g tps a a' b b' hg hes ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases bin_stuck hs with hsa | ⟨va, hva, hsb⟩ | ⟨va, vb, hva, hvb, hop⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
      exact ⟨max (max fuel Ne1) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      cases hka; cases hkb; simp [fp_binary] at hop
  case fpRUn u e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases run_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpRBin o e s g tps r r' a a' b b' hg hes hr ha hb ihr iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases rbin_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, va, hm0, hva, hsb⟩ |
      ⟨m0, va, vb, hm0, hva, hvb, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
      exact ⟨max (max fuel (max Ne0 Ne1)) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega), e1 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      cases hka; cases hkb; simp [fp_binary] at hop
  case fpFma e s g tps r r' a a' b b' c c' hg hes hr ha hb hc ihr iha ihb ihc =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases fma_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, va, hm0, hva, hsb⟩ |
      ⟨m0, va, vb, hm0, hva, hvb, hsc⟩ | ⟨m0, va, vb, vc, hm0, hva, hvb, hvc, hneg⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
      exact ⟨max (max fuel (max Ne0 Ne1)) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega), e1 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨-, vb', -, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      obtain ⟨m, hm⟩ := ihc Bf env env' hΓ hTy fuel hfn hsc
      exact ⟨max (max fuel (max Ne0 (max Ne1 Ne2))) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega), e1 f (by omega),
          e2 f (by omega), peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      obtain ⟨hkc, -⟩ := (both n hc).1 Bf env env' hΓ hTy fuel hfn vc hvc
      cases hka; cases hkb; cases hkc
      exact (hneg ⟨_, _, _, _, _, rfl, rfl, rfl⟩).elim
  case fpCast e s e2 s2 g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases cast_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; simp only [fp_cast] at hop; repeat (split at hop <;> try cases hop)
  case fpOfBv sg w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases cast_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      obtain ⟨y, rfl, -⟩ := bv_has hk
      simp [fp_cast] at hop
  case fpOfReal e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases cast_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; simp [fp_cast] at hop
  case fpFromBits sg e s g tps a a' hg hes ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases fromBits_stuck hs with hsa | ⟨v, hv, hn⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      obtain ⟨y, rfl, -⟩ := bv_has hk
      exact (hn _ _ rfl).elim
  case fpToReal e s g tps a a' hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toReal_stuck hs with hsa | ⟨v, hv, hn⟩ | ⟨e1, s1, x, hv, hop⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
    · obtain ⟨-, va', ra, Ne1, -, e1'⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hv
      obtain ⟨x', hx', rfl, -⟩ := ra
      cases hx'
      refine ⟨max (max fuel Ne1) 2, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, e1' f (by omega)]
      rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
      exact hop
  case fpToBvU w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toBv_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpToBvS w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toBv_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpToBvEnc w e s sg r a a' e' k0 hes ha h hrl iha ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toBv_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · obtain ⟨m1, rfl⟩ := hrl (by simpa [LSig.at] using hSP)
      cases m1 <;> simp [rmExpr, feval_rmA, fevalA] at hrs
    · exact ih Bf env env' hΓ hTy fuel hfn (by simp only [fpToBvEnc, fevalA, feval_boolA, hsa])
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case member a a' t t' e hok ha ht iha iht =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next sv hsv =>
        replace hsv := setA_ok hsv
        obtain ⟨hks, sv', rs, -, -, -⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hsv
        obtain ⟨B, xs, rfl⟩ := has_setV hks
        cases sv' <;> simp only [VK] at rs
        split at hs
        · cases hs
        · next hc =>
          rcases so_contains hO (fuel := fuel) (hDom (LSig.clOk_el hok hSP)) hka (has_set_inv hks).1 with hb | ⟨b, hb, -⟩ <;>
            simp only [set_elems, hb] at hc <;>
            cases hc
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setUnion a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV hka
      obtain ⟨_, _, rfl⟩ := mset_low ra
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV hkb
        split at hs
        · cases hs
        · next hop =>
          rcases so_insert_all hO (fuel := fuel) (hDomF hok) (has_set_inv hka).1 (has_set_inv hkb).1 with hz | ⟨zs, hz, -⟩ <;>
            simp only [set_elems, hz] at hop <;>
            cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setInter a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV hka
      obtain ⟨_, _, rfl⟩ := mset_low ra
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV hkb
        split at hs
        · cases hs
        · next hop =>
          rcases so_filter hO (fuel := fuel) (hDom (LSig.clOk_el hok hSP)) (keep := true) (has_set_inv hkb).1 (has_set_inv hka).1 with hz | ⟨zs, hz, -⟩ <;>
            simp only [set_elems, hz] at hop <;>
            cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setDiff a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV hka
      obtain ⟨_, _, rfl⟩ := mset_low ra
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV hkb
        split at hs
        · cases hs
        · next hop =>
          rcases so_filter hO (fuel := fuel) (hDom (LSig.clOk_el hok hSP)) (keep := false) (has_set_inv hkb).1 (has_set_inv hka).1 with hz | ⟨zs, hz, -⟩ <;>
            simp only [set_elems, hz] at hop <;>
            cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case subset a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV hka
      obtain ⟨_, _, rfl⟩ := mset_low ra
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV hkb
        split at hs
        · cases hs
        · next hop =>
          rcases so_subset hO (fuel := fuel) (hDom (LSig.clOk_el hok hSP)) (has_set_inv hkb).1 (has_set_inv hka).1 with hz | ⟨zs, hz, -⟩ <;>
            simp only [set_elems, hz] at hop <;>
            cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case foldSet t t' es es1' es' A0 e T0 hok hf hT0 hTo h hf' h1 h2 hnp ih =>
    intro Bf env env' hΓ hTy fuel hfn hst
    have hins : ∀ xs0 v, (∀ x ∈ xs0, Has S.kinds Cd e x) → Has S.kinds Cd e v →
        Ran (set_insert O Ps fuel xs0 v) fun ys => ∀ y ∈ ys, Has S.kinds Cd e y :=
      fun xs0 v hx0 hv => so_insert hO (hDomF hok) hx0 hv
    rcases hnp (by simpa [LSig.at] using hSP) with hv | ⟨hl, T', rfl⟩
    swap
    · -- both sets evaluate the elements in the same order
      have hsl : feval_listA A Gs O Ps fuel env es = .Stuck := by
        unfold LitOf at hl
        split at hl
        · next es0 T1 =>
          subst hl
          simp only [fevalA] at hst
          split at hst
          · next vs hvs =>
            obtain ⟨hks, -⟩ :=
              (both n h).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
            rcases insert_all_D hins (xs := []) (vs := vs) (by simp) (has_tuple_all hks) with
              hys | ⟨ys, hys, -⟩ <;> simp [hys] at hst
          · next hs => exact hs
          · cases hst
        · next T1 a =>
          subst hl
          refine set_stuck_list hins (t := .SetAdd (.FiniteSet [] T1) a) rfl (fun x hx v hxv => ?_) hst
          obtain rfl := List.mem_singleton.mp hx
          obtain ⟨hks, -⟩ := (both n h).1 Bf env env' hΓ hTy fuel hfn (.TupleV [v])
            (by simp only [fevalA, feval_listA, hxv])
          exact has_tuple_all hks v (.head _)
        · exact hl.elim
      obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    exfalso
    obtain ⟨es2, hs2, hmem⟩ := flat_setArgs hf
    have hD : ∀ a ∈ es2, ∀ v, fevalA A Gs O Ps fuel env a = .Ok v →
        Has S.kinds Cd e v := by
      intro a ha v hav
      obtain ⟨x, y, rfl, hx⟩ := hv a ((hmem a).1 ha)
      obtain ⟨w, hw, hk, w', rw', -⟩ := hΓ x y _ hx
      rw [fevalA, hw] at hav
      cases hav
      exact hk
    have hok2 : ∀ a ∈ es2, ∃ v, fevalA A Gs O Ps fuel env a = .Ok v := by
      intro a ha
      obtain ⟨x, y, rfl, hx⟩ := hv a ((hmem a).1 ha)
      obtain ⟨w, hw, -⟩ := hΓ x y _ hx
      exact ⟨w, by rw [fevalA]; exact hw⟩
    obtain ⟨vs, hvs⟩ := list_all_ok hok2
    have := set_stuck_list hins hs2 hD hst
    rw [hvs] at this
    cases this
  case setLet t b' es es' e ef xs ks k0 hok hs hef hx hl hlk hfr ha hb ihe iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hst
    have hsl := set_stuck_list (D := fun v => Has S.kinds Cd e v)
      (fun xs0 v hx0 hv => so_insert hO (hDomF hok) hx0 hv) hs
      (fun x hx v hxv => by
        obtain ⟨hkx, xv', rx, -⟩ := (both n (hef x hx)).1 Bf env env' hΓ hTy fuel hfn v hxv
        exact hkx) hst
    cases env' with
    | Env tys' l' =>
    obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
    have hne : es' ≠ [] := by
      intro h0
      subst h0
      have := tuple_stuck.mp (peelK_stuck (hm m (Int.le_refl _)))
      simp [feval_listA] at this
    have hpl : peel (lets xs es' b') = lets xs es' b' := by
      obtain ⟨e0, es0, he0⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨x0, xs0, hx0⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
        intro h; simp [h, he0] at hl)
      rw [hx0, he0]; simp only [lets, peel]
    exact ⟨m, fun f hf => by
      simp only [peelK]; rw [hpl]
      exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
  case setAdd t t' a a' e hok ht ha iht iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sv hsv =>
      replace hsv := setA_ok hsv
      obtain ⟨hkt, tv', rt, N1, -, e1⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hsv
      obtain ⟨A1, xs, rfl⟩ := has_setV hkt
      obtain ⟨_, _, rfl⟩ := mset_low rt
      split at hs
      · next va hva =>
        obtain ⟨hka, va', ra, -, -, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
        rcases so_insert hO (fuel := fuel) (hDomF hok) (has_set_inv hkt).1
          hka with hy | ⟨ys, hy, -⟩ <;>
          simp [set_elems, hy] at hs
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case mapApply m m' x x' kk w hok hm hx ihm ihx =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next mv hmv =>
      obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
      split at hs
      · next xv hxv =>
        obtain ⟨hkx, xv', rx, -, -, -⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
        obtain ⟨A0, B0, xs, d0, rfl⟩ : ∃ A0 B0 xs d0, mv = .MapV A0 B0 xs d0 := by
          cases hkm; exact ⟨_, _, _, _, rfl⟩
        cases hkm with
        | mmap hmk hmw hmd _ _ _ =>
        rcases so_map_get hO (fuel := fuel) (hDom hok) (d := d0) hkx
          hmk with hr | ⟨r, hr, -⟩ <;>
          simp [hr] at hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hst
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hst
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case mapUpdated m m' x x' y y' kk w hok hm hx hy ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next mv hmv =>
      obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
      split at hs
      · next xv hxv =>
        obtain ⟨hkx, xv', rx, N2, -, e2⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
        split at hs
        · next yv hyv =>
          cases hkm with
          | mmap hmk hmw hmd _ _ _ =>
          rcases so_map_put (fuel := fuel) (hDom hok) (v := yv) hkx
            hmk with hz | ⟨zs, hz, -⟩ <;>
            simp [hz] at hs
        · next hst =>
          obtain ⟨m0, hm0⟩ := ihy Bf env env' hΓ hTy fuel hfn hst
          exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
              peelK_stuck (hm0 f (by omega))]⟩
        · cases hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hst
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hst
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case mapMerge t t' a a' b b' kk w g tps hg hkk hwk htab htab1 ht ha hb iht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hok := elK_of_key (E := S.eqSorts) hkk
    simp only [fevalA] at hs
    split at hs
    · next ks hks =>
      replace hks := setA_ok hks
      obtain ⟨hkt, tv', rt, N1, -, e1⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hks
      split at hs
      · next m1 hm1 =>
        obtain ⟨hk1, m1', r1, N2, -, e2⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hm1
        split at hs
        · next m2 hm2 =>
          exfalso
          obtain ⟨hk2, m2', r2, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hm2
          obtain ⟨A0, xs0, rfl⟩ := has_setV hkt
          obtain ⟨A1, B1, xs1, d1, rfl⟩ : ∃ A1 B1 xs1 d1, m1 = .MapV A1 B1 xs1 d1 := by
            cases hk1; exact ⟨_, _, _, _, rfl⟩
          cases hk1 with
          | mmap h1k h1w h1d _ _ _ =>
          cases hk2 with
          | mmap h2k h2w h2d _ _ _ =>
          have hD := fun {a b : Value} => hDom (fuel := fuel) (a := a) (b := b) hok
          have dks := (has_set_inv hkt).1
          rcases so_map_without hO hD dks h2k with hrest | ⟨rest, hrest, drest⟩
          · simp [set_elems, hrest] at hs
          rcases so_map_take hO hD (d := d1) h1k dks drest with hzs | ⟨zs, hzs, -⟩ <;>
            simp [set_elems, hrest, hzs] at hs
        · next hst =>
          obtain ⟨m0, hm0⟩ := ihb Bf env env' hΓ hTy fuel hfn hst
          obtain ⟨A0, xs0, rfl⟩ := has_setV hkt
          exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
            simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega), e2 f (by omega),
              peelK_stuck (hm0 f (by omega))]⟩
        · cases hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := iha Bf env env' hΓ hTy fuel hfn hst
        obtain ⟨A0, xs0, rfl⟩ := has_setV hkt
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega),
            peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1))
      exact ⟨m0, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case constMap d d' K V kk w g tps hg hK hV _ hd ihd =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_map_entriesA] at hs
    split at hs
    · cases hs
    · next hsd =>
      obtain ⟨m0, hm0⟩ := ihd Bf env env' hΓ hTy fuel hfn hsd
      exact ⟨m0, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case finiteMapCons ps d x y m' x' y' K V A1 B1 kk w hok hm hx hy hdt ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hdv : ∃ dv, fevalA A Gs O Ps fuel env d = .Ok dv := by
      rcases hdt (by simpa [LSig.at] using hSP) with ⟨_, ht⟩ | ⟨c, tps, rfl, hc, hni⟩
      · obtain ⟨dv, h, -⟩ := total_ok hO (A := A) (G := Gs) (O := O) (P := Ps) (envOk_all hΓ).has ht fuel
        exact ⟨dv, h⟩
      · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hc
        obtain ⟨fs, hcf⟩ := hC.noInv hSP c _ c' (ctorAt_val hO hC hTy (ctorAt_spec hc')) hni
        exact ⟨.ADTV c (erase_all (O.resolve_all (env_types env) tps)) [], by simp only [fevalA, feval_listA, construct_of hcf (Am := A)]⟩
    obtain ⟨dv, hdv⟩ := hdv
    simp only [fevalA] at hs
    split at hs
    · split at hs
      · cases hs
      · next hds => rw [hdv] at hds; cases hds
      · cases hs
    · next hst =>
      rcases map_entries_append_stuck hst with hps | ⟨xs, hxs, hrest⟩
      · have hmS : fevalA A Gs O Ps fuel env (.FiniteMap ps d K V) = .Stuck := by
          simp only [fevalA, hps]
        obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hmS
        exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
      · have hmv : fevalA A Gs O Ps fuel env (.FiniteMap ps d K V) =
            .Ok (.MapV (O.resolve (env_types env) K) (O.resolve (env_types env) V) xs dv) := by
          simp only [fevalA, hxs, hdv]
        obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
        rcases hrest with hxs' | ⟨xv, hxv, hrest⟩
        · obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hxs'
          exact ⟨max (max fuel N1) m0, fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
        · obtain ⟨hkx, xv', rx, N2, -, e2⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
          rcases hrest with hys' | ⟨yv, hyv, hput⟩
          · obtain ⟨m0, hm0⟩ := ihy Bf env env' hΓ hTy fuel hfn hys'
            exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
              simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
                peelK_stuck (hm0 f (by omega))]⟩
          · exfalso
            cases hkm with
            | mmap hmk hmw hmd _ _ _ =>
            rcases so_map_put (fuel := fuel) (hDom hok) (v := yv) hkx
              hmk with hz | ⟨zs, hz, -⟩ <;>
              rw [hz] at hput <;>
              cases hput
    · cases hs
  case finiteMapLet ps d b' K V kk kf ws z es' ks k0 hok hkf hx hl hlk hw hfr ha hb ihk iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hsl := map_stuck_list (D := fun v => Has S.kinds Cd kk v)
      (fun acc kv vv hacc hkv => so_map_put (hDom hok) hkv hacc)
      (fun x y hm v hxv => by
        obtain ⟨hkx, xv', rx, -⟩ := (both n (hkf x y hm)).1 Bf env env' hΓ hTy fuel hfn v hxv
        exact hkx) hs
    cases env' with
    | Env tys' l' =>
    obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
    have hpl : peel (lets (ws ++ [z]) es' b') = lets (ws ++ [z]) es' b' := by
      obtain ⟨x0, xs0, hx0⟩ := List.exists_cons_of_ne_nil (by simp : ws ++ [z] ≠ [])
      obtain ⟨e0, es0, he0⟩ := List.exists_cons_of_ne_nil (show es' ≠ [] by
        intro h; simp [h] at hl)
      rw [hx0, he0]; simp only [lets, peel]
    exact ⟨m, fun f hf => by
      simp only [peelK]; rw [hpl]
      exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
  case adtInvLet Θ Γ c c' p fields B I J n0 ks k0 tps tps' es es' xs hc hv0 hq hx hl hlk hfr hI hi ha hk0
      ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    cases env' with
    | Env tys' l' =>
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hks, t', rt, Ne2, -, e2⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      have hvx : feval_listA A Gs O Ps fuel (.Env (env_types env) (letEnv xs vs []))
          (xs.map .Variable) = .Ok vs := vars_eval (letEnv_lookups hx (by omega))
      have hE := envOk_vars (G := G) (O := O) (P := P) (l := []) (l' := l') (tys := env_types env)
        (tys' := tys') (B := Bf) hx hlk hks hvks
      have hTx : TyOk O Θ (.Env (env_types env) (letEnv xs vs [])) :=
        tyOk_types hTy rfl
      have hlow : ∀ f', max fuel Ne2 ≤ f' → feval G O P f' (.Env tys' l')
          (lets xs es' (.Assume J (.ADT c' tps' (xs.map .Variable)))) =
          feval G O P f' (.Env tys' (letEnv xs vs' l')) (.Assume J (.ADT c' tps' (xs.map .Variable))) :=
        fun f' hf' => lets_ok hfr hl (eval_tuple_inv (e2 f' (by omega)))
      subst hPs
      rw [fconstructA] at hs
      simp only [hcs, hss] at hs
      have hI0 := fun (r : Result Value) (hB : fevalA A Gs O
          (.Program fns cs ss is eqm ft) fuel (Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) B = r) =>
        (instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env) tps))
          (env1 := Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
          (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvx rfl
            (fun _ _ h => LSig.Selects.none (Gs := Gs) _ (LSig.plainFields_pick hq h)) n0 B I
            hI).symm.trans hB
      split at hs
      · next holds hcall =>
        obtain ⟨_, bs, hbs, hB⟩ := fcall_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB)
        obtain ⟨hkI, w', r1, Ne1, -, e1⟩ := (both n hi).1 Bf _ _ hE hTx fuel hfn _ hB
        rw [vk_primLike_eq rfl r1] at e1
        exact ⟨max (max fuel Ne1) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          exact assume_stuck (e1 f (by omega)) (fun b hb => by
            subst hb; cases b
            · rfl
            · simp at hs)⟩
      · next hcall =>
        obtain ⟨_, hb | ⟨bs, hbs, hB⟩⟩ := fcall_stuck_inv (hSrc.inv _ _ hv0 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcs hss) hfun hcall
        · simp [bind_all] at hb
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).stuck hB)
        obtain ⟨m, hm⟩ := ihi Bf _ _ hE hTx fuel hfn hB
        exact ⟨max (max fuel m) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          simp only [fevalA, feval_boolA, peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
    · cases hs
  case adtInvCall Θ Γ c c' f q J ks k0 tps tps' es es' xs hc hf0 hsep hx hl hlk hfr hi ha hk0
      ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' (ctorAt_val hO hC hTy hc)
    obtain ⟨fns, cs, ss, is, eqm, ft, c1, s, fs1, s0, tpsS, eq, hPs, hcs, hss⟩ := hC.invFn c f hf0
    cases env' with
    | Env tys' l' =>
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hks, t', rt, Ne2, -, e2⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      obtain ⟨hk, hvk⟩ := invCall_val (tys' := tys') (tps' := tps') hO hC hSrc hTy hc hf0 hsep hk0 hks hvks
      have hE := envOk_one (G := G) (O := O) (P := P) (B := Bf) (q := q)
        (tys := env_types env) hk hvk (fun n _ => eval_ctor_vars (l' := l') hP hx (by omega) n)
      have hTx : TyOk O Θ (.Env (env_types env)
          [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) :=
        tyOk_types hTy rfl
      have hlow : ∀ f', max fuel Ne2 ≤ f' → feval G O P f' (.Env tys' l')
          (lets xs es' (.Assume J (.ADT c' tps' (xs.map .Variable)))) =
          feval G O P f' (.Env tys' (letEnv xs vs' l')) (.Assume J (.ADT c' tps' (xs.map .Variable))) :=
        fun f' hf' => lets_ok hfr hl (eval_tuple_inv (e2 f' (by omega)))
      subst hPs
      rw [fconstructA] at hs
      simp only [hcs, hss] at hs
      split at hs
      · next holds hcall =>
        have hB : fevalA A Gs O (.Program fns cs ss is eqm ft) fuel (.Env (env_types env)
            [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
            (.FunctionInvocation f tps [.Variable q]) = .Ok holds := by
          rw [eval_call_var]; exact hcall
        obtain ⟨hkI, w', r1, Ne1, -, e1⟩ := (both n hi).1 Bf _ _ hE hTx fuel hfn _ hB
        rw [vk_primLike_eq rfl r1] at e1
        exact ⟨max (max fuel Ne1) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          exact assume_stuck (e1 f (by omega)) (fun b hb => by
            subst hb; cases b
            · rfl
            · simp at hs)⟩
      · next hcall =>
        have hB : fevalA A Gs O (.Program fns cs ss is eqm ft) fuel (.Env (env_types env)
            [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
            (.FunctionInvocation f tps [.Variable q]) = .Stuck := by
          rw [eval_call_var]; exact hcall
        obtain ⟨m, hm⟩ := ihi Bf _ _ hE hTx fuel hfn hB
        exact ⟨max (max fuel m) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          simp only [fevalA, feval_boolA, peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
    · cases hs
  case adtInvProp Θ Γ c c' f g ks k0 kp tps tps' es es' xs hc hf0 hg0 hkp hsep hpa hx hl hlk hfr ha hk0
      iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' (ctorAt_val hO hC hTy hc)
    obtain ⟨fns, cs, ss, is, eqm, ft, c1, s, fs1, s0, tpsS, eq, hPs, hcs, hss⟩ := hC.invFn c f hf0
    cases env' with
    | Env tys' l' =>
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hks, t', rt, Ne2, -, e2⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      obtain ⟨hk, hvk⟩ := invCall_val (tys' := tys') (tps' := tps') hO hC hSrc hTy hc hf0 hsep hk0 hks hvks
      obtain ⟨hns, hdec⟩ := hSrc.invP (tenv' := tys') hf0 hg0 hkp hk hvk
      have hJ : (asmC G O P).as (.Env tys' (letEnv xs vs' l'))
          (.FunctionInvocation g [] [.ADT c' tps' (xs.map .Variable)]) = some false := by
        rw [as_invProp hO hP hx (by omega)]
        subst hPs
        rw [fconstructA] at hs
        simp only [hcs, hss] at hs
        split at hs
        · next holds hcall =>
          have hcallC := (Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl _) _ _ _ _).ok hcall
          obtain ⟨hbp, hd⟩ := hdec fuel holds hcallC
          refine hd false ?_
          split at hs
          · cases hs
          · next t penv =>
            split at hs
            · cases hs
            · next hf => exact hAle.2 _ _ _ hf
            · cases hs
          · rename_i h1 h2
            rcases hbp with ⟨b, rfl⟩ | ⟨t, penv, rfl⟩
            · cases b
              · rfl
              · exact absurd rfl h1
            · exact absurd rfl (h2 t penv)
        · next hcall =>
          exact absurd ((Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl _) _ _ _ _).stuck hcall)
            (hns fuel)
        · cases hs
      exact ⟨max fuel Ne2, fun f hf => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        rw [lets_ok hfr hl (eval_tuple_inv (e2 f (by omega)))]
        simp only [fevalA, hJ]⟩
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
    · cases hs
  case adtInvCallB Θ Γ c c' f q J ks k0 tps tps' es es' xs n1 hc hf0 hsep hx hl hlk hfr hi ha hk0
      iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨_, fs, fs', _, hP, _⟩ := hC.ctor c _ c' (ctorAt_val hO hC hTy hc)
    obtain ⟨fns, cs, ss, is, eqm, ft, c1, s, fs1, s0, tpsS, eq, hPs, hcs, hss⟩ := hC.invFn c f hf0
    have hlow : Lowers (S.invB.at Θ) _ _ _ _ := (lowers_sound _ n1).1 _ _ _ _ hi
    cases env' with
    | Env tys' l' =>
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hks, t', rt, Ne2, -, e2⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      obtain ⟨hk, hvk⟩ := invCallB_val (tys' := tys') (tps' := tps') hO hC hSrc hTy hc hk0 hks hvks
      have hE := envOk_one (G := G) (O := O) (P := P) (B := Bf) (q := q)
        (tys := env_types env) hk hvk (fun n _ => eval_ctor_vars (l' := l') hP hx (by omega) n)
      have hTx : TyOk O Θ (.Env (env_types env)
          [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) :=
        tyOk_types hTy rfl
      have hI := hSrc.call hsep hlow Bf _ _ hE hTx
      have hlow : ∀ f', max fuel Ne2 ≤ f' → feval G O P f' (.Env tys' l')
          (lets xs es' (.Assume J (.ADT c' tps' (xs.map .Variable)))) =
          feval G O P f' (.Env tys' (letEnv xs vs' l')) (.Assume J (.ADT c' tps' (xs.map .Variable))) :=
        fun f' hf' => lets_ok hfr hl (eval_tuple_inv (e2 f' (by omega)))
      subst hPs
      rw [fconstructA] at hs
      simp only [hcs, hss] at hs
      split at hs
      · next holds hcall =>
        have hB : feval Gs O (.Program fns cs ss is eqm ft) fuel (.Env (env_types env)
            [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
            (.FunctionInvocation f tps [.Variable q]) = .Ok holds := by
          rw [eval_call_var]; exact (Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl _) _ _ _ _).ok hcall
        obtain ⟨w', r1, Ne1, -, e1⟩ := hI.1 fuel _ hB
        rw [vk_primLike_eq rfl r1] at e1
        exact ⟨max (max fuel Ne1) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          exact assume_stuck (e1 f (by omega)) (fun b hb => by
            subst hb; cases b
            · rfl
            · simp at hs)⟩
      · next hcall =>
        have hB : feval Gs O (.Program fns cs ss is eqm ft) fuel (.Env (env_types env)
            [.Binding q (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
            (.FunctionInvocation f tps [.Variable q]) = .Stuck := by
          rw [eval_call_var]; exact (Inox.FMono.fcall_mono_allA hO hAle (Int.le_refl _) _ _ _ _).stuck hcall
        obtain ⟨m, hm⟩ := hI.2 hSP fuel hB
        exact ⟨max (max fuel m) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          simp only [fevalA, feval_boolA, hm f (by omega)]⟩
      · cases hs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
    · cases hs
  case unintRefLet f c g r r' xs ys ks k0 tps θ tps' tpc es es' pred p' m p0
      hu htt hte hg hr hpq ha hy hl hfr hp hug hto iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnSA f θ c g hu
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Stuck := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      have hln := list_length es
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by omega)
      have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
          .Ok wc := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      simp only [peelK]; rw [peel_lets (by simp only [peel])]
      rw [lets_ok hfr hl es]
      simp only [fevalA, feval_listA, ey,
        vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      simp only [hggs]
    · next hsl =>
      obtain ⟨m0, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m0, fun f' hf' => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f' hf')))⟩
    · cases hs
  case unintRefPropLet f c g r r' xs ys ks k0 tps θ tps' tpc es es' pred p' m
      hu htt hte hg hr hpq ha hy hl hfr hp iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnSA f θ c g hu
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Stuck := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      have hln := list_length es
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by omega)
      have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
          .Ok wc := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      simp only [peelK]; rw [peel_lets (by simp only [peel])]
      rw [lets_ok hfr hl es]
      simp only [fevalA, feval_listA, ey,
        vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      simp only [hggs]
    · next hsl =>
      obtain ⟨m0, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m0, fun f' hf' => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f' hf')))⟩
    · cases hs
  case unintRefGuardLet f c g r r' xs ys ks k0 tps θ tps' tpc es es' pred p' m ts p0
      hu htt hte hg hr hpq ha hy hl hfr hp hug hto iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnSA f θ c g hu
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC Gs O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt Gs O Ps fuel f θ vs = .Stuck := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy htt, hte]) hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      have hln := list_length es
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by omega)
      have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
          .Ok wc := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      simp only [peelK]; rw [peel_lets (by simp only [peel])]
      rw [lets_ok hfr hl es]
      simp only [fevalA, feval_listA, ey,
        vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      simp only [hggs]
    · next hsl =>
      obtain ⟨m0, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m0, fun f' hf' => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f' hf')))⟩
    · cases hs

end Evaluation

end Inox.Lowered
