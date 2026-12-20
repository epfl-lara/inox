/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Values

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

/-! ## Evaluation -/

/-- The value of a call of the uninterpreted function `f` without type arguments with the
arguments `vs`, as the semantics evaluates it: its interpretation in `Ps`, where its parameters
are the arguments. -/
noncomputable def unintEval (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f [] with
    | .Ok (.Interpretation _ _ params body) => match bind_all params vs with
      | .Ok bs => feval noGraph O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

theorem feval_unint {O : Oracle} (hO : O.Sound) {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {es : List Expr} {vs : List Value}
    (h : feval_list noGraph O Ps fuel env es = .Ok vs) :
    feval noGraph O Ps fuel env (.UninterpretedCall f [] es) = unintEval O Ps fuel f vs := by
  rw [fevalA, h]
  simp only [hO.resolve_all, unintEval, erase_all]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, ite_false]
    cases Ps with
    | Program _ _ _ is _ _ =>
    simp only
    cases lookup_interpretation is f [] with
    | Ok i => cases i; rfl
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The value of a call of the uninterpreted function `f` with the arguments `vs`, where its type
arguments resolve to `θ`, as the semantics evaluates it: its interpretation at `θ` in `Ps`, where
its parameters are the arguments. -/
noncomputable def unintEvalAt (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (θ : List Ty)
    (vs : List Value) : Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f θ with
    | .Ok (.Interpretation _ _ params body) => match bind_all params vs with
      | .Ok bs => feval noGraph O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

theorem unintEval_at (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    unintEvalAt O Ps fuel f [] vs = unintEval O Ps fuel f vs := rfl

theorem feval_unintAt {O : Oracle} {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {tps θ : List Ty} {es : List Expr} {vs : List Value}
    (ht : erase_all (O.resolve_all (env_types env) tps) = θ)
    (h : feval_list noGraph O Ps fuel env es = .Ok vs) :
    feval noGraph O Ps fuel env (.UninterpretedCall f tps es) = unintEvalAt O Ps fuel f θ vs := by
  rw [fevalA, h]
  simp only [ht, unintEvalAt]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, ite_false]
    cases Ps with
    | Program _ _ _ is _ _ =>
    simp only
    cases lookup_interpretation is f θ with
    | Ok i => cases i; rfl
    | Stuck => rfl
    | OutOfFuel => rfl

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

theorem fpick_eval {Am : Asm} {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {v : Value}
      {a : Expr}, select_field fields vs sel = .Ok v → feval_listA Am G O P fuel env args = .Ok vs →
      pick fields args sel = some a → fevalA Am G O P fuel env a = .Ok v
  | .Param f _ :: fs, b :: bs, vs, sel, v, a, hs, hl, hp => by
    rw [feval_listA] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field] at hs
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          simp only [hf, dite_true, Result.Ok.injEq] at hs
          subst hp; subst hs; exact hb
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false] at hs
          exact fpick_eval fs bs ws sel hs hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, _, _, hp => by simp [pick] at hp

theorem pick_eval {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {v : Value}
      {a : Expr}, select_field fields vs sel = .Ok v → eval_list O P true fuel env args = .Ok vs →
      pick fields args sel = some a → eval O P true fuel env a = .Ok v
  | .Param f _ :: fs, b :: bs, vs, sel, v, a, hs, hl, hp => by
    rw [eval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field] at hs
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          simp only [hf, dite_true, Result.Ok.injEq] at hs
          subst hp; subst hs; exact hb
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false] at hs
          exact pick_eval fs bs ws sel hs hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, _, _, hp => by simp [pick] at hp


theorem construct_ok {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {w : Value} (h : construct O P true fuel env c tps vs = .Ok w) : ∃ tps', w = .ADTV c tps' vs := by
  rw [construct] at h
  repeat' (split at h)
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h


theorem pick_eq {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {a : Expr},
      eval_list O P true fuel env args = .Ok vs → pick fields args sel = some a →
      eval O P true fuel env a = select_field fields vs sel
  | .Param f _ :: fs, b :: bs, vs, sel, a, hl, hp => by
    rw [eval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field]
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          subst hp; simp [hf, hb]
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false]
          exact pick_eq fs bs ws sel hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, hp => by simp [pick] at hp


theorem fconstruct_ok {Am : Asm} {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {w : Value} (h : fconstructA Am G O P fuel env c tps vs = .Ok w) :
    w = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs := by
  rw [fconstructA] at h
  repeat' (split at h)
  all_goals first | (cases h; rfl) | cases h

theorem fpick_eq {Am : Asm} {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {a : Expr},
      feval_listA Am G O P fuel env args = .Ok vs → pick fields args sel = some a →
      fevalA Am G O P fuel env a = select_field fields vs sel
  | .Param f _ :: fs, b :: bs, vs, sel, a, hl, hp => by
    rw [feval_listA] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field]
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          subst hp; simp [hf, hb]
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false]
          exact fpick_eq fs bs ws sel hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, hp => by simp [pick] at hp

theorem eval_lists_eq {Am : Asm} {f1 f2 : Int} {env1 env2 : Env} {r : Expr → Option Expr}
    (ih : ∀ e e', r e = some e' → fevalA Am G O P f1 env1 e = fevalA Am G O P f2 env2 e') :
    ∀ (es es' : List Expr), es.mapM r = some es' →
      feval_andA Am G O P f1 env1 es = feval_andA Am G O P f2 env2 es' ∧
      feval_orA Am G O P f1 env1 es = feval_orA Am G O P f2 env2 es'
  | [], es', h => by
    simp at h; subst h
    exact ⟨by rw [feval_andA, feval_andA], by rw [feval_orA, feval_orA]⟩
  | a :: as, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    obtain ⟨h2, h3⟩ := eval_lists_eq ih as as' has
    have hae := ih a a' ha
    exact ⟨by rw [feval_andA, feval_andA, feval_boolA, feval_boolA, hae, h2],
      by rw [feval_orA, feval_orA, feval_boolA, feval_boolA, hae, h3]⟩

/-- Where `p` is a construction of `c` of the values `vs` of the arguments `args`, the body of
an invariant has the value of what `instInv` makes of it, whatever the fuel and the types. -/
theorem feval_cmpShaped {Am : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {x : Expr}
    {v : Value} (hx : cmpShaped x = true) (h : fevalA Am G O P f env x = .Ok v) : ∃ b, v = .BoolV b := by
  cases x <;> simp only [cmpShaped, Bool.false_eq_true] at hx <;> simp only [fevalA] at h <;>
    (split at h <;> try cases h) <;> (split at h <;> try cases h) <;>
    (split at h <;> try cases h) <;> exact ⟨_, rfl⟩

theorem feval_or_false {Am : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {x : Expr}
    (hx : cmpShaped x = true) :
    fevalA Am G O P f env (.Or [.BooleanLiteral false, x]) = fevalA Am G O P f env x := by
  simp only [fevalA, feval_orA, feval_boolA, Bool.false_eq_true, ↓reduceDIte]
  cases h : fevalA Am G O P f env x with
  | Ok v =>
    obtain ⟨b, rfl⟩ := feval_cmpShaped hx h
    cases b <;> simp
  | Stuck => rfl
  | OutOfFuel => rfl

theorem instInv_eval {Am : Asm} {p : Id} {fields : List Param} {args : List Expr} {f1 f2 : Int}
    {env1 env2 : Env} {c s : Id} {tps : List Ty} {vs : List Value}
    (hp : lookup_var (env_vars env1) p = .Ok (.ADTV c tps vs))
    (hc : ∃ fns cs ss is eqm ft c0, P = .Program fns cs ss is eqm ft ∧
      lookup_ctor cs c = .Ok (.Constructor c0 s fields))
    (ha : feval_listA Am G O P f2 env2 args = .Ok vs) (hf : f1 = f2) :
    ∀ n e e', instInv c p fields args n e = some e' → fevalA Am G O P f1 env1 e = fevalA Am G O P f2 env2 e'
  | 0, _, _, h => by simp [instInv] at h
  | n + 1, e, e', h => by
    subst hf
    have ih := instInv_eval (f1 := f1) hp hc ha rfl n
    cases e
    case IsConstructor a d =>
      simp only [instInv] at h
      split at h
      · next q =>
        by_cases hq : q = p
        · subst hq
          simp only [ite_true, Option.some.injEq] at h
          subst h
          simp [fevalA, hp]
        · simp [hq] at h
      · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fevalA, ih _ _ h1]
    case Not a =>
      simp only [instInv] at h
      split at h
      · next b hb =>
        cases h
        simp only [fevalA, feval_boolA, ih _ _ hb]
        try (cases b <;> rfl)
      · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fevalA, feval_boolA, ih _ _ h1]
    case Or es =>
      simp only [instInv] at h
      split at h
      · next x hes =>
        have heq := (eval_lists_eq ih _ _ hes).2
        split at h
        · next hx =>
          cases h
          have h2 := feval_or_false (Am := Am) (G := G) (O := O) (P := P) (f := f1) (env := env2) hx
          simp only [fevalA] at h2 ⊢
          rw [heq, h2]
        · cases h
          simp only [fevalA]; exact heq
      · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fevalA]
        exact (eval_lists_eq ih _ _ hes).2
    case IfExpr d a b =>
      simp only [instInv] at h
      split at h
      · next hd =>
        simp only [fevalA, feval_boolA, ih _ _ hd]
        try simp only [dite_true]
        exact ih _ _ h
      · next hd =>
        simp only [fevalA, feval_boolA, ih _ _ hd]
        try simp only [Bool.false_eq_true, ↓reduceDIte]
        exact ih _ _ h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨d', h1, a', h2, b', h3, rfl⟩ := h
        simp only [fevalA, feval_boolA, ih _ _ h1, ih _ _ h2, ih _ _ h3]
    all_goals simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    all_goals first
      | (obtain ⟨a', h1, b', h2, rfl⟩ := h; simp only [fevalA, feval_boolA, ih _ _ h1, ih _ _ h2])
      | (obtain ⟨a', h1, rfl⟩ := h; simp only [fevalA, ih _ _ h1])
      | (cases h; done)
      | (cases h; simp only [fevalA]; done)
      | (obtain ⟨c', h1, a', h2, b', h3, rfl⟩ := h
         simp only [fevalA, feval_boolA, ih _ _ h1, ih _ _ h2, ih _ _ h3])
      | (obtain ⟨es', hes, rfl⟩ := h
         simp only [fevalA]
         first | exact (eval_lists_eq ih _ _ hes).1 | exact (eval_lists_eq ih _ _ hes).2)
      | skip
    split at h
    · next q =>
      by_cases hq : q = p
      · subst hq
        simp only [ite_true] at h
        obtain ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ := hc
        simp only [fevalA, hp, hcs]
        exact (fpick_eq fields args vs _ ha h).symm
      · simp [hq] at h
    · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, ih _ _ h1]

/-- The value `w` of the variable `x` that the lambda of the constant `c` of `lamsC` captures, and
the argument `v` of the call of `c` that stands for it: an integer, passed as itself, or, where
`lamFn` says so, a function value of a code, passed as its code. -/
def LamArgV (S : LSig) (C : Codes) (Cd : Id → Value → Prop) (c x : Id) (w v : Value) : Prop :=
  S.lamFn c x = none ∧ (∃ i, w = .IntV i) ∧ v = w ∨
    ∃ g, S.lamFn c x = some g ∧ Cd g w ∧ VR S.ctors C w v

/-- The code `v` of the function value `w` that the lambda of the constant `c` captures at the
variable `x` is one that `CT` accepts for the dispatcher of `x`. -/
def LamCT (CT : DCodes) (S : LSig) (c x : Id) (w v : Value) : Prop :=
  ∀ g, S.lamFn c x = some g → CT.plain = true ∨ DF CT (.code g) w v

/-- The variables of `Γ` have values in `env` and `env'` that relate, of their kinds. -/
def EnvOk (G : Graph) (O : Oracle) (P : Program) (K : Id → Option Id)
    (C : Codes) (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
        (B : Int)
    (Γ : Id → Option (Expr × LK)) (env env' : Env) (CT : DCodes := DCodes.all) :
    Prop :=
  ∀ x y k, Γ x = some (y, k) → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has T Cd k v ∧
    ∃ v' : Value, VK K C k v v' CT ∧ ∀ fuel : Int, B ≤ fuel → feval G O P fuel env' y = .Ok v'

/-- `EnvOk` at some codes of the dispatchers is `EnvOk` without checking the codes. -/
theorem envOk_all {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {env env' : Env} {CT : DCodes} (h : EnvOk G O P K C T Cd B Γ env env' CT) :
    EnvOk G O P K C T Cd B Γ env env' := by
  intro x y k hx
  obtain ⟨v, h1, h2, v', h3, h4⟩ := h x y k hx
  exact ⟨v, h1, h2, v', vk_all h3, h4⟩

theorem envOk_mono {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B B' : Int} {Γ : Id → Option (Expr × LK)} {env
        env' : Env}
    (h : EnvOk G O P K C T Cd B Γ env env' CT) (hB : B ≤ B') : EnvOk G O P K C T Cd B' Γ env env' CT := by
  intro x y k hx
  obtain ⟨v, h1, h2, v', h3, h4⟩ := h x y k hx
  exact ⟨v, h1, h2, v', h3, fun f hf => h4 f (by omega)⟩

theorem envOk_params {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)}
    {params params' : List Id} {ks : List LK} {tys tys' : List TypeBinding} {bs bs' : List Binding}
    (h : ∀ x y k, (params.zip (params'.zip ks)).lookup x = some (y, k) →
      ∃ v v', lookup_var bs x = .Ok v ∧ lookup_var bs' y = .Ok v' ∧ VK K C k v v' CT ∧ Has T Cd k v)
    (B : Int) :
    EnvOk G O P K C T Cd B (paramsCtx params params' ks) (.Env tys bs) (.Env tys' bs') CT := by
  intro x y k hx
  simp only [paramsCtx, Option.map_eq_some_iff] at hx
  obtain ⟨⟨y0, k0⟩, hl, he⟩ := hx
  obtain ⟨v, v', h1, h2, h3, h4⟩ := h x y0 k0 hl
  cases k0
  case sbv w =>
    simp only [paramEntry, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨x', rfl, rfl⟩ := h3
    cases h4 with
    | sbv hb =>
      exact ⟨_, h1, .bv hb, _, .prim rfl, fun _ _ => by simp only [fevalA, env_vars, h2]⟩
  all_goals
    simp only [paramEntry, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨v, h1, h4, v', h3, fun _ _ => by simp only [fevalA, env_vars, h2]⟩

theorem envOk_letIn {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {x : Id} {a' : Expr} {ka : LK} {va va' : Value}
    {B : Int} (h : EnvOk G O P K C T Cd B Γ env env' CT) (hk : Has T Cd ka va) (hr : VK K C ka va va' CT)
    (he : ∀ fuel : Int, B ≤ fuel → feval G O P fuel env' a' = .Ok va') :
    EnvOk G O P K C T Cd B (bindCtx Γ x (some (a', ka))) (env_bind env x va) env' CT := by
  intro z y k hz
  cases env with
  | Env tys bs =>
  by_cases hzx : z = x
  · subst hzx
    simp only [bindCtx, ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨va, by simp [env_bind, env_vars, lookup_var], hk, va', hr, he⟩
  · simp only [bindCtx, hzx, ite_false] at hz
    obtain ⟨v, h1, h2, h3⟩ := h z y k hz
    exact ⟨v, by simpa [env_bind, env_vars, lookup_var, hzx] using h1, h2, h3⟩

theorem envOk_letDrop {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {Γ : Id → Option (Expr × LK)} {env env' : Env} {x :
        Id}
    {va : Value} {B : Int} (h : EnvOk G O P K C T Cd B Γ env env' CT) :
    EnvOk G O P K C T Cd B (bindCtx Γ x none) (env_bind env x va) env' CT := by
  intro z y k hz
  cases env with
  | Env tys bs =>
  by_cases hzx : z = x
  · subst hzx
    simp [bindCtx] at hz
  · simp only [bindCtx, hzx, ite_false] at hz
    obtain ⟨v, h1, h2, h3⟩ := h z y k hz
    exact ⟨v, by simpa [env_bind, env_vars, lookup_var, hzx] using h1, h2, h3⟩

theorem toSigned_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {v : Value}
    (h : fevalA Am G O Q fuel env (.BVUnsignedToSigned a) = .Ok v) :
    ∃ w x, v = .BVV true w x ∧ fevalA Am G O Q fuel env a = .Ok (.BVV false w x) := by
  simp only [fevalA] at h
  split at h
  · next va ha =>
    split at h
    · cases h; exact ⟨_, _, rfl, ha⟩
    · cases h
  · cases h
  · cases h

theorem toUnsigned_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {v : Value}
    (h : fevalA Am G O Q fuel env (.BVSignedToUnsigned a) = .Ok v) :
    ∃ w x, v = .BVV false w x ∧ fevalA Am G O Q fuel env a = .Ok (.BVV true w x) := by
  simp only [fevalA] at h
  split at h
  · next va ha =>
    split at h
    · cases h; exact ⟨_, _, rfl, ha⟩
    · cases h
  · cases h
  · cases h

/-- What is lowered to the signed view of `a'` is a signed bit-vector, whose unsigned view is the
value of `a'`. -/
theorem unsigned_of {Am : Asm} {Q : Program} {env : Env} {a' : Expr} {w x : Int} {m : Int}
    (h : ∀ f : Int, m ≤ f → fevalA Am G O Q f env (.BVUnsignedToSigned a') = .Ok (.BVV true w x)) :
    ∀ f : Int, m ≤ f → fevalA Am G O Q f env a' = .Ok (.BVV false w x) := by
  intro f hf
  obtain ⟨w', x', he, h'⟩ := toSigned_inv (h f hf)
  cases he
  exact h'

/-! ### Bit-vectors -/

theorem toSigned_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {w x : Int}
    (h : fevalA Am G O Q fuel env a = .Ok (.BVV false w x)) :
    fevalA Am G O Q fuel env (.BVUnsignedToSigned a) = .Ok (.BVV true w x) := by
  simp only [fevalA, h]

theorem toUnsigned_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {w x : Int}
    (h : fevalA Am G O Q fuel env a = .Ok (.BVV true w x)) :
    fevalA Am G O Q fuel env (.BVSignedToUnsigned a) = .Ok (.BVV false w x) := by
  simp only [fevalA, h]

theorem feval_bin {Am : Asm} {Q : Program} {fuel : Int} {env : Env} (o : BvBin) (a b : Expr) :
    fevalA Am G O Q fuel env (o.e a b) =
      match fevalA Am G O Q fuel env a with
      | .Ok va =>
        (match fevalA Am G O Q fuel env b with
        | .Ok vb => o.f va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases o <;> simp only [BvBin.e, BvBin.f, fevalA] <;>
    (generalize fevalA Am G O Q fuel env a = ra
     generalize fevalA Am G O Q fuel env b = rb
     cases ra <;> cases rb <;> rfl)

theorem feval_un {Am : Asm} {Q : Program} {fuel : Int} {env : Env} (o : BvUn) (a : Expr) :
    fevalA Am G O Q fuel env (o.e a) =
      match fevalA Am G O Q fuel env a with
      | .Ok va => o.f va
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases o <;> simp only [BvUn.e, BvUn.f, fevalA] <;>
    (generalize fevalA Am G O Q fuel env a = ra
     cases ra with
     | Ok va => cases va <;> rfl
     | _ => rfl)

theorem bin_args {o : BvBin} {a b v : Value} (h : o.f a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true ∧ IsPrim v = true := by
  cases o
  all_goals
    simp only [BvBin.f] at h
    first
    | exact ⟨(plus_args h).1, (plus_args h).2, plus_prim h⟩
    | exact ⟨(minus_args h).1, (minus_args h).2, minus_prim h⟩
    | exact ⟨(times_args h).1, (times_args h).2, times_prim h⟩
    | (unfold bv_binary at h
       split at h
       · split at h
         · split at h
           · cases h
             exact ⟨rfl, rfl, rfl⟩
           · cases h
         · cases h
       · cases h)

theorem un_args {o : BvUn} {a v : Value} (h : o.f a = .Ok v) : IsPrim a = true ∧ IsPrim v = true := by
  cases o
  all_goals simp only [BvUn.f] at h
  · unfold bvNotV at h; split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · exact ⟨neg_args h, neg_prim h⟩
  all_goals
    unfold bv_cast at h; split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- The bits of a binary operation don't depend on the signedness of its operands. -/
theorem bin_signed {o : BvBin} {w x w' y : Int} {v : Value}
    (h : o.f (.BVV true w x) (.BVV true w' y) = .Ok v) :
    ∃ r, v = .BVV true w r ∧ o.f (.BVV false w x) (.BVV false w' y) = .Ok (.BVV false w r) := by
  cases o
  all_goals
    simp only [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv,
      decide_true, Bool.true_and, decide_eq_true_eq] at h ⊢
    split at h
    · next hw =>
      subst hw
      cases h
      refine ⟨_, rfl, ?_⟩
      simp [bit_op, bv]
    · cases h

theorem un_signed {o : BvUn} (ho : o.flips = true) {w x : Int} {v : Value}
    (h : o.f (.BVV true w x) = .Ok v) :
    ∃ r, v = .BVV true w r ∧ o.f (.BVV false w x) = .Ok (.BVV false w r) := by
  cases o
  · simp only [BvUn.f, bvNotV] at h ⊢
    cases h; exact ⟨_, rfl, rfl⟩
  · simp only [BvUn.f, arith_neg, bv] at h ⊢
    cases h; exact ⟨_, rfl, rfl⟩
  · cases ho
  · cases ho

/-! ### Bit-vectors of a width -/

theorem pow2_pow : ∀ (k : Nat) (w : Int), w.toNat = k → 0 ≤ w → pow2 w = 2 ^ k
  | 0, w, hk, hw => by
    have : w = 0 := by omega
    subst this
    rw [pow2]; simp
  | k + 1, w, hk, hw => by
    rw [pow2]
    have hn : ¬ w ≤ 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hn), pow2_pow k (w - 1) (by omega) (by omega), Int.pow_succ, Int.mul_comm]

/-- The power of two of the semantics, at a width, is that of the integers. -/
theorem pow2_pow_eq {w : Int} (hw : 0 ≤ w) : pow2 w = 2 ^ w.toNat := pow2_pow _ w rfl hw

theorem two_pow_pos' (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem pow2_pos' (n : Int) : 0 < pow2 n := by
  by_cases h : 0 ≤ n
  · rw [pow2_pow_eq h]; exact two_pow_pos' _
  · unfold pow2; simp [show n ≤ 0 by omega]

theorem bit_and_le : ∀ (k : Nat) (a b : Int), a.toNat = k → 0 ≤ a →
    0 ≤ bit_and a b ∧ bit_and a b ≤ a := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro a b hk ha
    unfold bit_and
    split
    · exact ⟨Int.le_refl 0, ha⟩
    · next h =>
      have ⟨h1, h2⟩ := ih (a / 2).toNat (by omega) (a / 2) (b / 2) rfl (by omega)
      simp only [bit]
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hb with hb | hb <;> rw [hb] <;> omega

theorem bit_or_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_or a b ∧ bit_or a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_or; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_or
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_or_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with h3 | h3 <;> rcases hb2 with h4 | h4 <;> rw [h3, h4] <;> omega

theorem bit_xor_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_xor a b ∧ bit_xor a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_xor; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_xor
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_xor_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        omega

theorem bit_and_ones : ∀ (n : Nat) (y : Int), 0 ≤ y → y < 2 ^ n → bit_and y (2 ^ n - 1) = y
  | 0, y, hy, hy' => by
    have : y = 0 := by simp at hy'; omega
    subst this
    unfold bit_and; simp
  | n + 1, y, hy, hy' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at hy' ⊢
    unfold bit_and
    split
    · omega
    · have h1 : (2 ^ n * 2 - 1) / 2 = (2 : Int) ^ n - 1 := by omega
      rw [h1, bit_and_ones n (y / 2) (by omega) (by omega)]
      simp only [bit]
      have h2 : (2 ^ n * 2 - 1) % 2 = (1 : Int) := by omega
      rw [h2]; omega

theorem bit_or_zero (y : Int) (hy : 0 ≤ y) : bit_or y 0 = y := by
  unfold bit_or; split
  · omega
  · simp

theorem bit_xor_zero (y : Int) (hy : 0 ≤ y) : bit_xor y 0 = y := by
  unfold bit_xor; split
  · omega
  · simp


/-- The bits of a result of `bv` at a positive width are below `2 ^ w`. -/
theorem bv_bits (s : Bool) {w : Int} (hw : 0 < w) (z : Int) :
    ∃ r, bv s w z = .BVV s w r ∧ 0 ≤ r ∧ r < 2 ^ w.toNat := by
  have hp : pow2 w = 2 ^ w.toNat := pow2_pow_eq (Int.le_of_lt hw)
  have hpos : (0 : Int) < 2 ^ w.toNat := by rw [← hp]; exact pow2_pos' w
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [hp]; exact Int.emod_nonneg _ (Int.ne_of_gt hpos)
  · rw [hp]; exact Int.emod_lt_of_pos _ hpos

/-- A binary operation on bit-vectors of the width `w` whose bits are below `2 ^ w` gives one. -/
theorem bin_bits {o : BvBin} {s : Bool} {w x w' y : Int} {v : Value}
    (hx : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) (hy : 0 ≤ y ∧ y < 2 ^ w'.toNat)
    (h : o.f (.BVV s w x) (.BVV s w' y) = .Ok v) :
    ∃ r, v = .BVV s w r ∧ 0 < w ∧ 0 ≤ r ∧ r < 2 ^ w.toNat := by
  obtain ⟨hw, hx0, hx1⟩ := hx
  cases o
  all_goals
    simp only [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv,
      decide_true, Bool.true_and, decide_eq_true_eq] at h
    split at h
    · next he =>
      subst he
      cases h
      first
      | (obtain ⟨r, hr, h0, h1⟩ := bv_bits s hw _; exact ⟨r, hr, hw, h0, h1⟩)
      | (simp only [bit_op]
         first
         | (obtain ⟨r, hr, h0, h1⟩ := bv_bits s hw _; exact ⟨r, hr, hw, h0, h1⟩)
         | (refine ⟨_, rfl, hw, ?_⟩
            first
            | (have := bit_and_le _ x y rfl hx0; exact ⟨this.1, Int.lt_of_le_of_lt this.2 hx1⟩)
            | exact bit_or_lt _ x y hx0 hy.1 hx1 hy.2
            | exact bit_xor_lt _ x y hx0 hy.1 hx1 hy.2
            | exact ⟨Int.ediv_nonneg hx0 (Int.le_of_lt (pow2_pos' _)),
                Int.lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx1⟩))
    · cases h

/-- The operation `o` on an unsigned bit-vector of the width `w` and the neutral element of `o`
at `w` gives the bit-vector. -/
theorem unit_bits {o : BvBin} {w y n : Int} (hn : o.unit w = some n)
    (hy : 0 < w ∧ 0 ≤ y ∧ y < 2 ^ w.toNat) :
    o.f (.BVV false w y) (.BVV false w n) = .Ok (.BVV false w y) := by
  obtain ⟨hw, hy0, hy1⟩ := hy
  have hp : pow2 w = 2 ^ w.toNat := pow2_pow_eq (Int.le_of_lt hw)
  cases o <;> simp only [BvBin.unit, Option.some.injEq, reduceCtorEq] at hn <;> subst hn <;>
    simp only [BvBin.f, bv_binary, arith_plus, arith_times, same_bv, decide_true,
      Bool.and_self, dite_true, bit_op, bv, hp, Int.add_zero, Int.mul_one,
      Int.emod_eq_of_lt hy0 hy1]
  · rw [bit_and_ones _ y hy0 hy1]; simp
  · rw [bit_or_zero y hy0]; simp
  · rw [bit_xor_zero y hy0]; simp

/-- The remainders of `pow2 w` at a positive width are bits of the width. -/
theorem bits_emod {w : Int} (hw : 0 < w) (z : Int) : 0 ≤ z % pow2 w ∧ z % pow2 w < 2 ^ w.toNat := by
  obtain ⟨r, hr, h⟩ := bv_bits false hw z
  simp only [bv, Value.BVV.injEq, true_and] at hr
  rw [hr]; exact h

theorem BvUn.width_flips {o : BvUn} (ho : o.flips = true) (u : Int) : o.width u = some u := by
  cases o <;> simp_all [BvUn.flips, BvUn.width]

/-- A unary operation on a bit-vector of the width `u` whose bits are below `2 ^ u` gives one of
the width `o.width u`. -/
theorem un_bits {o : BvUn} {s : Bool} {u v x : Int} {r : Value} (hw : o.width u = some v)
    (hx : 0 < u ∧ 0 ≤ x ∧ x < 2 ^ u.toNat) (h : o.f (.BVV s u x) = .Ok r) :
    ∃ r', r = .BVV s v r' ∧ 0 < v ∧ 0 ≤ r' ∧ r' < 2 ^ v.toNat := by
  obtain ⟨hu, hx0, hx1⟩ := hx
  cases o with
  | not =>
    simp only [BvUn.width, Option.some.injEq] at hw
    subst hw
    simp only [BvUn.f, bvNotV] at h
    cases h
    have hp : pow2 u = 2 ^ u.toNat := pow2_pow_eq (Int.le_of_lt hu)
    exact ⟨_, rfl, hu, by rw [hp]; omega, by rw [hp]; omega⟩
  | neg =>
    simp only [BvUn.width, Option.some.injEq] at hw
    subst hw
    simp only [BvUn.f, arith_neg] at h
    cases h
    obtain ⟨r', hr, h0, h1⟩ := bv_bits s hu (0 - x)
    exact ⟨r', hr, hu, h0, h1⟩
  | wide w | narrow w =>
    simp only [BvUn.width] at hw
    split at hw
    · next hw0 =>
      simp only [Option.some.injEq] at hw
      subst hw
      simp only [BvUn.f, bv_cast] at h
      cases h
      obtain ⟨r', hr, h0, h1⟩ := bv_bits s hw0 (bv_int s u x)
      exact ⟨r', hr, hw0, h0, h1⟩
    · cases hw

theorem eval_bin_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    {F : Expr → Expr → Expr} {g : Value → Value → Result Value}
    (hF : ∀ a b, fevalA Am G O Q fuel env (F a b) =
      match fevalA Am G O Q fuel env a with
      | .Ok va =>
        (match fevalA Am G O Q fuel env b with
        | .Ok vb => g va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel)
    (h : fevalA Am G O Q fuel env (F a b) = .Ok v) :
    ∃ va vb, fevalA Am G O Q fuel env a = .Ok va ∧ fevalA Am G O Q fuel env b = .Ok vb ∧ g va vb = .Ok v := by
  rw [hF] at h
  split at h
  · split at h
    · exact ⟨_, _, ‹_›, ‹_›, h⟩
    · cases h
    · cases h
  · cases h
  · cases h

local macro "signed_res" h:ident : tactic => `(tactic| (
  repeat' (first | split at $h:ident | (dsimp only at $h:ident))
  all_goals first
    | (cases $h:ident; done)
    | (cases $h:ident; exact ⟨_, _, rfl⟩)
    | skip))

/-- A conditional of signed views is the signed view of the conditional. -/
theorem ite_signed {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {c a b : Expr} {v : Value}
    (h : fevalA Am G O Q fuel env (.IfExpr c (.BVUnsignedToSigned a) (.BVUnsignedToSigned b)) =
      .Ok v) :
    fevalA Am G O Q fuel env (.BVUnsignedToSigned (.IfExpr c a b)) = .Ok v := by
  simp only [fevalA] at h ⊢
  generalize feval_boolA Am G O Q fuel env c = rc at h ⊢
  cases rc with
  | Ok bc =>
    cases bc
    · simp only [Bool.false_eq_true, dite_false] at h ⊢
      exact h
    · simp only [dite_true] at h ⊢
      exact h
  | Stuck => cases h
  | OutOfFuel => cases h

/-- What `signedOut` says of an expression: its values are signed bit-vectors. -/
theorem signedOut_val {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hs : signedOut e = true) (h : fevalA Am G O Q fuel env e = .Ok v) : ∃ w x, v = .BVV true w x := by
  unfold signedOut at hs
  split at hs
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Division) (g := arith_div) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_div] at hv; signed_res hv
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Remainder) (g := arith_rem) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_rem] at hv; signed_res hv
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Modulo) (g := arith_mod) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_mod] at hv; signed_res hv
  · rename_i a u
    have h' := h
    rw [show Expr.BVWideningCast (.BVUnsignedToSigned a) u = (BvUn.wide u).e (.BVUnsignedToSigned a)
      from rfl, feval_un] at h'
    split at h'
    · next va ha =>
      obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
      simp only [BvUn.f, bv_cast, bv] at h'
      cases h'
      exact ⟨_, _, rfl⟩
    · cases h'
    · cases h'
  · cases hs

/-- What `widthE` says of an expression: the width of its values. -/
theorem widthE_val {Am : Asm} {Q : Program} : ∀ {fuel : Int} {env : Env} {e : Expr} {u : Int} {s : Bool}
    {w x : Int}, widthE e = some u → fevalA Am G O Q fuel env e = .Ok (.BVV s w x) → w = u
  | fuel, env, .BVLiteral _ _ _, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    simp only [fevalA] at h
    cases h; exact hw
  | fuel, env, .BVWideningCast a v, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    rw [show Expr.BVWideningCast a v = (BvUn.wide v).e a from rfl, feval_un] at h
    split at h
    · simp only [BvUn.f, bv_cast, bv] at h
      split at h
      · cases h; exact hw
      · cases h
    · cases h
    · cases h
  | fuel, env, .BVNarrowingCast a v, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    rw [show Expr.BVNarrowingCast a v = (BvUn.narrow v).e a from rfl, feval_un] at h
    split at h
    · simp only [BvUn.f, bv_cast, bv] at h
      split at h
      · cases h; exact hw
      · cases h
    · cases h
    · cases h
  | fuel, env, .BVSignedToUnsigned a, u, s, w, x, hw, h => by
    simp only [widthE] at hw
    obtain ⟨_, _, he, ha⟩ := toUnsigned_inv h
    cases he
    exact widthE_val hw ha
  | fuel, env, .BVUnsignedToSigned a, u, s, w, x, hw, h => by
    simp only [widthE] at hw
    obtain ⟨_, _, he, ha⟩ := toSigned_inv h
    cases he
    exact widthE_val hw ha

theorem pow2_dvd : ∀ (k : Nat) (v w : Int), (w - v).toNat = k → v ≤ w → pow2 v ∣ pow2 w
  | 0, v, w, hk, hvw => by
    have : w = v := by omega
    subst this; exact Int.dvd_refl _
  | k + 1, v, w, hk, hvw => by
    by_cases hw : w ≤ 0
    · have h1 : pow2 w = 1 := by rw [pow2]; simp [hw]
      have h2 : pow2 v = 1 := by rw [pow2]; simp [show v ≤ 0 by omega]
      rw [h1, h2]; exact Int.dvd_refl 1
    · have h1 : pow2 w = 2 * pow2 (w - 1) := by rw [pow2]; simp [hw]
      rw [h1]
      exact Int.dvd_trans (pow2_dvd k v (w - 1) (by omega) (by omega)) (Int.dvd_mul_left _ _)

/-- The low bits of a signed bit-vector are those of its unsigned view. -/
theorem twos_low {w v x : Int} (hvw : v ≤ w) : twos w x % pow2 v = x % pow2 v := by
  unfold twos
  split
  · obtain ⟨c, hc⟩ := pow2_dvd _ v w rfl hvw
    rw [hc, Int.sub_mul_emod_self_left]
  · rfl

/-- The variables of `Γ` in the body of a quantifier, where its parameter is the value `w` of
its kind. -/
theorem envOk_forall {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    {x x' : Id} {k : LK} {w : Value}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) (hk : Has T Cd k w)
    (hp : IsPrim w = true) (hpl : k.plain = true) :
    EnvOk G O P K C T Cd B (forallCtx Γ x x' k) (.Env tys (.Binding x w :: vars))
      (.Env tys' (.Binding x' w :: vars')) CT := by
  intro z y k' hz
  unfold forallCtx at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨w, by simp [env_vars, lookup_var], hk, w, vk_prim hpl hp,
      fun _ _ => by simp [fevalA, env_vars, lookup_var]⟩
  · simp only [hzx, ite_false] at hz
    split at hz
    · next y0 k0 hΓz =>
      by_cases hyx : y0 = x'
      · simp [hyx] at hz
      · simp only [hyx, ite_false, Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
        refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
        have := h4 f hf
        simp only [fevalA, env_vars] at this
        simp only [fevalA, env_vars, lookup_var, hyx, dite_false, this]
    · next i k0 hΓz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
      refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
      have := h4 f hf
      simp only [fevalA] at this ⊢
      exact this
    · cases hz

theorem instance_one {Am : Asm} {Q : Program} {fuel : Int} {tys : List TypeBinding} {vars : List Binding}
    {x : Id} {T : Ty} {w : Value} {b : Expr} :
    finstanceA Am G O Q fuel (.Env tys vars) [.Param x T] [w] b =
      fevalA Am G O Q fuel (.Env tys (.Binding x w :: vars)) b := by
  simp [finstanceA, param_ids, bind_all, append_env]

/-- The value `w` is of the type `T`, of the integers or the Booleans. -/
def primOf : Ty → Value → Bool
  | .IntegerType, .IntV _ | .BooleanType, .BoolV _ => true
  | _, _ => false

theorem has_primOf {K : Id → Option (Id × List Ty × List LK)} {T : Ty} {k : LK} {w : Value}
    (hT : (T = .IntegerType ∧ k = .int) ∨ (T = .BooleanType ∧ k = .prim))
    (h : primOf T w = true) : Has K Cd k w ∧ IsPrim w = true := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;> simp [primOf] at h
  · exact ⟨.int _, rfl⟩
  · exact ⟨.prim rfl, rfl⟩

/-- The values of the parameters of a quantifier over the integers or the Booleans, which don't
depend on the program or the types. -/
theorem pht_one (hO : O.Sound) {Q : Program} {env : Env} {x : Id} {T : Ty} {k : LK}
    (hT : (T = .IntegerType ∧ k = .int) ∨ (T = .BooleanType ∧ k = .prim)) (vs : List Value) :
    O.params_have_types Q env vs [.Param x T] = true ↔ ∃ w, vs = [w] ∧ primOf T w = true := by
  have hw : ∀ w, O.WF (.has_type Q env w T) := by
    intro w; rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wf_leaf
  match vs with
  | [] => rw [hO.params_have_types _ _ _ _ (by wf_leaf)]; simp
  | w :: rest =>
    have hw' : O.WF (.params_have_types Q env (w :: rest) [.Param x T]) :=
      wf_params_cons (hO.det_answer (hw w)) fun _ => by cases rest <;> wf_leaf
    rw [hO.params_have_types _ _ _ _ hw']
    cases rest with
    | cons _ _ => simp (disch := wf_leaf) [hO.params_have_types]
    | nil =>
      simp (disch := wf_leaf) only [hO.params_have_types, Bool.and_true, List.cons.injEq,
        and_true, exists_eq_left']
      rw [hO.has_type _ _ _ _ (hw w)]
      rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;> simp [primOf]

/-- The values `vs` of the parameters `ps`, of the integers and the Booleans. -/
def PrimVs : List Param → List Value → Prop
  | [], [] => True
  | .Param _ T :: ps, w :: vs => primOf T w = true ∧ PrimVs ps vs
  | _, _ => False

theorem PrimPs.right {Θ Θ' : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK},
    PrimPs Θ ps ps' ks → PrimPs Θ' ps' ps' ks
  | [], [], [], _ => trivial
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, ⟨_, hT, h⟩ => ⟨.inl rfl, hT, PrimPs.right h⟩

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {a y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv a = some (.TypeBinding y u uenv) →
    sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding y0 u0 e0 :: rest, a, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_type_size h
      simp only [List.cons.sizeOf_spec]
      omega

/-- A value is of a type that is the integers or the Booleans where the type environment
`tenv` resolves it, as it is of that type. -/
theorem has_type_resolve (hO : O.Sound) {Q : Program} {T' : Ty}
    (hT' : T' = .IntegerType ∨ T' = .BooleanType) (tenv : List TypeBinding) (u : Ty)
    (vars : List Binding) (w : Value) (h : O.resolve tenv u = T') :
    O.WF (.has_type Q (.Env tenv vars) w u) ∧
      O.has_type Q (.Env tenv vars) w u = primOf T' w := by
  rw [hO.resolve] at h
  cases u with
  | IntegerType =>
    subst h
    exact ⟨by wf_leaf, by rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases w <;> rfl⟩
  | BooleanType =>
    subst h
    exact ⟨by wf_leaf, by rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases w <;> rfl⟩
  | TypeParameter a =>
    simp only at h
    split at h
    · next y u' uenv hl =>
      have hsz := lookup_type_size hl
      have ih := has_type_resolve (Q := Q) hO hT' uenv u' [] w h
      have hw : O.WF (.has_type Q (.Env tenv vars) w (.TypeParameter a)) :=
        let ⟨β, d⟩ := ih.1
        ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam qa (env := .Env tenv vars) hl⟩
      refine ⟨hw, ?_⟩
      rw [hO.has_type _ _ _ _ hw]
      simp only [env_types, hl]
      exact ih.2
    · rcases hT' with rfl | rfl <;> cases h
  | _ => rcases hT' with rfl | rfl <;> cases h
termination_by sizeOf tenv
decreasing_by all_goals (simp_wf; first | assumption | omega)

/-- A value is of the type of a parameter of a quantifier of the input as it is of the type of
the parameter of the quantifier of the query. -/
theorem has_type_param (hO : O.Sound) {Q : Program} {Θ : List (Id × Ty)} {env : Env}
    (hty : TyOk O Θ env) {T T' : Ty}
    (hT : T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T')
    (hT' : T' = .IntegerType ∨ T' = .BooleanType) (w : Value) :
    O.WF (.has_type Q env w T) ∧ O.has_type Q env w T = primOf T' w := by
  cases env with
  | Env tenv vars =>
  rcases hT with rfl | ⟨a, rfl, ha⟩
  · exact has_type_resolve hO hT' tenv T' vars w (by
      rw [hO.resolve]; rcases hT' with rfl | rfl <;> rfl)
  · exact has_type_resolve hO hT' tenv _ vars w (hty a T' ha)

/-- The typing of the values of the parameters of a quantifier over the integers and the
Booleans has an answer, and they are of the types of the parameters of the quantifier of the
query. -/
theorem pht_prims (hO : O.Sound) {Q : Program} {Θ : List (Id × Ty)} :
    ∀ {ps ps' : List Param} {ks : List LK}, PrimPs Θ ps ps' ks → ∀ (env : Env),
      TyOk O Θ env → ∀ (vs : List Value),
      O.WF (.params_have_types Q env vs ps) ∧
        (O.params_have_types Q env vs ps = true ↔ PrimVs ps' vs)
  | [], [], [], _, env, _, vs => by
    have hw : O.WF (.params_have_types Q env vs []) := by cases vs <;> wf_leaf
    refine ⟨hw, ?_⟩
    rw [hO.params_have_types _ _ _ _ hw]
    cases vs <;> simp [PrimVs]
  | .Param x T :: ps, .Param x' T' :: ps', k :: ks, ⟨hT, hk, h⟩, env, hty, vs => by
    have hT' : T' = .IntegerType ∨ T' = .BooleanType := by
      rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl rfl
      · exact .inr rfl
    match vs with
    | [] =>
      have hw : O.WF (.params_have_types Q env [] (.Param x T :: ps)) := by wf_leaf
      refine ⟨hw, ?_⟩
      rw [hO.params_have_types _ _ _ _ hw]
      simp [PrimVs]
    | w :: rest =>
      obtain ⟨hwt, het⟩ := has_type_param hO (Q := Q) hty hT hT' w
      have ih := pht_prims (Q := Q) hO h (env_bind env x w)
        (tyOk_types hty (by cases env; rfl)) rest
      have hw : O.WF (.params_have_types Q env (w :: rest) (.Param x T :: ps)) :=
        wf_params_cons (hO.det_answer hwt) fun _ => ih.1
      refine ⟨hw, ?_⟩
      rw [hO.params_have_types _ _ _ _ hw]
      simp only [PrimVs]
      rw [Bool.and_eq_true, ih.2]
      rw [het]

theorem bind_all_prims {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK},
    PrimPs Θ ps ps' ks → ∀ {vs : List Value}, PrimVs ps' vs →
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs
  | [], [], [], _, [], _ => ⟨[], rfl⟩
  | .Param x _ :: ps, .Param _ _ :: _, _ :: _, ⟨_, _, hp⟩, w :: vs, ⟨_, h⟩ => by
    obtain ⟨bs, hbs⟩ := bind_all_prims hp h
    refine ⟨.Binding x w :: bs, ?_⟩
    simp only [param_ids, bind_all, hbs]

/-- The variables of `Γ` in the body of a quantifier over the integers and the Booleans, where
its parameters are the values `vs`. -/
theorem envOk_foralls {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) :
    ∀ {Θ : List (Id × Ty)} {ps ps' : List Param} {ks : List LK}, PrimPs Θ ps ps' ks →
      ∀ {vs : List Value} {bs bs' : List Binding}, PrimVs ps' vs →
      bind_all (param_ids ps) vs = .Ok bs →
      bind_all (param_ids ps') vs = .Ok bs' →
      EnvOk G O P K C T Cd B (forallsCtx Γ (param_ids ps) (param_ids ps') ks)
        (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) CT
  | _, [], [], [], _, [], bs, bs', _, h1, h2 => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at h1 h2
    subst h1 h2
    exact h
  | _, .Param x Tx :: ps, .Param x' _ :: ps', k :: ks, ⟨_, hT, hp⟩, w :: vs, bs, bs', ⟨hw, hv⟩,
      h1, h2 => by
    simp only [param_ids, bind_all] at h1 h2
    split at h1
    · next bs0 hb0 =>
      split at h2
      · next bs0' hb0' =>
        simp only [Result.Ok.injEq] at h1 h2
        subst h1 h2
        obtain ⟨hk, hpr⟩ := has_primOf (K := T) (Cd := Cd) hT hw
        exact envOk_forall (envOk_foralls h hp hv hb0 hb0') hk hpr
          (by rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
      · cases h2
      · cases h2
    · cases h1
    · cases h1

theorem feval_list_cons_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr}
    {es : List Expr} {v : Value} {vs : List Value}
    (h : feval_listA Am G O Q fuel env (a :: es) = .Ok (v :: vs)) :
    fevalA Am G O Q fuel env a = .Ok v ∧ feval_listA Am G O Q fuel env es = .Ok vs := by
  rw [feval_listA] at h
  split at h
  · next w hw =>
    split at h
    · next ws hws => cases h; exact ⟨hw, hws⟩
    · cases h
    · cases h
  · cases h
  · cases h

/-- Binding the arguments of a call to the parameters of a refinement of its result gives these
parameters the values of the lowered arguments. -/
theorem bind_ref {Am : Asm} {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {env' : Env} :
    ∀ {xs : List Id} {es' : List Expr} {ks : List LK} {vs vs' : List Value} {bs : List Binding},
    Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT →
    (∀ f, B ≤ f → feval_listA Am G O P f env' es' = .Ok vs') → bind_all xs vs = .Ok bs →
    ∀ x e k, (xs.zip (es'.zip ks)).lookup x = some (e, k) → ∃ u u', lookup_var bs x = .Ok u ∧
      (∀ f, B ≤ f → fevalA Am G O P f env' e = .Ok u') ∧ VK K C k u u' CT ∧ Has T Cd k u
  | [], _, _, _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, hHas, _, _, _, _, _, _, _ => by cases hHas
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, hvr, _, _, _, _, _, _ => by simp [VKs] at hvr
  | p :: ps, a :: es, k0 :: ks, v :: vs, v' :: vs', bs, hHas, hvr, hes, hb, x, e, k, h => by
    cases hHas with
    | tupleCons hv hr =>
      obtain ⟨hvv, hvrs⟩ : VK K C k0 v v' CT ∧ VKs K C ks vs vs' CT := hvr
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        by_cases hxp : x = p
        · subst hxp
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨v, v', by simp [lookup_var], fun f hf => (feval_list_cons_ok (hes f hf)).1,
            hvv, hv⟩
        · have hb : (x == p) = false := by simpa using hxp
          have hx' : (ps.zip (es.zip ks)).lookup x = some (e, k) := by
            simpa only [List.zip_cons_cons, List.lookup, hb] using h
          obtain ⟨u, u', h1, h2, h3, h4⟩ := bind_ref hr hvrs
            (fun f hf => (feval_list_cons_ok (hes f hf)).2) hbs1 x e k hx'
          exact ⟨u, u', by simp [lookup_var, hxp, h1], h2, h3, h4⟩
      · cases hb
      · cases hb

theorem envOk_ref {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {env' : Env} {xs : List Id} {ks : List LK} {es' : List Expr} {r : Id} {k : LK}
    {call : Expr} {vs vs' : List Value} {bs : List Binding} {v v' : Value}
    {tys : List TypeBinding}
    (hHas : Has T Cd (.tuple ks) (.TupleV vs)) (hvrs : VKs K C ks vs vs' CT)
    (hes : ∀ f, B ≤ f → feval_list G O P f env' es' = .Ok vs') (hbs : bind_all xs vs = .Ok bs)
    (hk : Has T Cd k v) (hr : VK K C k v v' CT)
    (hc : ∀ f, B ≤ f → feval G O P f env' call = .Ok v') :
    EnvOk G O P K C T Cd B (refCtx xs ks es' r k call) (.Env tys (.Binding r v :: bs)) env' CT := by
  intro z y k' hz
  unfold refCtx at hz
  split at hz
  · next hzr =>
    subst hzr
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨v, by simp [env_vars, lookup_var], hk, v', hr, hc⟩
  · next hzr =>
    obtain ⟨u, u', h1, h2, h3, h4⟩ := bind_ref hHas hvrs hes hbs z y k' hz
    exact ⟨u, by simp [env_vars, lookup_var, hzr, h1], h4, u', h3, h2⟩

/-! ### Sets and maps

The equality of the semantics compares values of a kind of `EK` as it compares what they are
lowered to, so that the membership of an element in a set, and the value of a key in a map, are
those of what they are lowered to. -/

/-- A value of a kind of integers, primitive values or Booleans is primitive. -/
theorem has_eq_prim {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {k : LK} (hk : k = .int ∨ k = .prim ∨ k = .bool ∨ k = .real ∨ ∃ s w, k = .bv s w) {v : Value}
    (h : Has T Cd k v) : IsPrim v = true := by
  rcases hk with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> cases h <;> first | rfl | assumption

/-- The kind of primitive values that values of a kind are. -/
def LK.pk : LK → Option PK
  | .int => some .int
  | .bool => some .bool
  | .real => some .real
  | .bv s w => some (.bv s w)
  | _ => none

theorem has_pk {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {k : LK}
    {p : PK} {v : Value} (h : Has T Cd k v) (hp : k.pk = some p) : p.ofV v := by
  cases h <;> simp [LK.pk] at hp <;> subst hp <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩

theorem ek_pk (p : PK) : (EK.prim p).lk.pk = some p := by
  cases p <;> rfl

theorem ofV_prim {p : PK} {v : Value} (h : p.ofV v) : IsPrim v = true := by
  cases p <;> simp only [PK.ofV] at h
  all_goals first | (obtain ⟨_, rfl⟩ := h; rfl) | (obtain ⟨_, _, rfl⟩ := h; rfl)

open Classical in
/-- The equality of the semantics compares primitive values of the same kind as they are. -/
theorem ofV_veq {O : Oracle} (hO : O.Sound) {P : Program} {p : PK} {a b : Value}
    (ha : p.ofV a) (hb : p.ofV b) : O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  cases p <;> simp only [PK.ofV] at ha hb
  all_goals first
    | (obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rw [hO.value_eq]; try simp)
    | (obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; rw [hO.value_eq]; try simp)

mutual
/-- Values of a kind of `eqKind` are equal in the input where what they are lowered to are equal
in the lowered program: the constructors of the lowered values are those of the values, up to
the injective renaming `K`, and no sort has an equality of its own. -/
theorem vr_eq {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) (hne : ∀ c, sort_equality P c = none) :
    ∀ (n : Nat) {k : LK} {a b a' b' : Value}, sizeOf a < n → eqKind E k = true →
      Has T Cd k a → Has T Cd k b → VR K C a a' → VR K C b b' →
      ∃ r : Bool, O.value_eq Ps fuel a b = .Ok r ∧ O.value_eq P fuel a' b' = .Ok r
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, k, a, b, a', b', hn, hk, ha, hb, ra, rb => by
    cases k <;> simp only [eqKind] at hk <;> try cases hk
    case data s =>
      cases ha with
      | @data _ c _ _ vs hc h1 =>
      cases hb with
      | @data _ d _ _ ws hd h2 =>
      cases ra with
      | prim hp => simp [IsPrim] at hp
      | adt hKc r1 =>
      cases rb with
      | prim hp => simp [IsPrim] at hp
      | adt hKd r2 =>
      rw [hO.value_eq, hO.value_eq]
      simp only [hs, hne]
      by_cases hcd : c = d
      · subst hcd
        rw [hd] at hc
        cases hc
        rw [hKc] at hKd
        cases hKd
        obtain ⟨q, e1, e2⟩ := vrs_eq hO hK hE hs hne n
          (by simp only [Value.ADTV.sizeOf_spec] at hn; omega) (hE _ _ _ _ hd hk) h1 h2 r1 r2
        exact ⟨q, by simpa using e1, by simpa using e2⟩
      · refine ⟨false, by simp [hcd], ?_⟩
        rw [dite_eq_right]
        intro h
        subst h
        exact hcd (hK _ _ _ hKc hKd)
    all_goals
      have hpa := has_pk ha rfl
      have hpb := has_pk hb rfl
      cases vr_prim ra (ofV_prim hpa)
      cases vr_prim rb (ofV_prim hpb)
      exact ⟨_, ofV_veq hO hpa hpb, ofV_veq hO hpa hpb⟩
/-- `vr_eq` of the fields of a constructor. -/
theorem vrs_eq {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) (hne : ∀ c, sort_equality P c = none) :
    ∀ (n : Nat) {ks : List LK} {vs ws vs' ws' : List Value}, sizeOf vs < n →
      ks.all (eqKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
      Has T Cd (.tuple ks) (.TupleV ws) → VRs K C vs vs' → VRs K C ws ws' →
      ∃ r : Bool, O.values_eq Ps fuel vs ws = .Ok r ∧ O.values_eq P fuel vs' ws' = .Ok r
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, _, _, _, _, _, hn, hk, .tupleNil, .tupleNil, .nil, .nil => by
    rw [hO.values_eq, hO.values_eq]; exact ⟨_, rfl, rfl⟩
  | n + 1, _, _, _, _, _, hn, hk, .tupleCons h1 hr1, .tupleCons h2 hr2, .cons r1 rs1,
      .cons r2 rs2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨r, e1, e2⟩ := vr_eq (fuel := fuel) hO hK hE hs hne n (by simp at hn; omega) hk.1 h1 h2 r1 r2
    obtain ⟨q, e3, e4⟩ := vrs_eq (fuel := fuel) hO hK hE hs hne n (by simp at hn; omega) hk.2 hr1 hr2 rs1 rs2
    rw [hO.values_eq, hO.values_eq]
    simp only [e1, e2]
    cases r
    · exact ⟨false, by simp, by simp⟩
    · exact ⟨q, by simpa using e3, by simpa using e4⟩
end
section KeyNF
open Classical

theorem keyNF_ofV {p : PK} {v : Value} (h : p.ofV v) : keyNF v = v := by
  cases p <;> simp only [PK.ofV] at h
  all_goals first | (obtain ⟨_, rfl⟩ := h; rfl) | (obtain ⟨_, _, rfl⟩ := h; rfl)

mutual
/-- The equality of the semantics compares values of a kind of `eqKind` as their `keyNF`: as they
are, but for the type arguments of their datatype values, which it doesn't compare. -/
theorem veq_keyNF {O : Oracle} (hO : O.Sound) {Ps : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) :
    ∀ (n : Nat) {k : LK} {a b : Value}, sizeOf a < n → eqKind E k = true →
      Has T Cd k a → Has T Cd k b → O.value_eq Ps fuel a b = .Ok (decide (keyNF a = keyNF b))
  | 0, _, _, _, h, _, _, _ => by omega
  | n + 1, k, a, b, hn, hk, ha, hb => by
    cases k <;> simp only [eqKind] at hk <;> try cases hk
    case data s =>
      cases ha with
      | @data _ c _ _ vs hc h1 =>
      cases hb with
      | @data _ d _ _ ws hd h2 =>
      rw [hO.value_eq]
      simp only [hs]
      by_cases hcd : c = d
      · subst hcd
        rw [hd] at hc
        cases hc
        have e := veqs_keyNF (fuel := fuel) hO hE hs n
          (by simp only [Value.ADTV.sizeOf_spec] at hn; omega) (hE _ _ _ _ hd hk) h1 h2
        simp [e, keyNF]
      · simp [hcd, keyNF]
    all_goals
      have hpa := has_pk ha rfl
      have hpb := has_pk hb rfl
      rw [ofV_veq hO hpa hpb, keyNF_ofV hpa, keyNF_ofV hpb]
/-- `veq_keyNF` of the fields of a constructor. -/
theorem veqs_keyNF {O : Oracle} (hO : O.Sound) {Ps : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) :
    ∀ (n : Nat) {ks : List LK} {vs ws : List Value}, sizeOf vs < n →
      ks.all (eqKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
      Has T Cd (.tuple ks) (.TupleV ws) →
      O.values_eq Ps fuel vs ws = .Ok (decide (keyNFs vs = keyNFs ws))
  | 0, _, _, _, h, _, _, _ => by omega
  | n + 1, _, _, _, hn, hk, .tupleNil, .tupleNil => by
    rw [hO.values_eq]; simp [keyNFs]
  | n + 1, _, _, _, hn, hk, .tupleCons h1 hr1, .tupleCons h2 hr2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    have e1 := veq_keyNF (fuel := fuel) hO hE hs n (by simp at hn; omega) hk.1 h1 h2
    have e2 := veqs_keyNF (fuel := fuel) hO hE hs n (by simp at hn; omega) hk.2 hr1 hr2
    rw [hO.values_eq]
    simp only [e1, e2, keyNFs, List.cons.injEq]
    split <;> simp_all
end

/-- Where the semantics compares the elements of `ks` with `k` as their `keyNF`, `k` is in `ks`
when an element of its class is. -/
theorem set_contains_keyNF {O : Oracle} (hO : O.Sound) {Ps : Program} {k : Value} :
    ∀ {ks : List Value}, (∀ x ∈ ks, O.value_eq Ps fuel x k = .Ok (decide (keyNF x = keyNF k))) →
      O.set_contains Ps fuel ks k = .Ok (ks.any fun x => decide (keyNF x = keyNF k))
  | [], _ => by rw [hO.set_contains]; rfl
  | x :: ks, h => by
    rw [hO.set_contains]
    dsimp only
    rw [h x (.head _)]
    by_cases hx : keyNF x = keyNF k
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false, List.any_cons,
        Bool.false_or]
      exact set_contains_keyNF hO fun y hy => h y (.tail _ hy)

/-- Where the semantics compares the elements of `xs` and `ys` as their `keyNF`, `xs` is a subset
of `ys` when each element of `xs` has an element of its class in `ys`. -/
theorem subset_keyNF {O : Oracle} (hO : O.Sound) {Ps : Program} {ys : List Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∀ y ∈ ys,
      O.value_eq Ps fuel y x = .Ok (decide (keyNF y = keyNF x))) →
      O.subset Ps fuel xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, keyNF y = keyNF x))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]
    dsimp only
    rw [set_contains_keyNF hO (h x (.head _))]
    by_cases hx : ∃ y ∈ ys, keyNF y = keyNF x
    · have : (ys.any fun y => decide (keyNF y = keyNF x)) = true := by
        simpa [List.any_eq_true] using hx
      simp only [this, dite_true]
      rw [subset_keyNF hO fun x' hx' => h x' (.tail _ hx')]
      congr 1
      simp only [List.mem_cons, forall_eq_or_imp, hx, true_and]
    · have : (ys.any fun y => decide (keyNF y = keyNF x)) = false := by
        simpa [List.any_eq_true] using hx
      simp only [this, Bool.false_eq_true, dite_false]
      congr 1
      simp only [List.mem_cons, forall_eq_or_imp, hx, false_and, decide_false]

/-- The equality of the semantics compares keys of a kind of `EK` whose equality the lowering
keeps as their `keyNF`. -/
theorem ek_veq_keyNF {O : Oracle} (hO : O.Sound) {Ps : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none) {e : EK} (hok : e.ok E = true)
    {a b : Value} (ha : Has T Cd e.lk a) (hb : Has T Cd e.lk b) :
    O.value_eq Ps fuel a b = .Ok (decide (keyNF a = keyNF b)) := by
  induction e generalizing a b with
  | prim p =>
    have hpa := has_pk ha (ek_pk p)
    have hpb := has_pk hb (ek_pk p)
    rw [ofV_veq hO hpa hpb, keyNF_ofV hpa, keyNF_ofV hpb]
  | wrap c =>
    cases ha with
    | wrap i =>
    cases hb with
    | wrap j =>
    rw [hO.value_eq]
    by_cases hij : i = j <;> simp [hij, keyNF]
  | data s =>
    exact veq_keyNF (fuel := fuel) hO hE (hs s hok) (sizeOf a + 1) (Nat.lt_succ_self _)
      (k := .data s) hok ha hb
  | set e ih =>
    cases ha with
    | @mset _ _ xs h1 _ _ =>
    cases hb with
    | @mset _ _ ys h2 _ _ =>
    have hq : ∀ {xs ys : List Value}, (∀ x ∈ xs, Has T Cd e.lk x) → (∀ y ∈ ys, Has T Cd e.lk y) →
        O.subset Ps fuel xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, keyNF y = keyNF x)) :=
      fun hx hy => subset_keyNF hO fun x hx' y hy' => ih hok (hy y hy') (hx x hx')
    rw [hO.value_eq]
    dsimp only
    rw [hq h1 h2, keyNF_set_eq]
    dsimp only
    split
    · next hd =>
      have h := of_decide_eq_true hd
      rw [hq h2 h1]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => ⟨h, hq⟩, fun hq => hq.2⟩
    · next hd =>
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff]
      exact fun hpq => hd (decide_eq_true hpq.1)

end KeyNF

/-- The equality of the semantics compares values of the input that `R` relates as it compares
what they are related to in the lowered program. -/
def EqOn (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) : Prop :=
  ∀ {fuel : Int} {a a' b b' : Value}, R a a' → R b b' →
    ∃ r : Bool, O.value_eq Ps fuel a b = .Ok r ∧ O.value_eq P fuel a' b' = .Ok r

/-- `R` relates values without closures, which sets keep without comparing them. -/
def NoClo (R : Value → Value → Prop) : Prop :=
  ∀ {a a' : Value}, R a a' → has_closure a = false ∧ has_closure a' = false

/-- The kinds whose equality the lowering keeps, and the tuples of these. -/
def eqK (E : Id → Bool) : LK → Bool
  | .tuple ks => ks.all (eqKind E)
  | k => eqKind E k

/-- A value of a kind whose equality the lowering keeps has no closure. -/
theorem has_no_closure {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    {k : LK} {v : Value} (h : Has T Cd k v) : eqK E k = true → has_closure v = false := by
  induction h with
  | @prim v hp =>
    intro _
    cases v <;> simp_all [IsPrim, has_closure]
  | tupleNil => intro _; simp [has_closure, any_has_closure]
  | @tupleCons k ks _ _ _ _ ih ihr =>
    intro hk
    simp only [eqK, List.all_cons, Bool.and_eq_true] at hk
    have h1 : eqK E k = true := by cases k <;> simp_all [eqK, eqKind]
    have h2 := ihr (by simpa [eqK] using hk.2)
    simp_all [has_closure, any_has_closure]
  | data hc _ ih =>
    intro hk
    have h1 := hE _ _ _ _ hc (by simpa [eqK, eqKind] using hk)
    have h2 := ih (by simpa [eqK] using h1)
    simp_all [has_closure]
  | _ => intro hk; simp_all [eqK, eqKind, has_closure]

mutual
/-- The values that the lowering lowers values to have no closure. -/
theorem vr_no_closure {K : Id → Option Id} {C : Codes} :
    ∀ {v v' : Value}, VR K C v v' → has_closure v' = false
  | _, _, .prim h => by rename_i v; cases v <;> simp_all [IsPrim, has_closure]
  | _, _, .adt _ hs => by simp only [has_closure]; exact vrs_no_closure hs
  | _, _, .tuple hs => by simp only [has_closure]; exact vrs_no_closure hs
  | _, _, .code _ _ => by simp [has_closure]
  | _, _, .prop _ _ _ _ => by simp [has_closure]
  | _, _, .set _ _ => by simp [has_closure]
  | _, _, .map _ _ _ _ => by simp [has_closure]
theorem vrs_no_closure {K : Id → Option Id} {C : Codes} :
    ∀ {vs vs' : List Value}, VRs K C vs vs' → any_has_closure vs' = false
  | _, _, .nil => by simp [any_has_closure]
  | _, _, .cons h hs => by simp [any_has_closure, vr_no_closure h, vrs_no_closure hs]
end

/-- Values of a kind of elements whose equality is kept, and what they are lowered to, have no
closures. -/
theorem vh_no_closure {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    {e : EK} (hok : e.ok E = true) : NoClo (VH T Cd K C e) := by
  intro a a' ⟨hk, hv⟩
  cases e with
  | prim p =>
    obtain ⟨-, rfl⟩ := hv
    have h := has_no_closure hE hk (by cases p <;> simp [EK.lk, eqK, eqKind])
    exact ⟨h, h⟩
  | wrap c =>
    obtain ⟨i, tps, rfl, rfl⟩ := hv
    simp [has_closure, any_has_closure]
  | data s =>
    exact ⟨has_no_closure hE hk (by simpa [EK.lk, eqK, eqKind, EK.ok] using hok),
      vr_no_closure hv⟩
  | set _ =>
    cases a with
    | SetV _ _ =>
      cases a' with
      | SetV _ _ => exact ⟨rfl, rfl⟩
      | _ => simp [VE] at hv
    | _ => simp [VE] at hv

/-- A value that is lowered as an element of its kind is lowered as a value of that kind. -/
theorem ve_vk {K : Id → Option Id} {C : Codes} {e : EK} {v v' : Value} (h : VE K C e v v')
    (hd : CT.plain = true ∨ DF CT e.lk v v') : VK K C e.lk v v' CT := by
  cases e with
  | prim p => obtain ⟨hp, rfl⟩ := h; cases p <;> exact .prim (ofV_prim hp)
  | wrap c => exact h
  | data s => exact vk_data.mpr ⟨h, hd⟩
  | set _ => cases v <;> cases v' <;> exact h

/-- The codes of a value of a kind of elements are codes that `CT` accepts, unless it checks
nothing. -/
theorem df_or_ek {K : Id → Option Id} {C : Codes} {e : EK} {v v' : Value}
    (h : VK K C e.lk v v' CT) : CT.plain = true ∨ DF CT e.lk v v' := by
  cases hp : CT.plain
  · right
    cases e with
    | prim p => cases p <;> exact df_of_vk rfl hp h
    | data s => exact df_of_vk rfl hp h
    | wrap c => exact .other (by simp [EK.lk]) (by simp [EK.lk]) (by simp [EK.lk])
    | set _ => exact .other (by simp [EK.lk]) (by simp [EK.lk]) (by simp [EK.lk])
  · exact .inl rfl

theorem lk_ve {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {v v' : Value}
    (hk : Has T Cd e.lk v) (h : VK K C e.lk v v' CT) : VE K C e v v' := by
  cases e with
  | prim p =>
    have hp := has_pk hk (ek_pk p)
    cases p <;> exact ⟨hp, vr_prim h (ofV_prim hp)⟩
  | wrap c => exact h
  | data s => exact (vk_data.mp h).1
  | set _ => cases v <;> cases v' <;> exact h

/-- A value of a kind of elements that is lowered as a value of that kind is related as the
elements are. -/
theorem lk_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {v v' : Value}
    (hk : Has T Cd e.lk v) (h : VK K C e.lk v v' CT) : VH T Cd K C e v v' := ⟨hk, lk_ve hk h⟩

theorem pw_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, Has T Cd e.lk x) → VEs K C e xs xs' →
      Pw (VH T Cd K C e) xs xs'
  | [], [], _, _ => trivial
  | x :: xs, x' :: xs', h, ⟨h1, h2⟩ =>
    ⟨⟨h x (.head _), h1⟩, pw_vh (fun y hy => h y (.tail _ hy)) h2⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Pw] at h

/-- The set of the elements `xs` of a value of a kind of sets that is lowered. -/
theorem set_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {A : Ty} {xs xs' : List Value}
    (h : Has T Cd (.set e) (.SetV A xs)) (r : VEs K C e xs xs') : Pw (VH T Cd K C e) xs xs' := by
  cases h with
  | set h => exact pw_vh h r

theorem vh_has {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {xs xs' : List Value}, Pw (VH T Cd K C e) xs xs' → ∀ x ∈ xs, Has T Cd e.lk x
  | [], [], _, x, hx => by simp at hx
  | y :: ys, y' :: ys', ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.1
    · exact vh_has h2 x hx
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [Pw] at h

theorem vh_ves {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {xs xs' : List Value}, Pw (VH T Cd K C e) xs xs' → VEs K C e xs xs'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.2, vh_ves h2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem pwe_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {k w : EK} :
    ∀ {xs xs' : List MapEntry},
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a ∧ Has T Cd w.lk b) →
      VEntries K C k w xs xs' → PwE (VH T Cd K C k) (VH T Cd K C w) xs xs'
  | [], [], _, _ => trivial
  | .MapEntry a b :: xs, .MapEntry a' b' :: xs', h, ⟨h1, h2, h3⟩ =>
    ⟨⟨(h a b (.head _)).1, h1⟩, ⟨(h a b (.head _)).2, h2⟩,
      pwe_vh (fun c d hm => h c d (.tail _ hm)) h3⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [PwE] at h

/-- Entries related by `Rk` and `Rw`, whose values are also related by `R` where `Q` doesn't
hold, are related by `Rk` and by `Rw` with that. -/
theorem pwe_and_or {Rk Rw R : Value → Value → Prop} {Q : Prop} :
    ∀ {xs xs' : List MapEntry}, PwE Rk Rw xs xs' → (Q ∨ PwE (fun _ _ => True) R xs xs') →
      PwE Rk (fun a b => Rw a b ∧ (Q ∨ R a b)) xs xs'
  | [], [], _, _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h1, h2, h3⟩, hq => by
    rcases hq with hq | ⟨-, hr, hrs⟩
    · exact ⟨h1, ⟨h2, .inl hq⟩, pwe_and_or h3 (.inl hq)⟩
    · exact ⟨h1, ⟨h2, .inr hr⟩, pwe_and_or h3 (.inr hrs)⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [PwE] at h

theorem pwe_and_or_inv {Rk Rw R : Value → Value → Prop} {Q : Prop} :
    ∀ {xs xs' : List MapEntry}, PwE Rk (fun a b => Rw a b ∧ (Q ∨ R a b)) xs xs' →
      PwE Rk Rw xs xs' ∧ (Q ∨ PwE (fun _ _ => True) R xs xs')
  | [], [], _ => ⟨trivial, .inr trivial⟩
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h1, ⟨h2, hq⟩, h3⟩ => by
    obtain ⟨h4, h5⟩ := pwe_and_or_inv h3
    refine ⟨⟨h1, h2, h4⟩, ?_⟩
    rcases hq with hq | hr
    · exact .inl hq
    · rcases h5 with hq | hrs
      · exact .inl hq
      · exact .inr ⟨trivial, hr, hrs⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

theorem vh_hasE {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {k w : EK} :
    ∀ {xs xs' : List MapEntry}, PwE (VH T Cd K C k) (VH T Cd K C w) xs xs' →
      ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a ∧ Has T Cd w.lk b
  | [], [], _ => fun _ _ h => by cases h
  | .MapEntry x y :: xs, .MapEntry _ _ :: _, ⟨hx, hy, hr⟩ => fun a b h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨hx.1, hy.1⟩
    · exact vh_hasE hr a b h
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

theorem vh_ventries {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {k w : EK} :
    ∀ {xs xs' : List MapEntry}, PwE (VH T Cd K C k) (VH T Cd K C w) xs xs' →
      VEntries K C k w xs xs'
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨hx, hy, hr⟩ => ⟨hx.2, hy.2, vh_ventries hr⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

/-- Values of the kinds of elements that are lowered, as arguments are, are lowered as the
elements of a set are. -/
theorem ves_of_vks {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {es : List Expr} {vs vs' : List Value},
      Has T Cd (.tuple (es.map fun _ => e.lk)) (.TupleV vs) →
      VKs K C (es.map fun _ => e.lk) vs vs' CT → Pw (VH T Cd K C e) vs vs'
  | [], [], [], _, _ => trivial
  | _ :: es, v :: vs, v' :: vs', .tupleCons h hr, ⟨h1, h2⟩ =>
    ⟨lk_vh h h1, ves_of_vks (es := es) hr h2⟩
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | [], [], _ :: _, _, h => by simp [VKs] at h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

theorem set_contains_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v') :
    ∀ {xs xs' : List Value}, Pw R xs xs' →
      O.set_contains Ps fuel xs v = O.set_contains P fuel xs' v'
  | [], [], _ => by rw [hO.set_contains, hO.set_contains]
  | x :: xs, x' :: xs', ⟨hx, hr⟩ => by
    rw [hO.set_contains, hO.set_contains]
    obtain ⟨b, e1, e2⟩ := hq (fuel := fuel) hx hv
    simp only [e1, e2]
    split
    · rfl
    · exact set_contains_pw hO hq hv hr
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

/-- Adding an element to the elements of a set, and what it is lowered to to theirs. -/
theorem set_insert_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) (hn : NoClo R) {v v' : Value} (hv : R v v')
    {xs xs' ys : List Value} (hx : Pw R xs xs') (h : set_insert O Ps fuel xs v = .Ok ys) :
    ∃ ys', set_insert O P fuel xs' v' = .Ok ys' ∧ Pw R ys ys' := by
  unfold set_insert at h ⊢
  rw [dite_eq_right (by simp [(hn hv).1])] at h
  rw [dite_eq_right (by simp [(hn hv).2])]
  rw [← set_contains_pw (Ps := Ps) hO hq hv hx]
  split at h
  · next b hb =>
    by_cases hbt : b = true
    · simp only [dite_eq_left hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, hx⟩
    · simp only [dite_eq_right hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, hv, hx⟩
  all_goals cases h

/-- Adding elements to the elements of a set, and what they are lowered to to theirs. -/
theorem set_insert_all_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) (hn : NoClo R) :
    ∀ {vs vs' xs xs' zs : List Value}, Pw R vs vs' → Pw R xs xs' →
      set_insert_all O Ps fuel xs vs = .Ok zs →
      ∃ zs', set_insert_all O P fuel xs' vs' = .Ok zs' ∧ Pw R zs zs'
  | [], [], xs, xs', zs, _, hx, h => by
    unfold set_insert_all at h ⊢
    cases h
    exact ⟨_, rfl, hx⟩
  | v :: vs, v' :: vs', xs, xs', zs, ⟨hv, hr⟩, hx, h => by
    simp only [set_insert_all] at h ⊢
    split at h
    · next ys hys =>
      obtain ⟨ys', hys', hy⟩ := set_insert_pw (Ps := Ps) (P := P) hO hq hn hv hx hys
      simp only [hys']
      exact set_insert_all_pw hO hq hn hr hy h
    all_goals cases h
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [Pw] at h

/-- Keeping the elements of a set that are, or are not, in another, and those that they are
lowered to. -/
theorem set_filter_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {keep : Bool} :
    ∀ {xs xs' ys ys' zs : List Value}, Pw R xs xs' → Pw R ys ys' →
      set_filter O Ps fuel xs ys keep = .Ok zs →
      ∃ zs', set_filter O P fuel xs' ys' keep = .Ok zs' ∧ Pw R zs zs'
  | [], [], ys, ys', zs, _, _, h => by
    simp only [set_filter, Result.Ok.injEq] at h ⊢
    subst h
    exact ⟨_, rfl, trivial⟩
  | x :: xs, x' :: xs', ys, ys', zs, ⟨hx, hr⟩, hy, h => by
    simp only [set_filter] at h ⊢
    rw [← set_contains_pw (Ps := Ps) hO hq hx hy]
    split at h
    · next b hb =>
      split at h
      · next ws hws =>
        obtain ⟨ws', hws', hw⟩ := set_filter_pw (Ps := Ps) (P := P) hO hq hr hy hws
        simp only [hws']
        by_cases hk : b = keep
        · simp only [dite_eq_left hk, Result.Ok.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, hx, hw⟩
        · simp only [dite_eq_right hk, Result.Ok.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, hw⟩
      all_goals cases h
    all_goals cases h
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [Pw] at h

theorem map_get_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {a a' d d' : Value} (ha : Rk a a')
    (hd : Rw d d') :
    ∀ {xs xs' : List MapEntry} {r : Value}, PwE Rk Rw xs xs' →
      O.map_get Ps fuel xs a d = .Ok r → ∃ r', O.map_get P fuel xs' a' d' = .Ok r' ∧ Rw r r'
  | [], [], r, _, h => by
    rw [hO.map_get] at h
    cases h
    exact ⟨d', by rw [hO.map_get], hd⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', r, ⟨hx, hy, hr⟩, h => by
    rw [hO.map_get] at h
    rw [hO.map_get]
    obtain ⟨b, e1, e2⟩ := hq (fuel := fuel) hx ha
    simp only [e1] at h
    simp only [e2]
    cases b
    · simp only [Bool.false_eq_true, dite_false] at h ⊢
      exact map_get_pw hO hq ha hd hr h
    · simp only [dite_true] at h ⊢
      cases h
      exact ⟨y', rfl, hy⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [PwE] at h

theorem map_remove_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {a a' : Value} (ha : Rk a a') :
    ∀ {xs xs' : List MapEntry} {ys : List MapEntry}, PwE Rk Rw xs xs' →
      map_remove O Ps fuel xs a = .Ok ys → ∃ ys', map_remove O P fuel xs' a' = .Ok ys' ∧ PwE Rk Rw ys ys'
  | [], [], ys, _, h => by
    simp only [map_remove] at h
    cases h
    exact ⟨[], by simp only [map_remove], trivial⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', ys, ⟨hx, hy, hr⟩, h => by
    simp only [map_remove] at h ⊢
    obtain ⟨b, e1, e2⟩ := hq (fuel := fuel) hx ha
    simp only [e1] at h
    simp only [e2]
    cases b
    · simp only [Bool.false_eq_true, dite_false] at h ⊢
      split at h
      · next zs hz =>
        cases h
        obtain ⟨zs', hz', hzr⟩ := map_remove_pw hO hq ha hr hz
        simp only [hz']
        exact ⟨_, rfl, hx, hy, hzr⟩
      · cases h
      · cases h
    · simp only [dite_true] at h ⊢
      cases h
      exact ⟨xs', rfl, hr⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [PwE] at h

theorem map_put_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {a a' v v' : Value} (ha : Rk a a')
    (hv : Rw v v') {xs xs' ys : List MapEntry} (hxs : PwE Rk Rw xs xs')
    (h : map_put O Ps fuel xs a v = .Ok ys) :
    ∃ ys', map_put O P fuel xs' a' v' = .Ok ys' ∧ PwE Rk Rw ys ys' := by
  simp only [map_put] at h ⊢
  split at h
  · next zs hz =>
    cases h
    obtain ⟨zs', hz', hzr⟩ := map_remove_pw hO hq ha hxs hz
    simp only [hz']
    exact ⟨_, rfl, ha, hv, hzr⟩
  · cases h
  · cases h

section KeyStableMaps
open Classical

/-- The entries of a map whose key is of the class of `a` (of the same `keyNF`). -/
noncomputable def keyIs (a : Value) (e : MapEntry) : Bool := decide (keyNF (mapEntryKey e) = keyNF a)

/-- Where the semantics compares the keys of `xs` with `a` as their `keyNF`, the lookup of `a`
finds the first entry of the class of `a`. -/
theorem map_get_find {O : Oracle} (hO : O.Sound) {Ps : Program} {a d : Value} :
    ∀ {xs : List MapEntry}, (∀ k b, MapEntry.MapEntry k b ∈ xs →
      O.value_eq Ps fuel k a = .Ok (decide (keyNF k = keyNF a))) →
      O.map_get Ps fuel xs a d = .Ok ((xs.find? (keyIs a)).elim d fun e =>
        match e with | .MapEntry _ b => b)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry k b :: xs, h => by
    rw [hO.map_get]
    dsimp only
    rw [h k b (.head _), List.find?_cons]
    by_cases hk : keyNF k = keyNF a
    · simp [hk, keyIs, mapEntryKey]
    · simp only [hk, decide_false, Bool.false_eq_true, dite_false, keyIs, mapEntryKey]
      exact map_get_find hO fun k' b' hm => h k' b' (.tail _ hm)

theorem keyStable_mem {ys xs : List MapEntry} (h : KeyStable ys xs) {e : MapEntry} (he : e ∈ ys) :
    e ∈ xs := (keyStable_perm h).subset he

/-- A lookup that finds the first entry of the class of its key finds the same value in maps whose
entries of each class come in the same order. -/
theorem map_get_keyStable {O : Oracle} (hO : O.Sound) {Ps : Program} {a d : Value}
    {xs ys : List MapEntry} (hs : KeyStable ys xs)
    (h : ∀ k b, MapEntry.MapEntry k b ∈ xs →
      O.value_eq Ps fuel k a = .Ok (decide (keyNF k = keyNF a))) :
    O.map_get Ps fuel ys a d = O.map_get Ps fuel xs a d := by
  rw [map_get_find hO h, map_get_find hO fun k b hm => h k b (keyStable_mem hs hm),
    ← List.head?_filter, ← List.head?_filter]
  rw [show keyIs a = fun e => decide (keyNF (mapEntryKey e) = keyNF a) from rfl, hs (keyNF a)]

/-- Where the semantics compares the keys of `xs` with `a` as their `keyNF`, the removal of `a`
removes the first entry of the class of `a`. -/
theorem map_remove_eraseP {O : Oracle} {Ps : Program} {a : Value} :
    ∀ {xs : List MapEntry}, (∀ k b, MapEntry.MapEntry k b ∈ xs →
      O.value_eq Ps fuel k a = .Ok (decide (keyNF k = keyNF a))) →
      map_remove O Ps fuel xs a = .Ok (xs.eraseP (keyIs a))
  | [], _ => by simp [map_remove]
  | .MapEntry k b :: xs, h => by
    rw [map_remove]
    rw [h k b (.head _), List.eraseP_cons]
    by_cases hk : keyNF k = keyNF a
    · simp [hk, keyIs, mapEntryKey]
    · simp only [hk, decide_false, Bool.false_eq_true, dite_false, keyIs, mapEntryKey]
      rw [map_remove_eraseP fun k' b' hm => h k' b' (.tail _ hm)]
      simp

theorem filter_eraseP_keyIs (a : Value) (v : Value) :
    ∀ xs : List MapEntry,
      (xs.eraseP (keyIs a)).filter (fun e => decide (keyNF (mapEntryKey e) = v)) =
        if v = keyNF a then (xs.filter (fun e => decide (keyNF (mapEntryKey e) = v))).tail
        else xs.filter (fun e => decide (keyNF (mapEntryKey e) = v))
  | [] => by simp
  | e :: xs => by
    rw [List.eraseP_cons]
    by_cases he : keyNF (mapEntryKey e) = keyNF a
    · have : keyIs a e = true := by simp [keyIs, he]
      simp only [this, ite_true]
      by_cases hv : v = keyNF a
      · simp [hv, he]
      · have : ¬ keyNF (mapEntryKey e) = v := fun h => hv (h ▸ he)
        simp [hv, this]
    · have : keyIs a e = false := by simp [keyIs, he]
      simp only [this, Bool.false_eq_true, ite_false, List.filter_cons]
      rw [filter_eraseP_keyIs a v xs]
      by_cases hv : v = keyNF a
      · subst hv; simp [he]
      · simp only [hv, ite_false]

/-- Removing the first entry of the class of `a` keeps the order of the entries of each class. -/
theorem keyStable_eraseP {ys xs : List MapEntry} (h : KeyStable ys xs) (a : Value) :
    KeyStable (ys.eraseP (keyIs a)) (xs.eraseP (keyIs a)) := by
  intro v
  rw [filter_eraseP_keyIs, filter_eraseP_keyIs, h v]

/-- Adding an entry in front keeps the order of the entries of each class. -/
theorem keyStable_cons {ys xs : List MapEntry} (h : KeyStable ys xs) (e : MapEntry) :
    KeyStable (e :: ys) (e :: xs) := by
  intro v
  simp only [List.filter_cons, h v]

/-- Where the semantics compares keys as their `keyNF`, putting `a` removes the first entry of
its class and adds it in front. -/
theorem map_put_eraseP {O : Oracle} {Ps : Program} {a v : Value} {xs : List MapEntry}
    (h : ∀ k b, MapEntry.MapEntry k b ∈ xs →
      O.value_eq Ps fuel k a = .Ok (decide (keyNF k = keyNF a))) :
    map_put O Ps fuel xs a v = .Ok (.MapEntry a v :: xs.eraseP (keyIs a)) := by
  simp only [map_put, map_remove_eraseP h]

/-- The entries whose key has no element of its class in `ks`. -/
noncomputable def outOf (ks : List Value) (e : MapEntry) : Bool :=
  !(ks.any fun x => decide (keyNF x = keyNF (mapEntryKey e)))

/-- Where the semantics compares keys as their `keyNF`, `map_without` keeps the entries whose key
has no element of its class in `ks`. -/
theorem map_without_filter {O : Oracle} (hO : O.Sound) {Ps : Program} {ks : List Value} :
    ∀ {xs : List MapEntry}, (∀ k b, MapEntry.MapEntry k b ∈ xs → ∀ x ∈ ks,
      O.value_eq Ps fuel x k = .Ok (decide (keyNF x = keyNF k))) →
      map_without O Ps fuel xs ks = .Ok (xs.filter (outOf ks))
  | [], _ => by simp [map_without]
  | .MapEntry k b :: xs, h => by
    rw [map_without, set_contains_keyNF hO (h k b (.head _))]
    dsimp only
    rw [map_without_filter hO fun k' b' hm => h k' b' (.tail _ hm)]
    have ho : outOf ks (.MapEntry k b) = !(ks.any fun x => decide (keyNF x = keyNF k)) := rfl
    rw [List.filter_cons, ho]
    generalize (ks.any fun x => decide (keyNF x = keyNF k)) = c
    cases c <;> rfl

/-- Keeping the entries of the classes that `q` accepts keeps the order of the entries of each
class. -/
theorem keyStable_filter {ys xs : List MapEntry} (h : KeyStable ys xs) (q : Value → Bool) :
    KeyStable (ys.filter fun e => q (keyNF (mapEntryKey e)))
      (xs.filter fun e => q (keyNF (mapEntryKey e))) := by
  intro v
  have hl : ∀ l : List MapEntry,
      (l.filter fun e => q (keyNF (mapEntryKey e))).filter
          (fun e => decide (keyNF (mapEntryKey e) = v)) =
        if q v then l.filter (fun e => decide (keyNF (mapEntryKey e) = v)) else [] := by
    intro l
    rw [List.filter_filter]
    split
    · next hq =>
      apply List.filter_congr
      intro e _
      by_cases he : keyNF (mapEntryKey e) = v
      · simp [he, hq]
      · simp [he]
    · next hq =>
      rw [List.filter_eq_nil_iff]
      intro e _ he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact hq (he.1 ▸ he.2)
  rw [hl, hl, h v]

theorem keyStable_outOf {ys xs : List MapEntry} (h : KeyStable ys xs) (ks : List Value) :
    KeyStable (ys.filter (outOf ks)) (xs.filter (outOf ks)) :=
  keyStable_filter h fun v => !(ks.any fun x => decide (keyNF x = v))

/-- Where the semantics compares keys, the elements of `ks` and the keys of the maps as their
`keyNF` (values of `Q`), `map_take` on maps whose entries of each class come in the same order
gives maps whose entries of each class come in the same order. -/
theorem map_take_keyStable {O : Oracle} (hO : O.Sound) {Ps : Program} {Q : Value → Prop}
    (hq : ∀ a b, Q a → Q b → O.value_eq Ps fuel a b = .Ok (decide (keyNF a = keyNF b)))
    {xs xr : List MapEntry} {d : Value} (hx : KeyStable xr xs)
    (hxQ : ∀ k b, MapEntry.MapEntry k b ∈ xs → Q k) :
    ∀ {ks : List Value} {acc accr zs : List MapEntry}, (∀ x ∈ ks, Q x) →
      (∀ k b, MapEntry.MapEntry k b ∈ acc → Q k) → KeyStable accr acc →
      map_take O Ps fuel acc ks xs d = .Ok zs →
        ∃ zsr, map_take O Ps fuel accr ks xr d = .Ok zsr ∧ KeyStable zsr zs
  | [], acc, accr, zs, _, _, ha, h => by
    simp only [map_take] at h ⊢
    cases h
    exact ⟨_, rfl, ha⟩
  | k :: ks, acc, accr, zs, hk, haQ, ha, h => by
    have hkQ := hk k (.head _)
    have hg := map_get_keyStable (d := d) hO hx fun k' b hm => hq _ _ (hxQ k' b hm) hkQ
    have hp := fun v => map_put_eraseP (v := v) fun k' b hm => hq _ _ (haQ k' b hm) hkQ
    have hpr := fun v => map_put_eraseP (v := v) fun k' b hm =>
      hq _ _ (haQ k' b (keyStable_mem ha hm)) hkQ
    simp only [map_take] at h ⊢
    rw [hg]
    split at h
    · next v hv =>
      rw [hp v] at h
      dsimp only at h
      rw [hpr v]
      dsimp only
      refine map_take_keyStable hO hq hx hxQ (fun x hx' => hk x (.tail _ hx')) ?_
        (keyStable_cons (keyStable_eraseP ha k) _) h
      intro k' b hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact hkQ
      · exact haQ k' b (List.mem_of_mem_eraseP hm)
    · cases h
    · cases h

/-! Classes of keys up to lone entries of the default (`KeyStableD`). -/

theorem head_dropC (d : Value) : ∀ C : List MapEntry,
    (C.head?.elim d fun e => match e with | .MapEntry _ b => b) =
      ((dropC d C).head?.elim d fun e => match e with | .MapEntry _ b => b)
  | [] => rfl
  | [.MapEntry k b] => by by_cases h : b = d <;> simp [dropC, mapEntryVal, h]
  | _ :: _ :: _ => rfl

theorem find_keyIs (a : Value) (l : List MapEntry) :
    l.find? (keyIs a) = (keyCls (keyNF a) l).head? := by
  rw [← List.head?_filter]; rfl

/-- A lookup finds the same value in maps with the same entries of each class of keys but for
lone entries of the default. -/
theorem map_get_keyStableD {O : Oracle} (hO : O.Sound) {Ps : Program} {a d : Value}
    {xs ys : List MapEntry} (hsub : ys ⊆ xs) (hs : KeyStableD d ys xs)
    (h : ∀ k b, MapEntry.MapEntry k b ∈ xs →
      O.value_eq Ps fuel k a = .Ok (decide (keyNF k = keyNF a))) :
    O.map_get Ps fuel ys a d = O.map_get Ps fuel xs a d := by
  rw [map_get_find hO h, map_get_find hO fun k b hm => h k b (hsub hm), find_keyIs, find_keyIs,
    head_dropC d (keyCls _ ys), head_dropC d (keyCls _ xs), hs (keyNF a)]

theorem keyCls_eraseP (a v : Value) (l : List MapEntry) :
    keyCls v (l.eraseP (keyIs a)) = if v = keyNF a then (keyCls v l).tail else keyCls v l :=
  filter_eraseP_keyIs a v l

theorem keyCls_put {a : Value} {e : MapEntry} (he : keyNF (mapEntryKey e) = keyNF a)
    (v : Value) (l : List MapEntry) :
    keyCls v (e :: l.eraseP (keyIs a)) =
      if v = keyNF a then e :: (keyCls v l).tail else keyCls v l := by
  have h1 : keyCls v (e :: l.eraseP (keyIs a)) =
      (if keyNF (mapEntryKey e) = v then [e] else []) ++ keyCls v (l.eraseP (keyIs a)) := by
    simp only [keyCls, List.filter_cons]
    split <;> simp_all
  rw [h1, keyCls_eraseP]
  by_cases hv : v = keyNF a
  · simp [hv, he]
  · have : ¬ keyNF (mapEntryKey e) = v := fun h => hv (h ▸ he)
    simp [hv, this]

/-- Putting an entry keeps the entries of each class but for lone entries of the default. -/
theorem keyStableD_put {d a : Value} {e : MapEntry} (he : keyNF (mapEntryKey e) = keyNF a)
    {ys xs : List MapEntry} (h : KeyStableD d ys xs) :
    KeyStableD d (e :: ys.eraseP (keyIs a)) (e :: xs.eraseP (keyIs a)) := by
  intro v
  rw [keyCls_put he, keyCls_put he]
  split
  · rw [dropC_tail (h v)]
  · exact h v

theorem subset_put {d a : Value} {e : MapEntry} {ys xs : List MapEntry} (hsub : ys ⊆ xs)
    (h : KeyStableD d ys xs) : e :: ys.eraseP (keyIs a) ⊆ e :: xs.eraseP (keyIs a) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .head _
  · apply List.mem_cons_of_mem
    have hx' : x ∈ keyCls (keyNF (mapEntryKey x)) (ys.eraseP (keyIs a)) :=
      mem_keyCls.mpr ⟨hx, rfl⟩
    suffices x ∈ keyCls (keyNF (mapEntryKey x)) (xs.eraseP (keyIs a)) from (mem_keyCls.mp this).1
    rw [keyCls_eraseP] at hx' ⊢
    split at hx'
    · next hv => rw [ite_eq_left hv, ← dropC_tail (h _)]; exact hx'
    · next hv =>
      rw [ite_eq_right hv]
      have := mem_keyCls.mp hx'
      exact mem_keyCls.mpr ⟨hsub this.1, this.2⟩

theorem keyCls_filter (q : Value → Bool) (v : Value) (l : List MapEntry) :
    keyCls v (l.filter fun e => q (keyNF (mapEntryKey e))) = if q v then keyCls v l else [] := by
  simp only [keyCls]
  rw [List.filter_filter]
  split
  · next hq =>
    apply List.filter_congr
    intro e _
    by_cases he : keyNF (mapEntryKey e) = v
    · simp [he, hq]
    · simp [he]
  · next hq =>
    rw [List.filter_eq_nil_iff]
    intro e _ he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hq (he.1 ▸ he.2)

theorem keyStableD_outOf {d : Value} {ys xs : List MapEntry} (h : KeyStableD d ys xs)
    (ks : List Value) : KeyStableD d (ys.filter (outOf ks)) (xs.filter (outOf ks)) := by
  intro v
  have e := fun l => keyCls_filter (fun v => !(ks.any fun x => decide (keyNF x = v))) v l
  show dropC d (keyCls v (ys.filter fun e => !(ks.any fun x => decide (keyNF x = keyNF (mapEntryKey e))))) =
    dropC d (keyCls v (xs.filter fun e => !(ks.any fun x => decide (keyNF x = keyNF (mapEntryKey e)))))
  rw [e, e]
  split
  · exact h v
  · rfl

/-- `map_take_keyStable` up to lone entries of the defaults. -/
theorem map_take_keyStableD {O : Oracle} (hO : O.Sound) {Ps : Program} {Q : Value → Prop}
    (hq : ∀ a b, Q a → Q b → O.value_eq Ps fuel a b = .Ok (decide (keyNF a = keyNF b)))
    {xs xr : List MapEntry} {d d2 : Value} (hxsub : xr ⊆ xs) (hx : KeyStableD d xr xs)
    (hxQ : ∀ k b, MapEntry.MapEntry k b ∈ xs → Q k) :
    ∀ {ks : List Value} {acc accr zs : List MapEntry}, (∀ x ∈ ks, Q x) →
      (∀ k b, MapEntry.MapEntry k b ∈ acc → Q k) → accr ⊆ acc → KeyStableD d2 accr acc →
      map_take O Ps fuel acc ks xs d = .Ok zs →
        ∃ zsr, map_take O Ps fuel accr ks xr d = .Ok zsr ∧ zsr ⊆ zs ∧ KeyStableD d2 zsr zs
  | [], acc, accr, zs, _, _, hs, ha, h => by
    simp only [map_take] at h ⊢
    cases h
    exact ⟨_, rfl, hs, ha⟩
  | k :: ks, acc, accr, zs, hk, haQ, hs, ha, h => by
    have hkQ := hk k (.head _)
    have hg := map_get_keyStableD (d := d) hO hxsub hx fun k' b hm => hq _ _ (hxQ k' b hm) hkQ
    have hp := fun v => map_put_eraseP (v := v) fun k' b hm => hq _ _ (haQ k' b hm) hkQ
    have hpr := fun v => map_put_eraseP (v := v) fun k' b hm => hq _ _ (haQ k' b (hs hm)) hkQ
    simp only [map_take] at h ⊢
    rw [hg]
    split at h
    · next v hv =>
      rw [hp v] at h
      dsimp only at h
      rw [hpr v]
      dsimp only
      refine map_take_keyStableD hO hq hxsub hx hxQ (fun x hx' => hk x (.tail _ hx')) ?_
        (subset_put hs ha) (keyStableD_put rfl ha) h
      intro k' b hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact hkQ
      · exact haQ k' b (List.mem_of_mem_eraseP hm)
    · cases h
    · cases h

/-- The entries of a merge are entries of its accumulator, or keys of its mask with a value of
the map it takes from or its default. -/
theorem map_take_mem {O : Oracle} (hO : O.Sound) {Ps : Program} {xs : List MapEntry} {d : Value} :
    ∀ {ks : List Value} {acc zs : List MapEntry}, map_take O Ps fuel acc ks xs d = .Ok zs →
      ∀ k r, MapEntry.MapEntry k r ∈ zs → MapEntry.MapEntry k r ∈ acc ∨
        (k ∈ ks ∧ (r = d ∨ ∃ x, MapEntry.MapEntry x r ∈ xs))
  | [], acc, zs, h => by
    simp only [map_take] at h; cases h
    exact fun k r hm => .inl hm
  | k0 :: ks, acc, zs, h => by
    simp only [map_take] at h
    split at h
    · next v hv =>
      split at h
      · next acc2 hacc2 =>
        intro k r hm
        rcases map_take_mem hO h k r hm with hm | ⟨hk, hr⟩
        · rcases Inox.Encoded.map_put_sub hacc2 _ hm with he | he
          · cases he
            exact .inr ⟨.head _, Inox.Bridge.map_get_val hO hv⟩
          · exact .inl he
        · exact .inr ⟨.tail _ hk, hr⟩
      · cases h
      · cases h
    · cases h
    · cases h

/-- The first-match lookup of a map: the value of the first entry of the key `k`, or `d`. -/
noncomputable def lookupF (l : List MapEntry) (k d : Value) : Value :=
  (l.find? fun e => decide (mapEntryKey e = k)).elim d mapEntryVal

theorem ventries_prim_eq {K : Id → Option Id} {C : Codes} {p q : PK} :
    ∀ {ys xs' : List MapEntry}, VEntries K C (.prim p) (.prim q) ys xs' → xs' = ys
  | [], [], _ => rfl
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ => by
    rw [h1, h2, ventries_prim_eq h3]
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

theorem keyNF_eq_prim {p : PK} {x k : Value} (hx : p.ofV x) (h : keyNF k = x) : k = x := by
  cases p <;> simp only [PK.ofV] at hx
  all_goals
    first | obtain ⟨_, rfl⟩ := hx | obtain ⟨_, _, rfl⟩ := hx
    cases k <;> simp_all [keyNF]

/-- On keys of a primitive kind, the first-match lookup finds the first entry of the class of
the key. -/
theorem lookupF_keyCls {p : PK} {l : List MapEntry} (hl : ∀ k b, MapEntry.MapEntry k b ∈ l → p.ofV k)
    (k d : Value) :
    lookupF l k d = ((keyCls (keyNF k) l).head?.elim d fun e => match e with | .MapEntry _ b => b) := by
  have hf : (l.find? fun e => decide (mapEntryKey e = k)) = (keyCls (keyNF k) l).head? := by
    rw [← List.head?_filter]
    congr 1
    apply List.filter_congr
    intro e he
    cases e with
    | MapEntry x b =>
      have hx := hl x b he
      simp only [mapEntryKey, keyNF_ofV hx]
      by_cases h : x = k
      · subst h; simp [keyNF_ofV hx]
      · have : ¬ x = keyNF k := fun h' => h (keyNF_eq_prim hx h'.symm).symm
        simp [h, this]
  rw [lookupF, hf]
  cases (keyCls (keyNF k) l).head? with
  | none => rfl
  | some e => cases e; rfl

/-- A map of primitive keys and values lowered member by member has the same default and the same
first-match lookups as its lowering. -/
theorem vk_mmap_prim_lookup {K : Id → Option Id} {C : Codes} {CT : DCodes} {p q : PK}
    {A B A' B' : Ty} {xs xs' : List MapEntry} {d d' : Value}
    (hk : ∀ k b, MapEntry.MapEntry k b ∈ xs → p.ofV k)
    (h : VK K C (.mmap (.prim p) (.prim q)) (.MapV A B xs d) (.MapV A' B' xs' d') CT) :
    d' = d ∧ ∀ k, lookupF xs' k d' = lookupF xs k d := by
  simp only [VK] at h
  obtain ⟨⟨-, rfl⟩, ys, hsub, hs, he, -⟩ := h
  obtain rfl := ventries_prim_eq he
  refine ⟨rfl, fun k => ?_⟩
  rw [lookupF_keyCls (fun k b hm => hk k b (hsub hm)), lookupF_keyCls hk,
    head_dropC _ (keyCls _ xs'), head_dropC _ (keyCls _ xs), hs]

end KeyStableMaps

theorem map_without_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {ks ks' : List Value}
    (hks : Pw Rk ks ks') :
    ∀ {xs xs' : List MapEntry} {ys : List MapEntry}, PwE Rk Rw xs xs' →
      map_without O Ps fuel xs ks = .Ok ys →
        ∃ ys', map_without O P fuel xs' ks' = .Ok ys' ∧ PwE Rk Rw ys ys'
  | [], [], ys, _, h => by
    simp only [map_without] at h
    cases h
    exact ⟨[], by simp only [map_without], trivial⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', ys, ⟨hx, hy, hr⟩, h => by
    simp only [map_without] at h ⊢
    rw [← set_contains_pw (Ps := Ps) hO hq hx hks]
    split at h
    · next b hb =>
      split at h
      · next zs hz =>
        obtain ⟨zs', hz', hzr⟩ := map_without_pw hO hq hks hr hz
        simp only [hz']
        by_cases hb' : b = true
        · simp only [hb', dite_true] at h ⊢
          cases h
          exact ⟨_, rfl, hzr⟩
        · simp only [hb'] at h ⊢
          cases h
          exact ⟨_, rfl, hx, hy, hzr⟩
      · cases h
      · cases h
    · cases h
    · cases h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [PwE] at h

theorem map_take_pw {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {Rk Rw : Value → Value → Prop} (hq : EqOn O Ps P Rk) {xs xs' : List MapEntry} {d d' : Value}
    (hxs : PwE Rk Rw xs xs') (hd : Rw d d') :
    ∀ {ks ks' : List Value} {acc acc' zs : List MapEntry}, Pw Rk ks ks' →
      PwE Rk Rw acc acc' → map_take O Ps fuel acc ks xs d = .Ok zs →
        ∃ zs', map_take O P fuel acc' ks' xs' d' = .Ok zs' ∧ PwE Rk Rw zs zs'
  | [], [], acc, acc', zs, _, hacc, h => by
    simp only [map_take] at h
    cases h
    exact ⟨acc', by simp only [map_take], hacc⟩
  | k :: ks, k' :: ks', acc, acc', zs, ⟨hk, hr⟩, hacc, h => by
    simp only [map_take] at h ⊢
    split at h
    · next v hv =>
      obtain ⟨v', hv', hvr⟩ := map_get_pw hO hq hk hd hxs hv
      simp only [hv']
      split at h
      · next acc2 h2 =>
        obtain ⟨acc2', h2', hr2⟩ := map_put_pw hO hq hk hvr hacc h2
        simp only [h2']
        exact map_take_pw hO hq hxs hd hr hr2 h
      · cases h
      · cases h
    · cases h
    · cases h
  | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _ => by simp [Pw] at h

/-- The merge of the set `ks` of keys and of the maps `m1` and `m2`, as the semantics merges
them: the keys of `ks` take their values in `m1`, the others in `m2`. -/
def mergeRes (O : Oracle) (P : Program) (fuel : Int) (ks m1 m2 : Value) : Result Value :=
  match m1, m2 with
  | .MapV _ _ xs d1, .MapV kt vt ys d2 =>
    match map_without O P fuel ys (set_elems ks) with
    | .Ok rest => match map_take O P fuel rest (set_elems ks) xs d1 with
      | .Ok zs => .Ok (.MapV kt vt zs d2)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | _, _ => .Stuck

/-- The value `ks` of the lowered program is a set of elements that values of the kind `e` of
the input are lowered to. -/
def SetLow (e : EK) (ks : Value) : Prop :=
  ∃ K C A xs0 xs, ks = .SetV A xs ∧ VEs K C e xs0 xs

/-- The value `m` of the lowered program is a map of entries that entries of the kinds `kk` and
`w` of the input are lowered to. -/
def MapLow (kk w : EK) (m : Value) : Prop :=
  ∃ K C A B xs0 xs d0 d, m = .MapV A B xs d ∧ VEntries K C kk w xs0 xs ∧ VE K C w d0 d

/-- The function `g` of the lowered program evaluates to the merge of its arguments, a set and
two maps of keys of the kind `kk` and values that values of the input are lowered to, with the
fuel `2` or more. -/
def MergeOk (G : Graph) (O : Oracle) (P : Program) (g : Id) (kk : EK) : Prop :=
  ∀ w ks m1 m2 r, kk.key = true → w.key = true → SetLow kk ks → MapLow kk w m1 →
    MapLow kk w m2 →
    ∀ f0, mergeRes O P f0 ks m1 m2 = .Ok r → ∀ fuel, 2 ≤ fuel → ∀ tps tenv,
      fcall G O P fuel g tps tenv [ks, m1, m2] = .Ok r

/-- The function `g` of the lowered program evaluates to the constant map of its argument, with
the fuel `2` or more. -/
def ConstOk (G : Graph) (O : Oracle) (P : Program) (g : Id) : Prop :=
  ∀ v tps tenv, ∃ A B, ∀ fuel, 2 ≤ fuel → fcall G O P fuel g tps tenv [v] = .Ok (.MapV A B [] v)

/-- The function `g` of the lowered program evaluates to the operation `o` on floating-point
numbers of the bits of its arguments, with the fuel `2` or more. -/
def FpOk (G : Graph) (O : Oracle) (P : Program) (g : Id) (o : FpFn) : Prop :=
  ∀ vs tps tenv fuel, 2 ≤ fuel → fcall G O P fuel g tps tenv vs = o.graph vs

/-- The functions of `S` that merges of maps, constant maps and operations on floating-point
numbers are lowered to calls of evaluate to these. -/
def MapsOk (G : Graph) (O : Oracle) (P : Program) (S : LSig) : Prop :=
  (∀ g kk, S.merges g kk = true → MergeOk G O P g kk) ∧ (∀ g, S.consts g = true → ConstOk G O P g) ∧
    (∀ g o, S.fps g = some o → FpOk G O P g o)

/-- A function whose graph is that of an operation on floating-point numbers evaluates to it. -/
theorem fpOk_graph {G : Graph} {O : Oracle} {P : Program} {g : Id} {o : FpFn}
    (h : G g = some o.graph) : FpOk G O P g o := by
  intro vs tps tenv fuel hf
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h]

/-- The graph of a function to the constant maps of keys of the type `K` and values of the type
`V`: the constant map of its argument. -/
def constG (K V : Ty) : List Value → Result Value
  | [v] => .Ok (.MapV K V [] v)
  | _ => .Stuck

/-- A function whose graph is `constG` evaluates to the constant map of its argument. -/
theorem constOk_graph {G : Graph} {O : Oracle} {P : Program} {g : Id} {K V : Ty}
    (h : G g = some (constG K V)) : ConstOk G O P g := by
  intro v tps tenv
  refine ⟨K, V, fun fuel hf => ?_⟩
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h]
  rfl

open Classical in
/-- The equality of the semantics says that a primitive value is equal to a value only where it
is that value. -/
theorem veq_prim {O : Oracle} (hO : O.Sound) {P : Program} {x v : Value}
    (hx : IsPrim x = true) (h : O.value_eq P fuel x v = .Ok true) : x = v := by
  rw [hO.value_eq] at h
  cases x <;> simp [IsPrim] at hx <;> cases v <;> simp_all

section
open Classical

mutual
/-- A value of a kind of `eqKind` that the equality of the input finds equal to a value that is
lowered is lowered to the same value: the lowering does not look at type arguments, and no sort
has an equality of its own. -/
theorem vr_close {O : Oracle} (hO : O.Sound) {Ps : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) :
    ∀ (n : Nat) {k : LK} {x y y' : Value}, sizeOf x < n → eqKind E k = true →
      Has T Cd k x → Has T Cd k y →
      (O.value_eq Ps fuel x y = .Ok true ∨ O.value_eq Ps fuel y x = .Ok true) → VR K C y y' → VR K C x y'
  | 0, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, k, x, y, y', hn, hk, hx, hy, he, ry => by
    cases k <;> simp only [eqKind] at hk <;> try cases hk
    case data s =>
      cases hx with
      | @data _ c _ _ vs hc h1 =>
      cases hy with
      | @data _ d _ _ ws hd h2 =>
      cases ry with
      | prim hp => simp [IsPrim] at hp
      | adt hKd r2 =>
      have hcd : c = d ∧ (O.values_eq Ps fuel vs ws = .Ok true ∨ O.values_eq Ps fuel ws vs = .Ok true) := by
        rcases he with he | he <;> rw [hO.value_eq] at he <;> simp only [hs] at he <;>
          (split at he
           · next h => exact ⟨by first | exact h | exact h.symm, by first | exact .inl he | exact .inr he⟩
           · cases he)
      obtain ⟨rfl, hv⟩ := hcd
      rw [hd] at hc
      cases hc
      exact .adt hKd (vrs_close hO hE hs n (by simp only [Value.ADTV.sizeOf_spec] at hn; omega)
        (hE _ _ _ _ hd hk) h1 h2 hv r2)
    all_goals
      have hpx := has_eq_prim (by simp) hx
      have hpy := has_eq_prim (by simp) hy
      have hxy : x = y := by
        rcases he with he | he
        · exact veq_prim hO hpx he
        · exact (veq_prim hO hpy he).symm
      subst hxy
      exact ry
/-- `vr_close` of the fields of a constructor. -/
theorem vrs_close {O : Oracle} (hO : O.Sound) {Ps : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ c, sort_equality Ps c = none) :
    ∀ (n : Nat) {ks : List LK} {vs ws ws' : List Value}, sizeOf vs < n →
      ks.all (eqKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
      Has T Cd (.tuple ks) (.TupleV ws) →
      (O.values_eq Ps fuel vs ws = .Ok true ∨ O.values_eq Ps fuel ws vs = .Ok true) → VRs K C ws ws' →
      VRs K C vs ws'
  | 0, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, _, _, _, _, hn, hk, .tupleNil, .tupleNil, _, .nil => .nil
  | n + 1, _, _, _, _, hn, hk, .tupleCons h1 hr1, .tupleCons h2 hr2, he, .cons r2 rs2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    have hh : ∀ {a b : Value} {as bs : List Value}, O.values_eq Ps fuel (a :: as) (b :: bs) = .Ok true →
        O.value_eq Ps fuel a b = .Ok true ∧ O.values_eq Ps fuel as bs = .Ok true := by
      intro a b as bs h
      rw [hO.values_eq] at h
      simp only [] at h
      split at h
      · next q hq =>
        by_cases hqt : q = true
        · subst hqt; simp only [dite_true] at h; exact ⟨hq, h⟩
        · simp [hqt] at h
      all_goals cases h
    rcases he with he | he
    · exact .cons (vr_close hO hE hs n (by simp at hn; omega) hk.1 h1 h2 (.inl (hh he).1) r2)
        (vrs_close hO hE hs n (by simp at hn; omega) hk.2 hr1 hr2 (.inl (hh he).2) rs2)
    · exact .cons (vr_close hO hE hs n (by simp at hn; omega) hk.1 h1 h2 (.inr (hh he).1) r2)
        (vrs_close hO hE hs n (by simp at hn; omega) hk.2 hr1 hr2 (.inr (hh he).2) rs2)
end

end

/-- Elements of a kind that are lowered member by member are related member by member as the
elements of the kind are. -/
theorem pm_vh {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {xs xs' : List Value}
    (hx : ∀ x ∈ xs, Has T Cd e.lk x) (h : Pm (VE K C e) xs xs') : Pm (VH T Cd K C e) xs xs' :=
  ⟨fun x hm => let ⟨x', hx', r⟩ := h.1 x hm; ⟨x', hx', hx x hm, r⟩,
    fun x' hx' => let ⟨x, hm, r⟩ := h.2 x' hx'; ⟨x, hm, hx x hm, r⟩⟩

open Classical in
/-- Whether a value is in a list whose elements the equality compares with it. -/
theorem contains_ok {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∃ b, O.value_eq P fuel x v = .Ok b) →
      O.set_contains P fuel xs v = .Ok (decide (∃ x ∈ xs, O.value_eq P fuel x v = .Ok true))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := h x (.head _)
    rw [hO.set_contains]
    simp only [hb]
    cases b
    · simp only [Bool.false_eq_true, dite_false]
      rw [contains_ok hO (fun y hy => h y (.tail _ hy))]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨y, hy, he⟩; exact ⟨y, .tail _ hy, he⟩
      · rintro ⟨y, hy, he⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hb] at he; cases he
        · exact ⟨y, hy, he⟩
    · simp only [dite_true]
      congr 1
      exact (decide_eq_true ⟨x, .head _, hb⟩).symm

/-- A value that is in a list is equal to one of its elements. -/
theorem contains_true {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} :
    ∀ {xs : List Value}, O.set_contains P fuel xs v = .Ok true →
      ∃ x ∈ xs, O.value_eq P fuel x v = .Ok true
  | [], h => by rw [hO.set_contains] at h; simp at h
  | x :: xs, h => by
    rw [hO.set_contains] at h
    simp only [] at h
    split at h
    · next b hb =>
      by_cases hbt : b = true
      · subst hbt; exact ⟨x, .head _, hb⟩
      · simp only [hbt] at h
        obtain ⟨y, hy, he⟩ := contains_true hO h
        exact ⟨y, .tail _ hy, he⟩
    all_goals cases h

/-- Whether a value is in elements of a set, and whether what it is lowered to is in what they
are lowered to, member by member. -/
theorem set_contains_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v')
    {xs xs' : List Value} (h : Pm R xs xs') :
    O.set_contains Ps fuel xs v = O.set_contains P fuel xs' v' := by
  rw [contains_ok hO (fun x hx => let ⟨_, _, r⟩ := h.1 x hx; let ⟨b, e1, _⟩ := hq r hv; ⟨b, e1⟩),
    contains_ok hO (fun x' hx' => let ⟨_, _, r⟩ := h.2 x' hx'; let ⟨b, _, e2⟩ := hq r hv; ⟨b, e2⟩)]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨x', hx', r⟩ := h.1 x hx
    obtain ⟨b, e1, e2⟩ := hq r hv
    rw [he] at e1; cases e1
    exact ⟨x', hx', e2⟩
  · rintro ⟨x', hx', he⟩
    obtain ⟨x, hx, r⟩ := h.2 x' hx'
    obtain ⟨b, e1, e2⟩ := hq r hv
    rw [he] at e2; cases e2
    exact ⟨x, hx, e1⟩

/-- Adding an element to the elements of a set, and what it is lowered to to theirs, member by
member. -/
theorem set_insert_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) (hn : NoClo R) {v v' : Value} (hv : R v v')
    {xs xs' ys : List Value} (hx : Pm R xs xs') (h : set_insert O Ps fuel xs v = .Ok ys) :
    ∃ ys', set_insert O P fuel xs' v' = .Ok ys' ∧ Pm R ys ys' := by
  unfold set_insert at h ⊢
  rw [dite_eq_right (by simp [(hn hv).1])] at h
  rw [dite_eq_right (by simp [(hn hv).2])]
  rw [← set_contains_pm (Ps := Ps) hO hq hv hx]
  split at h
  · next b hb =>
    by_cases hbt : b = true
    · simp only [dite_eq_left hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, hx⟩
    · simp only [dite_eq_right hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, pm_cons hv hx⟩
  all_goals cases h

/-- The list `zs` holds values of `L` and, for each value of `L`, that value or one that is
equal to it. -/
def SetOf (O : Oracle) (P : Program) (fuel : Int) (zs L : List Value) : Prop :=
  (∀ z ∈ zs, z ∈ L) ∧ ∀ v ∈ L, v ∈ zs ∨ ∃ z ∈ zs, O.value_eq P fuel z v = .Ok true

/-- Adding elements to the elements of a set keeps these and makes a set of all of them. -/
theorem insert_all_setOf {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ {vs xs zs : List Value}, set_insert_all O P fuel xs vs = .Ok zs →
      (∀ x ∈ xs, x ∈ zs) ∧ SetOf O P fuel zs (xs ++ vs)
  | [], xs, zs, h => by
    unfold set_insert_all at h
    cases h
    exact ⟨fun _ h => h, fun z hz => by simpa using hz, fun v hv => .inl (by simpa using hv)⟩
  | v :: vs, xs, zs, h => by
    simp only [set_insert_all] at h
    split at h
    · next ys hys =>
      obtain ⟨hsub, ⟨hzL, hL⟩⟩ := insert_all_setOf hO h
      have hy : (∀ x ∈ xs, x ∈ ys) ∧ (∀ y ∈ ys, y = v ∨ y ∈ xs) ∧
          (v ∈ ys ∨ ∃ y ∈ ys, O.value_eq P fuel y v = .Ok true) := by
        unfold set_insert at hys
        split at hys
        · cases hys
          exact ⟨fun _ h => .tail _ h, fun _ h => List.mem_cons.mp h, .inl (.head _)⟩
        split at hys
        · next b hb =>
          by_cases hbt : b = true
          · simp only [dite_eq_left hbt, Result.Ok.injEq] at hys
            subst hys hbt
            exact ⟨fun _ h => h, fun _ h => .inr h, .inr (contains_true hO hb)⟩
          · simp only [dite_eq_right hbt, Result.Ok.injEq] at hys
            subst hys
            exact ⟨fun _ h => .tail _ h, fun _ h => List.mem_cons.mp h, .inl (.head _)⟩
        all_goals cases hys
      obtain ⟨hxy, hyx, hv⟩ := hy
      refine ⟨fun x hx => hsub x (hxy x hx), fun z hz => ?_, fun u hu => ?_⟩
      · rcases List.mem_append.mp (hzL z hz) with hz | hz
        · rcases hyx z hz with rfl | hz
          · simp
          · simp [hz]
        · simp [hz]
      · simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact .inl (hsub u (hxy u hu))
        · rcases hv with hv | ⟨y, hy, he⟩
          · exact .inl (hsub u hv)
          · exact .inr ⟨y, hsub y hy, he⟩
        · exact hL u (by simp [hu])
    all_goals cases h

open Classical in
/-- Adding elements to the elements of a set, where the equality compares all of them, gives a
set. -/
theorem insert_all_ok {O : Oracle} (hO : O.Sound) {P : Program} {L : List Value}
    (hL : ∀ a ∈ L, ∀ b ∈ L, ∃ r, O.value_eq P fuel a b = .Ok r) :
    ∀ {vs xs : List Value}, (∀ v ∈ vs, v ∈ L) → (∀ x ∈ xs, x ∈ L) →
      ∃ zs, set_insert_all O P fuel xs vs = .Ok zs
  | [], xs, _, _ => ⟨xs, by unfold set_insert_all; rfl⟩
  | v :: vs, xs, hv, hx => by
    have hc := contains_ok hO (v := v) (xs := xs) (P := P)
      (fun x hm => hL x (hx x hm) v (hv v (.head _)))
    have hy : ∃ ys, set_insert O P fuel xs v = .Ok ys ∧ ∀ y ∈ ys, y ∈ L := by
      unfold set_insert
      by_cases hcl : has_closure v = true
      · rw [dite_eq_left hcl]
        refine ⟨v :: xs, rfl, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv _ (.head _)
        · exact hx y hy
      rw [dite_eq_right hcl, hc]
      by_cases hin : ∃ x ∈ xs, O.value_eq P fuel x v = .Ok true
      · simp only [hin, decide_true, dite_true]
        exact ⟨xs, rfl, hx⟩
      · simp only [hin, decide_false, Bool.false_eq_true, dite_false]
        refine ⟨v :: xs, rfl, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv _ (.head _)
        · exact hx y hy
    obtain ⟨ys, hys, hyL⟩ := hy
    obtain ⟨zs, hzs⟩ := insert_all_ok hO hL (fun w hw => hv w (.tail _ hw)) hyL
    exact ⟨zs, by simp only [set_insert_all, hys, hzs]⟩

/-- Sets of values related member by member, where the equality of the input keeps to the
relation. -/
theorem pm_setOf {O : Oracle} {Ps P : Program} {R : Value → Value → Prop} {H : Value → Prop}
    (hq : EqOn O Ps P R)
    (hcl : ∀ {x y y' : Value}, H x →
      (O.value_eq Ps fuel x y = .Ok true ∨ O.value_eq Ps fuel y x = .Ok true) → R y y' → R x y')
    {L L' zs zs' : List Value} (hH : ∀ x ∈ L, H x) (hL : Pm R L L') (h1 : SetOf O Ps fuel zs L)
    (h2 : SetOf O P fuel zs' L') : Pm R zs zs' := by
  refine ⟨fun z hz => ?_, fun z' hz' => ?_⟩
  · obtain ⟨p', hp', r⟩ := hL.1 z (h1.1 z hz)
    rcases h2.2 p' hp' with hp | ⟨z', hz', he⟩
    · exact ⟨p', hp, r⟩
    · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
      obtain ⟨b, e1, e2⟩ := hq ry r
      rw [he] at e2; cases e2
      exact ⟨z', hz', hcl (hH z (h1.1 z hz)) (.inr e1) ry⟩
  · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
    rcases h1.2 y hy with hy' | ⟨z, hz, he⟩
    · exact ⟨y, hy', ry⟩
    · exact ⟨z, hz, hcl (hH z (h1.1 z hz)) (.inl he) ry⟩

/-- The equality of the lowered program compares any values that values of the input are
related to. -/
theorem eq_of_pm {O : Oracle} {Ps P : Program} {R : Value → Value → Prop} (hq : EqOn O Ps P R)
    {L L' : List Value} (hL : ∀ x' ∈ L', ∃ x ∈ L, R x x') :
    ∀ a ∈ L', ∀ b ∈ L', ∃ r, O.value_eq P fuel a b = .Ok r := fun a ha b hb =>
  let ⟨_, _, ra⟩ := hL a ha
  let ⟨_, _, rb⟩ := hL b hb
  let ⟨r, _, e⟩ := hq ra rb
  ⟨r, e⟩

/-- Keeping the elements of a set that are, or are not, in another. -/
theorem set_filter_eq {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value} {keep : Bool}
    {f : Value → Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.set_contains P fuel ys x = .Ok (f x)) →
      set_filter O P fuel xs ys keep = .Ok (xs.filter fun x => f x == keep)
  | [], _ => by simp [set_filter]
  | x :: xs, h => by
    simp only [set_filter, h x (.head _), set_filter_eq hO (xs := xs) (fun y hy => h y (.tail _ hy))]
    by_cases hk : f x = keep
    · simp [hk]
    · simp [hk]

/-- Keeping the elements, related member by member, for which related values agree. -/
theorem pm_filter {R : Value → Value → Prop} {p p' : Value → Bool} {xs xs' : List Value}
    (h : Pm R xs xs') (hp : ∀ x x', R x x' → p x = p' x') :
    Pm R (xs.filter p) (xs'.filter p') := by
  refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
  · simp only [List.mem_filter] at hx
    obtain ⟨y, hy, r⟩ := h.1 x hx.1
    exact ⟨y, List.mem_filter.mpr ⟨hy, (hp _ _ r) ▸ hx.2⟩, r⟩
  · simp only [List.mem_filter] at hx'
    obtain ⟨y, hy, r⟩ := h.2 x' hx'.1
    exact ⟨y, List.mem_filter.mpr ⟨hy, (hp _ _ r).symm ▸ hx'.2⟩, r⟩

open Classical in
/-- Keeping the elements of a set that are, or are not, in another, and those of what they are
lowered to, member by member. -/
theorem set_filter_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {keep : Bool}
    {xs xs' ys ys' zs : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys')
    (h : set_filter O Ps fuel xs ys keep = .Ok zs) :
    ∃ zs', set_filter O P fuel xs' ys' keep = .Ok zs' ∧ Pm R zs zs' := by
  have hs : ∀ x ∈ xs, O.set_contains Ps fuel ys x =
      .Ok (decide (∃ y ∈ ys, O.value_eq Ps fuel y x = .Ok true)) := fun x hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.1 y hm'
      let ⟨_, _, rx⟩ := hx.1 x hm
      let ⟨b, e, _⟩ := hq ry rx
      ⟨b, e⟩)
  have hs' : ∀ x' ∈ xs', O.set_contains P fuel ys' x' =
      .Ok (decide (∃ y ∈ ys', O.value_eq P fuel y x' = .Ok true)) := fun x' hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.2 y hm'
      let ⟨_, _, rx⟩ := hx.2 x' hm
      let ⟨b, _, e⟩ := hq ry rx
      ⟨b, e⟩)
  rw [set_filter_eq hO hs] at h
  cases h
  refine ⟨_, set_filter_eq hO hs', pm_filter hx fun x x' r => ?_⟩
  show (decide _ == keep) = (decide _ == keep)
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨y, hy1, he⟩
    obtain ⟨y', hy', ry⟩ := hy.1 y hy1
    obtain ⟨b, e1, e2⟩ := hq ry r
    rw [he] at e1; cases e1
    exact ⟨y', hy', e2⟩
  · rintro ⟨y', hy', he⟩
    obtain ⟨y, hy1, ry⟩ := hy.2 y' hy'
    obtain ⟨b, e1, e2⟩ := hq ry r
    rw [he] at e2; cases e2
    exact ⟨y, hy1, e1⟩

theorem pm_append {R : Value → Value → Prop} {xs xs' ys ys' : List Value} (hx : Pm R xs xs')
    (hy : Pm R ys ys') : Pm R (xs ++ ys) (xs' ++ ys') := by
  refine ⟨fun x hm => ?_, fun x' hm => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, hy, r⟩ := hx.1 x hm; exact ⟨y, List.mem_append.mpr (.inl hy), r⟩
    · obtain ⟨y, hy, r⟩ := hy.1 x hm; exact ⟨y, List.mem_append.mpr (.inr hy), r⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, hy, r⟩ := hx.2 x' hm; exact ⟨y, List.mem_append.mpr (.inl hy), r⟩
    · obtain ⟨y, hy, r⟩ := hy.2 x' hm; exact ⟨y, List.mem_append.mpr (.inr hy), r⟩

theorem pm_has {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {e : EK} {xs xs' : List Value}
    (h : Pm (VH T Cd K C e) xs xs') : ∀ x ∈ xs, Has T Cd e.lk x := fun x hx =>
  let ⟨_, _, r⟩ := h.1 x hx; r.1

/-- Adding elements to the elements of a set, and what they are lowered to to theirs, member by
member. -/
theorem set_insert_all_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} {H : Value → Prop} (hq : EqOn O Ps P R)
    (hcl : ∀ {x y y' : Value}, H x →
      (O.value_eq Ps fuel x y = .Ok true ∨ O.value_eq Ps fuel y x = .Ok true) → R y y' → R x y')
    {xs xs' vs vs' zs : List Value} (hH : ∀ x ∈ xs ++ vs, H x) (hx : Pm R xs xs')
    (hv : Pm R vs vs') (h : set_insert_all O Ps fuel xs vs = .Ok zs) :
    ∃ zs', set_insert_all O P fuel xs' vs' = .Ok zs' ∧ Pm R zs zs' := by
  have hL := pm_append hx hv
  obtain ⟨zs', hzs'⟩ := insert_all_ok hO (eq_of_pm hq hL.2) (xs := xs') (vs := vs')
    (fun v hm => List.mem_append.mpr (.inr hm)) (fun x hm => List.mem_append.mpr (.inl hm))
  exact ⟨zs', hzs', pm_setOf hq hcl hH hL (insert_all_setOf hO h).2
    (insert_all_setOf hO hzs').2⟩

open Classical in
/-- Whether elements are all in a set, where the equality compares them with its elements. -/
theorem subset_ok {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value}
    {f : Value → Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.set_contains P fuel ys x = .Ok (f x)) →
      O.subset P fuel xs ys = .Ok (xs.all f)
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]
    simp only [h x (.head _)]
    cases hfx : f x
    · simp [hfx]
    · simp only [dite_true]
      rw [subset_ok hO (fun y hy => h y (.tail _ hy))]
      simp [hfx]

open Classical in
/-- Whether the elements of a set are all in another, and whether what they are lowered to are
all in what those are lowered to, member by member. -/
theorem subset_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {xs xs' ys ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') : O.subset Ps fuel xs ys = O.subset P fuel xs' ys' := by
  have hs : ∀ x ∈ xs, O.set_contains Ps fuel ys x =
      .Ok (decide (∃ y ∈ ys, O.value_eq Ps fuel y x = .Ok true)) := fun x hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.1 y hm'
      let ⟨_, _, rx⟩ := hx.1 x hm
      let ⟨b, e, _⟩ := hq ry rx
      ⟨b, e⟩)
  have hs' : ∀ x' ∈ xs', O.set_contains P fuel ys' x' =
      .Ok (decide (∃ y ∈ ys', O.value_eq P fuel y x' = .Ok true)) := fun x' hm =>
    contains_ok hO (fun y hm' =>
      let ⟨_, _, ry⟩ := hy.2 y hm'
      let ⟨_, _, rx⟩ := hx.2 x' hm
      let ⟨b, _, e⟩ := hq ry rx
      ⟨b, e⟩)
  have hf : ∀ {x x'}, R x x' → ((∃ y ∈ ys, O.value_eq Ps fuel y x = .Ok true) ↔
      (∃ y ∈ ys', O.value_eq P fuel y x' = .Ok true)) := fun {x x'} r => by
    constructor
    · rintro ⟨y, hy1, he⟩
      obtain ⟨y', hy', ry⟩ := hy.1 y hy1
      obtain ⟨b, e1, e2⟩ := hq ry r
      rw [he] at e1; cases e1
      exact ⟨y', hy', e2⟩
    · rintro ⟨y', hy', he⟩
      obtain ⟨y, hy1, ry⟩ := hy.2 y' hy'
      obtain ⟨b, e1, e2⟩ := hq ry r
      rw [he] at e2; cases e2
      exact ⟨y, hy1, e1⟩
  rw [subset_ok hO hs, subset_ok hO hs']
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h x' hx'
    obtain ⟨x, hx1, r⟩ := hx.2 x' hx'
    exact (hf r).mp (h x hx1)
  · intro h x hx1
    obtain ⟨x', hx', r⟩ := hx.1 x hx1
    exact (hf r).mpr (h x' hx')

/-- The equality of sets, and of what they are lowered to, member by member. -/
theorem seteq_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {A B A' B' : Ty}
    {xs xs' ys ys' : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys') :
    O.value_eq Ps fuel (.SetV A xs) (.SetV B ys) = O.value_eq P fuel (.SetV A' xs') (.SetV B' ys') := by
  rw [hO.value_eq, hO.value_eq (P := P)]
  simp only []
  rw [subset_pm hO hq hx hy, subset_pm hO hq hy hx]

section
open Classical

/-- Values of a kind of elements whose equality is kept are equal in the input where what they
are lowered to are equal in the lowered program. -/
theorem vh_eq {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none)
    (hne : ∀ c, sort_equality P c = none) {e : EK} (hok : e.ok E = true) :
    EqOn O Ps P (VH T Cd K C e) := by
  induction e with
  | prim p =>
    intro fuel a a' b b' ha hb
    obtain ⟨-, hpa, rfl⟩ := ha
    obtain ⟨-, hpb, rfl⟩ := hb
    exact ⟨_, ofV_veq hO hpa hpb, ofV_veq hO hpa hpb⟩
  | wrap c =>
    intro fuel a a' b b' ha hb
    obtain ⟨-, i, tpa, rfl, rfl⟩ := ha
    obtain ⟨-, j, tpb, rfl, rfl⟩ := hb
    refine ⟨decide (i = j), by rw [hO.value_eq]; simp, ?_⟩
    rw [hO.value_eq]
    simp only [hne c, dite_true]
    rw [hO.values_eq]
    simp only []
    rw [hO.value_eq]
    by_cases hij : i = j
    · subst hij
      simp [hO.values_eq]
    · simp [hij]
  | data s =>
    intro fuel a a' b b' ha hb
    exact vr_eq (fuel := fuel) hO hK hE (hs s hok) hne (sizeOf a + 1) (Nat.lt_succ_self _) (k := .data s) hok
      ha.1 hb.1 ha.2 hb.2
  | set e ih =>
    intro fuel a a' b b' ha hb
    have ih' : EqOn O Ps P (VH T Cd K C e) := ih hok
    obtain ⟨hka, hva⟩ := ha
    obtain ⟨hkb, hvb⟩ := hb
    cases hka with
    | @mset _ A xs hxs hA hn =>
    cases hkb with
    | @mset _ B ys hys _ _ =>
    cases a' with
    | SetV A' xs' =>
      cases b' with
      | SetV B' ys' =>
        have px := pm_vh hxs hva
        have py := pm_vh hys hvb
        have hc1 : ∀ x ∈ xs, O.set_contains Ps fuel ys x =
            .Ok (decide (∃ y ∈ ys, O.value_eq Ps fuel y x = .Ok true)) := fun x hx =>
          contains_ok hO (fun y hy =>
            let ⟨_, _, ry⟩ := py.1 y hy
            let ⟨_, _, rx⟩ := px.1 x hx
            let ⟨q, e1, _⟩ := ih' ry rx
            ⟨q, e1⟩)
        have hc2 : ∀ y ∈ ys, O.set_contains Ps fuel xs y =
            .Ok (decide (∃ x ∈ xs, O.value_eq Ps fuel x y = .Ok true)) := fun y hy =>
          contains_ok hO (fun x hx =>
            let ⟨_, _, rx⟩ := px.1 x hx
            let ⟨_, _, ry⟩ := py.1 y hy
            let ⟨q, e1, _⟩ := ih' rx ry
            ⟨q, e1⟩)
        let f1 : Value → Bool := fun x => decide (∃ y ∈ ys, O.value_eq Ps fuel y x = .Ok true)
        let f2 : Value → Bool := fun y => decide (∃ x ∈ xs, O.value_eq Ps fuel x y = .Ok true)
        have hsub1 : O.subset Ps fuel xs ys = .Ok (xs.all f1) := subset_ok hO hc1
        have hsub2 : O.subset Ps fuel ys xs = .Ok (ys.all f2) := subset_ok hO hc2
        have hveq : O.value_eq Ps fuel (.SetV A xs) (.SetV B ys) =
            .Ok (if xs.all f1 = true then ys.all f2 else false) := by
          rw [hO.value_eq]
          simp only [hsub1]
          split
          · exact hsub2
          · rfl
        exact ⟨_, hveq, (seteq_pm (Ps := Ps) (P := P) hO ih' px py).symm.trans hveq⟩
      | _ => simp [VE] at hvb
    | _ => simp [VE] at hva

theorem mem_subset_true {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value} :
    ∀ {xs : List Value}, O.subset P fuel xs ys = .Ok true →
      ∀ x ∈ xs, O.set_contains P fuel ys x = .Ok true
  | [], _, x, hx => by cases hx
  | a :: as, h, x, hx => by
    rw [hO.subset] at h
    simp only [] at h
    split at h
    · next b hb =>
      by_cases hbt : b = true
      · subst hbt
        simp only [dite_true] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact mem_subset_true hO h x hx
      · simp [hbt] at h
    all_goals cases h

theorem set_veq_subset {O : Oracle} (hO : O.Sound) {P : Program} {A B : Ty} {xs ys : List Value}
    (h : O.value_eq P fuel (.SetV A xs) (.SetV B ys) = .Ok true) :
    O.subset P fuel xs ys = .Ok true ∧ O.subset P fuel ys xs = .Ok true := by
  rw [hO.value_eq] at h
  simp only [] at h
  split at h
  · next b hb =>
    by_cases hbt : b = true
    · subst hbt; simp only [dite_true] at h; exact ⟨hb, h⟩
    · simp [hbt] at h
  all_goals cases h

/-- A value of a kind of elements whose equality is kept, that the equality of the input finds
equal to a value that is lowered, is lowered to the same value. -/
theorem vh_close {O : Oracle} (hO : O.Sound) {Ps : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none) {e : EK} (hok : e.ok E = true)
    {x y y' : Value} (hx : Has T Cd e.lk x)
    (he : O.value_eq Ps fuel x y = .Ok true ∨ O.value_eq Ps fuel y x = .Ok true)
    (hy : VH T Cd K C e y y') : VH T Cd K C e x y' := by
  revert hx he hy
  induction e generalizing x y y' with
  | prim p =>
    intro hx he hy
    refine ⟨hx, ?_⟩
    obtain ⟨-, hpy, hyy⟩ := hy
    have hpx := has_pk hx (ek_pk p)
    have : x = y := by
      rcases he with he | he
      · rw [ofV_veq hO hpx hpy] at he; simpa using he
      · rw [ofV_veq hO hpy hpx] at he; exact (by simpa using he : y = x).symm
    exact ⟨hpx, hyy.trans this.symm⟩
  | wrap c =>
    intro hx he hy
    refine ⟨hx, ?_⟩
    obtain ⟨-, i, tps, rfl, rfl⟩ := hy
    cases hx with
    | wrap j =>
    have : j = i := by
      rcases he with he | he
      · exact Value.IntV.inj (veq_prim hO rfl he)
      · exact (Value.IntV.inj (veq_prim hO rfl he)).symm
    subst this
    exact ⟨j, tps, rfl, rfl⟩
  | data s =>
    intro hx he hy
    exact ⟨hx, vr_close hO hE (hs s hok) (sizeOf x + 1) (Nat.lt_succ_self _) (k := .data s) hok
      hx hy.1 he hy.2⟩
  | set e ih =>
    intro hx he hy
    cases hx with
    | @mset _ A xs hxs hA hn =>
    obtain ⟨hky, hvy⟩ := hy
    cases hky with
    | @mset _ B ys hys _ _ =>
    cases y' with
    | SetV B' ys' =>
      have hsub : O.subset Ps fuel xs ys = .Ok true ∧ O.subset Ps fuel ys xs = .Ok true := by
        rcases he with he | he
        · exact set_veq_subset hO he
        · exact (set_veq_subset hO he).symm
      refine ⟨.mset hxs hA hn, fun a ha => ?_, fun b' hb' => ?_⟩
      · obtain ⟨b, hb, hba⟩ := contains_true hO (mem_subset_true hO hsub.1 a ha)
        obtain ⟨b', hb', rbb'⟩ := hvy.1 b hb
        exact ⟨b', hb', (ih hok (hxs a ha) (.inr hba) ⟨hys b hb, rbb'⟩).2⟩
      · obtain ⟨b, hb, rbb'⟩ := hvy.2 b' hb'
        obtain ⟨a, ha, hab⟩ := contains_true hO (mem_subset_true hO hsub.2 b hb)
        exact ⟨a, ha, (ih hok (hxs a ha) (.inl hab) ⟨hys b hb, rbb'⟩).2⟩
    | _ => simp [VE] at hvy

end

/-- A set of `L` with more elements added is a set of `L` and of these. -/
theorem setOf_extend {O : Oracle} {P : Program} {xs ys L M : List Value} (h1 : SetOf O P fuel xs L)
    (hsub : ∀ x ∈ xs, x ∈ ys) (h2 : SetOf O P fuel ys (xs ++ M)) : SetOf O P fuel ys (M ++ L) := by
  refine ⟨fun y hy => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp (h2.1 y hy) with hy | hy
    · exact List.mem_append.mpr (.inr (h1.1 y hy))
    · exact List.mem_append.mpr (.inl hy)
  · rcases List.mem_append.mp hu with hu | hu
    · exact h2.2 u (List.mem_append.mpr (.inr hu))
    · rcases h1.2 u hu with hu | ⟨x, hx, he⟩
      · exact .inl (hsub u hu)
      · exact .inr ⟨x, hsub x hx, he⟩

/-- A set that is built of elements is a set of the values of these. -/
theorem flat_eval {Am : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {Q : Program} {fuel : Int} {env : Env} :
    ∀ (t : Expr) {es : List Expr} {v : Value}, flat t = some es →
      fevalA Am G O Q fuel env t = .Ok v →
      ∃ vs A xs, feval_listA Am G O Q fuel env es = .Ok vs ∧ v = .SetV A xs ∧ SetOf O Q fuel xs vs
  | .FiniteSet es T, es0, v, hf, hv => by
    simp only [flat, Option.some.injEq] at hf
    subst hf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      split at hv
      · next xs hxs =>
        cases hv
        exact ⟨vs, _, xs, hvs, rfl, by simpa using (insert_all_setOf hO hxs).2⟩
      all_goals cases hv
    all_goals cases hv
  | .SetAdd t a, es0, v, hf, hv => by
    simp only [flat, Option.map_eq_some_iff] at hf
    obtain ⟨es, hes, rfl⟩ := hf
    simp only [fevalA] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          simp only [feval_setA] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨vs, A', xs', hl, hw', hm⟩ := flat_eval hO t hes hw
              cases hw'
              simp only [set_elems] at hys
              have h1 : set_insert_all O Q fuel xs [va] = .Ok ys := by
                simp only [set_insert_all, hys]
              obtain ⟨hsub, h2⟩ := insert_all_setOf hO h1
              exact ⟨va :: vs, A, ys, by rw [feval_listA]; simp only [ha, hl], rfl,
                setOf_extend hm hsub h2 (M := [va])⟩
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- A set that is built of elements whose values the equality compares has, with any fuel that
these evaluate with, a value that is a set of them. -/
theorem flat_low {Am : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    (hne : ∀ c, sort_equality P c = none) :
    ∀ (t' : Expr) {es' : List Expr} {ws : List Value}, flat t' = some es' →
      (∀ a ∈ ws, ∀ b ∈ ws, ∃ r, O.value_eq P fuel a b = .Ok r) →
      ∃ A zs, SetOf O P fuel zs ws ∧
        ∀ f, feval_listA Am G O P f env es' = .Ok ws → fevalA Am G O P f env t' = .Ok (.SetV A zs)
  | .FiniteSet es T, es0, ws, hf, hw => by
    simp only [flat, Option.some.injEq] at hf
    subst hf
    obtain ⟨zs, hzs⟩ := insert_all_ok hO hw (xs := []) (vs := ws) (fun _ h => h)
      (fun _ h => by cases h)
    refine ⟨O.resolve (env_types env) T, zs, by simpa using (insert_all_setOf hO hzs).2,
      fun f h => ?_⟩
    have hzs' : set_insert_all O P f [] ws = .Ok zs := by
      rw [← hzs]
      exact Inox.Bridge.Le.antisymm
        (Inox.Bridge.le_set_insert_all hO (Inox.Bridge.veLe_fuel hO hne _ _))
        (Inox.Bridge.le_set_insert_all hO (Inox.Bridge.veLe_fuel hO hne _ _))
    simp only [fevalA, h, hzs']
  | .SetAdd t a, es0, ws, hf, hw => by
    simp only [flat, Option.map_eq_some_iff] at hf
    obtain ⟨es, hes, rfl⟩ := hf
    cases ws with
    | nil =>
      obtain ⟨A, zs, h1, -⟩ := flat_low hO hne (Am := Am) (G := G) (env := env) t hes hw
      refine ⟨A, zs, h1, fun f h => ?_⟩
      rw [feval_listA] at h
      split at h
      · split at h <;> cases h
      all_goals cases h
    | cons w ws =>
      obtain ⟨A, zs, h1, h3⟩ := flat_low hO hne (Am := Am) (G := G) (env := env) t hes
        (fun x hx y hy => hw x (.tail _ hx) y (.tail _ hy))
      obtain ⟨ys, hys⟩ := insert_all_ok hO hw (xs := zs) (vs := [w]) (fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact .head _)
        (fun x hx => .tail _ (h1.1 x hx))
      obtain ⟨hsub, h2⟩ := insert_all_setOf hO hys
      refine ⟨A, ys, setOf_extend h1 hsub h2 (M := [w]), fun f h => ?_⟩
      obtain ⟨e1, e2⟩ := feval_list_cons_ok h
      have hys' : set_insert O P f zs w = .Ok ys := by
        rw [Inox.Bridge.Le.antisymm
          (Inox.Bridge.le_set_insert hO (Inox.Bridge.veLe_fuel hO hne f fuel))
          (Inox.Bridge.le_set_insert hO (Inox.Bridge.veLe_fuel hO hne fuel f))]
        simp only [set_insert_all] at hys
        split at hys
        · next ys' hy => cases hys; exact hy
        all_goals cases hys
      simp only [fevalA, feval_setA, h3 f e2, e1, set_elems, hys', set_with]

theorem list_pick {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA Am G O Q f0 env es = .Ok vs →
      ∀ x ∈ es, ∃ w ∈ vs, ∀ f, feval_listA Am G O Q f env es = .Ok vs → fevalA Am G O Q f env x = .Ok w
  | [], _, _, x, hx => by cases hx
  | a :: es, vs, h, x, hx => by
    cases vs with
    | nil =>
      rw [feval_listA] at h
      split at h
      · split at h <;> cases h
      all_goals cases h
    | cons v vs =>
      obtain ⟨-, h2⟩ := feval_list_cons_ok h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨v, .head _, fun f hf => (feval_list_cons_ok hf).1⟩
      · obtain ⟨w, hw, hf⟩ := list_pick h2 x hx
        exact ⟨w, .tail _ hw, fun f hf' => hf f (feval_list_cons_ok hf').2⟩

/-- Each value of a list that evaluates is that of an expression of the list. -/
theorem list_unpick {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA Am G O Q f0 env es = .Ok vs →
      ∀ w ∈ vs, ∃ x ∈ es, fevalA Am G O Q f0 env x = .Ok w
  | [], vs, h, w, hw => by
    rw [feval_listA] at h
    cases h
    cases hw
  | a :: es, vs, h, w, hw => by
    cases vs with
    | nil => cases hw
    | cons v vs =>
      obtain ⟨h1, h2⟩ := feval_list_cons_ok h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨a, .head _, h1⟩
      · obtain ⟨x, hx, hf⟩ := list_unpick h2 w hw
        exact ⟨x, .tail _ hx, hf⟩

/-- A list of expressions of a list that evaluates evaluates to values of the list, with any
fuel that the list evaluates with, and to all of them where it has all the expressions. -/
theorem list_sub {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int}
    {es1 : List Expr} {vs1 : List Value} (h0 : feval_listA Am G O Q f0 env es1 = .Ok vs1) :
    ∀ (es : List Expr), (∀ x ∈ es, x ∈ es1) →
      ∃ ws, (∀ w ∈ ws, w ∈ vs1) ∧
        (∀ f, feval_listA Am G O Q f env es1 = .Ok vs1 → feval_listA Am G O Q f env es = .Ok ws) ∧
        ∀ x ∈ es, ∃ w ∈ ws, fevalA Am G O Q f0 env x = .Ok w
  | [], _ => ⟨[], fun _ h => (by cases h), fun f _ => (by rw [feval_listA]), fun _ h => (by cases h)⟩
  | x :: es, h => by
    obtain ⟨w, hw, hf⟩ := list_pick h0 x (h x (.head _))
    obtain ⟨ws, h1, h2, h3⟩ := list_sub h0 es (fun y hy => h y (.tail _ hy))
    refine ⟨w :: ws, fun u hu => ?_, fun f hf' => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact h1 u hu
    · rw [feval_listA]; simp only [hf f hf', h2 f hf']
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨w, .head _, hf f0 h0⟩
      · obtain ⟨u, hu, he⟩ := h3 y hy
        exact ⟨u, .tail _ hu, he⟩

/-- Where the signature lowers lambdas, the environment binds no type parameters. -/
def LamTy (S : LSig) (env : Env) : Prop :=
  env_types env = [] ∨ ∀ c, S.lams c = none ∧ S.lamsC c = none

theorem lamTy_types {S : LSig} {env env' : Env} (h : LamTy S env)
    (he : env_types env' = env_types env) : LamTy S env' := by
  rw [LamTy, he]; exact h

/-- The lowering of `S.base` is sound: what it lowers an expression to has the value of the
expression, with enough fuel. -/
def BaseSound (G : Graph) (O : Oracle) (Ps P : Program) (C : Codes)
    (Cd : Id → Value → Prop) (S : LSig) (CT : DCodes := DCodes.all) : Prop :=
  ∀ n Γ e e' k, lowersCheck S.base n Γ e e' k = true → ∀ B env env',
    EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT → LamTy S env → ∀ fuel v,
      feval noGraph O Ps fuel env e = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.ctors C k v v' CT ∧
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v'

theorem append_nil : ∀ xs : List Int, append_chars xs [] = xs
  | [] => by unfold append_chars; rfl
  | x :: xs => by unfold append_chars; simp [append_nil xs]

theorem fstr_of {Am : Asm} {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program}
    {fuel : Int} {env : Env} {a : Expr} {cs : List Int}
    (h : feval_stringA Am G O P fuel env a = .Ok cs) : fevalA Am G O P fuel env a = .Ok (.StringV cs) := by
  rw [feval_stringA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem fint_of {Am : Asm} {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program}
    {fuel : Int} {env : Env} {a : Expr} {i : Int}
    (h : feval_intA Am G O P fuel env a = .Ok i) : fevalA Am G O P fuel env a = .Ok (.IntV i) := by
  rw [feval_intA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

end Evaluation

end Inox.Lowered
