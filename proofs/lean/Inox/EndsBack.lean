/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Ends
public import Inox.StuckEq
public import Inox.PrimStuck
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Encodings that end come from expressions that end

`EndsBack` (`Inox/AsmPartial.lean`): where an encoding with the converse ends, the expression of
the input ends too, under answers to the assumptions where those of the input stop the evaluation
where the encoded ones do.

"Ends" alone isn't inductive: where the encoding stops at a subterm, the input might go on there
and run out of fuel later. So the induction carries that where the encoding gets stuck, the input
gets stuck at the same fuel (`stuck_back`). With it, an encoding that has a value comes from an
input that has a value or is stuck (`ok_back`), and one that is stuck from one that is stuck.

At each construct, a subterm of the encoding that is stuck gives, by the induction, the subterm of
the input stuck, and one that has a value gives, by `ok_back`, the subterm of the input with a
value that relates, or stuck (`Back`). What remains are the operations on values that relate:
where they get stuck in the encoded program, they do in the input.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.FMono Inox.Bags

namespace StuckBack

/-- Where `r'` is stuck, `r` is, and where `r'` has a value, `r` is stuck or has one that relates
to it. -/
def Back {α : Type} (Rk : α → α → Prop) (r r' : Result α) : Prop :=
  (r' = .Stuck → r = .Stuck) ∧ ∀ v', r' = .Ok v' → r = .Stuck ∨ ∃ v, r = .Ok v ∧ Rk v v'

theorem Back.cases {α : Type} {Rk : α → α → Prop} {r r' : Result α} (h : Back Rk r r') :
    (r' = .Stuck ∧ r = .Stuck) ∨ r' = .OutOfFuel ∨ (∃ v', r' = .Ok v' ∧ r = .Stuck) ∨
      ∃ v v', r' = .Ok v' ∧ r = .Ok v ∧ Rk v v' := by
  cases r' with
  | Stuck => exact .inl ⟨rfl, h.1 rfl⟩
  | OutOfFuel => exact .inr (.inl rfl)
  | Ok v' =>
    rcases h.2 v' rfl with e | ⟨v, e, hR⟩
    · exact .inr (.inr (.inl ⟨v', rfl, e⟩))
    · exact .inr (.inr (.inr ⟨v, v', rfl, e, hR⟩))

/-- The result of a construction whose invariant has the result `r`, with the assumptions `A`. -/
def invRes (A : Asm) : Result Value → Value → Result Value
  | .Ok (.BoolV true), v => .Ok v
  | .Ok (.PropV t e), v => match A.as e t with
    | some true => .Ok v
    | some false => .Stuck
    | none => .OutOfFuel
  | .Ok _, _ => .Stuck
  | .Stuck, _ => .Stuck
  | .OutOfFuel, _ => .OutOfFuel

theorem rl_stuck {α β : Type} {R : α → β → Prop} {s : Result β}
    (h : Inox.FEquivalent.RL R .Stuck s) : s = .Stuck := by
  rcases h with h | h
  · cases h
  · cases s <;> simp only [Inox.Equivalent.RR] at h ⊢

theorem rl_oof {α β : Type} {R : α → β → Prop} {r : Result α}
    (h : Inox.FEquivalent.RL R r .OutOfFuel) : r = .OutOfFuel := by
  rcases h with h | h
  · exact h
  · cases r <;> simp only [Inox.Equivalent.RR] at h ⊢

theorem construct_eq {A : Asm} {O : Oracle} {Q : Program} {I : Id → Option Id} {c s : Id}
    {fs : List (Id × Kind)} {Fq : Id → Option Id} (h : CtorIn I c s fs Q Fq)
    (fuel : Int) (env : Env) (tps : List Ty)
    (vs : List Value) :
    fconstructA A noGraph O Q fuel env c tps vs =
      match I s with
      | none => .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
      | some g => invRes A (fcallA A noGraph O Q fuel g tps (env_types env)
          [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs])
          (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc, _, hs⟩ := h
  rw [fconstructA]
  simp only [hc, hs]
  cases I s with
  | none => rfl
  | some g =>
    simp only []
    cases fcallA A noGraph O (.Program fns cs ss is eqs _) fuel g tps (env_types env)
        [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
    | Ok r =>
      cases r with
      | BoolV b => cases b <;> rfl
      | PropV t e => simp only [invRes]; cases A.as e t <;> rfl
      | _ => rfl
    | Stuck => rfl
    | OutOfFuel => rfl

theorem uninterp_stuck {A : Asm} {O : Oracle} {Q : Program} {f : Id} {tps tps0 : List Ty}
    {params : List Id} {body : Expr} (h : InterpIn f tps0 params body Q) {fuel : Int} {env : Env}
    (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) {es : List Expr} {vs : List Value}
    (hvs : feval_listA A noGraph O Q fuel env es = .Ok vs) (hf : 0 < fuel)
    (hbs : bind_all params vs = .Stuck) :
    fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) = .Stuck := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ := h
  rw [fevalA, hvs]
  simp only []
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hr, h, hbs]

theorem uninterp_oof {A : Asm} {O : Oracle} {Q : Program} {f : Id} {tps : List Ty} {fuel : Int}
    {env : Env} {es : List Expr} {vs : List Value}
    (hvs : feval_listA A noGraph O Q fuel env es = .Ok vs) (hf : ¬ 0 < fuel) :
    fevalA A noGraph O Q fuel env (.UninterpretedCall f tps es) = .OutOfFuel := by
  rw [fevalA, hvs]
  simp only []
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]

theorem apply_bind_stuck {A : Asm} {O : Oracle} {Q : Program} {fuel : Int} {ps : List Param}
    {body : Expr} {tys : List TypeBinding} {vars : List Binding} {vs : List Value}
    (hf : ¬ fuel ≤ 0) (hb : bind_all (param_ids ps) vs = .Stuck) :
    fapplyA A noGraph O Q fuel (.ClosureV ps body (.Env tys vars)) vs = .Stuck := by
  rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false hf)]
  simp only [hb]

theorem const_apply_stuck {A : Asm} {O : Oracle} {Q : Program} {b : Expr} {w : Value} {k : Kind}
    (h : constVal b = some (w, k)) {ps : List Param} {tys : List TypeBinding} {vars : List Binding}
    {vs : List Value} {fuel : Int}
    (hv : fapplyA A noGraph O Q fuel (.ClosureV ps b (.Env tys vars)) vs = .Stuck) :
    ¬ fuel ≤ 0 ∧ bind_all (param_ids ps) vs = .Stuck := by
  rw [fapplyA_closure] at hv
  by_cases hf0 : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv; cases hv
  · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv
    refine ⟨hf0, ?_⟩
    split at hv
    · cases b <;> simp [constVal] at h <;> simp [fevalA] at hv
    · assumption
    · cases hv

theorem nth_stuck : ∀ {vs vs' : List Value}, vs.length = vs'.length → ∀ {i : Int},
    nth vs' i = .Stuck → nth vs i = .Stuck
  | [], [], _, _, _ => by simp [nth]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | _ :: ws, _ :: ws', hl, i, h => by
    rw [nth] at h ⊢
    by_cases hi : i = 1
    · simp [hi] at h
    · simp only [hi, dite_false] at h ⊢
      exact nth_stuck (vs := ws) (by simpa using hl) h

theorem select_stuck : ∀ {ps ps' : List Param} {vs vs' : List Value},
    paramNames ps = paramNames ps' → vs.length = vs'.length → ∀ {sel : Id},
    select_field ps' vs' sel = .Stuck → select_field ps vs sel = .Stuck
  | [], [], _, _, _, _, _, _ => by simp [select_field]
  | [], .Param _ _ :: _, _, _, hp, _, _, _ => by simp [paramNames] at hp
  | .Param _ _ :: _, [], _, _, hp, _, _, _ => by simp [paramNames] at hp
  | .Param _ _ :: _, .Param _ _ :: _, [], [], _, _, _, _ => by simp [select_field]
  | .Param _ _ :: _, .Param _ _ :: _, [], _ :: _, _, hl, _, _ => by simp at hl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, hl, _, _ => by simp at hl
  | .Param x _ :: ps, .Param x' _ :: ps', _ :: ws, _ :: ws', hp, hl, sel, h => by
    simp only [paramNames, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    rw [select_field] at h ⊢
    by_cases hx : x = sel
    · simp [hx] at h
    · simp only [hx, dite_false] at h ⊢
      exact select_stuck (ps := ps) (vs := ws) hp (by simpa using hl) h

theorem Back.oof {α : Type} {Rk : α → α → Prop} {r : Result α} : Back Rk r .OutOfFuel :=
  ⟨fun h => (nomatch h), fun _ h => (nomatch h)⟩

theorem Back.stuck {α : Type} {Rk : α → α → Prop} {r' : Result α} : Back Rk .Stuck r' :=
  ⟨fun _ => rfl, fun _ _ => .inl rfl⟩

theorem Back.refl {α : Type} (r : Result α) : Back Eq r r :=
  ⟨id, fun v h => .inr ⟨v, h, rfl⟩⟩

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {A A' : Asm} {fuel : Int} {env env' : Env} {a a' : Expr}

theorem Back.bool
    (h : Back (Rel O P N R E T0 S .bool) (fevalA A noGraph O Ps fuel env a)
      (fevalA A' noGraph O P fuel env' a')) :
    Back Eq (feval_boolA A noGraph O Ps fuel env a) (feval_boolA A' noGraph O P fuel env' a') := by
  rw [feval_boolA, feval_boolA]
  rcases Back.cases h with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, r⟩
  · simp only [e2]; exact Back.stuck
  · simp only [e1]; exact Back.oof
  · simp only [e2]; exact Back.stuck
  · simp only [e1, e2]; cases r; exact Back.refl _

theorem Back.int
    (h : Back (Rel O P N R E T0 S .int) (fevalA A noGraph O Ps fuel env a)
      (fevalA A' noGraph O P fuel env' a')) :
    Back Eq (feval_intA A noGraph O Ps fuel env a) (feval_intA A' noGraph O P fuel env' a') := by
  rw [feval_intA, feval_intA]
  rcases Back.cases h with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, r⟩
  · simp only [e2]; exact Back.stuck
  · simp only [e1]; exact Back.oof
  · simp only [e2]; exact Back.stuck
  · simp only [e1, e2]; cases r; exact Back.refl _

theorem Back.string
    (h : Back (Rel O P N R E T0 S (.prim .string)) (fevalA A noGraph O Ps fuel env a)
      (fevalA A' noGraph O P fuel env' a')) :
    Back Eq (feval_stringA A noGraph O Ps fuel env a) (feval_stringA A' noGraph O P fuel env' a') := by
  rw [feval_stringA, feval_stringA]
  rcases Back.cases h with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, r⟩
  · simp only [e2]; exact Back.stuck
  · simp only [e1]; exact Back.oof
  · simp only [e2]; exact Back.stuck
  · simp only [e1, e2]; cases r; exact Back.refl _


theorem Back.set {k : Kind}
    (h : Back (Rel O P N R E T0 S (.set k)) (fevalA A noGraph O Ps fuel env a)
      (fevalA A' noGraph O P fuel env' a')) :
    Back (Rel O P N R E T0 S (.set k)) (feval_setA A noGraph O Ps fuel env a)
      (feval_setA A' noGraph O P fuel env' a') := by
  rw [feval_setA, feval_setA]
  rcases Back.cases h with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, r⟩
  · simp only [e2]; exact Back.stuck
  · simp only [e1]; exact Back.oof
  · simp only [e2]; exact Back.stuck
  · simp only [e1, e2]
    obtain ⟨t, t', xs, xs', rfl, rfl, _, _⟩ := rel_set_inv r
    exact ⟨fun h => (nomatch h), fun _ e => .inr ⟨_, rfl, by cases e; exact r⟩⟩

end

/-! ## Bags in the encoded program -/

section
variable {A : Asm} {O : Oracle} {Q : Program} {N : Names} {inv bi eq : Id} {fuel : Int} {env : Env}

/-- The constructors of the encoder's trees aren't stuck, whatever the fuel. -/
theorem construct_leaf_ns (hN : N.Distinct) (hS : HasSort N inv bi Q) (tps : List Ty) :
    fconstructA A noGraph O Q fuel env N.leaf tps [] ≠ .Stuck := by
  by_cases hf : 0 < fuel
  · rw [construct_leaf hN hS hf]; exact fun h => (nomatch h)
  · cases Q with
    | Program fs cs ss is eqs _ =>
    obtain ⟨_, hsort, hleaf⟩ := hS
    rw [fconstructA]
    simp only [hleaf, hsort]
    rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))]
    exact fun h => (nomatch h)

theorem construct_node_ns (hN : N.Distinct) (hP : HasBags N Q) (hS : HasSort N inv bi Q)
    (tps : List Ty) (vs : List Value) :
    fconstructA A noGraph O Q fuel env N.node tps vs ≠ .Stuck := by
  by_cases hf : 0 < fuel
  · rw [construct_node hN hP hS hf]; exact fun h => (nomatch h)
  · cases Q with
    | Program fs cs ss is eqs _ =>
    obtain ⟨_, hsort, _⟩ := hS
    obtain ⟨_, hnode, _⟩ := hP
    rw [fconstructA]
    simp only [hnode, hsort]
    rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))]
    exact fun h => (nomatch h)

theorem construct_elem_ns (hN : N.Distinct) (hP : HasBags N Q) (hS : HasSort N inv bi Q)
    (tps : List Ty) (k : Value) {n : Int} (hn : 0 ≤ n) :
    fconstructA A noGraph O Q fuel env N.elem tps [k, .IntV n] ≠ .Stuck := by
  by_cases hf : 0 < fuel
  · rw [construct_elem hN hP hS hf env tps k hn]; exact fun h => (nomatch h)
  · cases Q with
    | Program fs cs ss is eqs _ =>
    obtain ⟨_, hsort, _⟩ := hS
    obtain ⟨_, _, helem⟩ := hP
    rw [fconstructA]
    simp only [helem, hsort]
    rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))]
    exact fun h => (nomatch h)

/-- Where the tree that the encoder reads of a bag is stuck, the bag is stuck or isn't of the
datatype of the encoder. -/
theorem operand_back (hW : HasWrap N eq Q) :
    ∀ {e t : Expr}, IsOperand N e t → fevalA A noGraph O Q fuel env t = .Stuck →
      fevalA A noGraph O Q fuel env e = .Stuck ∨
        ∃ v, fevalA A noGraph O Q fuel env e = .Ok v ∧ ∀ tps tv, v ≠ .ADTV N.wrap tps [tv] := by
  intro e t ho
  induction ho with
  | wrapped tps0 t =>
    intro ht
    left
    simp only [fevalA, feval_listA, ht]
  | sel e =>
    intro ht
    cases he : fevalA A noGraph O Q fuel env e with
    | Ok v =>
      refine .inr ⟨v, rfl, ?_⟩
      rintro tps tv rfl
      cases Q with
      | Program fs cs ss is eqs _ =>
      obtain ⟨hwrap, _⟩ := hW
      simp [fevalA, he, hwrap, select_field] at ht
    | Stuck => exact .inl rfl
    | OutOfFuel => simp [fevalA, he] at ht
  | @ite c x y p q _ _ ihx ihy =>
    intro ht
    cases hc : feval_boolA A noGraph O Q fuel env c with
    | Ok b =>
      simp only [fevalA, hc] at ht ⊢
      cases b with
      | true => simp only [dite_true] at ht ⊢; exact ihx ht
      | false => simp only [Bool.false_eq_true, dite_false] at ht ⊢; exact ihy ht
    | Stuck => left; simp only [fevalA, hc]
    | OutOfFuel => simp [fevalA, hc] at ht

/-- Where the tree that the encoder reads of a bag has a value, so has the bag. -/
theorem operand_ok (hW : HasWrap N eq Q) :
    ∀ {e t : Expr}, IsOperand N e t → ∀ {w : Value}, fevalA A noGraph O Q fuel env t = .Ok w →
      ∃ v, fevalA A noGraph O Q fuel env e = .Ok v := by
  intro e t ho
  induction ho with
  | wrapped tps0 t =>
    intro w ht
    simp only [fevalA, feval_listA, ht, construct_wrap hW]
    exact ⟨_, rfl⟩
  | sel e =>
    intro w ht
    cases he : fevalA A noGraph O Q fuel env e with
    | Ok v => exact ⟨v, rfl⟩
    | Stuck => simp [fevalA, he] at ht
    | OutOfFuel => simp [fevalA, he] at ht
  | @ite c x y p q _ _ ihx ihy =>
    intro w ht
    cases hc : feval_boolA A noGraph O Q fuel env c with
    | Ok b =>
      simp only [fevalA, hc] at ht ⊢
      cases b with
      | true => simp only [dite_true] at ht ⊢; exact ihx ht
      | false => simp only [Bool.false_eq_true, dite_false] at ht ⊢; exact ihy ht
    | Stuck => simp [fevalA, hc] at ht
    | OutOfFuel => simp [fevalA, hc] at ht

end

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- The `Back` of a subterm, from its being stuck where its encoding is and `ok_back`. -/
theorem back_of (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S (fun a b => Stops b a) A A') {Te : Nat → Ty → Prop}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u)
    {env env' : Env} (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int}
    (hs : fevalA A' noGraph O P fuel env' e' = .Stuck → fevalA A noGraph O Ps fuel env e = .Stuck) :
    Back (Rel O P N R E T0 S k) (fevalA A noGraph O Ps fuel env e)
      (fevalA A' noGraph O P fuel env' e') :=
  ⟨hs, fun _ hv' => (ok_back hB h0 hSo hF hasms hA h hE hv').elim
    (fun ⟨v, hR, e⟩ => .inr ⟨v, e, hR⟩) .inl⟩

/-- The `Back` of the values of a tuple is that of its list of terms. -/
theorem Back.list {A A' : Asm} {fuel : Int} {env env' : Env} {es es' : List Expr} {ks : List Kind}
    (h : Back (Rel O P N R E T0 S (.tuple ks)) (fevalA A noGraph O Ps fuel env (.Tuple es))
      (fevalA A' noGraph O P fuel env' (.Tuple es'))) :
    Back (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (feval_listA A noGraph O Ps fuel env es) (feval_listA A' noGraph O P fuel env' es') := by
  obtain ⟨h1, h2⟩ := h
  simp only [fevalA] at h1 h2
  refine ⟨fun e => ?_, fun vs' e => ?_⟩
  · rw [e] at h1
    have := h1 rfl
    split at this <;> simp_all
  · rw [e] at h2
    rcases h2 _ rfl with e2 | ⟨v, e2, hR⟩
    · left; split at e2 <;> simp_all
    · split at e2
      · next ws hws => cases e2; exact .inr ⟨ws, hws, hR⟩
      · cases e2
      · cases e2

theorem bind_all_stuck : ∀ {ps : List Id} {vs vs' : List Value}, vs.length = vs'.length →
    bind_all ps vs' = .Stuck → bind_all ps vs = .Stuck
  | [], [], [], _, h => by simp [bind_all] at h
  | [], _ :: _, _, _, _ => by simp [bind_all]
  | _ :: _, [], _, _, _ => by simp [bind_all]
  | [], [], _ :: _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], hl, _ => by simp at hl
  | _ :: ps, _ :: vs, _ :: vs', hl, h => by
    simp only [bind_all] at h ⊢
    split at h
    · cases h
    · next hs => rw [bind_all_stuck (ps := ps) (vs := vs) (by simpa using hl) hs]
    · cases h

theorem bind_all_ok_or_stuck : ∀ (ps : List Id) (vs : List Value),
    (∃ bs, bind_all ps vs = .Ok bs) ∨ bind_all ps vs = .Stuck
  | [], [] => .inl ⟨[], by simp [bind_all]⟩
  | [], _ :: _ => .inr (by simp [bind_all])
  | _ :: _, [] => .inr (by simp [bind_all])
  | p :: ps, v :: vs => by
    rcases bind_all_ok_or_stuck ps vs with ⟨bs, h⟩ | h
    · exact .inl ⟨.Binding p v :: bs, by simp [bind_all, h]⟩
    · exact .inr (by simp [bind_all, h])

theorem call_stuck {A : Asm} {O : Oracle} {Q : Program} {f : Id} {tparams params : List Id}
    {body : Expr} (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel) (tps : List Ty)
    (tenv : List TypeBinding) {vs : List Value} (hbs : bind_all params vs = .Stuck) :
    fcallA A noGraph O Q fuel f tps tenv vs = .Stuck := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [h, hbs]

theorem call_oof {A : Asm} {O : Oracle} {Q : Program} {f : Id} {fuel : Int} (hf : ¬ 0 < fuel)
    (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    fcallA A noGraph O Q fuel f tps tenv vs = .OutOfFuel := by
  rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))]


theorem envAlike_bind {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') (x : Id) {kx : Kind} {w w' : Value}
    (hR : Rel O P N R E T0 S kx w w') :
    EnvAlike O P N R E T0 S Te (fun y => if y = x then some kx else Γ y) (env_bind env x w)
      (env_bind env' x w') := by
  refine ⟨by rw [bind_tys, bind_tys]; exact hE.1, fun y k hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, Option.some.injEq] at hy
    subst hy
    exact ⟨w, w', lookup_bind_self, lookup_bind_self, hR⟩
  · simp only [hyx, ite_false] at hy
    obtain ⟨u, u', h1, h2, hRu⟩ := hE.2 y k hy
    cases env; cases env'
    exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
      by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩

theorem envAlike_bind_none {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') (x : Id) (w' : Value) :
    EnvAlike O P N R E T0 S Te (fun y => if y = x then none else Γ y) env
      (env_bind env' x w') :=
  ⟨by rw [bind_tys]; exact hE.1, bind_none hE.2⟩

variable (O Ps P N R E T0 S) in
/-- The claim of the induction at the fuel `n`: where an encoding with the converse is stuck, the
expression of the input is stuck at the same fuel. -/
def SB (A A' : Asm) (n : Nat) : Prop :=
  ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
    Encodes N S Te true Γ e e' k u → ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
      ∀ fuel : Int, fuel ≤ n → fevalA A' noGraph O P fuel env' e' = .Stuck →
        fevalA A noGraph O Ps fuel env e = .Stuck

/-- The calls of a function and of its encoding, to arguments that relate, given the claim at
less fuel. -/
theorem call_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S (fun a b => Stops b a) A A') {n : Nat}
    (hlt : ∀ m < n, SB O Ps P N R E T0 S A A' m) {f : Id} {Tf : Nat → Ty → Prop}
    {tparams params : List Id} {body body' : Expr} {ks : List Kind} {kb : Kind} {ub : Bool}
    (hFS : FunIn f tparams params body Ps) (hFP : FunIn f tparams params body' P)
    (hEnc : Encodes N S Tf true (fun x => (params.zip ks).lookup x) body body' kb ub)
    {tps tps' : List Ty} {tenv tenv' : List TypeBinding}
    (hT : TysAt O N S.quant Tf T0 (bind_types tparams tps tenv) (bind_types tparams tps' tenv'))
    {vs vs' : List Value} (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
    {fuel : Int} (hfn : fuel ≤ n) :
    Back (Rel O P N R E T0 S kb) (fcallA A noGraph O Ps fuel f tps tenv vs)
      (fcallA A' noGraph O P fuel f tps' tenv' vs') := by
  by_cases hf : 0 < fuel
  · rcases bind_all_ok_or_stuck params vs' with ⟨bs', hbs'⟩ | hbs'
    · obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
      rw [call_fun hFS hf _ _ hbs, call_fun hFP hf _ _ hbs']
      have hE : EnvAlike O P N R E T0 S Tf (fun x => (params.zip ks).lookup x)
          (Env.Env (bind_types tparams tps tenv) bs) (Env.Env (bind_types tparams tps' tenv') bs') :=
        ⟨hT, hl⟩
      exact back_of hB h0 hSo hF hasms hA hEnc hE
        (hlt (fuel - 1).toNat (by omega) hEnc _ _ hE (fuel - 1) (by omega))
    · rw [call_stuck hFP hf _ _ hbs', call_stuck hFS hf _ _
        (bind_all_stuck (rel_tuple_len hR) hbs')]
      exact Back.stuck
  · rw [call_oof hf, call_oof hf]
    exact Back.oof

/-- Where the encoded program is stuck constructing a value, so is the input, given the claim at
less fuel. -/
theorem construct_stuck (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S (fun a b => Stops b a) A A') {n : Nat}
    (hlt : ∀ m < n, SB O Ps P N R E T0 S A A' m) {Te : Nat → Ty → Prop} {u : Bool} {c s : Id}
    {fs : List (Id × Kind)} {Fq Fq' : Id → Option Id} (hc : CtorIn S.invs c s fs Ps Fq)
    (hc' : CtorIn S.invs c s fs P Fq')
    {tps : List Ty} {k : Kind} (hi : ∀ g, S.invs s = some g → InvCall S Te true u g tps k)
    (hnb : noBags N tps = true) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env')) {vs vs' : List Value}
    (hR : Rel O P N R E T0 S k (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
      (.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs')) {fuel : Int}
    (hfn : fuel ≤ n)
    (hv : fconstructA A' noGraph O P fuel env' c (encTys N tps) vs' = .Stuck) :
    fconstructA A noGraph O Ps fuel env c tps vs = .Stuck := by
  rw [construct_eq hc'] at hv
  rw [construct_eq hc]
  cases hI : S.invs s with
  | none => rw [hI] at hv; cases hv
  | some g =>
    rw [hI] at hv
    simp only [] at hv ⊢
    obtain ⟨tps0, hat, Tf, tparams, params, body, body', kb, clb, ub, hkb, hFS, hFP, hEnc, _, hcl, hTb⟩ :=
      inv_body hB hF (hi g hI) hnb hT
    rw [hcl rfl] at hEnc
    have Bc := call_back hB h0 hSo hF hasms hA hlt hFS hFP hEnc hTb (.tupleCons hR .tupleNil) hfn
    have hE1 := (hat.callsEnc hB A' fuel (env_types env') [.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs']).1
    have hE2 := (hat.callsEnc hB A' fuel (env_types env') [.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs']).2
    have hP2 := (hat.calls hB A (.inl rfl) fuel (env_types env) [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs]).2
    rcases Back.cases Bc with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨r, r', e1, e2, hRr⟩
    · rw [e2] at hP2; rw [rl_stuck hP2]; rfl
    · rw [e1] at hE1; rw [rl_oof hE1] at hv; cases hv
    · rw [e2] at hP2; rw [rl_stuck hP2]; rfl
    · subst hkb
      cases hRr with
      | bool b =>
        obtain ⟨w, hw, hew⟩ := hE2.ok e1
        rw [ev_scalar hew rfl] at hw
        rw [hw] at hv
        obtain ⟨w', hw', hew'⟩ := hP2.ok e2
        rw [ev_scalar hew' rfl] at hw'
        rw [hw']
        cases b <;> simp_all [invRes]

variable (O Ps P N R E T0 S) in
/-- The claim for one encoding `e'` of `e`, of the kinds of variables `Γ`. -/
def StuckAt (A A' : Asm) (n : Nat) (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) (e e' : Expr) :
    Prop :=
  ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' → ∀ fuel : Int, fuel ≤ n →
    fevalA A' noGraph O P fuel env' e' = .Stuck → fevalA A noGraph O Ps fuel env e = .Stuck

variable (O Ps P N R E T0 S) in
/-- The claim for each term of a tuple, which the operations that read the terms one by one, as
literals of maps do, need. -/
def EachStuck (A A' : Asm) (n : Nat) (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) :
    List Kind → List Expr → List Expr → Prop
  | k :: ks, x :: xs, x' :: xs' => (∃ u, Encodes N S Te true Γ x x' k u) ∧
      StuckAt O Ps P N R E T0 S A A' n Te Γ x x' ∧ EachStuck A A' n Te Γ ks xs xs'
  | [], [], [] => True
  | _, _, _ => False

/-- Environments that relate, without the variable `x`, which the encoded one binds. -/
theorem envAlike_hide {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') (x : Id) (w : Value) :
    EnvAlike O P N R E T0 S Te (fun y => if y = x then none else Γ y) env
      (env_bind env' x w) :=
  ⟨by rw [bind_tys]; exact hE.1, bind_none hE.2⟩

/-- Where the tree that the encoder reads of a bag is stuck, so is the bag of the input. -/
theorem opnd_stuck (hW : HasWrap N eq P) {A A' : Asm} {fuel : Int} {env env' : Env} {i : Nat}
    {e e' t : Expr} (ho : IsOperand N e' t)
    (hb : Back (Rel O P N R E T0 S (.bag i)) (fevalA A noGraph O Ps fuel env e)
      (fevalA A' noGraph O P fuel env' e'))
    (ht : fevalA A' noGraph O P fuel env' t = .Stuck) :
    feval_bagA A noGraph O Ps fuel env e = .Stuck := by
  rw [feval_bagA]
  rcases operand_back hW ho ht with h | ⟨v, h, hn⟩
  · rw [hb.1 h]
  · rcases hb.2 v h with h | ⟨u, e1, hR⟩
    · rw [h]
    · cases hR; exact absurd rfl (hn _ _)

/-- Where the tree that the encoder reads of a bag has a value, the bag of the input is stuck or
is a bag. -/
theorem opnd_ok (hW : HasWrap N eq P) {A A' : Asm} {fuel : Int} {env env' : Env} {i : Nat}
    {e e' t : Expr} (ho : IsOperand N e' t)
    (hb : Back (Rel O P N R E T0 S (.bag i)) (fevalA A noGraph O Ps fuel env e)
      (fevalA A' noGraph O P fuel env' e'))
    {w : Value} (ht : fevalA A' noGraph O P fuel env' t = .Ok w) :
    feval_bagA A noGraph O Ps fuel env e = .Stuck ∨
      ∃ tb xs, feval_bagA A noGraph O Ps fuel env e = .Ok (.BagV tb xs) := by
  rw [feval_bagA]
  obtain ⟨v, h⟩ := operand_ok hW ho ht
  rcases hb.2 v h with h | ⟨u, e1, hR⟩
  · rw [h]; exact .inl rfl
  · cases hR; rw [e1]; exact .inr ⟨_, _, rfl⟩

/-- The bags of the encoder are never stuck themselves. -/
theorem wrap_stuck (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {A' : Asm} {fuel : Int}
    {env' : Env} {tps : List Ty} {x : Expr}
    (h : fevalA A' noGraph O P fuel env' (.ADT N.wrap tps [x]) = .Stuck) :
    fevalA A' noGraph O P fuel env' x = .Stuck := by
  cases hx : fevalA A' noGraph O P fuel env' x with
  | Stuck => rfl
  | OutOfFuel => simp [fevalA, feval_listA, hx] at h
  | Ok w => simp [fevalA, feval_listA, hx, construct_wrap hB.wrap] at h

theorem leaf_ns (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {A' : Asm} {fuel : Int}
    {env' : Env} {tps : List Ty} :
    fevalA A' noGraph O P fuel env' (.ADT N.leaf tps []) ≠ .Stuck := by
  simp only [fevalA, feval_listA]
  exact construct_leaf_ns hB.names hB.sort _

theorem ite_false_eval {A' : Asm} {Q : Program} {fuel : Int} {env' : Env} {a b : Expr} :
    fevalA A' noGraph O Q fuel env' (.IfExpr (.BooleanLiteral false) a b) =
      fevalA A' noGraph O Q fuel env' b := by
  simp [fevalA, feval_boolA]

/-- Where the encoding of an operation on two bags is stuck, the encoding of one of them is. -/
theorem node_stuck (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {A' : Asm} {fuel : Int}
    {env' : Env} {tps' : List Ty} {j : Int} {x y : Expr}
    (h : fevalA A' noGraph O P fuel env' (.ADT N.node tps' [.IntegerLiteral j, x, y]) = .Stuck) :
    fevalA A' noGraph O P fuel env' x = .Stuck ∨
      ∃ w, fevalA A' noGraph O P fuel env' x = .Ok w ∧ fevalA A' noGraph O P fuel env' y = .Stuck := by
  cases hx : fevalA A' noGraph O P fuel env' x with
  | Stuck => exact .inl rfl
  | OutOfFuel => simp [fevalA, feval_listA, hx] at h
  | Ok w =>
    refine .inr ⟨w, rfl, ?_⟩
    cases hy : fevalA A' noGraph O P fuel env' y with
    | Stuck => rfl
    | OutOfFuel => simp [fevalA, feval_listA, hx, hy] at h
    | Ok z =>
      simp only [fevalA, feval_listA, hx, hy] at h
      exact absurd h (construct_node_ns hB.names hB.bags hB.sort _ _)

/-- Where the encoding of an element of a bag is stuck, so is the element. -/
theorem elem_stuck (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {A' : Asm} {fuel : Int}
    {env' : Env} {tps : List Ty} {x : Expr} {n : Int} (hn : 0 ≤ n)
    (h : fevalA A' noGraph O P fuel env' (.ADT N.elem tps [x, .IntegerLiteral n]) = .Stuck) :
    fevalA A' noGraph O P fuel env' x = .Stuck := by
  cases hx : fevalA A' noGraph O P fuel env' x with
  | Stuck => rfl
  | OutOfFuel => simp [fevalA, feval_listA, hx] at h
  | Ok w =>
    simp only [fevalA, feval_listA, hx] at h
    exact absurd h (construct_elem_ns hB.names hB.bags hB.sort _ _ hn)

/-- The encoder's multiplicity of an element in the tree of a bag isn't stuck, whatever the
fuel. -/
theorem get_ns (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {A' : Asm} {i : Nat}
    {xs : List BagEntry} {t : Value} (henc : Enc O P N (R i) (E i) xs t) {w w' : Value}
    (hw : R i w w') (fuel : Int) (tps : List Ty) (tenv : List TypeBinding) :
    fcallA A' noGraph O P fuel N.get tps tenv [w', t] = .OutOfFuel ∨
      fcallA A' noGraph O P fuel N.get tps tenv [w', t] = .Ok (.IntV (Bags.mult (E i) xs w)) := by
  obtain ⟨d, hd⟩ := henc.2 w w' hw
  have e := get_eval (A := A') hB.sound hB.names hB.bags hd (max fuel (d + 1)) tps tenv (by omega)
  rcases fcall_mono_all (A := A') (G := noGraph) hB.sound (show fuel ≤ max fuel (d + 1) by omega) N.get tps tenv
    [w', t] with h | h
  · exact .inl h
  · exact .inr (h ▸ e)

/-- The claim and `ok_back` for each term of a tuple, whose kinds relate only equal values. -/
theorem each_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S (fun a b => Stops b a) A A') {n : Nat}
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} (hfn : fuel ≤ n) :
    ∀ {ks : List Kind}, (∀ k ∈ ks, ∀ v v', Rel O P N R E T0 S k v v' → v' = v) →
      ∀ {es es' : List Expr}, EachStuck O Ps P N R E T0 S A A' n Te Γ ks es es' →
      ∀ x x', (x, x') ∈ es.zip es' →
        (fevalA A' noGraph O P fuel env' x' = .Stuck → fevalA A noGraph O Ps fuel env x = .Stuck) ∧
        ∀ v, fevalA A' noGraph O P fuel env' x' = .Ok v →
          fevalA A noGraph O Ps fuel env x = .Stuck ∨ fevalA A noGraph O Ps fuel env x = .Ok v
  | [], _, es, es', h => by
    cases es <;> cases es' <;> first | exact (h : False).elim | intro x x' hm; cases hm
  | k :: ks, hk, es, es', h => by
    cases es <;> cases es' <;> try exact (h : False).elim
    rename_i y ys y' ys'
    obtain ⟨⟨_, hy⟩, cy, hys⟩ := h
    intro x x' hm
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · have By := back_of hB h0 hSo hF hasms hA hy hE (cy _ _ hE fuel hfn)
      refine ⟨By.1, fun v hv => ?_⟩
      rcases By.2 v hv with h | ⟨u, h, hR⟩
      · exact .inl h
      · rw [← hk k (by simp) _ _ hR] at h
        exact .inr h
    · exact each_back hB h0 hSo hF hasms hA hE hfn (fun k' hk' => hk k' (by simp [hk'])) hys x x' hm

/-- Where the encoder's test of a multiplicity is stuck, the multiplicity isn't an integer or the
branch that it takes is stuck. -/
theorem gt_ite_stuck {A' : Asm} {Q : Program} {fuel : Int} {env' : Env} {a x y : Expr}
    (h : fevalA A' noGraph O Q fuel env' (.IfExpr (.GreaterThan a (.IntegerLiteral 0)) x y) = .Stuck) :
    feval_intA A' noGraph O Q fuel env' a = .Stuck ∨ ∃ j, feval_intA A' noGraph O Q fuel env' a = .Ok j ∧
      (0 < j ∧ fevalA A' noGraph O Q fuel env' x = .Stuck ∨
        ¬ 0 < j ∧ fevalA A' noGraph O Q fuel env' y = .Stuck) := by
  cases ha : fevalA A' noGraph O Q fuel env' a with
  | Stuck => left; simp only [feval_intA, ha]
  | OutOfFuel => simp [fevalA, feval_boolA, ha] at h
  | Ok v =>
    cases v
    case IntV j =>
      right
      refine ⟨j, by simp only [feval_intA, ha], ?_⟩
      by_cases hj : 0 < j
      · left; refine ⟨hj, ?_⟩
        simpa [fevalA, feval_boolA, ha, arith_lt, hj] using h
      · right; refine ⟨hj, ?_⟩
        simpa [fevalA, feval_boolA, ha, arith_lt, hj] using h
    all_goals (left; simp only [feval_intA, ha])

/-- Where the multiplicity that the encoder gives an element is stuck or negative, the multiplicity
is stuck, or it is positive and stuck or negative where it is evaluated again. -/
theorem gt_ite_int {A' : Asm} {Q : Program} {fuel : Int} {env' : Env} {a x : Expr}
    (h : feval_intA A' noGraph O Q fuel env'
        (.IfExpr (.GreaterThan a (.IntegerLiteral 0)) x (.IntegerLiteral 0)) = .Stuck ∨
      ∃ j, feval_intA A' noGraph O Q fuel env'
        (.IfExpr (.GreaterThan a (.IntegerLiteral 0)) x (.IntegerLiteral 0)) = .Ok j ∧ j < 0) :
    feval_intA A' noGraph O Q fuel env' a = .Stuck ∨ ∃ j, feval_intA A' noGraph O Q fuel env' a = .Ok j ∧
      0 < j ∧ (feval_intA A' noGraph O Q fuel env' x = .Stuck ∨
        ∃ j, feval_intA A' noGraph O Q fuel env' x = .Ok j ∧ j < 0) := by
  cases ha : fevalA A' noGraph O Q fuel env' a with
  | Stuck => left; simp only [feval_intA, ha]
  | OutOfFuel => simp [feval_intA, fevalA, feval_boolA, ha] at h
  | Ok v =>
    cases v
    case IntV j =>
      right
      refine ⟨j, by simp only [feval_intA, ha], ?_⟩
      by_cases hj : 0 < j
      · exact ⟨hj, by simpa [feval_intA, fevalA, feval_boolA, ha, arith_lt, hj] using h⟩
      · simp [feval_intA, fevalA, feval_boolA, ha, arith_lt, hj] at h
    all_goals (left; simp only [feval_intA, ha])

/-- Where the encoding of an element of a bag is stuck, the element is stuck, or its multiplicity
is stuck or negative. -/
theorem elem2_stuck (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) {A' : Asm} {fuel : Int}
    {env' : Env} {tps : List Ty} {x y : Expr}
    (h : fevalA A' noGraph O P fuel env' (.ADT N.elem tps [x, y]) = .Stuck) :
    fevalA A' noGraph O P fuel env' x = .Stuck ∨ ∃ w, fevalA A' noGraph O P fuel env' x = .Ok w ∧
      (feval_intA A' noGraph O P fuel env' y = .Stuck ∨
        ∃ j, feval_intA A' noGraph O P fuel env' y = .Ok j ∧ j < 0) := by
  cases hx : fevalA A' noGraph O P fuel env' x with
  | Stuck => exact .inl rfl
  | OutOfFuel => simp [fevalA, feval_listA, hx] at h
  | Ok w =>
    refine .inr ⟨w, rfl, ?_⟩
    cases hy : fevalA A' noGraph O P fuel env' y with
    | Stuck => left; simp only [feval_intA, hy]
    | OutOfFuel => simp [fevalA, feval_listA, hx, hy] at h
    | Ok z =>
      cases z
      case IntV j =>
        right
        refine ⟨j, by simp only [feval_intA, hy], ?_⟩
        by_cases hj : j < 0
        · exact hj
        · simp only [fevalA, feval_listA, hx, hy] at h
          exact absurd h (construct_elem_ns hB.names hB.bags hB.sort _ _ (by omega))
      all_goals (left; simp only [feval_intA, hy])

/-- What `map_without` gives at some fuel, it gives at more. -/
theorem without_le {O : Oracle} {Q : Program} (hO : O.Sound) {n m : Int} (h : n ≤ m)
    {xs : List MapEntry} {ks : List Value} :
    Inox.Bridge.Le (map_without O Q n xs ks) (map_without O Q m xs ks) :=
  Inox.Bridge.le_map_without hO fun a b => Inox.Bridge.value_eq_mono_all hO h a b

/-- What `map_take` gives at some fuel, it gives at more. -/
theorem take_le {O : Oracle} {Q : Program} (hO : O.Sound) {n m : Int} (h : n ≤ m)
    {xs acc : List MapEntry} {d : Value} {ks : List Value} :
    Inox.Bridge.Le (map_take O Q n acc ks xs d) (map_take O Q m acc ks xs d) :=
  Inox.Bridge.le_map_take hO fun a b => Inox.Bridge.value_eq_mono_all hO h a b

/-- The entries of literals of maps, whose keys and values have the claim, read one by one. -/
theorem entries_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S (fun a b => Stops b a) A A') {n : Nat}
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} (hfn : fuel ≤ n) {kk kv : Kind} :
    ∀ (m : Nat) {ks ks' vs vs' : List Expr},
      EachStuck O Ps P N R E T0 S A A' n Te Γ (List.replicate m kk) ks ks' →
      EachStuck O Ps P N R E T0 S A A' n Te Γ (List.replicate m kv) vs vs' →
      ∀ {acc acc' : List MapEntry},
      Inox.SetOps.Each (Inox.SetOps.EntryRel (fun v' v => Rel O P N R E T0 S kk v v')
        (fun v' v => Rel O P N R E T0 S kv v v')) acc' acc →
      Back (fun xs xs' => Inox.SetOps.Each (Inox.SetOps.EntryRel (fun v' v => Rel O P N R E T0 S kk v v')
          (fun v' v => Rel O P N R E T0 S kv v v')) xs' xs)
        (feval_map_entriesA A noGraph O Ps fuel env acc (List.zipWith ExprPair.ExprPair ks vs))
        (feval_map_entriesA A' noGraph O P fuel env' acc' (List.zipWith ExprPair.ExprPair ks' vs')) := by
  intro m
  induction m with
  | zero =>
    intro ks ks' vs vs' h1 h2 acc acc' h
    cases ks <;> cases ks' <;> try (exfalso; simp [EachStuck] at h1; done)
    simp only [List.zipWith_nil_left, feval_map_entriesA]
    exact ⟨fun e => (nomatch e), fun _ e => .inr ⟨_, rfl, by cases e; exact h⟩⟩
  | succ m ih =>
    intro ks ks' vs vs' h1 h2 acc acc' h
    cases ks <;> cases ks' <;> try exact (h1 : False).elim
    cases vs <;> cases vs' <;> try exact (h2 : False).elim
    rename_i k ks k' ks' v vs v' vs'
    obtain ⟨⟨_, hk⟩, ck, hks⟩ := h1
    obtain ⟨⟨_, hv⟩, cv, hvs⟩ := h2
    simp only [List.zipWith_cons_cons, feval_map_entriesA]
    have Bk := back_of hB h0 hSo hF hasms hA hk hE (ck _ _ hE fuel hfn)
    have Bv := back_of hB h0 hSo hF hasms hA hv hE (cv _ _ hE fuel hfn)
    rcases Back.cases Bk with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨x, x', e1, e2, hRk⟩
    · simp only [e1, e2]; exact Back.stuck
    · simp only [e1]; exact Back.oof
    · simp only [e2]; exact Back.stuck
    simp only [e1, e2]
    rcases Back.cases Bv with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨y, y', e1, e2, hRv⟩
    · simp only [e1, e2]; exact Back.stuck
    · simp only [e1]; exact Back.oof
    · simp only [e2]; exact Back.stuck
    simp only [e1, e2]
    have a : Inox.SetOps.Agree _ (map_put O P fuel acc' x' y') (map_put O Ps fuel acc x y) :=
      Inox.SetOps.map_put_agree (rel_value_eq_agree hB.eqs h0)
      (R' := fun v' v => Rel O P N R E T0 S kv v v') hRk hRv h
    cases e : map_put O P fuel acc' x' y' with
    | Ok z' =>
      rw [e] at a
      obtain ⟨z, e3, hz⟩ := a
      rw [e3]
      exact ih hks hvs hz
    | Stuck =>
      rw [e] at a
      rw [a]
      exact Back.stuck
    | OutOfFuel => exact Back.oof

/-- **Where an encoding with the converse is stuck, the expression of the input is stuck at the
same fuel.** -/
theorem stuck_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S (fun a b => Stops b a) A A') :
    ∀ n, SB O Ps P N R E T0 S A A' n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  suffices h : ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
      {u : Bool}, Encodes N S Te cl Γ e e' k u → cl = true →
        StuckAt O Ps P N R E T0 S A A' n Te Γ e e' ∧
        ∀ es es' ks, e = .Tuple es → e' = .Tuple es' → k = .tuple ks →
          EachStuck O Ps P N R E T0 S A A' n Te Γ ks es es' from by
    intro _ _ _ _ _ _ he; exact (h he rfl).1
  intro Te cl Γ e e' k u h
  induction h with
  | plus ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | minus ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | lt ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | gt ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | le ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | ge ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | times ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | idiv ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | irem ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | imod ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | div ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRb
    exact hv'
  | strConcat ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.string (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Bb := Back.string (back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRb
    exact hv'
  | substr ha hb hc iha ihb ihc =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.string (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Bb := Back.int (back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn))
    have Bc := Back.int (back_of hB h0 hSo hF hasms hA hc hE ((ihc rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRa
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRb
    rcases Back.cases Bc with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vc, vc', e1, e2, hRc⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRc
    exact hv'
  | uminus ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    exact hv'
  | toSigned ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    exact hv'
  | toUnsigned ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRa
    exact hv'
  | strLen ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.string (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRa
    exact hv'
  | not ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.bool (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRa
    exact hv'
  | int | bool | lambda | forall_ | forallUnused | propNot | propImplies | propEquals | propIf | propAndNil | propAndCons | propOrNil | propOrCons | extEquals | extMember | extSubset | bvLit | strLit | andNil | orNil | setEmpty =>
    intro _
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    simp [fevalA, feval_listA, set_insert_all, feval_andA, feval_orA] at hv'
  | var x k hx =>
    intro _
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    obtain ⟨v, v', h1, h2, _⟩ := hE.2 x k hx
    simp [fevalA, h2] at hv'
  | error k =>
    intro _
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    simp [fevalA]
  | frac n d =>
    intro _
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    simp only [fevalA] at hv' ⊢
    exact hv'
  | ite hc ha hb ihc iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bc := Back.bool (back_of hB h0 hSo hF hasms hA hc hE ((ihc rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Bc with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vc, vc', e1, e2, hRc⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRc
    cases vc <;> simp only [dite_true, dite_false, Bool.false_eq_true] at hv' ⊢
    · exact (ihb rfl).1 _ _ hE fuel hfn hv'
    · exact (iha rfl).1 _ _ hE fuel hfn hv'
  | assume hp hb ihp ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bp := Back.bool (back_of hB h0 hSo hF hasms hA hp hE ((ihp rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Bp with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vp, vp', e1, e2, hRp⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRp
    cases vp <;> simp only [dite_true, dite_false, Bool.false_eq_true] at hv' ⊢
    exact (ihb rfl).1 _ _ hE fuel hfn hv'
  | implies ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.bool (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Bb := Back.bool (back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRa
    cases va <;> simp only [dite_true, dite_false, Bool.false_eq_true, reduceCtorEq] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRb
    exact hv'
  | let_ x ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    exact (ihb rfl).1 _ _ (envAlike_bind hE x hRa) fuel hfn hv'
  | andCons ha hr iha ihr =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.bool (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rw [feval_andA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRa
    cases va <;> simp only [dite_true, dite_false, Bool.false_eq_true, reduceCtorEq] at hv' ⊢
    have := (ihr rfl).1 _ _ hE fuel hfn (by simp only [fevalA]; exact hv')
    simpa only [fevalA] using this
  | orCons ha hr iha ihr =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.bool (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rw [feval_orA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    subst hRa
    cases va <;> simp only [dite_true, dite_false, Bool.false_eq_true, reduceCtorEq] at hv' ⊢
    have := (ihr rfl).1 _ _ hE fuel hfn (by simp only [fevalA]; exact hv')
    simpa only [fevalA] using this
  | tupleNil =>
    intro _
    refine ⟨?_, by intro _ _ _ h h' h''; cases h; cases h'; cases h''; trivial⟩
    intro env env' hE fuel hfn hv'
    simp [fevalA, feval_listA] at hv'
  | @tupleCons cl Γ u e e' es es' k ks he hr ihe ihr =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h h' h''; cases h; cases h'; cases h''; exact ⟨⟨u, he⟩, (ihe rfl).1, (ihr rfl).2 _ _ _ rfl rfl rfl⟩⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    have Br := back_of hB h0 hSo hF hasms hA hr hE ((ihr rfl).1 _ _ hE fuel hfn)
    simp only [fevalA, feval_listA] at hv' ⊢
    rcases Back.cases Be with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨ve, ve', e1, e2, hRe⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases (Back.list Br) with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vr, vr', e1, e2, hRr⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    simp at hv'
  | tupleSelect i ht hk iht =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bt := back_of hB h0 hSo hF hasms hA ht hE ((iht rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Bt with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vt, vt', e1, e2, hRt⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hRt rfl
    exact nth_stuck (rel_tuple_len hRt) hv'
  | sel sel he hk ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    rcases Back.cases Be with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, hRe⟩
    · simp only [fevalA, e2]
    · simp only [fevalA, e1, reduceCtorEq] at hv'
    · simp only [fevalA, e2]
    · cases hRe with
      | @adt c _ fs tps _ vs vs' hc hr _ =>
      obtain ⟨hps', hsel'⟩ := sel_eval (hB.ctor _ _ _ hc) e1 sel
      obtain ⟨hps, hsel⟩ := sel_eval (hB.ctorS _ _ _ hc) e2 sel
      rw [hsel'] at hv'
      rw [hsel]
      exact select_stuck (hps.trans hps'.symm) (rel_tuple_len hr) hv'
  | selApp sel he hk ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    rcases Back.cases Be with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, hRe⟩
    · simp only [fevalA, e2]
    · simp only [fevalA, e1, reduceCtorEq] at hv'
    · simp only [fevalA, e2]
    · cases hRe with
      | @app c _ fs _ tps tps' vs vs' hc hr =>
      obtain ⟨hps', hsel'⟩ := sel_eval (hB.pctor _ _ _ hc) e1 sel
      obtain ⟨hps, hsel⟩ := sel_eval (hB.pctorS _ _ _ hc) e2 sel
      rw [hsel'] at hv'
      rw [hsel]
      exact select_stuck (hps.trans hps'.symm) (rel_tuple_len hr) hv'
  | isCtor c he ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Be with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, hRe⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRe
    simp at hv'
  | isCtorApp c he ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Be with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, hRe⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRe
    simp at hv'
  | @propAssume cl Γ u p p' b b' kp k hcl0 hkp hp hb ihp ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have hS := hA hp hkp env env' hE
    simp only [fevalA] at hv' ⊢
    split at hv'
    · next h1 =>
      cases h2 : A.as env p with
      | none => exact absurd h2 (hS.1 h1)
      | some c =>
        cases c
        · rfl
        · exact (ihb rfl).1 _ _ hE fuel hfn hv'
    · next h1 => simp [hS.2 h1]
    · cases hv'
  | @callPoly cl Γ u f is tps ks k es es' hf hts hnb hu0 hcl1 ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ hf
    rw [hcl1 rfl] at hEnc
    have key : ∀ tps : List Ty, ElemTys Te is tps → noBags N tps = true →
        StuckAt O Ps P N R E T0 S A A' n Te Γ (.FunctionInvocation f tps es)
          (.FunctionInvocation f (encTys N tps) es') := by
      intro tps hts hnb env env' hE fuel hfn hv'
      have hr1 := (poly_tys hB.toBaseCore hE.1 hts).1
      have Ba := Back.list (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
      simp only [fevalA] at hv' ⊢
      rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vs, vs', e1, e2, hR⟩
      · simp only [e2]
      · simp only [e1, reduceCtorEq] at hv'
      · simp only [e2]
      simp only [e1, e2] at hv' ⊢
      exact (call_back hB h0 hSo hF hasms hA ihn hFS hFP hEnc
        (.ofAnd hB.sound (hTf _ _ hr1) (hE.1.2.2.1.bind tparams hnb)) hR hfn).1 hv'
    rcases hts with hts | ⟨he, hts, -⟩
    · exact key tps hts hnb
    -- At type arguments whose erasures are of elements, the calls give equivalent values.
    intro env env' hE fuel hfn hv'
    obtain ⟨-, -, -, hC⟩ := hB.erasedFns f he
    have hw' := ((hC A').2.eval fuel env' (encTys N tps) es').1.stuck hv'
    rw [erase_all_enc] at hw'
    exact ((hC A).1.eval fuel env tps es).2.stuck
      (key (erase_all tps) hts (noBags_erase N tps hnb) env env' hE fuel hfn hw')
  | @callAt cl Γ f tps ks k es es' hf ha hnb hcl1 iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.2.2.1 _ _ _ _ hf
    rw [hcl1 rfl] at hEnc
    have Ba := Back.list (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vs, vs', e1, e2, hR⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    exact (call_back hB h0 hSo hF hasms hA ihn hFS hFP hEnc
      (.ofAnd hB.sound (hTf _) (hE.1.2.2.1.bind tparams hnb)) hR hfn).1 hv'
  | @uninterp cl Γ u is f tps ks k es es' hf hts _ hu0 hcl1 ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    obtain ⟨_, hrS, hrP⟩ := poly_tys hB.toBaseCore hE.1 hts
    rw [erase_resolve_erase_all hB.sound] at hrS
    rw [← erase_all_enc, erase_resolve_erase_all hB.sound] at hrP
    have Ba := Back.list (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vs, vs', e1, e2, hR⟩
    · simp only [fevalA, e2]
    · simp only [fevalA, e1, reduceCtorEq] at hv'
    · simp only [fevalA, e2]
    obtain ⟨Tu, params, body, body', hIS, hIP, hEnc, hTu⟩ | ⟨hNS, hNP⟩ := hF.2.1 _ _ _ _ hf
    case inr =>
      by_cases hf0 : 0 < fuel
      · rw [uninterp_none hNS hrS e2 hf0]
      · rw [uninterp_oof e1 hf0] at hv'; cases hv'
    rw [hcl1 rfl] at hEnc
    by_cases hf0 : 0 < fuel
    · rcases bind_all_ok_or_stuck params vs' with ⟨bs', hbs'⟩ | hbs'
      · obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
        rw [uninterp_fun hIP hrP e1 hf0 hbs'] at hv'
        rw [uninterp_fun hIS hrS e2 hf0 hbs]
        exact ihn (fuel - 1).toNat (by omega) hEnc (Env.Env [] bs) (Env.Env [] bs')
          ⟨.of hB.sound hTu.1 hTu.2 (TysRel.nil N), hl⟩ (fuel - 1) (by omega) hv'
      · exact uninterp_stuck hIS hrS e2 hf0 (bind_all_stuck (rel_tuple_len hR) hbs')
    · rw [uninterp_oof e1 hf0] at hv'; cases hv'
  | adt tps tps' hc htps hnb hi ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    subst htps
    have Ba := Back.list (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vs, vs', e1, e2, hR⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    exact construct_stuck hB h0 hSo hF hasms hA ihn (hB.ctorS _ _ _ hc) (hB.ctor _ _ _ hc) hi hnb hE.1
      (Rel.adt hc hR (.inr (tps_enc hB.sound N hE.1.2.2.1 hnb))) hfn hv'
  | adtApp tps tps' hc ha htps hnb hi iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    subst htps
    have Ba := Back.list (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vs, vs', e1, e2, hR⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    exact construct_stuck hB h0 hSo hF hasms hA ihn (hB.pctorS _ _ _ hc) (hB.pctor _ _ _ hc) hi hnb hE.1
      (Rel.app hc hR (tps_enc hB.sound N hE.1.2.2.1 hnb).1 (tps_enc hB.sound N hE.1.2.2.1 hnb).2) hfn hv'
  | app hff hcl1 hf ha ihf iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bf := back_of hB h0 hSo hF hasms hA hf hE ((ihf rfl).1 _ _ hE fuel hfn)
    have Ba := Back.list (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Bf with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨fv, fv', e1, e2, hRf⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vs, vs', e1, e2, hR⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    cases hRf with
    | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks0 k0 tys tys' vars vars' cvs cvs' hp hTc hb
        hr hv1 hv2 =>
      rw [fapplyA_closure] at hv' ⊢
      by_cases hf0 : fuel ≤ 0
      · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv'; cases hv'
      · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv' ⊢
        rcases bind_all_ok_or_stuck (param_ids ps) vs with ⟨bs, hbs⟩ | hbs
        · obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hR hbs
          rw [← hp, hbs''] at hv'
          rw [hbs]
          simp only [] at hv' ⊢
          rw [hcb (hcl1 rfl)] at hb
          exact ihn (fuel - 1).toNat (by omega) hb (Env.Env tys (append_env bs vars))
            (Env.Env tys' (append_env bs'' vars'))
            ⟨by simpa [env_types] using hTc, fun x kx hx => by
              simp only [List.lookup_append] at hx
              simp only [env_vars]
              rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
              · exact hl x _ hz
              · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
                obtain ⟨g1, g2⟩ := hn x hz
                exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩⟩
            (fuel - 1) (by omega) hv'
        · simp only [hbs]
    | const hb _ hp _ _ =>
      obtain ⟨hf0, hbs'⟩ := const_apply_stuck hb hv'
      exact apply_bind_stuck hf0 (bind_all_stuck (rel_tuple_len hR) (by rw [hp]; exact hbs'))
  | eq hn ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨va, va', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vb, vb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [(rel_value_eq_agree hB.eqs h0) _ _ _ _ hRa hRb (by rw [heq]; simp), heq]
    · cases hv'
  | setAdd hn ha he iha ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.set (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sa, sa', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    rcases Back.cases Be with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨ve, ve', e1, e2, hRe⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    simp only [set_elems] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.insert_back hB.sound (rel_value_eq_agree hB.eqs h0) (rel_closure_back hB _) hRe hxs.symm heq]
    · cases hv'
  | member hn he ha ihe iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    have Ba := Back.set (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Be with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨ve, ve', e1, e2, hRe⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sa, sa', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    simp only [set_elems] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.contains_back hB.sound (rel_value_eq_agree hB.eqs h0) hRe hxs.symm (by rw [heq]; simp), heq]
    · cases hv'
  | subset hn ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.set (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Bb := Back.set (back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sa, sa', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sb, sb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨u, u', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.subset_back hB.sound (rel_value_eq_agree hB.eqs h0) hys.symm hxs.symm (by rw [heq]; simp), heq]
    · cases hv'
  | setUnion hn ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.set (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Bb := Back.set (back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sa, sa', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sb, sb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨u, u', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.insert_all_back hB.sound (rel_value_eq_agree hB.eqs h0) (rel_closure_back hB _) hys.symm hxs.symm heq]
    · cases hv'
  | setInter hn ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.set (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Bb := Back.set (back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sa, sa', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sb, sb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨u, u', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.filter_back hB.sound (rel_value_eq_agree hB.eqs h0) hys.symm true hxs.symm heq]
    · cases hv'
  | setDiff hn ha hb iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.set (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    have Bb := Back.set (back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sa, sa', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sb, sb', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨u, u', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.filter_back hB.sound (rel_value_eq_agree hB.eqs h0) hys.symm false hxs.symm heq]
    · cases hv'
  | @setLit cl Γ u k es es' t hn ht ha iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := Back.list (back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn))
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨vs, vs', e1, e2, hR⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.insert_all_back hB.sound (rel_value_eq_agree hB.eqs h0) (rel_closure_back hB _) (rel_rep hR).symm .nil heq]
    · cases hv'
  | mapEmpty hkt hvt hd _ ihd =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bd := back_of hB h0 hSo hF hasms hA hd hE ((ihd rfl).1 _ _ hE fuel hfn)
    simp only [fevalA, feval_map_entriesA] at hv' ⊢
    rcases Back.cases Bd with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨dv, dv', e1, e2, hRd⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    simp at hv'
  | mapApply hn hm hk ihm ihk =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bm := back_of hB h0 hSo hF hasms hA hm hE ((ihm rfl).1 _ _ hE fuel hfn)
    have Bk := back_of hB h0 hSo hF hasms hA hk hE ((ihk rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Bm with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨mv, mv', e1, e2, hRm⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bk with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨kv, kv', e1, e2, hRk⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hxs, hd, _, _⟩ := rel_map_inv hRm
    simp only [] at hv' ⊢
    exact Inox.SetOps.map_get_back hB.sound (rel_value_eq_agree hB.eqs h0) (R' := fun v' v => Rel O P N R E T0 S _ v v') hRk hd
      (hxs.symm.imp fun _ _ h => h.symm) hv'
  | mapUpdated hn hm hk hw ihm ihk ihw =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bm := back_of hB h0 hSo hF hasms hA hm hE ((ihm rfl).1 _ _ hE fuel hfn)
    have Bk := back_of hB h0 hSo hF hasms hA hk hE ((ihk rfl).1 _ _ hE fuel hfn)
    have Bw := back_of hB h0 hSo hF hasms hA hw hE ((ihw rfl).1 _ _ hE fuel hfn)
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Bm with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨mv, mv', e1, e2, hRm⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bk with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨kv, kv', e1, e2, hRk⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bw with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨wv, wv', e1, e2, hRw⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hxs, hd, _, _⟩ := rel_map_inv hRm
    simp only [] at hv' ⊢
    split at hv'
    · cases hv'
    · next heq => rw [Inox.SetOps.map_put_back (rel_value_eq_agree hB.eqs h0) (R' := fun v' v => Rel O P N R E T0 S _ v v') hRk hRw
      (hxs.symm.imp fun _ _ h => h.symm) heq]
    · cases hv'
  | @mapLit cl Γ u kk kv ks ks' vs vs' d d' kt vt hn hkt hvt hks hvs hd _ ihks ihvs ihd =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bd := back_of hB h0 hSo hF hasms hA hd hE ((ihd rfl).1 _ _ hE fuel hfn)
    have Bx := entries_back hB h0 hSo hF hasms hA hE hfn ks.length ((ihks rfl).2 _ _ _ rfl rfl rfl)
      ((ihvs rfl).2 _ _ _ rfl rfl rfl) .nil
    simp only [fevalA] at hv' ⊢
    rcases Back.cases Bx with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨xs, xs', e1, e2, hRx⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bd with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨dv, dv', e1, e2, hRd⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    simp only [e1, e2] at hv' ⊢
    simp at hv'
  | union i hT ha oa hb ob iha ihb | difference i hT ha oa hb ob iha ihb
  | intersection i hT ha oa hb ob iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    rcases node_stuck hB (wrap_stuck hB hv') with hx | ⟨w, hx, hy⟩
    · simp only [fevalA, opnd_stuck hB.wrap oa Ba hx]
    · rcases opnd_ok hB.wrap oa Ba hx with h | ⟨tb, xs, h⟩
      · simp only [fevalA, h]
      · simp only [fevalA, h, opnd_stuck hB.wrap ob Bb hy]
  | add i hT hk hb ob he ihb ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    rcases node_stuck hB (wrap_stuck hB hv') with hx | ⟨w, hx, hy⟩
    · simp only [fevalA, opnd_stuck hB.wrap ob Bb hx]
    · rcases opnd_ok hB.wrap ob Bb hx with h | ⟨tb, xs, h⟩
      · simp only [fevalA, h]
      · simp only [fevalA, h, Be.1 (elem_stuck hB (by decide) hy)]
  | empty i hT hbase hA0 =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    exact absurd (wrap_stuck hB hv') (leaf_ns hB)
  | single i hT hbase hA0 n0 hn hk he ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    have h := wrap_stuck hB hv'
    rw [ite_false_eval] at h
    rcases node_stuck hB h with hx | ⟨w, hx, hy⟩
    · exact absurd hx (leaf_ns hB)
    · simp only [fevalA, feval_bag_entriesA, Be.1 (elem_stuck hB (by omega) hy)]
  | singleZero i hT hbase hA0 n0 hn hk he ihe =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    have h := wrap_stuck hB hv'
    rw [ite_false_eval] at h
    rcases node_stuck hB h with hx | ⟨w, hx, hy⟩
    · exact absurd hx (leaf_ns hB)
    · simp only [fevalA, feval_bag_entriesA, Be.1 (elem_stuck hB (by omega) hy)]
  | @mult cl Γ i T hT e0 e0' b0 b0' b0'' k0 hk he hb ob ihe ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    cases hy : fevalA A' noGraph O P fuel env' e0' with
    | Stuck => simp only [fevalA, Be.1 hy]
    | OutOfFuel => simp [fevalA, feval_listA, hy] at hv'
    | Ok ve' =>
      rcases Be.2 ve' hy with h2 | ⟨ve, h2, hRe⟩
      · simp only [fevalA, h2]
      have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
      simp only [fevalA, hy, feval_listA] at hv'
      cases hx : fevalA A' noGraph O P fuel env' b0'' with
      | Stuck => simp only [fevalA, h2, opnd_stuck hB.wrap ob Bb hx]
      | OutOfFuel => simp [hx] at hv'
      | Ok tv =>
        obtain ⟨vb', hb'⟩ := operand_ok hB.wrap ob hx
        rcases Bb.2 vb' hb' with h3 | ⟨vb, h3, hRb⟩
        · simp only [fevalA, h2, feval_bagA, h3]
        cases hRb with
        | bag _ t xs c args hxs henc hc _ hto =>
        have e4 := operand_eval hB.wrap ob hb'
        rw [hx] at e4
        cases e4
        simp only [hx] at hv'
        rcases get_ns hB henc (rel_bagKind hB.toBaseCore hk hRe) fuel [encTy N T] (env_types env') with
          h4 | h4 <;>
          (rw [h4] at hv'; cases hv')
  | primOp hp ha hk iha =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; subst h; cases hp⟩
    intro env env' hE fuel hfn hv'
    exact Inox.Prim.primOp_stuck hp (each_back hB h0 hSo hF hasms hA hE hfn
      (fun k hk v v' hR => by
        obtain ⟨k0, _, rfl⟩ := List.mem_map.1 hk
        exact (rel_primKind hR).1)
      ((iha rfl).2 _ _ _ rfl rfl rfl)) hv'
  | @singleIf cl Γ i T hT e0 e0' m0 m0' m0'' k0 base A0 hbase hA0 hk he hm hm2 ihe ihm ihm2 =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    have Bm := Back.int (back_of hB h0 hSo hF hasms hA hm hE ((ihm rfl).1 _ _ hE fuel hfn))
    have Bm2 := Back.int (back_of hB h0 hSo hF hasms hA hm2 hE ((ihm2 rfl).1 _ _ hE fuel hfn))
    have h := wrap_stuck hB hv'
    rw [ite_false_eval] at h
    rcases node_stuck hB h with hx | ⟨w, -, hy⟩
    · exact absurd hx (leaf_ns hB)
    simp only [fevalA, feval_bag_entriesA]
    rcases elem2_stuck hB hy with h4 | ⟨w4, h0, h4⟩
    · simp only [Be.1 h4]
    rcases Be.2 _ h0 with h2 | ⟨ve, hve, _⟩
    · simp only [h2]
    simp only [hve]
    rcases gt_ite_int h4 with h1 | ⟨j, h1, hj, h5⟩
    · simp only [Bm.1 h1]
    · rcases Bm.2 j h1 with h3 | ⟨_, h3, rfl⟩
      · simp only [h3]
      rcases h5 with h5 | ⟨j2, h5, h6⟩
      · rw [Bm2.1 h5] at h3; cases h3
      · rcases Bm2.2 j2 h5 with h7 | ⟨_, h7, rfl⟩
        · rw [h7] at h3; cases h3
        · rw [h7] at h3; cases h3; omega
  | @singleLet cl Γ i T hT e0 e0' m0 m0' m0'' k0 base A0 hbase hA0 hk he x hm hm2 ihe ihm ihm2 =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Be := back_of hB h0 hSo hF hasms hA he hE ((ihe rfl).1 _ _ hE fuel hfn)
    cases hy : fevalA A' noGraph O P fuel env' e0' with
    | Stuck => simp only [fevalA, feval_bag_entriesA, Be.1 hy]
    | OutOfFuel => simp [fevalA, hy] at hv'
    | Ok ve' =>
      rcases Be.2 ve' hy with h2 | ⟨ve, hve, hRe⟩
      · simp only [fevalA, feval_bag_entriesA, h2]
      have hEx := envAlike_hide hE x ve'
      have Bm := Back.int (back_of hB h0 hSo hF hasms hA hm hEx ((ihm rfl).1 _ _ hEx fuel hfn))
      have Bm2 := Back.int (back_of hB h0 hSo hF hasms hA hm2 hEx ((ihm2 rfl).1 _ _ hEx fuel hfn))
      rw [fevalA] at hv'
      simp only [hy] at hv'
      have h := wrap_stuck hB hv'
      rw [ite_false_eval] at h
      rcases node_stuck hB h with hx | ⟨w, -, hy⟩
      · exact absurd hx (leaf_ns hB)
      simp only [fevalA, feval_bag_entriesA, hve]
      rcases gt_ite_stuck hy with h1 | ⟨j, h1, ⟨hj, h2⟩ | ⟨hj, h2⟩⟩
      · simp only [Bm.1 h1]
      · rcases Bm.2 j h1 with h3 | ⟨_, h3, rfl⟩
        · simp only [h3]
        rcases elem2_stuck hB h2 with h4 | ⟨w4, -, h4 | ⟨j2, h4, h5⟩⟩
        · simp [fevalA, lookup_bind_self] at h4
        · rw [Bm2.1 h4] at h3; cases h3
        · rcases Bm2.2 j2 h4 with h6 | ⟨_, h6, rfl⟩
          · rw [h6] at h3; cases h3
          · rw [h6] at h3; cases h3; omega
      · exact absurd h2 (leaf_ns hB)
  | @snoc cl Γ i T hT ps e0 e0' m0 m0' b0' k0 base A0 hA0 hk b x y hxb hyb hyx hb he hm ihb ihe
      ihm =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    cases hq : feval_bag_entriesA A noGraph O Ps fuel env [] ps with
    | Stuck => simp only [fevalA, bag_entries_append, hq]
    | OutOfFuel =>
      have hfb : fevalA A noGraph O Ps fuel env (.FiniteBag ps base) = .OutOfFuel := by
        simp only [fevalA, hq]
      cases hb' : fevalA A' noGraph O P fuel env' b0' with
      | Stuck => have h := Bb.1 hb'; rw [hfb] at h; cases h
      | OutOfFuel => simp [fevalA, hb'] at hv'
      | Ok W => rcases Bb.2 W hb' with h | ⟨_, h, _⟩ <;> rw [hfb] at h <;> cases h
    | Ok acc =>
      have hfb : fevalA A noGraph O Ps fuel env (.FiniteBag ps base) =
          .Ok (.BagV (O.resolve (env_types env) base) acc) := by
        simp only [fevalA, hq]
      cases hb' : fevalA A' noGraph O P fuel env' b0' with
      | Stuck => have h := Bb.1 hb'; rw [hfb] at h; cases h
      | OutOfFuel => simp [fevalA, hb'] at hv'
      | Ok W =>
      rcases Bb.2 W hb' with h | ⟨_, h, hRb⟩
      · rw [hfb] at h; cases h
      rw [hfb] at h
      cases h
      have hEb := envAlike_hide hE b W
      have Be := back_of hB h0 hSo hF hasms hA he hEb ((ihe rfl).1 _ _ hEb fuel hfn)
      rw [fevalA] at hv'
      simp only [hb'] at hv'
      simp only [fevalA, bag_entries_append, hq, feval_bag_entriesA]
      cases hy : fevalA A' noGraph O P fuel (env_bind env' b W) e0' with
      | Stuck => simp only [Be.1 hy]
      | OutOfFuel => rw [fevalA] at hv'; simp [hy] at hv'
      | Ok ve' =>
      rcases Be.2 ve' hy with h2 | ⟨ve, hve, hRe⟩
      · simp only [h2]
      have hEx := envAlike_hide hEb x ve'
      have Bm := back_of hB h0 hSo hF hasms hA hm hEx ((ihm rfl).1 _ _ hEx fuel hfn)
      rw [fevalA] at hv'
      simp only [hy] at hv'
      simp only [hve]
      cases hz : fevalA A' noGraph O P fuel (env_bind (env_bind env' b W) x ve') m0' with
      | Stuck => simp only [feval_intA, Bm.1 hz]
      | OutOfFuel => rw [fevalA] at hv'; simp [hz] at hv'
      | Ok vm' =>
      rcases Bm.2 vm' hz with h3 | ⟨vm, hvm, hRm⟩
      · simp only [feval_intA, h3]
      cases hRm with
      | int j =>
      rw [fevalA] at hv'
      simp only [hz] at hv'
      exfalso
      cases hRb with
      | bag _ t xs c args hxs henc hc _ hto =>
      have hR := rel_bagKind hB.toBaseCore hk hRe
      have hS : fevalA A' noGraph O P fuel (env_bind (env_bind (env_bind env' b
          (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])) x ve') y (.IntV j))
          (.ADTSelector (.Variable b) N.tree) = .Ok (.ADTV c [encTy N (T0 i)] args) :=
        operand_eval hB.wrap (.sel _) (by
          simp only [fevalA, lookup_bind_other hyb.symm, lookup_bind_other hxb.symm, lookup_bind_self]
          rfl)
      simp only [setTree] at hv'
      have h := wrap_stuck hB hv'
      rcases node_stuck hB h with h1 | ⟨_, -, h1⟩
      · rcases node_stuck hB h1 with h2 | ⟨_, -, h2⟩
        · rw [hS] at h2; cases h2
        · rcases elem2_stuck hB h2 with h3 | ⟨_, -, h3 | ⟨j3, h3, h4⟩⟩
          · simp [fevalA, lookup_bind_other hyx.symm, lookup_bind_self] at h3
          · simp only [feval_intA, fevalA, feval_listA, hS, lookup_bind_other hyx.symm,
              lookup_bind_self] at h3
            rcases get_ns hB henc hR fuel [A0] (env_types (env_bind (env_bind (env_bind env' b
                (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])) x ve') y (.IntV j)))
              with h5 | h5 <;> (rw [h5] at h3; cases h3)
          · simp only [feval_intA, fevalA, feval_listA, hS, lookup_bind_other hyx.symm,
              lookup_bind_self] at h3
            have h0 := mult_nonneg hxs ve
            rcases get_ns hB henc hR fuel [A0] (env_types (env_bind (env_bind (env_bind env' b
                (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args])) x ve') y (.IntV j)))
              with h5 | h5 <;> rw [h5] at h3 <;> cases h3
            omega
      · rcases gt_ite_stuck h1 with h2 | ⟨j2, h2, ⟨_, h3⟩ | ⟨_, h3⟩⟩
        · simp [feval_intA, fevalA, lookup_bind_self] at h2
        · rcases elem2_stuck hB h3 with h4 | ⟨_, -, h4 | ⟨j3, h4, h5⟩⟩
          · simp [fevalA, lookup_bind_other hyx.symm, lookup_bind_self] at h4
          · simp [feval_intA, fevalA, lookup_bind_self] at h4
          · simp [feval_intA, fevalA, lookup_bind_self] at h4 h2
            omega
        · exact absurd h3 (leaf_ns hB)
  | @mapMerge cl Γ f g kk kv tps m m' a a' b b' hS hl ht hm ha hb ihm iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bm := back_of hB h0 hSo hF hasms hA hm hE ((ihm rfl).1 _ _ hE fuel hfn)
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA, feval_setA, feval_listA] at hv' ⊢
    rcases Back.cases Bm with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sv, sv', e1, e2, hRm⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ := rel_set_inv hRm
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨mv1, mv1', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ := rel_map_inv hRa
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨mv2, mv2', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ := rel_map_inv hRb
    simp only [e1, e2] at hv' ⊢
    obtain ⟨A0, B0, x, y, z, q0, q1, q2, hAB, hxy, hxz, hyz, h01, h02, h12, hFP, hI⟩ :=
      hB.toBaseCore.merge f g hS
    by_cases hpos : ¬ 0 < fuel
    · rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))] at hv'
      cases hv'
    replace hpos : 0 < fuel := by omega
    rw [call_fun hFP hpos _ _ rfl] at hv'
    have hargs : feval_listA A' noGraph O P (fuel - 1)
        (Env.Env (bind_types [A0, B0] tps (env_types env'))
          [.Binding x (.SetV t1' ks'), .Binding y (.MapV kt1' vt1' xs' d1'),
            .Binding z (.MapV kt' vt' ys' d2')])
        [.Variable x, .Variable y, .Variable z] =
        .Ok [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2'] := by
      simp only [feval_listA, fevalA, env_vars, lookup_var, hxy, hxz, hyz,
        dite_true, dite_false, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
    by_cases hpos2 : ¬ 0 < fuel - 1
    · simp only [fevalA, hargs, show fuel - 1 ≤ 0 by omega, dite_true, reduceCtorEq] at hv'
    replace hpos2 : 0 < fuel - 1 := by omega
    rw [uninterp_fun (hI _ (ht O hB.sound T0 _ _ hE.1.weak))
      (by simp only [env_types, resolve_merge_tys hB.sound hAB hl]) hargs hpos2 rfl] at hv'
    simp only [fevalA, feval_setA, env_vars, lookup_var, h01, h02, h12, dite_true,
      dite_false, Ne.symm h01, Ne.symm h02, Ne.symm h12, set_elems] at hv'
    simp only [set_elems]
    have he := rel_value_eq_agree (T0 := T0) (fuel := fuel - 1 - 1) (k := kk) hB.eqs h0
    have aw := Inox.SetOps.map_without_agree hB.sound he
      (R' := fun v' v => Rel O P N R E T0 S kv v v') hks.symm (hys.symm.imp fun _ _ h => h.symm)
    cases hw' : map_without O P (fuel - 1 - 1) ys' ks' with
    | OutOfFuel => simp only [hw', reduceCtorEq] at hv'
    | Stuck =>
      rw [hw'] at aw
      rcases without_le (Q := Ps) hB.sound (show fuel - 1 - 1 ≤ fuel by omega) (xs := ys) (ks := ks)
        with h | h
      · rw [aw] at h; cases h
      · rw [aw] at h; simp only [h]
    | Ok rest' =>
      rw [hw'] at aw
      obtain ⟨rest, hr, hrr⟩ := aw
      have hr2 : map_without O Ps fuel ys ks = .Ok rest := by
        rcases without_le (Q := Ps) hB.sound (show fuel - 1 - 1 ≤ fuel by omega) (xs := ys) (ks := ks)
          with h | h
        · rw [hr] at h; cases h
        · rw [h, hr]
      simp only [hw'] at hv'
      simp only [hr2]
      have at' := Inox.SetOps.map_take_agree hB.sound he
        (R' := fun v' v => Rel O P N R E T0 S kv v v') hd1 (hxs.symm.imp fun _ _ h => h.symm)
        hks.symm hrr
      cases hz' : map_take O P (fuel - 1 - 1) rest' ks' xs' d1' with
      | OutOfFuel => simp only [hz', reduceCtorEq] at hv'
      | Ok zs' => simp only [hz', reduceCtorEq] at hv'
      | Stuck =>
        rw [hz'] at at'
        rcases take_le (Q := Ps) hB.sound (show fuel - 1 - 1 ≤ fuel by omega) (xs := xs) (d := d1)
          (acc := rest) (ks := ks) with h | h
        · rw [at'] at h; cases h
        · rw [at'] at h; simp only [h]

  | @drop cl Γ d i T e e' hS hT0 ht hpf he ih =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bm := back_of hB h0 hSo hF hasms hA he hE ((ih rfl).1 _ _ hE fuel hfn)
    rcases Back.cases Bm with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, hR⟩
    · exact e2
    · simp [fevalA, feval_listA, e1] at hv'
    · exact e2
    exfalso
    have eT := ht O hB.sound T0 _ _ hE.1.weak
    obtain ⟨v'', F, -, hF⟩ := drop_rel hB hS (drop_ty hB hS hT0 eT) hR
    have m1 := Inox.FMono.feval_mono_allA (G := noGraph) (P := P) hB.sound (Asm.Le.refl A')
      (Int.le_max_left fuel F) e' env'
    rw [e1] at m1
    have e1' : fevalA A' noGraph O P (max fuel F) env' e' = .Ok v' := by
      rcases m1 with h | h
      · cases h
      · exact h
    have hmo := Inox.FMono.feval_mono_allA (G := noGraph) (P := P) hB.sound (Asm.Le.refl A')
      (Int.le_max_left fuel F) (.UninterpretedCall d [T] [e']) env'
    rw [hF _ (Int.le_max_right _ _) A' env' [T] [e'] eT (by simp only [feval_listA, e1'])] at hmo
    rw [hv'] at hmo
    rcases hmo with h | h <;> cases h
  | @rebuild cl Γ d ks Ts e e' es' hS hTs hne hpf hl he hes ih =>
    intro hcl
    have hes' : rebuildComps d e' 1 Ts = es' := Expr.Tuple.inj hes
    subst hes'
    subst hcl
    refine ⟨?_, fun es _ _ he => absurd he (hl es)⟩
    intro env env' hE fuel hfn hv'
    have Bm := back_of hB h0 hSo hF hasms hA he hE ((ih rfl).1 _ _ hE fuel hfn)
    rcases Back.cases Bm with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨v, v', e1, e2, hR⟩
    · exact e2
    · obtain ⟨T, Ts', rfl⟩ := List.exists_cons_of_ne_nil hne
      cases T <;> simp [rebuildComps, fevalA, feval_listA, e1] at hv'
    · exact e2
    exfalso
    have hTs' : Inox.Bags.Pairs (RebuildAt S N O T0 (env_types env')) ks Ts := hTs.imp fun {k T} h => by
      rcases T with _ | A
      · exact .inl rfl
      · obtain ⟨i, rfl, hA, ht⟩ := h
        have eT := ht O hB.sound T0 _ _ hE.1.weak
        exact .inr ⟨i, A, rfl, rfl, drop_ty hB hS hA eT, eT⟩
    obtain ⟨v'', F, -, hF⟩ := rebuild_rel hB hS hTs' hR
    have m1 := Inox.FMono.feval_mono_allA (G := noGraph) (P := P) hB.sound (Asm.Le.refl A')
      (Int.le_max_left fuel F) e' env'
    rw [e1] at m1
    have e1' : fevalA A' noGraph O P (max fuel F) env' e' = .Ok v' := by
      rcases m1 with h | h
      · cases h
      · exact h
    have hmo := Inox.FMono.feval_mono_allA (G := noGraph) (P := P) hB.sound (Asm.Le.refl A')
      (Int.le_max_left fuel F) (rebuildTuple d Ts e') env'
    rw [hF _ (Int.le_max_right _ _) A' env' e' rfl e1'] at hmo
    rw [show fevalA A' noGraph O P fuel env' (rebuildTuple d Ts e') = _ from hv'] at hmo
    rcases hmo with h | h <;> cases h
  | @mapMergeOp cl Γ kk kv m m' a a' b b' hm ha hb ihm iha ihb =>
    intro hcl
    subst hcl
    refine ⟨?_, by intro _ _ _ h; cases h⟩
    intro env env' hE fuel hfn hv'
    have Bm := back_of hB h0 hSo hF hasms hA hm hE ((ihm rfl).1 _ _ hE fuel hfn)
    have Ba := back_of hB h0 hSo hF hasms hA ha hE ((iha rfl).1 _ _ hE fuel hfn)
    have Bb := back_of hB h0 hSo hF hasms hA hb hE ((ihb rfl).1 _ _ hE fuel hfn)
    simp only [fevalA, feval_setA] at hv' ⊢
    rcases Back.cases Bm with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨sv, sv', e1, e2, hRm⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ := rel_set_inv hRm
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Ba with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨mv1, mv1', e1, e2, hRa⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ := rel_map_inv hRa
    simp only [e1, e2] at hv' ⊢
    rcases Back.cases Bb with ⟨e1, e2⟩ | e1 | ⟨_, e1, e2⟩ | ⟨mv2, mv2', e1, e2, hRb⟩
    · simp only [e2]
    · simp only [e1, reduceCtorEq] at hv'
    · simp only [e2]
    obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ := rel_map_inv hRb
    simp only [e1, e2] at hv' ⊢
    simp only [set_elems] at hv' ⊢
    have he := rel_value_eq_agree (T0 := T0) (fuel := fuel) (k := kk) hB.eqs h0
    have aw := Inox.SetOps.map_without_agree hB.sound he
      (R' := fun v' v => Rel O P N R E T0 S kv v v') hks.symm (hys.symm.imp fun _ _ h => h.symm)
    cases hw' : map_without O P fuel ys' ks' with
    | OutOfFuel => simp only [hw', reduceCtorEq] at hv'
    | Stuck =>
      rw [hw'] at aw
      rw [show map_without O Ps fuel ys ks = .Stuck from aw]
    | Ok rest' =>
      rw [hw'] at aw
      obtain ⟨rest, hr, hrr⟩ := aw
      simp only [hw'] at hv'
      simp only [hr]
      have at' := Inox.SetOps.map_take_agree hB.sound he
        (R' := fun v' v => Rel O P N R E T0 S kv v v') hd1 (hxs.symm.imp fun _ _ h => h.symm)
        hks.symm hrr
      cases hz' : map_take O P fuel rest' ks' xs' d1' with
      | OutOfFuel => simp only [hz', reduceCtorEq] at hv'
      | Ok zs' => simp only [hz', reduceCtorEq] at hv'
      | Stuck =>
        rw [hz'] at at'
        rw [show map_take O Ps fuel rest ks xs d1 = .Stuck from at']
end

end StuckBack

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- **Where an encoding with the converse ends, the expression of the input ends too**, where its
assumptions stop evaluation where the encoded ones do: at the same fuel, an encoding with a value
comes from an input with a value or stuck (`ok_back`), and one that is stuck from one that is
stuck (`StuckBack.stuck_back`). -/
theorem endsBack (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) : EndsBack O Ps P N R E T0 S := by
  intro A A' hA Te Γ e e' k u h env env' hE n hn
  refine ⟨n, ?_⟩
  cases hr : fevalA A' noGraph O P n env' e' with
  | OutOfFuel => exact absurd hr hn
  | Stuck =>
    rw [StuckBack.stuck_back hB h0 hSo hF hasms hA n.toNat h env env' hE n (by omega) hr]
    exact fun h => (nomatch h)
  | Ok v' =>
    rcases ok_back hB h0 hSo hF hasms hA h hE hr with ⟨v, _, e⟩ | e <;> rw [e] <;>
      exact fun h => (nomatch h)

end

end Inox.AsmConverse
