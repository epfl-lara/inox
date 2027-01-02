/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DropGuards
public import Inox.Joined.SetUnfold
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The typings of applications that the query assumes

The solver assumes the typing of the result of an uninterpreted function, and that of the function, where
it applies it, in the middle of an expression. Such a typing is the call of a function that nothing
defines and that holds of every value (`typingSyms`).

`dropCalls` removes these assumptions from an expression, and those that a variable of a quotient is its own
class, where the expression without them evaluates
what they are typings of (`eagerIn`), or where that is a part of a variable. An expression has the value
that it has without them, if it has one (`dropCalls_ok`): what follows from the value of the expression
without the assumptions follows of the expression.

The solver also has the typing of the variables of a quantifier that fails as the premise of its body.
`dropPrems` removes those assumptions and premises that are typings of variables (`isTyping`), wherever they
are in an expression (`dropPrems_sound`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- Parts of `e` that have values where `e` has one. -/
def eagerParts : Expr → List Expr
  | .Application a es => a :: es
  | .FunctionInvocation _ _ es | .ADT _ _ es => es
  | .ADTSelector a _ | .IsConstructor a _ | .Not a | .UMinus a => [a]
  | .Equals a b | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetUnion a b | .MapApply a b | .Assume a b => [a, b]
  | .MapUpdated a b c => [a, b, c]
  | .IfExpr c _ _ => [c]
  | _ => []

/-- The expression `t` is `e` or evaluated with it (`eagerParts`), at most `n` deep. -/
def eagerIn (t : Expr) : Nat → Expr → Bool
  | 0, e => exprEq 1000 t e
  | n + 1, e => exprEq 1000 t e || (eagerParts e).any (eagerIn t n)

/-- `c` is true whatever the variables `Γ` are, `n` deep: a conjunction of such expressions, a choice between two by
whether a set is empty, as the unfolded typing of a set is, `true`, a call of a function of `ts` at a part of a
variable, or an equality of one with itself. -/
def heldPlain (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) : Nat → Expr → Bool
  | _, .BooleanLiteral b => b
  | _, .FunctionInvocation g [] [t] => ts.contains g && (varPart D Γ [] t).isSome
  | _, .Equals a b => exprEq 1000 a b && (varPart D Γ [] a).any (eqTyCheck D)
  | n + 1, .And es => es.all (heldPlain D Γ ts n)
  | n + 1, .IfExpr (.Equals q (.FiniteSet [] A)) a b =>
    (varPart D Γ [] q).any (fun T => tysEqB [T] [.SetType A] && eqTyCheck D T) && heldPlain D Γ ts n a && heldPlain D Γ ts n b
  | _, _ => false

/-- `c` is `true`, or the call of a function of `ts` at a part of one of the variables `Γ`, or at an expression
that is evaluated with `e`, or says that an expression is its own class: that a function that `own` pairs with it
gives an equal value for it, or is one of the variables `tv`, or is true as `heldPlain` says. -/
def heldCall (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (own : List (Expr × Id)) (tv : List Id) (e : Expr) : Expr → Bool
  | .FunctionInvocation g [] [t] => ts.contains g && ((varPart D Γ [] t).isSome || eagerIn t 10 e)
  | .Equals a (.FunctionInvocation g [] [b]) => own.any fun p => p.2 == g && exprEq 1000 p.1 a && exprEq 1000 p.1 b
  | .BooleanLiteral b => b
  | .Variable y => tv.contains y
  | c => heldPlain D Γ ts 10 c

/-- `e` without the assumptions of `heldCall` and the premises of implications that are such ones, `n` deep,
outside of binders. -/
def dropCalls (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (own : List (Expr × Id)) (tv : List Id) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .Assume a b =>
    let a' := dropCalls D Γ ts own tv n a
    let b' := dropCalls D Γ ts own tv n b
    if (condParts a').all (heldCall D Γ ts own tv b') then b' else .Assume a' b'
  | n + 1, .Implies a b =>
    let a' := dropCalls D Γ ts own tv n a
    let b' := dropCalls D Γ ts own tv n b
    if onlyBool b' && (condParts a').all (heldCall D Γ ts own tv b') then b' else .Implies a' b'
  | n + 1, e => mapParts (dropCalls D Γ ts own tv n) e

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

theorem mapL_ok {f : Expr → Expr}
    (h : ∀ e v, fevalA A G O P n env (f e) = .Ok v → fevalA A G O P n env e = .Ok v) :
    ∀ es vs, feval_listA A G O P n env (es.map f) = .Ok vs → feval_listA A G O P n env es = .Ok vs
  | [], _, hv => hv
  | e :: es, vs, hv => by
    simp only [List.map_cons, feval_listA] at hv ⊢
    cases h1 : fevalA A G O P n env (f e) with
    | Ok v =>
      rw [h1] at hv
      cases h2 : feval_listA A G O P n env (es.map f) with
      | Ok ws => rw [h2] at hv; rw [h _ _ h1, mapL_ok h es _ h2]; exact hv
      | Stuck => rw [h2] at hv; cases hv
      | OutOfFuel => rw [h2] at hv; cases hv
    | Stuck => rw [h1] at hv; cases hv
    | OutOfFuel => rw [h1] at hv; cases hv

theorem bool_ok {f : Expr → Expr}
    (h : ∀ e v, fevalA A G O P n env (f e) = .Ok v → fevalA A G O P n env e = .Ok v) (e : Expr) (b : Bool)
    (hv : feval_boolA A G O P n env (f e) = .Ok b) : feval_boolA A G O P n env e = .Ok b := by
  simp only [feval_boolA] at hv ⊢
  cases h1 : fevalA A G O P n env (f e) with
  | Ok v => rw [h1] at hv; rw [h _ _ h1]; exact hv
  | Stuck => rw [h1] at hv; cases hv
  | OutOfFuel => rw [h1] at hv; cases hv

theorem set_ok {f : Expr → Expr}
    (h : ∀ e v, fevalA A G O P n env (f e) = .Ok v → fevalA A G O P n env e = .Ok v) (e : Expr) {b}
    (hv : feval_setA A G O P n env (f e) = .Ok b) : feval_setA A G O P n env e = .Ok b := by
  simp only [feval_setA] at hv ⊢
  cases h1 : fevalA A G O P n env (f e) with
  | Ok v => rw [h1] at hv; rw [h _ _ h1]; exact hv
  | Stuck => rw [h1] at hv; cases hv
  | OutOfFuel => rw [h1] at hv; cases hv

theorem mapL_and_ok {f : Expr → Expr}
    (h : ∀ e v, fevalA A G O P n env (f e) = .Ok v → fevalA A G O P n env e = .Ok v) :
    ∀ es v, feval_andA A G O P n env (es.map f) = .Ok v → feval_andA A G O P n env es = .Ok v
  | [], _, hv => hv
  | e :: es, v, hv => by
    simp only [List.map_cons, feval_andA] at hv ⊢
    cases h1 : feval_boolA A G O P n env (f e) with
    | Ok b =>
      rw [h1] at hv
      rw [bool_ok h _ _ h1]
      cases b with
      | true => simpa using mapL_and_ok h es v (by simpa using hv)
      | false => exact hv
    | Stuck => rw [h1] at hv; cases hv
    | OutOfFuel => rw [h1] at hv; cases hv

theorem mapL_or_ok {f : Expr → Expr}
    (h : ∀ e v, fevalA A G O P n env (f e) = .Ok v → fevalA A G O P n env e = .Ok v) :
    ∀ es v, feval_orA A G O P n env (es.map f) = .Ok v → feval_orA A G O P n env es = .Ok v
  | [], _, hv => hv
  | e :: es, v, hv => by
    simp only [List.map_cons, feval_orA] at hv ⊢
    cases h1 : feval_boolA A G O P n env (f e) with
    | Ok b =>
      rw [h1] at hv
      rw [bool_ok h _ _ h1]
      cases b with
      | false => simpa using mapL_or_ok h es v (by simpa using hv)
      | true => exact hv
    | Stuck => rw [h1] at hv; cases hv
    | OutOfFuel => rw [h1] at hv; cases hv

/-- An expression has the value of the one with the same operator, where its parts have the values of
that one's. -/
theorem mapParts_ok {f : Expr → Expr}
    (h : ∀ e v, fevalA A G O P n env (f e) = .Ok v → fevalA A G O P n env e = .Ok v) (e : Expr) (v : Value)
    (hv : fevalA A G O P n env (mapParts f e) = .Ok v) : fevalA A G O P n env e = .Ok v := by
  have hb := bool_ok h
  have hl := mapL_ok h
  have hs := @set_ok _ _ _ _ _ _ f h
  cases e
  case And es => simp only [mapParts, fevalA] at hv ⊢; exact mapL_and_ok h es v hv
  case Or es => simp only [mapParts, fevalA] at hv ⊢; exact mapL_or_ok h es v hv
  all_goals first
    | exact hv
    | (simp only [mapParts, fevalA] at hv ⊢
       repeat' split at hv
       all_goals first
         | contradiction
         | (repeat first
              | (rename fevalA _ _ _ _ _ _ (f _) = .Ok _ => h1; replace h1 := h _ _ h1; rw [h1])
              | (rename feval_boolA _ _ _ _ _ _ (f _) = .Ok _ => h1; replace h1 := hb _ _ h1; rw [h1])
              | (rename feval_listA _ _ _ _ _ _ (List.map f _) = .Ok _ => h1; replace h1 := hl _ _ h1; rw [h1])
              | (rename feval_setA _ _ _ _ _ _ (f _) = .Ok _ => h1; replace h1 := hs _ h1; rw [h1])
            simp_all))

/-- The parts `eagerParts` of an expression that has a value have values. -/
theorem eagerParts_ok {e p : Expr} (hp : p ∈ eagerParts e) {v : Value} (hv : fevalA A G O P n env e = .Ok v) :
    ∃ w, fevalA A G O P n env p = .Ok w := by
  have hl : ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P n env es = .Ok vs → ∀ p ∈ es,
      ∃ w, fevalA A G O P n env p = .Ok w := by
    intro es
    induction es with
    | nil => intro _ _ _ hp; cases hp
    | cons e es ih =>
      intro vs h p hp
      simp only [feval_listA] at h
      split at h
      · next v' h1 =>
        split at h
        · next h2 => exact (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, h1⟩) (ih h2 p)
        all_goals cases h
      all_goals cases h
  have hb : ∀ {e : Expr} {b}, feval_boolA A G O P n env e = .Ok b → ∃ w, fevalA A G O P n env e = .Ok w := by
    intro e b h
    simp only [feval_boolA] at h
    split at h
    · exact ⟨_, ‹_›⟩
    all_goals cases h
  have hs : ∀ {e : Expr} {b}, feval_setA A G O P n env e = .Ok b → ∃ w, fevalA A G O P n env e = .Ok w := by
    intro e b h
    simp only [feval_setA] at h
    split at h
    · exact ⟨_, ‹_›⟩
    all_goals cases h
  cases e <;> simp only [eagerParts, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals
    simp only [fevalA] at hv
    repeat' split at hv
    all_goals first
      | (cases hv; done)
      | exact hl ‹_› _ hp
      | (rcases hp with rfl | hp
         · exact ⟨_, ‹_›⟩
         · exact hl ‹_› _ hp)
      | (rcases hp with rfl | rfl | rfl <;> first | exact ⟨_, ‹_›⟩ | exact hb ‹_› | exact hs ‹_›)

/-- What is evaluated with an expression that has a value has one. -/
theorem eagerIn_ok {t : Expr} : ∀ {k : Nat} {e : Expr} {v : Value}, eagerIn t k e = true →
    fevalA A G O P n env e = .Ok v → ∃ w, fevalA A G O P n env t = .Ok w
  | 0, e, v, h, hv => ⟨v, exprEq_eq _ _ _ h ▸ hv⟩
  | k + 1, e, v, h, hv => by
    simp only [eagerIn, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨p, hp, h⟩
    · exact ⟨v, exprEq_eq _ _ _ h ▸ hv⟩
    · obtain ⟨w, hw⟩ := eagerParts_ok hp hv
      exact eagerIn_ok h hw

end

section
variable [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data}

theorem heldPlain_true [G.Reads] (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {m : Int} (hm : 1 ≤ m) : ∀ (n : Nat) (c : Expr), heldPlain D Γ ts n c = true →
      feval G O P m (.Env [] bs) c = .Ok (.BoolV true) := by
  have part : ∀ {t : Expr} {T : Ty}, varPart D Γ [] t = some T →
      ∃ w, feval G O P m (.Env [] bs) t = .Ok w ∧ HasV D w T := fun {t T} hT =>
    let ⟨w, hw, hwT, _⟩ := varPart_eval hD hPD hvs hbs (G := G) (O := O) (K := []) (fun p hp => by cases hp) t hT
    ⟨w, hw m, hwT⟩
  intro n
  induction n with
  | zero =>
    intro c h
    unfold heldPlain at h
    split at h
    · subst h; rw [fevalA]
    · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h.2
      obtain ⟨w, hw, -⟩ := part hT
      rw [fevalA]
      simp only [feval_listA, hw, env_types]
      exact hts _ h.1 w m hm
    · simp only [Bool.and_eq_true] at h
      obtain rfl := exprEq_eq _ _ _ h.1
      obtain ⟨T, hT, hE⟩ := (Option.any_eq_true ..).mp h.2
      obtain ⟨w, hw, hwT⟩ := part hT
      rw [feval_equals_ok hw hw, value_eq_hasV hD hO _ hPD (eqTy_of_check hD hE) hwT hwT]
      simp
    all_goals first | cases h | contradiction
  | succ n ih =>
    intro c h
    unfold heldPlain at h
    split at h
    · subst h; rw [fevalA]
    · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h.2
      obtain ⟨w, hw, -⟩ := part hT
      rw [fevalA]
      simp only [feval_listA, hw, env_types]
      exact hts _ h.1 w m hm
    · simp only [Bool.and_eq_true] at h
      obtain rfl := exprEq_eq _ _ _ h.1
      obtain ⟨T, hT, hE⟩ := (Option.any_eq_true ..).mp h.2
      obtain ⟨w, hw, hwT⟩ := part hT
      rw [feval_equals_ok hw hw, value_eq_hasV hD hO _ hPD (eqTy_of_check hD hE) hwT hwT]
      simp
    · next k es e =>
      cases e
      have hand : ∀ es : List Expr, (∀ c ∈ es, heldPlain D Γ ts n c = true) →
          feval_and G O P m (.Env [] bs) es = .Ok (.BoolV true) := by
        intro es
        induction es with
        | nil => intro _; simp [feval_andA]
        | cons e es ihs =>
          intro h
          simp only [feval_andA, feval_boolA, ih e (h e (.head _)), ihs fun c hc => h c (.tail _ hc)]
          simp
      rw [fevalA]
      exact hand es (List.all_eq_true.mp h)
    · next k q A a b e =>
      cases e
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨T, hT, h1⟩ := (Option.any_eq_true ..).mp h1
      simp only [Bool.and_eq_true] at h1
      obtain ⟨w, hw, hwT⟩ := part hT
      have h0 := tysEqB_eq h1.1
      simp only [List.cons.injEq, and_true] at h0
      subst h0
      have he : feval G O P m (.Env [] bs) (.FiniteSet [] A) = .Ok (.SetV A []) := by
        simp [fevalA, feval_listA, set_insert_all, env_types, resolve_empty hO]
      have he' : HasV D (.SetV A []) (.SetType A) := by
        obtain ⟨B, xs, rfl, -, hA, -⟩ := hasV_set hwT
        simp only [HasV] at hwT
        exact hasV_set_of hA hwT.2.1.2 (by simp)
      have hc := (feval_equals_ok hw he).trans
        (by rw [value_eq_hasV hD hO _ hPD (eqTy_of_check hD h1.2) hwT he'])
      rw [fevalA]
      simp only [feval_boolA, hc]
      split <;> simp_all [ih a h2, ih b h3]
    · cases h

/-- **An expression has the value that it has without the typings that it assumes of applications.** -/
theorem dropCalls_ok [G.Reads] (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {m : Int} (hm : 1 ≤ m) {own : List (Expr × Id)} (hown : ∀ p ∈ own, feval G O P m (.Env [] bs)
      (.Equals p.1 (.FunctionInvocation p.2 [] [p.1])) = .Ok (.BoolV true))
    {tv : List Id} (htv : ∀ y ∈ tv, lookup_var bs y = .Ok (.BoolV true)) : ∀ (k : Nat) (e : Expr) (v : Value),
      feval G O P m (.Env [] bs) (dropCalls D Γ ts own tv k e) = .Ok v → feval G O P m (.Env [] bs) e = .Ok v
  | 0, _, _, h => h
  | k + 1, e, v, h => by
    have ih := dropCalls_ok hO hD hPD hvs hbs hts hm hown htv k
    -- a condition of `heldCall` is true where the expression without it has a value
    have held : ∀ (a : Expr) {b' : Expr} {v : Value},
        (condParts (dropCalls D Γ ts own tv k a)).all (heldCall D Γ ts own tv b') = true →
          feval G O P m (.Env [] bs) b' = .Ok v → feval_bool G O P m (.Env [] bs) a = .Ok true := by
      intro a b' v hc h
      refine bool_ok (f := dropCalls D Γ ts own tv k) ih a true (condParts_true fun c hc' => ?_)
      have hc := List.all_eq_true.mp hc c hc'
      unfold heldCall at hc
      split at hc
      · next g t =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
        obtain ⟨w, hw⟩ : ∃ w, feval G O P m (.Env [] bs) t = .Ok w := by
          rcases hc.2 with h' | h'
          · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h'
            obtain ⟨w, hw, -⟩ := varPart_eval hD hPD hvs hbs (G := G) (O := O) (K := []) (fun p hp => by cases hp) t hT
            exact ⟨w, hw m⟩
          · exact eagerIn_ok h' h
        rw [fevalA]
        simp only [feval_listA, hw, env_types]
        exact hts g hc.1 w m hm
      · next a g b =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨p, hp, ⟨rfl, h1⟩, h2⟩ := hc
        obtain rfl := exprEq_eq _ _ _ h1
        obtain rfl := exprEq_eq _ _ _ h2
        exact hown _ hp
      · subst hc; rw [fevalA]
      · next y =>
        simp only [List.contains_iff_mem] at hc
        simp only [fevalA, env_vars, htv y hc]
      · exact heldPlain_true hO hD hPD hvs hbs hts hm 10 _ hc
    unfold dropCalls at h
    split at h
    · cases ‹_ = 0›
    · next k' a b hk =>
      cases hk
      dsimp only at h
      split at h
      · next hc =>
        rw [fevalA, held a hc h]
        simpa using ih b v h
      · exact mapParts_ok ih (.Assume a b) v h
    · next k' a b hk =>
      cases hk
      dsimp only at h
      split at h
      · next hc =>
        rw [Bool.and_eq_true] at hc
        obtain ⟨c, rfl⟩ := onlyBool_ok hc.1 h
        rw [fevalA, held a hc.2 h]
        simp [feval_boolA, ih b _ h]
      · exact mapParts_ok ih (.Implies a b) v h
    · next k' _ hk =>
      cases (Nat.succ.inj ‹k + 1 = _›)
      exact mapParts_ok ih _ v h

/-- The assumptions and the premises of implications in `e`, `n` deep, outside of binders. -/
def premsIn : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .Assume a b | .Implies a b => a :: (premsIn n a ++ premsIn n b)
    | .Not a => premsIn n a
    | .And es | .Or es => es.flatMap (premsIn n)
    | .IfExpr c a b => premsIn n c ++ premsIn n a ++ premsIn n b
    | _ => []

/-- `e` without the assumptions and the premises of implications that are among `ts`, `n` deep, outside of
binders. -/
def dropIn (ts : List Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .Assume a b =>
    if ts.any (exprEq 1000 a) then dropIn ts n b else .Assume (dropIn ts n a) (dropIn ts n b)
  | n + 1, .Implies a b =>
    let b' := dropIn ts n b
    if onlyBool b' && ts.any (exprEq 1000 a) then b' else .Implies (dropIn ts n a) b'
  | n + 1, e => mapParts (dropIn ts n) e

omit [FunTyping] in
theorem dropIn_ok {ts : List Expr} (hts : ∀ a ∈ ts, feval_boolA A G O P n env a = .Ok true) :
    ∀ (k : Nat) (e : Expr) (v : Value),
      fevalA A G O P n env (dropIn ts k e) = .Ok v → fevalA A G O P n env e = .Ok v
  | 0, _, _, h => h
  | k + 1, e, v, h => by
    have ih := dropIn_ok hts k
    have held : ∀ {a : Expr}, ts.any (exprEq 1000 a) = true → feval_boolA A G O P n env a = .Ok true := by
      intro a ha
      obtain ⟨t, ht, h⟩ := List.any_eq_true.mp ha
      obtain rfl := exprEq_eq _ _ _ h
      exact hts _ ht
    unfold dropIn at h
    split at h
    · cases ‹_ = 0›
    · next k' a b hk =>
      cases hk
      split at h
      · next hc =>
        rw [fevalA, held hc]
        simpa using ih b v h
      · exact mapParts_ok ih (.Assume a b) v h
    · next k' a b hk =>
      cases hk
      dsimp only at h
      split at h
      · next hc =>
        rw [Bool.and_eq_true] at hc
        obtain ⟨c, rfl⟩ := onlyBool_ok hc.1 h
        rw [fevalA, held hc.2]
        simp [feval_boolA, ih b _ h]
      · exact mapParts_ok ih (.Implies a b) v h
    · next k' _ hk =>
      cases (Nat.succ.inj ‹k + 1 = _›)
      exact mapParts_ok ih _ v h

/-- `e` without its assumptions and premises that are typings of the variables `Γ`. -/
def dropPrems (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (iv : Id → Id → Ty → Bool)
    (sd : List (Expr × Id × Id)) (e : Expr) : Expr :=
  dropIn ((premsIn 100 e).filter (isTyping D Γ ts iv (fun _ _ _ => false) sd 10 [] [])) 100 e

/-- An expression has the value that it has without the typings of variables that it assumes. -/
theorem dropPrems_sound [ByResults] [G.Reads] (hO : O.Sound) (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} (hts : ∀ g ∈ ts, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {iv : Id → Id → Ty → Bool} (hiv : InvParts G O P D Γ (lookup_var bs) iv)
    {sd : List (Expr × Id × Id)} (hsd : SetParts D (lookup_var bs) sd) {e : Expr} {v : Value} {B : Int}
    (h : ∀ m, B ≤ m → feval G O P m (.Env [] bs) (dropPrems D Γ ts iv sd e) = .Ok v) :
    ∃ M : Int, ∀ m, M ≤ m → feval G O P m (.Env [] bs) e = .Ok v := by
  obtain ⟨M, hM⟩ := all_eventually (p := fun m a => feval_bool G O P m (.Env [] bs) a = .Ok true)
    ((premsIn 100 e).filter (isTyping D Γ ts iv (fun _ _ _ => false) sd 10 [] [])) fun a ha =>
      isTyping_eval hO hD hF hPD hvs hbs hts hiv (fun _ _ _ h => by cases h) hsd 10 (K := []) (ns := []) (fun p hp => by cases hp)
        (fun _ _ _ he => by cases he)
        (List.mem_filter.mp ha).2
  exact ⟨max M B, fun m hm => dropIn_ok (hM m (le_trans (le_max_left _ _) hm)) 100 e v
    (h m (le_trans (le_max_right _ _) hm))⟩

end

end Inox.Joined
