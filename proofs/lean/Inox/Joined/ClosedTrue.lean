/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Closed propositions that hold

Some assumptions of the input hold of their own, such as the invariant of a datatype called on a
constructor without fields, like `inv(Leaf)` where `inv(t) = if t is Node then … else true`.
`cev` evaluates such expressions: variables, Boolean and integer literals, constructions,
constructor tests, conditionals, assumptions, and calls of the functions of the program, whose
bodies it evaluates. It runs on values up to their type arguments (`AV`). The semantics with no
graph evaluates the expression to the value that `cev` gives, with at least as much fuel
(`cev_sound`). So an expression that `cev` evaluates to `true` without variables holds in every
environment (`closedTrue_holds`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

/-- Values up to their type arguments: Booleans, integers, and constructions with their fields. -/
inductive AV where
  | bool (b : Bool)
  | int (i : Int)
  | adt (c : Id) (fs : List AV)

mutual
/-- The values of the semantics that a value up to its type arguments is. -/
def AV.Rep : AV → Value → Prop
  | .bool b, v => v = .BoolV b
  | .int i, v => v = .IntV i
  | .adt c fs, v => ∃ tps vs, v = .ADTV c tps vs ∧ AV.Reps fs vs
/-- `AV.Rep` field by field. -/
def AV.Reps : List AV → List Value → Prop
  | [], [] => True
  | a :: as, v :: vs => AV.Rep a v ∧ AV.Reps as vs
  | _, _ => False
end

/-- The values of the parameters `ps` given by `as`. -/
def avLookup : List Id → List AV → Id → Option AV
  | p :: ps, a :: as, x => if x = p then some a else avLookup ps as x
  | _, _, _ => none

/-- The value of the expression `e`, where the variables have the values `σ`, with the functions
`fs`, the constructors `cs` and the sorts `ss` of the program, and `n` fuel, which every
subexpression takes one of. -/
def cev (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) :
    Nat → (Id → Option AV) → Expr → Option AV
  | 0, _, _ => none
  | n + 1, σ, e => match e with
    | .Variable x => σ x
    | .BooleanLiteral b => some (.bool b)
    | .IntegerLiteral i => some (.int i)
    | .IsConstructor a c => match cev fs cs ss n σ a with
      | some (.adt d _) => some (.bool (decide (c = d)))
      | _ => none
    | .IfExpr c a d => match cev fs cs ss n σ c with
      | some (.bool b) => if b then cev fs cs ss n σ a else cev fs cs ss n σ d
      | _ => none
    | .Assume p a => match cev fs cs ss n σ p with
      | some (.bool true) => cev fs cs ss n σ a
      | _ => none
    | .FunctionInvocation f _ args => match args.mapM (cev fs cs ss n σ) with
      | some avs => match lookup_fun fs f with
        | .Ok (.FunDef _ _ ps _ _ body) =>
          if ps.length = avs.length then cev fs cs ss n (avLookup ps avs) body else none
        | _ => none
      | none => none
    | .ADT c _ args => match args.mapM (cev fs cs ss n σ) with
      | some avs => match lookup_ctor cs c with
        | .Ok (.Constructor _ s _) => match lookup_sort ss s with
          | .Ok (.Sort _ _ none _) => some (.adt c avs)
          | .Ok (.Sort _ _ (some i) _) => match lookup_fun fs i with
            | .Ok (.FunDef _ _ [p] _ _ body) =>
              match cev fs cs ss n (avLookup [p] [.adt c avs]) body with
              | some (.bool true) => some (.adt c avs)
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | none => none
    | _ => none

/-- The closed expressions that `cev` evaluates to `true`, with the program of the input. -/
def closedTrue (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (e : Expr) : Bool :=
  match cev fs cs ss 1000 (fun _ => none) e with
  | some (.bool true) => true
  | _ => false

section Sound

variable {A : Asm} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}

theorem avLookup_bind : ∀ {ps : List Id} {as : List AV} {vs : List Value} {bs : List Binding},
    AV.Reps as vs → bind_all ps vs = .Ok bs → ∀ x a, avLookup ps as x = some a →
      ∃ v, AV.Rep a v ∧ lookup_var bs x = .Ok v
  | [], _, _, _, _, _, x, a, h => by simp [avLookup] at h
  | p :: ps, [], _, _, _, _, x, a, h => by simp [avLookup] at h
  | p :: ps, a0 :: as, [], _, hr, _, _, _, _ => by simp [AV.Reps] at hr
  | p :: ps, a0 :: as, v :: vs, bs, hr, hb, x, a, h => by
    simp only [AV.Reps] at hr
    simp only [bind_all] at hb
    split at hb
    · next bs' hbs =>
      cases hb
      simp only [avLookup] at h
      by_cases hx : x = p
      · subst hx
        simp only [↓reduceIte] at h
        cases h
        exact ⟨v, hr.1, by simp [lookup_var]⟩
      · simp only [hx, ↓reduceIte] at h
        obtain ⟨w, hw, hl⟩ := avLookup_bind hr.2 hbs x a h
        exact ⟨w, hw, by simp [lookup_var, hx, hl]⟩
    · cases hb
    · cases hb

theorem reps_length : ∀ {as : List AV} {vs : List Value}, AV.Reps as vs → as.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [AV.Reps] at h; simp [reps_length h.2]
  | [], _ :: _, h => by simp [AV.Reps] at h
  | _ :: _, [], h => by simp [AV.Reps] at h

theorem bind_all_ok_of_length : ∀ {ps : List Id} {vs : List Value}, ps.length = vs.length →
    ∃ bs, bind_all ps vs = .Ok bs
  | [], [], _ => ⟨[], rfl⟩
  | p :: ps, v :: vs, h => by
    obtain ⟨bs, hb⟩ := bind_all_ok_of_length (ps := ps) (vs := vs) (by simpa using h)
    exact ⟨Binding.Binding p v :: bs, by simp [bind_all, hb]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The semantics with no graph evaluates an expression to the value that `cev` gives it, with at
least as much fuel, where the variables have the values that `σ` gives them. -/
theorem cev_sound : ∀ (n : Nat) (σ : Id → Option AV) (env : Env) (e : Expr) (a : AV) (F : Int),
    (∀ x a, σ x = some a → ∃ v, AV.Rep a v ∧ lookup_var (env_vars env) x = .Ok v) →
    cev fs cs ss n σ e = some a → (n : Int) ≤ F →
    ∃ v, AV.Rep a v ∧ fevalA A noGraph O (.Program fs cs ss is eqm ft) F env e = .Ok v := by
  intro n
  induction n with
  | zero => intro σ env e a F _ h; simp [cev] at h
  | succ n ih =>
    intro σ env e a F hσ h hF
    have hF' : (n : Int) ≤ F := by omega
    have hpos : ¬ F ≤ 0 := by omega
    -- the arguments of calls and constructions
    have hargs : ∀ (args : List Expr) (avs : List AV), args.mapM (cev fs cs ss n σ) = some avs →
        ∃ vs, AV.Reps avs vs ∧ feval_listA A noGraph O (.Program fs cs ss is eqm ft) F env args = .Ok vs := by
      intro args
      induction args with
      | nil => intro avs h; simp at h; subst h; exact ⟨[], trivial, by simp [feval_listA]⟩
      | cons x xs ihs =>
        intro avs h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
        obtain ⟨a1, h1, as, h2, rfl⟩ := h
        obtain ⟨v1, r1, e1⟩ := ih σ env x a1 F hσ h1 hF'
        obtain ⟨vs, rs, es⟩ := ihs as h2
        exact ⟨v1 :: vs, ⟨r1, rs⟩, by rw [feval_listA, e1]; simp only [es]⟩
    -- a call of a function of the program on values
    have hcall : ∀ (f : Id) (tps : List Ty) (avs : List AV) (vs : List Value) (b : AV),
        AV.Reps avs vs →
        (match lookup_fun fs f with
          | .Ok (.FunDef _ _ ps _ _ body) =>
            if ps.length = avs.length then cev fs cs ss n (avLookup ps avs) body else none
          | _ => none) = some b →
        ∃ v, AV.Rep b v ∧ fcallA A noGraph O (.Program fs cs ss is eqm ft) F f tps (env_types env) vs = .Ok v := by
      intro f tps avs vs b hr h
      split at h
      · next f0 tparams ps ptys res body hf =>
        split at h
        · next hl =>
          obtain ⟨bs, hbs⟩ := bind_all_ok_of_length (ps := ps) (vs := vs) (by rw [hl, reps_length hr])
          obtain ⟨v, rv, ev⟩ := ih (avLookup ps avs) (Env.Env (bind_types tparams tps (env_types env)) bs)
            body b (F - 1) (fun x a hx => avLookup_bind hr hbs x a hx) h (by omega)
          refine ⟨v, rv, ?_⟩
          rw [fcallA]
          simp only [hpos, ↓reduceDIte, hf, hbs, ev]
        · cases h
      · cases h
    unfold cev at h
    split at h
    · -- a variable
      obtain ⟨v, rv, lv⟩ := hσ _ _ h
      exact ⟨v, rv, by rw [fevalA]; exact lv⟩
    · cases h; exact ⟨_, rfl, by rw [fevalA]⟩
    · cases h; exact ⟨_, rfl, by rw [fevalA]⟩
    · -- a test of the constructor
      next a0 c =>
      split at h
      · next d fs0 hd =>
        cases h
        obtain ⟨v, ⟨tps, vs, rfl, -⟩, ev⟩ := ih σ env a0 _ F hσ hd hF'
        exact ⟨_, rfl, by rw [fevalA, ev]⟩
      · cases h
    · -- a conditional
      next c a0 d =>
      split at h
      · next b hc =>
        obtain ⟨v, rv, ev⟩ := ih σ env c _ F hσ hc hF'
        simp only [AV.Rep] at rv
        subst rv
        have hb : feval_boolA A noGraph O (.Program fs cs ss is eqm ft) F env c = .Ok b := by
          rw [feval_boolA, ev]
        cases b
        · obtain ⟨w, rw', ew⟩ := ih σ env d _ F hσ h hF'
          exact ⟨w, rw', by rw [fevalA, hb]; simpa using ew⟩
        · obtain ⟨w, rw', ew⟩ := ih σ env a0 _ F hσ h hF'
          exact ⟨w, rw', by rw [fevalA, hb]; simpa using ew⟩
      · cases h
    · -- an assumption
      next p a0 =>
      split at h
      · next hp =>
        obtain ⟨v, rv, ev⟩ := ih σ env p _ F hσ hp hF'
        simp only [AV.Rep] at rv
        subst rv
        have hb : feval_boolA A noGraph O (.Program fs cs ss is eqm ft) F env p = .Ok true := by
          rw [feval_boolA, ev]
        obtain ⟨w, rw', ew⟩ := ih σ env a0 _ F hσ h hF'
        exact ⟨w, rw', by rw [fevalA, hb]; simpa using ew⟩
      · cases h
    · -- a call
      next f tps args =>
      split at h
      · next avs hav =>
        obtain ⟨vs, rs, es⟩ := hargs args avs hav
        obtain ⟨v, rv, ev⟩ := hcall f tps avs vs a rs h
        exact ⟨v, rv, by rw [fevalA, es]; exact ev⟩
      · cases h
    · -- a construction, whose invariant holds
      next c tps args =>
      split at h
      · next avs hav =>
        obtain ⟨vs, rs, es⟩ := hargs args avs hav
        have hval : AV.Rep (.adt c avs)
            (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := ⟨_, vs, rfl, rs⟩
        split at h
        · next k0 s fields hk =>
          split at h
          · next t tparams eq hs =>
            cases h
            refine ⟨_, hval, ?_⟩
            rw [fevalA, es]
            simp only [fconstructA, hk, hs]
          · next t tparams i eq hs =>
            split at h
            · next f0 tparams' p ptys res body hf =>
              split at h
              · next hb =>
                cases h
                obtain ⟨w, rw', ew⟩ := hcall i tps [.adt c avs]
                  [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] (.bool true)
                  ⟨hval, trivial⟩ (by rw [hf]; simp only [List.length_singleton]; exact hb)
                simp only [AV.Rep] at rw'
                subst rw'
                refine ⟨_, hval, ?_⟩
                rw [fevalA, es]
                simp only [fconstructA, hk, hs, ew]
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-- A closed expression that `cev` evaluates to `true` holds in every environment, with no graph,
in the program of its functions, constructors and sorts. -/
theorem closedTrue_holds {e : Expr} (h : closedTrue fs cs ss e = true) (env : Env) :
    ∃ m, ftruth noGraph O (.Program fs cs ss is eqm ft) m env e = .Ok true := by
  unfold closedTrue at h
  split at h
  · next he =>
    obtain ⟨v, rv, ev⟩ := cev_sound (O := O)
      (is := is) (eqm := eqm) (ft := ft) 1000 (fun _ => none) env e _ 1000
      (fun _ _ h => by cases h) he (Int.le_refl _)
    simp only [AV.Rep] at rv
    subst rv
    exact ⟨1000, ftruth_of_bool ev⟩
  · cases h

end Sound

end Inox.Joined
