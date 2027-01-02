/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Steps
public import Inox.Quotient.Transport
public import Inox.Quotient.Contract
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation can't tell related values apart

Two evaluations of an expression that `J` checks, in related environments, have related results,
with the same truth (`fundamental`). They may have different graphs: `Calls` asks that these have
related results for related arguments. It says nothing of the functions that neither graph
answers and that no law is assumed of, whose bodies are checked and unfolded. No measure is
needed, and the results may need different fuels.

`Rules.Ok` states what the rules of the check must satisfy.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono

section
variable (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
  (Te : List TypeBinding → List TypeBinding → Prop)

/-- The question whether the values `xs` have the types of the parameters `ps` of a quantifier. -/
abbrev typedQ (env : Env) (ps : List Param) (xs : List Value) : Question :=
  .params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) xs ps

/-- Whether they do. -/
abbrev typedA (env : Env) (ps : List Param) (xs : List Value) : Bool :=
  O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) xs ps

/-- The template `t`, with holes of the types `Ts`, has related values of the type `U` for related
values of its holes: where it has one for the first values, it has one for the others. -/
def ExpLaw (t : Tm) (Ts : List ST) (U : ST) : Prop :=
  ∀ (h h' : Nat → Option Value) v,
    (∀ i x, h i = some x → ∃ T y, Ts[i]? = some T ∧ h' i = some y ∧ R D O P Rep Te T x y) →
      t.den P (semHolds O P) h [] = some v →
        ∃ w, t.den P (semAll O P) h' [] = some w ∧ R D O P Rep Te U v w

/-- Equivalent code has equivalent results (`Coded`), in a check that relies on it (`Rules.Cls`). -/
abbrev Rules.Coded : Prop := D.Cls ∧ Inox.Quotient.Coded O P Rep

/-- The values `xs` are related to themselves or, where equivalent code has equivalent results, of the
classes of values that are. -/
abbrev Near (Ts : List ST) (xs : List Value) : Prop :=
  ∃ us, Classes.Sames xs us ∧ (us = xs ∨ D.Coded O P Rep) ∧ RL D O P Rep Te Ts us us

/-- What the rules of the check must satisfy. -/
structure Rules.Ok : Prop where
  /-- Where there are quantifiers, no function gets stuck, as the instances that do wouldn't
  count. -/
  total : ∀ {tys Γ ps Ts}, D.Bnd tys Γ ps Ts → partialFns P = false
  /-- The equivalence of a quotient holds of representations that can't be told apart. -/
  rept : ∀ {g θ T x y}, D.RepT g θ T → R D O P Rep Te T x y → RepR O P Rep g θ x y
  /-- Related type environments give type arguments the same types. -/
  tag : ∀ {tys tys' tps}, Te tys tys' → tag O tys tps = tag O tys' tps
  bind : ∀ {tys tys' xs tps}, Te tys tys' → Te (bind_types xs tps tys) (bind_types xs tps tys')
  /-- The bodies of the functions are checked. -/
  body : ∀ {f tys Ts U g tparams params ptypes r body}, D.Body f tys Ts U →
    lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
      Ts.length = params.length ∧ J D O P tys (params.zip Ts) body U
  /-- The interpretations of the uninterpreted functions are related to themselves, as the closures that
  they are: their bodies are checked, or have related results on related arguments (`D.Fn`). -/
  interp : ∀ {f θ Ts U i}, D.Int f θ Ts U → lookup_interpretation (interps P) f θ = .Ok i →
    ¬ D.Opaque ∧ R D O P Rep Te (.fn Ts U) (Inox.Joined.interpClo i) (Inox.Joined.interpClo i)
  /-- A quantifier is over the same values in related environments, and these are of the types
  that the check gives to its parameters, or of the classes of such values where equivalent code
  has equivalent results. -/
  bnd : ∀ {tys Γ ps Ts tys' vs vs' xs}, D.Bnd tys Γ ps Ts → Te tys tys' →
    EnvR D O P Rep Te Γ vs vs' →
      (O.WFC (typedQ P (.Env tys vs) ps xs) ↔ O.WFC (typedQ P (.Env tys' vs') ps xs)) ∧
      typedA O P (.Env tys vs) ps xs = typedA O P (.Env tys' vs') ps xs ∧
      ((O.WFC (typedQ P (.Env tys vs) ps xs) → typedA O P (.Env tys vs) ps xs = true) →
        Near D O P Rep Te Ts xs)
  /-- Extensional equality has the same answer on related values. -/
  ext : ∀ {T a a' b b'}, D.Ext T → R D O P Rep Te T a a' → R D O P Rep Te T b b' →
    O.Det (.ext_equal P a b) (O.ext_equal P a b) ∨ O.WFC (.ext_equal P a b) →
      (O.Det (.ext_equal P a' b') (O.ext_equal P a' b') ∨ O.WFC (.ext_equal P a' b')) ∧
        O.ext_equal P a b = O.ext_equal P a' b'
  /-- The templates satisfy their laws. -/
  exp : ∀ {t Ts U}, D.Exp t Ts U → ExpLaw D O P Rep Te t Ts U
  /-- The templates select no representation of a quotient. -/
  expSel : ∀ {t Ts U}, D.Exp t Ts U → ∀ s, t.HasSel s → ¬ IsRep P s

/-- The calls of `f`, of a type that `E` gives it, have related results at related type arguments
and on related arguments. -/
def Dir (E : Id → List TypeBinding → List ST → ST → Prop) (G G' : Graph) (f : Id) : Prop :=
  ∀ {n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body},
    lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
    E f (bind_types tparams tps tys) Ts U → Te (bind_types tparams tps tys) (bind_types tparams tps' tys') → RL D O P Rep Te Ts vs vs' →
    fcall G O P n f tps tys vs = .Ok v →
      ∃ w, Ev (fun m => fcall G' O P m f tps' tys' vs') w ∧ R D O P Rep Te U v w

/-- The functions that satisfy a law, and those that a graph answers, have related results on
related arguments, and the read functions read representations of the same class. -/
structure Calls (G G' : Graph) : Prop where
  /-- Equivalent code has equivalent results with the graphs, where it has in the program. -/
  code : D.Coded O P Rep → CodeOk G O P ∧ CodeOk G' O P
  law : ∀ f, Dir D O P Rep Te D.Law G G' f
  body : ∀ f, Dir D O P Rep Te D.Body G G' f ∨ (G f = none ∧ G' f = none)
  ctor : ∀ {c tps tys vars g Ts xs ys n v}, D.CLaw c (tag O tys tps) g Ts →
    RL D O P Rep Te Ts xs ys → fconstruct G O P n (.Env tys vars) c tps xs = .Ok v →
      RepR O P Rep g (tag O tys tps) (.ADTV c (tag O tys tps) xs) (.ADTV c (tag O tys tps) ys)
  /-- The invariants of the values that templates build hold in the program itself. -/
  con : ∀ {c tps tys vars xs n v}, D.Con c (tag O tys tps) →
    fconstruct G O P n (.Env tys vars) c tps xs = .Ok v → InvHolds O P c (tag O tys tps) xs
  /-- The values whose invariants hold are built. -/
  build : ∀ {c tps tys vars xs}, D.Con c (tag O tys tps) → InvAll O P c (tag O tys tps) xs →
    Ev (fun m => fconstruct G' O P m (.Env tys vars) c tps xs) (.ADTV c (tag O tys tps) xs)
  /-- The invariants of the values that checked code builds hold in the program itself, when they
  do where the second graph is read, or when those of the first graph hold of related values. -/
  inv : ((∀ {T a b}, R D O P Rep Te T a b → R D O P Rep Te T a a) ∧ (∀ tys, Te tys tys) ∧
      ∀ {c tps tys vars xs n v}, fconstruct G' O P n (.Env tys vars) c tps xs = .Ok v →
        InvHolds O P c (tag O tys tps) xs) ∨
    ∀ {c s tps tys vars xs ys n v}, InvOk D P tys c tps (.raw s (tag O tys tps)) →
      R D O P Rep Te (.raw s (tag O tys tps)) (.ADTV c (tag O tys tps) xs)
        (.ADTV c (tag O tys tps) ys) → fconstruct G O P n (.Env tys vars) c tps xs = .Ok v →
          InvHolds O P c (tag O tys tps) xs ∧ InvHolds O P c (tag O tys tps) ys
  /-- The function values that are related to themselves whatever their code, and those that a graph
  answers, have related results on related arguments. -/
  app : ¬ D.Opaque → ∀ {Ts U f f' vs vs' n v},
    (D.Fn Ts U f ∧ f' = f) ∨ G.app f ≠ none ∨ G'.app f' ≠ none →
    R D O P Rep Te (.fn Ts U) f f' → RL D O P Rep Te Ts vs vs' → fapply G O P n f vs = .Ok v →
      ∃ w, Ev (fun m => fapply G' O P m f' vs') w ∧ R D O P Rep Te U v w
  /-- The graphs answer the uninterpreted functions as the closures of their interpretations. -/
  unint : Unints P G ∧ Unints P G'
  /-- Closures capture values that are related where the values of the environment are. -/
  clo : ∀ ps b e e', ∃ r r' : Value → Value, G.clo (.ClosureV ps b e) = mapCaps r (.ClosureV ps b e) ∧
    G'.clo (.ClosureV ps b e') = mapCaps r' (.ClosureV ps b e') ∧
      ∀ T v w, R D O P Rep Te T v w → R D O P Rep Te T (r v) (r' w)
  read : ∀ {f sel s g θ a b n tps tys tps' tys' x}, readFn P f = some sel → RepSel P s sel g →
    R D O P Rep Te (.sh (.adt s θ)) a b → fcall G O P n f tps tys [a] = .Ok x →
      ∃ y, Ev (fun m => fcall G' O P m f tps' tys' [b]) y ∧ RepR O P Rep g θ x y
  /-- The graphs read the representations of related values of a quotient as related ones. -/
  sel : ∀ {sel s g θ a b x}, RepSel P s sel g → R D O P Rep Te (.sh (.adt s θ)) a b →
    G.select P sel a = .Ok x → ∃ y, G'.select P sel b = .Ok y ∧ RepR O P Rep g θ x y
  /-- They answer no selection of a field that is no representation of a quotient. -/
  nonrep : ∀ {sel}, ¬ IsRep P sel → G.sel sel = none ∧ G'.sel sel = none
  /-- They read the fields of the values of the other sorts as the selections do. -/
  plain : ∀ {sel c tps vs}, sort_equality P c = none →
    G.select P sel (.ADTV c tps vs) = selectField P (.ADTV c tps vs) sel ∧
      G'.select P sel (.ADTV c tps vs) = selectField P (.ADTV c tps vs) sel

/-- The quantifiers and the assumptions that are checked have the truth that `A` gives them in
related environments. -/
structure Truths (A : Asm) (G' : Graph) : Prop where
  fa : ∀ {tys Γ ps b tys' vs vs' r}, J D O P tys Γ (.Forall ps b) .prop → Te tys tys' →
    EnvR D O P Rep Te Γ vs vs' → A.fa (.Env tys vs) ps b = some r →
      (asmC G' O P).fa (.Env tys' vs') ps b = some r
  as : ∀ {tys Γ p T tys' vs vs' r}, J D O P tys Γ p T → T.Truthy → Te tys tys' →
    EnvR D O P Rep Te Γ vs vs' → A.as (.Env tys vs) p = some r →
      (asmC G' O P).as (.Env tys' vs') p = some r

/-- Two evaluations of the checked expressions are related, the first with the fuel `n`. -/
def Fund (A : Asm) (G G' : Graph) (n : Int) : Prop :=
  ∀ {tys Γ e T tys' vs vs'}, J D O P tys Γ e T → Te tys tys' → EnvR D O P Rep Te Γ vs vs' →
    Val D O P Rep Te A G G' n (.Env tys vs) (.Env tys' vs') e T ∧
      (T.Truthy → Tru O P A G G' n (.Env tys vs) (.Env tys' vs') e)

end

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop} {A : Asm} {G G' : Graph} {n : Int}

theorem append_env_nil : ∀ bs : List Binding, append_env bs [] = bs
  | [] => by simp [append_env]
  | b :: bs => by rw [append_env, append_env_nil bs]

theorem not_truthy {T : ST} (h : T ≠ .bool) (h' : T ≠ .prop) : ¬ T.Truthy := fun e =>
  e.elim h h'

section
variable (hO : O.Sound) (hD : D.Ok O P Rep Te) (hC : Calls D O P Rep Te G G')
  (hA : A.Le (asmC G O P)) (ih : 0 < n → Fund D O P Rep Te A G G' (n - 1))

/-! ## Calls, applications and constructions -/

include hO hD hC hA ih in
theorem call_def {tps tps' : List Ty} {tys tys' : List TypeBinding}
    {f g : Id} {r : Ty}
    {tparams params : List Id} {ptypes : List Ty} {body : Expr} {Ts : List ST} {U : ST} {vs vs' : List Value} {v : Value}
    (hf : lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body))
    (hB : D.Body f (bind_types tparams tps tys) Ts U ∨ D.Law f (bind_types tparams tps tys) Ts U)
    (ht : Te (bind_types tparams tps tys) (bind_types tparams tps' tys'))
    (hv : RL D O P Rep Te Ts vs vs') (h : fcallA A G O P n f tps tys vs = .Ok v) :
    ∃ w, Ev (fun m => fcall G' O P m f tps' tys' vs') w ∧ R D O P Rep Te U v w := by
  have h' := (fcall_mono_allA hO hA (Int.le_refl n) f tps tys vs).ok h
  rcases hB with hB | hB
  case inr => exact hC.law f hf hB ht hv h'
  rcases hC.body f with hd | ⟨g1, g2⟩
  · exact hd hf hB ht hv h'
  · obtain ⟨-, hj⟩ := hD.body hB hf
    cases P with
    | Program fs cs ss is eqm ft =>
    dsimp only [funs] at hf
    rw [fcallA] at h
    split at h
    · cases h
    · next hn =>
      rw [g1] at h
      dsimp only at h
      rw [hf] at h
      dsimp only at h
      split at h <;> try cases h
      next bs hbs =>
      obtain ⟨bs', hbs', he⟩ := (EnvR.nil (D := D) (O := O)
        (P := .Program fs cs ss is eqm ft) (Rep := Rep) (Te := Te)).bind hv hbs
      rw [append_env_nil, append_env_nil, List.append_nil] at he
      obtain ⟨w, ⟨N, hN⟩, hw⟩ := (ih (by omega) hj ht he).1 v h
      refine ⟨w, ⟨max 1 (N + 1), fun m hm => ?_⟩, hw⟩
      dsimp only
      rw [fcallA]
      simp only [show ¬ m ≤ 0 by omega, dite_false, g2, hf, hbs']
      exact hN (m - 1) (by omega)

include hO hD hC hA ih in
theorem call_ok {tys tys' : List TypeBinding} {f : Id} {tps : List Ty} {Ts : List ST} {U : ST}
    {vs vs' : List Value} {v : Value} (hs : SigAt D P tys f tps Ts U) (ht : Te tys tys')
    (hv : RL D O P Rep Te Ts vs vs') (h : fcallA A G O P n f tps tys vs = .Ok v) :
    ∃ w, Ev (fun m => fcall G' O P m f tps tys' vs') w ∧ R D O P Rep Te U v w :=
  let ⟨_, _, _, _, _, _, hf, hB⟩ := hs
  call_def hO hD hC hA ih hf hB (hD.bind ht) hv h

/-- The calls of an uninterpreted function are the applications of the closure of its interpretation, where
the graph answers both alike. -/
theorem eval_unint {tys : List TypeBinding} {vars : List Binding} {f : Id} {tps : List Ty} {es : List Expr}
    {A : Asm} {G : Graph} {n : Int} (hu : Unints P G) {i : Interpretation}
    (hi : lookup_interpretation (interps P) f (tag O tys tps) = .Ok i) {xs : List Value}
    (hx : feval_listA A G O P n (.Env tys vars) es = .Ok xs) :
    fevalA A G O P n (.Env tys vars) (.UninterpretedCall f tps es) =
      fapplyA A G O P n (Inox.Joined.interpClo i) xs := by
  have hu := hu f (tag O tys tps)
  rw [hi] at hu
  cases P with
  | Program fs cs ss is eqm ft =>
  obtain ⟨g, ts, params, pts, r0, body⟩ := i
  rw [fevalA, hx, fapplyA.eq_def]
  simp only [tag, interps] at hi hu
  simp only [env_types, hu]
  split
  · cases G.app (Inox.Joined.interpClo (.Interpretation g ts params pts r0 body)) <;> rfl
  · cases G.app (Inox.Joined.interpClo (.Interpretation g ts params pts r0 body)) with
    | some a => rfl
    | none =>
      simp only [hi, Inox.Joined.interpClo, Inox.Joined.param_ids_interpParams]
      split <;> simp [append_env_nil]

include hO hC hA ih in
theorem apply_ok {f f' : Value} {Ts : List ST} {U : ST} {vs vs' : List Value} {v : Value}
    (hn : ¬ D.Opaque)
    (hf : R D O P Rep Te (.fn Ts U) f f') (hv : RL D O P Rep Te Ts vs vs')
    (h : fapplyA A G O P n f vs = .Ok v) :
    ∃ w, Ev (fun m => fapply G' O P m f' vs') w ∧ R D O P Rep Te U v w := by
  have h' := (fapply_mono_allA hO hA (Int.le_refl n) _ _).ok h
  by_cases ha : G.app f ≠ none ∨ G'.app f' ≠ none
  · exact hC.app hn (.inr ha) hf hv h'
  simp only [not_or, ne_eq, not_not] at ha
  obtain ⟨g1, g2⟩ := ha
  rcases r_clo_inv hn hf with hD | ⟨ps, b, tys, tys', us, us', Γ, rfl, rfl, hl, hj, ht, he⟩
  · exact hC.app hn (.inl hD) hf hv h'
  rw [fapplyA, g1] at h
  dsimp only at h
  split at h
  · cases h
  · next hn =>
    split at h <;> try cases h
    next bs hbs =>
    obtain ⟨bs', hbs', he⟩ := he.bind hv hbs
    obtain ⟨w, ⟨N, hN⟩, hw⟩ := (ih (by omega) hj ht he).1 v h
    refine ⟨w, ⟨max 1 (N + 1), fun m hm => ?_⟩, hw⟩
    dsimp only
    rw [fapplyA, g2]
    simp only [show ¬ m ≤ 0 by omega, dite_false, hbs']
    exact hN (m - 1) (by omega)

/-- An uninterpreted function without an interpretation has no result. -/
theorem eval_unint_other {tys : List TypeBinding} {vars : List Binding} {f : Id} {tps : List Ty} {es : List Expr}
    {A : Asm} {G : Graph} {n : Int} (hu : Unints P G)
    (hi : ∀ i, lookup_interpretation (interps P) f (tag O tys tps) ≠ .Ok i) {xs : List Value}
    (hx : feval_listA A G O P n (.Env tys vars) es = .Ok xs) {v : Value} :
    fevalA A G O P n (.Env tys vars) (.UninterpretedCall f tps es) ≠ .Ok v := by
  have hu := hu f (tag O tys tps)
  cases P with
  | Program fs cs ss is eqm ft =>
  rw [fevalA, hx]
  simp only [tag, interps] at hi hu
  simp only [env_types, hu]
  split
  · simp
  · cases h : lookup_interpretation is f (erase_all (O.resolve_all tys tps)) with
    | Ok i => exact absurd h (hi i)
    | _ => simp

include hO hD hC hA ih in
/-- The uninterpreted functions have related results on related arguments. -/
theorem interp_ok {tys tys' : List TypeBinding} {vars vars' : List Binding} {f : Id}
    {tps : List Ty} {es : List Expr} {Ts : List ST} {U : ST} (hI : D.Int f (tag O tys tps) Ts U)
    (ht : Te tys tys') (hl : es.length = Ts.length)
    (he : ∀ p ∈ es.zip Ts, Val D O P Rep Te A G G' n (.Env tys vars) (.Env tys' vars') p.1 p.2) :
    Val D O P Rep Te A G G' n (.Env tys vars) (.Env tys' vars') (.UninterpretedCall f tps es) U := by
  intro v hv
  have hg : tag O tys tps = tag O tys' tps := hD.tag ht
  cases hxs : feval_listA A G O P n (.Env tys vars) es with
  | OutOfFuel => rw [fevalA, hxs] at hv; cases hv
  | Stuck => rw [fevalA, hxs] at hv; cases hv
  | Ok xs =>
  obtain ⟨ys, h1, r⟩ := valsL hl he hxs
  cases hi : lookup_interpretation (interps P) f (tag O tys tps) with
  | OutOfFuel => exact absurd hv (eval_unint_other hC.unint.1 (by simp [hi]) hxs)
  | Stuck => exact absurd hv (eval_unint_other hC.unint.1 (by simp [hi]) hxs)
  | Ok i =>
  rw [eval_unint hC.unint.1 hi hxs] at hv
  obtain ⟨hn, hR⟩ := hD.interp hI hi
  obtain ⟨w, ⟨N, hN⟩, hw⟩ := apply_ok hO hC hA ih hn hR r hv
  obtain ⟨M, hM⟩ := h1
  refine ⟨w, ⟨max M N, fun m hm => ?_⟩, hw⟩
  dsimp only
  rw [eval_unint hC.unint.2 (hg ▸ hi) (hM m (by omega))]
  exact hN m (by omega)

include hO hA in
/-- What the truth of `A` constructs, that of the quantifiers does. -/
theorem fconstruct_ok {env : Env} {c : Id} {tps : List Ty} {xs : List Value} {v : Value}
    (h : fconstructA A G O P n env c tps xs = .Ok v) :
    fconstruct G O P n env c tps xs = .Ok v := by
  rw [fconstructA] at h ⊢
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only at h ⊢
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  · exact rfl
  · split at h <;> try cases h
    next hz =>
    rw [(fcall_mono_allA hO hA (Int.le_refl n) _ _ _ _).ok hz]
    dsimp only
    split at h <;> try cases h
    · rfl
    · split at h <;> cases h
      next ha => simp only [hA.2 _ _ _ ha]

include hO hD hC hA ih in
/-- A data value whose invariant is checked is constructed in both evaluations, where the
propositions that invariants give have the truth that `A` gives them (`Truths`). -/
theorem construct_ok (hT : Truths D O P Rep Te A G') {tys tys' : List TypeBinding} {vs vs' : List Binding} {c : Id}
    {tps : List Ty} {xs ys : List Value} {T : ST} {v : Value} (ht : Te tys tys')
    (hi : InvOk D P tys c tps T)
    (hr : R D O P Rep Te T (.ADTV c (tag O tys tps) xs) (.ADTV c (tag O tys tps) ys))
    (h : fconstructA A G O P n (.Env tys vs) c tps xs = .Ok v) :
    v = .ADTV c (tag O tys tps) xs ∧
      Ev (fun m => fconstruct G' O P m (.Env tys' vs') c tps ys) (.ADTV c (tag O tys tps) ys) := by
  have call := fun {f Ts U ws ws' v} => call_ok (tys := tys) (tys' := tys') (f := f) (tps := tps)
    (Ts := Ts) (U := U) (vs := ws) (vs' := ws') (v := v) hO hD hC hA ih
  have hg : erase_all (O.resolve_all tys tps) = erase_all (O.resolve_all tys' tps) := hD.tag ht
  cases P with
  | Program fs cs ss is eqm ft =>
  rw [fconstructA] at h
  simp only [env_types] at h
  split at h <;> try cases h
  next k hk =>
  obtain ⟨c', s, flds⟩ := k
  dsimp only at h
  split at h <;> try cases h
  next srt hs =>
  obtain ⟨s', tparams, inv, eq⟩ := srt
  cases inv with
  | none =>
    cases h
    refine ⟨rfl, ev_const fun m => ?_⟩
    rw [fconstructA]
    simp only [env_types, hk, hs, tag, hg]
  | some inv =>
    dsimp only at h
    obtain ⟨U, hsig, hU⟩ := hi _ _ _ _ _ _ _ hk hs
    split at h <;> try cases h
    next z hz =>
    obtain ⟨w, hw, r⟩ := call hsig ht (.cons hr .nil) hz
    have fin : ∀ w, Ev (fun m => fcall G' O (.Program fs cs ss is eqm ft) m inv tps tys'
        [.ADTV c (tag O tys tps) ys]) w →
        (w = .BoolV true ∨ ∃ t e, w = .PropV t e ∧ (asmC G' O (.Program fs cs ss is eqm ft)).as e t = some true) →
        Ev (fun m => fconstruct G' O (.Program fs cs ss is eqm ft) m (.Env tys' vs') c tps ys)
          (.ADTV c (tag O tys tps) ys) := by
      intro w hw h
      refine hw.step1 fun m e => ?_
      simp only [tag, hg] at e
      rw [fconstructA]
      simp only [env_types, hk, hs, tag, hg]
      rw [e]
      rcases h with rfl | ⟨t, e, rfl, ha⟩
      · rfl
      · simp only [ha]
    rcases hU with rfl | rfl
    · obtain ⟨b, rfl, rfl⟩ := r_bool hO r
      cases b with
      | false => cases h
      | true => cases h; exact ⟨rfl, fin _ hw (.inl rfl)⟩
    · obtain ⟨e, _, _, _, _, _, rfl, rfl, hj, hte, hev⟩ := r_prop_inv r
      dsimp only at h
      split at h <;> cases h
      next ha => exact ⟨rfl, fin _ hw (.inr ⟨_, _, rfl, hT.as hj (.inr rfl) hte hev ha⟩)⟩

/-- The value that a constructor builds. -/
theorem fconstruct_eq {G : Graph} {tys : List TypeBinding} {vars : List Binding} {c : Id}
    {tps : List Ty} {xs : List Value} {v : Value}
    (h : fconstructA A G O P n (.Env tys vars) c tps xs = .Ok v) : v = .ADTV c (tag O tys tps) xs := by
  rw [fconstructA] at h
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  · rfl
  · split at h <;> try cases h
    split at h
    · cases h; rfl
    · split at h <;> cases h; rfl
    · cases h

include hO hD hC hA in
/-- An instance of a template that satisfies a law has related values in two evaluations where the
expressions in its holes do. -/
theorem exp_ok (hl : FLocal.ALocal A) {tys tys' : List TypeBinding} {vs vs' : List Binding} {t : Tm}
    {Ts : List ST} {U : ST} {es : List Expr} {e : Expr} (hE : D.Exp t Ts U) (ht : Te tys tys')
    (hi : Inst O D.Con tys es [] t e) (hn : es.length = Ts.length)
    (he : ∀ p ∈ es.zip Ts, Val D O P Rep Te A G G' n (.Env tys vs) (.Env tys' vs') p.1 p.2) :
    Val D O P Rep Te A G G' n (.Env tys vs) (.Env tys' vs') e U := by
  intro v hv
  let h : Nat → Option Value := fun i => es[i]?.bind fun e => okOf (fevalA A G O P n (.Env tys vs) e)
  have hh : ∀ i, ∃ o : Option Value, ∀ x, (h i = some x → ∃ T y, Ts[i]? = some T ∧ o = some y ∧
      R D O P Rep Te T x y) ∧ (o = some x → ∃ e, es[i]? = some e ∧
        Ev (fun m => feval G' O P m (.Env tys' vs') e) x) := by
    intro i
    cases hx : h i with
    | none => exact ⟨none, fun x => ⟨nofun, nofun⟩⟩
    | some x =>
      simp only [h, Option.bind_eq_some_iff, okOf_iff] at hx
      obtain ⟨e, h1, h2⟩ := hx
      have h3 : i < Ts.length := hn ▸ (List.getElem?_eq_some_iff.1 h1).1
      obtain ⟨w, h4, h5⟩ := he (e, Ts[i]) (mem_zip_iff.2 ⟨i, h1, List.getElem?_eq_getElem h3⟩) x h2
      refine ⟨some w, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
      · cases hy; exact ⟨_, w, List.getElem?_eq_getElem h3, rfl, h5⟩
      · cases hy; exact ⟨e, h1, h4⟩
  choose h' hh using hh
  have hv := inst_up (S := semHolds O P) (h := h) hl
    (fun i e v h1 h2 => by simp only [h, h1, Option.bind_some, okOf_iff]; exact h2)
    (fun x y b h1 => eqV_of ⟨n, fun m hm => (value_eq_mono_all hO hm x y).ok h1⟩)
    (fun hc h1 => by
      cases fconstruct_eq h1
      exact ⟨rfl, hC.con hc (fconstruct_ok hO hA h1)⟩) hi
    (fun s hs => (hC.nonrep (hD.expSel hE s hs)).1) (β := []) rfl hv
  obtain ⟨w, hw, r⟩ := hD.exp hE h h' v (fun i x hx => (hh i x).1 hx) hv
  exact ⟨w, inst_down (S := semAll O P) (h := h') (fun i v hx => (hh i v).2 hx)
    (fun x y v hx => by
      simp only [semAll, eqV] at hx
      split at hx <;> cases hx
      next hb => exact ⟨_, rfl, veq_eqB hb⟩)
    (fun hc h1 => hC.build hc h1) (hi.tag (funext fun _ => hD.tag ht))
    (fun s hs => (hC.nonrep (hD.expSel hE s hs)).2) (β := []) rfl hw, r⟩

/-! ## The truth of expressions -/

section
variable {tys tys' : List TypeBinding} {vs vs' : List Binding}

local notation "Vl" => Val D O P Rep Te A G G' n (Env.Env tys vs) (Env.Env tys' vs')
local notation "Tr" => Tru O P A G G' n (Env.Env tys vs) (Env.Env tys' vs')

include hO ih in
/-- An expression that isn't a proposition holds or fails as its value does. -/
theorem leaf {e : Expr} {T : ST} (he : propForm e = false) (h : Vl e T) :
    Vl e T ∧ (T.Truthy → Tr e) := by
  refine ⟨h, fun hT b hb => ?_⟩
  rw [ftruthA_leaf _ _ _ _ _ _ he] at hb
  cases hv : fevalA A G O P n (.Env tys vs) e with
  | Stuck => rw [hv] at hb; cases hb
  | OutOfFuel => rw [hv] at hb; cases hb
  | Ok v =>
    rw [hv] at hb
    obtain ⟨w, hw, r⟩ := h v hv
    rcases hT with rfl | rfl
    · obtain ⟨c, rfl, rfl⟩ := r_bool hO r
      cases hb
      exact hw.step1 fun m e => by rw [ftruthA_leaf _ _ _ _ _ _ he, e]; rfl
    · obtain ⟨t, us, us', ws, ws', Γ, rfl, rfl, hj, ht, hE⟩ := r_prop_inv r
      simp only [leafT] at hb
      split at hb
      · cases hb
      · split at hb
        · next hn hp =>
          obtain ⟨N, hN⟩ := (ih (by omega) hj ht hE).2 (.inr rfl) b hb
          obtain ⟨N', hN'⟩ := hw
          refine ⟨max 1 (max N' (N + 1)), fun m hm => ?_⟩
          have h1 := hN' m (by omega)
          dsimp only at h1 ⊢
          rw [ftruthA_leaf _ _ _ _ _ _ he, h1]
          simp only [leafT, show ¬ m ≤ 0 by omega, ite_false, hp, ite_true]
          exact hN (m - 1) (by omega)
        · cases hb

theorem val_prop {Γ : List (Id × ST)} {e : Expr} (hj : J D O P tys Γ e .prop)
    (hc : Captures D Γ e) (hp : propForm e = true) (ht : Te tys tys')
    (he : EnvR D O P Rep Te Γ vs vs') :
    Vl e .prop := by
  intro v hv
  rw [feval_propForm hp] at hv
  cases hv
  exact ⟨_, ev_const fun m => feval_propForm hp, r_prop hj ht (he.caps hc) (he.capture e)⟩

theorem tru_all {es : List Expr} (h : ∀ e ∈ es, Tr e) : Tr (.PropAnd es) := by
  have key : ∀ {es : List Expr}, (∀ e ∈ es, Tr e) → ∀ b,
      ftruth_allA A G O P n (.Env tys vs) es = .Ok b →
        Ev (fun m => ftruth_all G' O P m (.Env tys' vs') es) b := by
    intro es
    induction es with
    | nil =>
      intro _ b hb
      rw [ftruth_allA] at hb; cases hb
      exact ev_const fun m => by rw [ftruth_allA]
    | cons e es ih =>
      intro h b hb
      rw [ftruth_allA] at hb
      split at hb <;> try cases hb
      next c hc =>
      have h1 := h e List.mem_cons_self c hc
      split at hb
      · next e' =>
        exact h1.step2 (ih (fun e m => h e (List.mem_cons_of_mem _ m)) b hb) fun m e1 e2 => by
          rw [ftruth_allA, e1]; simp only [e']; exact e2
      · next e' =>
        cases hb
        exact h1.step1 fun m e1 => by rw [ftruth_allA, e1]; simp [e']
  intro b hb
  rw [ftruthA] at hb
  exact (key h b hb).step1 fun m e => by rw [ftruthA]; exact e

theorem tru_any {es : List Expr} (h : ∀ e ∈ es, Tr e) : Tr (.PropOr es) := by
  have key : ∀ {es : List Expr}, (∀ e ∈ es, Tr e) → ∀ b,
      ftruth_anyA A G O P n (.Env tys vs) es = .Ok b →
        Ev (fun m => ftruth_any G' O P m (.Env tys' vs') es) b := by
    intro es
    induction es with
    | nil =>
      intro _ b hb
      rw [ftruth_anyA] at hb; cases hb
      exact ev_const fun m => by rw [ftruth_anyA]
    | cons e es ih =>
      intro h b hb
      rw [ftruth_anyA] at hb
      split at hb <;> try cases hb
      next c hc =>
      have h1 := h e List.mem_cons_self c hc
      split at hb
      · next e' =>
        cases hb
        exact h1.step1 fun m e1 => by rw [ftruth_anyA, e1]; simp [e']
      · next e' =>
        exact h1.step2 (ih (fun e m => h e (List.mem_cons_of_mem _ m)) b hb) fun m e1 e2 => by
          rw [ftruth_anyA, e1]; simp only [e']; exact e2
  intro b hb
  rw [ftruthA] at hb
  exact (key h b hb).step1 fun m e => by rw [ftruthA]; exact e

theorem tru_imp {a c : Expr} (ha : Tr a) (hc : Tr c) : Tr (.PropImplies a c) := by
  intro b hb
  rw [ftruthA] at hb
  split at hb <;> try cases hb
  next x hx =>
  split at hb
  · next e =>
    exact (ha x hx).step2 (hc b hb) fun m e1 e2 => by rw [ftruthA, e1]; simp only [e]; exact e2
  · next e =>
    cases hb
    exact (ha x hx).step1 fun m e1 => by rw [ftruthA, e1]; simp [e]

theorem tru_not {a : Expr} (ha : Tr a) : Tr (.PropNot a) := by
  intro b hb
  rw [ftruthA] at hb
  split at hb <;> cases hb
  next x hx =>
  exact (ha x hx).step1 fun m e1 => by rw [ftruthA, e1]

theorem tru_peq {a c : Expr} (ha : Tr a) (hc : Tr c) : Tr (.PropEquals a c) := by
  intro b hb
  rw [ftruthA] at hb
  split at hb <;> try cases hb
  next x hx =>
  split at hb <;> cases hb
  next y hy =>
  exact (ha x hx).step2 (hc y hy) fun m e1 e2 => by rw [ftruthA, e1]; dsimp only; rw [e2]

theorem tru_pif {a c d : Expr} (ha : Tr a) (hc : Tr c) (hd : Tr d) : Tr (.PropIf a c d) := by
  intro b hb
  rw [ftruthA] at hb
  split at hb <;> try cases hb
  next x hx =>
  split at hb
  · next e =>
    exact (ha x hx).step2 (hc b hb) fun m e1 e2 => by rw [ftruthA, e1]; simp only [e]; exact e2
  · next e =>
    exact (ha x hx).step2 (hd b hb) fun m e1 e2 => by rw [ftruthA, e1]; simp only [e]; exact e2

include hD in
theorem tru_ext {a c : Expr} {T : ST} (hT : D.Ext T) (ha : Vl a T) (hc : Vl c T) :
    Tr (.ExtEquals a c) := by
  intro b hb
  rw [ftruthA] at hb
  split at hb <;> try cases hb
  next x hx =>
  split at hb <;> try cases hb
  next y hy =>
  split at hb <;> cases hb
  next hq =>
  obtain ⟨x', h1, r1⟩ := ha x hx
  obtain ⟨y', h2, r2⟩ := hc y hy
  obtain ⟨hq', e⟩ := hD.ext hT r1 r2 hq
  rw [e]
  exact h1.step2 h2 fun m e1 e2 => by
    rw [ftruthA, e1]; dsimp only; rw [e2]; dsimp only; rw [dite_eq_left hq']

end

/-! ## The induction on expressions -/

include hO hD hC hA ih in
theorem fund_step (hL : Laws O P Rep) (hl : FLocal.ALocal A) (hT : Truths D O P Rep Te A G') :
    Fund D O P Rep Te A G G' n := by
  intro tys Γ e T tys' vs vs' hj ht he
  have lf : ∀ {vs vs' : List Binding} {e : Expr} {T : ST}, propForm e = false →
      Val D O P Rep Te A G G' n (.Env tys vs) (.Env tys' vs') e T →
        Val D O P Rep Te A G G' n (.Env tys vs) (.Env tys' vs') e T ∧
          (T.Truthy → Tru O P A G G' n (.Env tys vs) (.Env tys' vs') e) :=
    fun h1 h2 => leaf hO ih h1 h2
  induction hj generalizing vs vs' with
  | var hx hp =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    obtain ⟨w, hw, r⟩ := he.lookup hx hv
    exact ⟨w, ev_const fun m => by rw [fevalA]; exact hw, r_proj hp r⟩
  | lit h => exact lf (by revert h; cases ‹Expr› <;> simp [litKind, propForm]) (val_lit hO h)
  | err => exact lf rfl fun v hv => by rw [fevalA] at hv; cases hv
  | let_ _ _ iha ihb =>
    exact lf rfl (val_let (iha he).1 fun v w r => (ihb (he.cons _ r)).1)
  | ite _ _ _ ihc iha ihb => exact lf rfl (val_ite hO (ihc he).1 (iha he).1 (ihb he).1)
  | assume _ _ ihp ihb => exact lf rfl (val_assume hO (ihp he).1 (ihb he).1)
  | and _ ihe => exact lf rfl (val_and hO fun e m => (ihe e m he).1)
  | or _ ihe => exact lf rfl (val_or hO fun e m => (ihe e m he).1)
  | implies _ _ iha ihb => exact lf rfl (val_implies hO (iha he).1 (ihb he).1)
  | op1 h _ iha => exact lf (by cases h <;> rfl) (val_op1 hO h (iha he).1)
  | op2 h _ _ iha ihb => exact lf (by cases h <;> rfl) (val_op2 hO h (iha he).1 (ihb he).1)
  | op3 h _ _ _ iha ihb ihc =>
    exact lf (by cases h <;> rfl) (val_op3 hO h (iha he).1 (ihb he).1 (ihc he).1)
  | fma _ _ _ _ ihr iha ihb ihc =>
    exact lf rfl (val_fma hO (ihr he).1 (iha he).1 (ihb he).1 (ihc he).1)
  | eq _ _ iha ihb => exact lf rfl (val_eq hO hL (iha he).1 (ihb he).1)
  | tuple hl _ ihe => exact lf rfl (val_tuple hl fun p m => (ihe p m he).1)
  | proj _ hi hT iht => exact lf rfl (val_proj (iht he).1 hi hT)
  | tupS _ ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, (r_tuple_sh hO hL).1 r⟩
  | tupU _ ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, (r_tuple_sh hO hL).2 r⟩
  | ctor hc hq hF hl _ hi ihe =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next xs hxs =>
    obtain ⟨ys, h1, r⟩ := valsL hl (fun p m => (ihe p m he).1) hxs
    have r1 := r_raw hc hq hF r
    obtain ⟨rfl, h2⟩ := construct_ok (vs' := vs') hO hD hC hA ih hT ht hi r1 hv
    obtain ⟨v1, v2⟩ : InvHolds O P _ _ xs ∧ InvHolds O P _ _ ys := by
      rcases hC.inv with ⟨left, refl, inv⟩ | inv
      · obtain ⟨m, hm⟩ := h2.at
        have v2 := inv hm
        rw [← hD.tag ht] at v2
        obtain ⟨m, hm⟩ := (construct_ok (vs' := vs) hO hD hC hA ih hT (refl _) hi (left r1) hv).2.at
        exact ⟨inv hm, v2⟩
      · exact inv hi r1 (fconstruct_ok hO hA hv)
    exact ⟨_, h1.step2 h2 fun m e1 e2 => by rw [fevalA, e1]; exact e2,
      r_adt hc hq hF r (.inv v1) (.inv v2)⟩
  | adtW _ ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, r_adt_raw r⟩
  | isCtor _ ihe => exact lf rfl (val_isCtor (ihe he).1 hO)
  | field _ h ihe => exact lf rfl (val_field hC.plain (ihe he).1 h)
  | adtS _ hc ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, (r_adt_sh hO hL hc).1 r⟩
  | adtU _ hc ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, (r_adt_sh hO hL hc).2 r⟩
  | abs hc hq _ hi ihe =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next xs hxs =>
    rw [feval_listA] at hxs
    split at hxs <;> try cases hxs
    next x hx =>
    rw [feval_listA] at hxs
    cases hxs
    obtain ⟨y, h1, r⟩ := (ihe he).1 x hx
    have r := r_abs (D := D) (Te := Te) hO hc hq (r_rep.1 r)
    obtain ⟨rfl, h2⟩ := construct_ok (vs' := vs') hO hD hC hA ih hT ht hi r hv
    exact ⟨_, h1.step2 h2 fun m e1 e2 => by
      rw [fevalA, feval_listA, e1]; dsimp only; rw [feval_listA]; exact e2, r⟩
  | ctorR hc hl _ hi ihe =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next xs hxs =>
    obtain ⟨ys, h1, r⟩ := valsL hl (fun p m => (ihe p m he).1) hxs
    have r := (r_rep (D := D) (Te := Te)).2 (hC.ctor hc r (fconstruct_ok hO hA hv))
    obtain ⟨rfl, h2⟩ := construct_ok (vs' := vs') hO hD hC hA ih hT ht hi r hv
    exact ⟨_, h1.step2 h2 fun m e1 e2 => by rw [fevalA, e1]; exact e2, r⟩
  | same _ hr ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, r_rep.2 (hD.rept hr r)⟩
  | sel _ hs ihe => exact lf rfl (val_sel (hC.sel hs) (ihe he).1)
  | read hf _ hs ihe =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next xs hxs =>
    rw [feval_listA] at hxs
    split at hxs <;> try cases hxs
    next x hx =>
    rw [feval_listA] at hxs
    cases hxs
    obtain ⟨y, h1, r⟩ := (ihe he).1 x hx
    obtain ⟨w, h2, r⟩ := hC.read (tys' := tys') hf hs r
      ((fcall_mono_allA hO hA (Int.le_refl n) _ _ _ _).ok hv)
    exact ⟨_, h1.step2 h2 fun m e1 e2 => by
      rw [fevalA, feval_listA, e1]; dsimp only; rw [feval_listA]; exact e2, r_rep.2 r⟩
  | @lam Γ ps b Ts U hc hl hb _ =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    cases hv
    obtain ⟨r, r', e1, e2, hr⟩ := hC.clo ps b (capture (.Env tys vs) (.Lambda ps b))
      (capture (.Env tys' vs') (.Lambda ps b))
    refine ⟨_, ev_const fun m => by rw [fevalA, e2], ?_⟩
    rw [e1]
    exact r_clo hl hb ht (he.capsMap hc hr) ((he.capture (.Lambda ps b)).map hr)
  | app hn _ hl _ ihf ihe =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next f hf =>
    split at hv <;> try cases hv
    next xs hxs =>
    obtain ⟨f', h1, r1⟩ := (ihf he).1 f hf
    obtain ⟨ys, h2, r2⟩ := valsL hl (fun p m => (ihe p m he).1) hxs
    obtain ⟨w, h3, r⟩ := apply_ok hO hC hA ih hn r1 r2 hv
    exact ⟨w, h1.step3 h2 h3 fun m e1 e2 e3 => by
      rw [fevalA, e1]; dsimp only; rw [e2]; exact e3, r⟩
  | call hs hl _ ihe =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next xs hxs =>
    obtain ⟨ys, h2, r2⟩ := valsL hl (fun p m => (ihe p m he).1) hxs
    obtain ⟨w, h3, r⟩ := call_ok hO hD hC hA ih hs ht r2 hv
    exact ⟨w, h2.step2 h3 fun m e1 e2 => by rw [fevalA, e1]; exact e2, r⟩
  | uninterp hI hl _ ihe => exact lf rfl (interp_ok hO hD hC hA ih hI ht hl fun p m => (ihe p m he).1)
  | exp hE ht' hi hn _ ihe =>
    exact lf (hi.propForm ht') (exp_ok hO hD hC hA hl hE ht hi hn fun p m => (ihe p m he).1)
  | setLit _ hk ihe =>
    exact lf rfl (val_setLit hO hL (fun e m => (ihe e m he).1) hk
      (by show ∀ u ∈ tag O tys' [_], _; rw [← hD.tag ht]; exact hk))
  | setAdd _ _ iha ihb => exact lf rfl (val_setAdd hO hL (iha he).1 (ihb he).1)
  | setMem _ _ iha ihb => exact lf rfl (val_setMem hO hL (iha he).1 (ihb he).1)
  | setSub _ _ iha ihb => exact lf rfl (val_setSub hO hL (iha he).1 (ihb he).1)
  | setInter _ _ iha ihb => exact lf rfl (val_setInter hO hL (iha he).1 (ihb he).1)
  | setUnion _ _ iha ihb => exact lf rfl (val_setUnion hO hL (iha he).1 (ihb he).1)
  | setDiff _ _ iha ihb => exact lf rfl (val_setDiff hO hL (iha he).1 (ihb he).1)
  | bagLit _ _ ihk ihv =>
    exact lf rfl (val_bagLit hO hL (fun k v m => (ihk k v m he).1) fun k v m => (ihv k v m he).1)
  | bagAdd _ _ iha ihb => exact lf rfl (val_bagAdd hO hL (iha he).1 (ihb he).1)
  | bagMul _ _ iha ihb => exact lf rfl (val_bagMul hO hL (iha he).1 (ihb he).1)
  | bagInter _ _ iha ihb => exact lf rfl (val_bagInter hO hL (iha he).1 (ihb he).1)
  | bagUnion _ _ iha ihb => exact lf rfl (val_bagUnion hO hL (iha he).1 (ihb he).1)
  | bagDiff _ _ iha ihb => exact lf rfl (val_bagDiff hO hL (iha he).1 (ihb he).1)
  | mapLit _ _ _ hk ihk ihv ihd =>
    exact lf rfl (val_mapLit hO hL (fun k v m => (ihk k v m he).1) (fun k v m => (ihv k v m he).1)
      (ihd he).1 hk (by show (tag O tys' [_]).all _ = true; rw [← hD.tag ht]; exact hk))
  | mapGet _ _ iha ihb => exact lf rfl (val_mapGet hO hL (iha he).1 (ihb he).1)
  | mapPut _ _ _ iha ihb ihc => exact lf rfl (val_mapPut hO hL (iha he).1 (ihb he).1 (ihc he).1)
  | mapMerge _ _ _ iha ihb ihc =>
    exact lf rfl (val_mapMerge hO hL (iha he).1 (ihb he).1 (ihc he).1)
  | mapS _ ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, (r_map_sh hO hL).1 r⟩
  | mapU _ ihe =>
    refine ⟨fun v hv => ?_, fun h => absurd h (not_truthy nofun nofun)⟩
    obtain ⟨w, hw, r⟩ := (ihe he).1 v hv
    exact ⟨w, hw, (r_map_sh hO hL).2 r⟩
  | all T hc hT hj ihe =>
    exact ⟨val_prop (.all T hc hT hj) hc rfl ht he, fun _ =>
      tru_all fun e m => (ihe e m he).2 (hT e m)⟩
  | any T hc hT hj ihe =>
    exact ⟨val_prop (.any T hc hT hj) hc rfl ht he, fun _ =>
      tru_any fun e m => (ihe e m he).2 (hT e m)⟩
  | pimp hc hT hU ja jb iha ihb =>
    exact ⟨val_prop (.pimp hc hT hU ja jb) hc rfl ht he, fun _ => tru_imp ((iha he).2 hT) ((ihb he).2 hU)⟩
  | pnot hc hT ja iha => exact ⟨val_prop (.pnot hc hT ja) hc rfl ht he, fun _ => tru_not ((iha he).2 hT)⟩
  | peq hc hT hU ja jb iha ihb =>
    exact ⟨val_prop (.peq hc hT hU ja jb) hc rfl ht he, fun _ => tru_peq ((iha he).2 hT) ((ihb he).2 hU)⟩
  | pif hc hT hU hV jc ja jb ihc iha ihb =>
    exact ⟨val_prop (.pif hc hT hU hV jc ja jb) hc rfl ht he, fun _ =>
      tru_pif ((ihc he).2 hT) ((iha he).2 hU) ((ihb he).2 hV)⟩
  | ext hc hE ja jb iha ihb =>
    exact ⟨val_prop (.ext hc hE ja jb) hc rfl ht he, fun _ => tru_ext hD hE (iha he).1 (ihb he).1⟩
  | forall_ hc hB hl hU jb _ =>
    have hj := J.forall_ hc hB hl hU jb
    refine ⟨val_prop hj hc rfl ht he, fun _ b hb => ?_⟩
    rw [ftruthA] at hb
    split at hb <;> cases hb
    next r hr =>
    have := hT.fa hj ht he hr
    exact ev_const fun m => by rw [ftruthA, this]
  | passume hp jp _ _ ihb =>
    refine lf rfl fun v hv => ?_
    rw [fevalA] at hv
    split at hv <;> try cases hv
    next hr =>
    have := hT.as jp hp ht he hr
    obtain ⟨w, hw, r⟩ := (ihb he).1 v hv
    exact ⟨w, hw.step1 fun m e => by rw [fevalA, this]; exact e, r⟩

end

theorem j_forall {tys : List TypeBinding} {Γ : List (Id × ST)} {ps : List Param} {b : Expr}
    (h : J D O P tys Γ (.Forall ps b) .prop) : ∃ Ts U, D.Bnd tys Γ ps Ts ∧ Ts.length = ps.length ∧
      U.Truthy ∧ J D O P tys ((param_ids ps).zip Ts ++ Γ) b U := by
  generalize he : Expr.Forall ps b = e at h
  generalize hT : ST.prop = T at h
  cases h <;> first
    | (cases hT; done)
    | (cases he; done)
    | (cases he; exact ⟨_, _, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    | (subst he; cases ‹Inst _ _ _ _ _ _ _›.propForm ‹_›)

/-- Evaluations with the truth of `A` are related where this truth is. -/
theorem fund_all (hO : O.Sound) (hL : Laws O P Rep) (hD : D.Ok O P Rep Te)
    (hC : Calls D O P Rep Te G G') (hA : A.Le (asmC G O P)) (hl : FLocal.ALocal A)
    (hT : Truths D O P Rep Te A G') :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → Fund D O P Rep Te A G G' n
  | 0, n, hn => fund_step hO hD hC hA (fun h => absurd h (by omega)) hL hl hT
  | k + 1, n, hn =>
    fund_step hO hD hC hA (fun _ => fund_all hO hL hD hC hA hl hT k (n - 1) (by omega)) hL hl hT

section
variable (hO : O.Sound) (hL : Laws O P Rep) (hD : D.Ok O P Rep Te) (hC : Calls D O P Rep Te G G')
include hO hL hD hC

/-- A quantifier has the same truth in related environments, where its instances have the truth that
it says they have, by quantifiers that have the same truth in related environments. -/
theorem truths_forall {A : List Value → Asm} (hl : ∀ xs, FLocal.ALocal (A xs))
    (hA : ∀ xs, (A xs).Le (asmC G O P)) (hT : ∀ xs, Truths D O P Rep Te (A xs) G')
    (hr : D.Coded O P Rep → ∀ xs, FEquivalent.AsmRespects (A xs) (A xs))
    {tys tys' : List TypeBinding} {Γ : List (Id × ST)} {ps : List Param} {b : Expr}
    {vs vs' : List Binding} {r : Bool} (hj : J D O P tys Γ (.Forall ps b) .prop) (ht : Te tys tys')
    (he : EnvR D O P Rep Te Γ vs vs') (h : Insts G O P A (.Env tys vs) ps b r) :
    asmC G' O P (.Env tys' vs') ps b = some r := by
  obtain ⟨Ts, U, hB, hl', hU, jb⟩ := j_forall hj
  have he' := he.capture (.Forall ps b)
  have inst : ∀ {xs : List Value} {b0 : Bool} {m : Int},
      Near D O P Rep Te Ts xs →
      ftinstanceA (A xs) G O P m (capture (.Env tys vs) (.Forall ps b)) ps xs b = .Ok b0 →
      ∃ m, ftinstance G' O P m (capture (.Env tys' vs') (.Forall ps b)) ps xs b = .Ok b0 := by
    rintro xs b0 m ⟨us, hs, hu, hx⟩ h
    -- the instance at the values of the classes that are related to themselves
    have h : ftinstanceA (A xs) G O P m (capture (.Env tys vs) (.Forall ps b)) ps us b = .Ok b0 := by
      rcases hu with rfl | hc
      · exact h
      · exact (instance_class (hC.code hc).1 (hr hc xs) hs).1 h
    suffices H : ∃ m, ftinstance G' O P m (capture (.Env tys' vs') (.Forall ps b)) ps us b = .Ok b0 by
      rcases hu with rfl | hc
      · exact H
      · exact H.imp fun m => (instance_class (hC.code hc).2 (asmD_code (hC.code hc).2 _) hs).2
    simp only [ftinstanceA, capture] at h ⊢
    split at h <;> try cases h
    next bs hbs =>
    obtain ⟨bs', hbs', hb⟩ := he'.bind hx hbs
    obtain ⟨N, hN⟩ := ((fund_all hO hL hD hC (hA xs) (hl xs) (hT xs) _ m (Nat.le_refl _)
      jb ht hb).2 hU b0 h).at
    rw [hbs] at hbs'; cases hbs'
    exact ⟨N, hN⟩
  rcases h with ⟨rfl, xs, hw, hx, m, hm⟩ | ⟨rfl, h⟩
  · obtain ⟨b1, b2, b3⟩ := hD.bnd (xs := xs) hB ht he
    exact (asmC_false_iff hO).2 ⟨xs, b1.1 hw, b2.symm.trans hx, inst (b3 fun _ => hx) hm⟩
  · refine (asmC_true_iff hO).2 fun xs hx _ => ?_
    obtain ⟨b1, b2, b3⟩ := hD.bnd (xs := xs) hB ht he
    have hx' : O.WFC (typedQ P (.Env tys vs) ps xs) → typedA O P (.Env tys vs) ps xs = true :=
      fun hw => b2.trans (hx (b1.1 hw))
    obtain ⟨m, hm⟩ := h xs hx' fun hp => absurd hp (by simp [hD.total hB])
    exact inst (b3 hx') hm

/-- The classes of the quantifiers at each depth have the same truth in related environments, where
equivalent code has equivalent results. -/
theorem truths_class (hc : D.Coded O P Rep) :
    ∀ d : Depth, Truths D O P Rep Te (classA (asmD G O P d)) G'
  | .zero => ⟨fun _ _ _ h => (by rw [classA_zero] at h; cases h),
      fun _ _ _ _ h => (by rw [classA_zero_as] at h; cases h)⟩
  | .node g => by
    have hG := (hC.code hc).1
    constructor
    · intro tys Γ ps b tys' vs vs' r hj ht he hr
      obtain ⟨e, qs, c, hi⟩ := classA_node hG hr
      exact truths_forall hO hL hD hC (fun _ => classA_local _) (fun _ => classA_le_asmC hG _)
        (fun xs => truths_class hc (g e qs c xs)) (fun _ _ => classA_respects _) hj ht he hi
    · intro tys Γ p T tys' vs vs' r hj hT ht he hr
      obtain ⟨e, q, m, hm⟩ := classA_node_as hG hr
      obtain ⟨N, hN⟩ := ((fund_all hO hL hD hC (classA_le_asmC hG _) (classA_local _)
        (truths_class hc (g e [] q [])) _ m (Nat.le_refl _) hj ht (he.capture p)).2 hT r hm).at
      exact asmC_as_of_capture hO hN

/-- The quantifiers at each depth have the same truth in related environments. -/
theorem truths_depth : ∀ d : Depth, Truths D O P Rep Te (asmD G O P d) G'
  | .zero => ⟨fun _ _ _ h => by simp [asmD] at h, fun _ _ _ _ h => by simp [asmD] at h⟩
  | .node g => by
    by_cases hc : D.Coded O P Rep
    · have hT := truths_class hO hL hD hC hc (.node g)
      have hl := le_classA (hC.code hc).1 (.node g)
      exact ⟨fun hj ht he hr => hT.fa hj ht he (hl.1 _ _ _ _ hr),
        fun hj hU ht he hr => hT.as hj hU ht he (hl.2 _ _ _ hr)⟩
    constructor
    · intro tys Γ ps b tys' vs vs' r hj ht he hr
      exact truths_forall hO hL hD hC (fun _ => FLocal.asmD_local _) (fun _ => asmD_le_asmC hO _)
        (fun xs => truths_depth (g _ ps b xs)) (fun h => absurd h hc) hj ht he
        ((insts_node hO).1 hr)
    · intro tys Γ p T tys' vs vs' r hj hT ht he hr
      obtain ⟨m, hm⟩ := asmD_node_as_inv hr
      obtain ⟨N, hN⟩ := ((fund_all hO hL hD hC (asmD_le_asmC hO _) (FLocal.asmD_local _)
        (truths_depth (g _ [] p [])) _ m (Nat.le_refl _) hj ht (he.capture p)).2 hT r hm).at
      exact asmC_as_of_capture hO hN

end

/-- The quantifiers and assumptions have the same truth in related environments. -/
theorem truths_asmC (hO : O.Sound) (hL : Laws O P Rep) (hD : D.Ok O P Rep Te)
    (hC : Calls D O P Rep Te G G') : Truths D O P Rep Te (asmC G O P) G' :=
  truths_depth hO hL hD hC (dstar G O P)

/-- Two evaluations of a checked expression in related environments, with graphs whose answers
are related, have related results and the same truth. -/
theorem fundamental (hO : O.Sound) (hL : Laws O P Rep) (hD : D.Ok O P Rep Te)
    (hC : Calls D O P Rep Te G G') (n : Int) : Fund D O P Rep Te (asmC G O P) G G' n :=
  fund_all hO hL hD hC (Asm.Le.refl _) FLocal.asmC_local (truths_depth hO hL hD hC (dstar G O P)) n.toNat n
    (Nat.le_refl _)

/-- The calls of the functions whose bodies are checked or that satisfy a law, on related
arguments, have related results. -/
theorem calls_ok (hO : O.Sound) (hL : Laws O P Rep) (hD : D.Ok O P Rep Te)
    (hC : Calls D O P Rep Te G G') (f : Id) :
    Dir D O P Rep Te (fun f tys Ts U => D.Body f tys Ts U ∨ D.Law f tys Ts U) G G' f :=
  fun hf hB ht hv h => call_def hO hD hC (Asm.Le.refl _) (fun _ => fundamental hO hL hD hC _)
    hf hB ht hv h

end

end Inox.Quotient
