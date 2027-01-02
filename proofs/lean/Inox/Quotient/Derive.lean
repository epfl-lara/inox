/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Contract
public import Inox.Quotient.Fundamental
public import Inox.Quotient.Held
import all Inox.Semantics

@[expose] public section


/-!
# The solver's assumption on reads, from the laws of the functions and a check of the program

`readsChosen_of` and `bodiesChosen_of` derive `ReadsChosen` and `BodiesChosen` of
`Inox/Quotient/Contract.lean` for a program and constraints that `J` checks (`Checked`): the
functions that take representations have related results on related arguments (`law`), and the
representations are read only to be passed to them. The measures of the functions play no role:
the proof is by induction on the fuel of the evaluation that is known to have a result.

The proof relates an evaluation of the program with itself (`calls_self`), which makes the
functions of `A` respect the relation, and then the evaluation of the program with the one where
the reads are of the chosen members and the calls of `A` are answered by their results, in the two
directions (`calls_chosen`, `calls_actual`).

What is asked of a function with a law is in two parts. `lawRel`: the results on related arguments
are related where there is one on both. `lawDef`: the function has a result on arguments when it
has one on related arguments, so that its precondition holds of a whole class or of no member of
it. The derivation needs both, as the chosen member may otherwise violate a precondition that the
actual one satisfies. Stainless proves both by assuming the precondition of the first call alone in
the law of a function. `ctorRel` and `ctorDef` are the same for the constructors, of their
invariants.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono

/-! ## Type environments of the same meaning -/

section
variable {O : Oracle}

theorem SameTys.refl (tys : List TypeBinding) : SameTys O tys tys := fun _ => rfl

theorem SameTys.eucl {a b c : List TypeBinding} (h : SameTys O a b) (h' : SameTys O a c) :
    SameTys O b c := fun t => (h t).symm.trans (h' t)

variable (hO : O.Sound)
include hO

theorem SameTys.all {tys tys' : List TypeBinding} (h : SameTys O tys tys') :
    ∀ ts : List Ty, O.resolve_all tys ts = O.resolve_all tys' ts
  | [] => by rw [hO.resolve_all tys, hO.resolve_all tys']
  | t :: ts => by
    rw [hO.resolve_all tys, hO.resolve_all tys']; simp only [h t, SameTys.all h ts]

theorem SameTys.tag {tys tys' : List TypeBinding} (h : SameTys O tys tys') (ts : List Ty) :
    tag O tys ts = tag O tys' ts := by rw [Quotient.tag, Quotient.tag, h.all hO]

mutual
/-- Type environments that bind each variable to types of the same meaning. -/
theorem sameTys_of {a b : List TypeBinding} (h : ∀ x,
    (lookup_type a x = none ∧ lookup_type b x = none) ∨ ∃ y u e y' u' e',
      lookup_type a x = some (.TypeBinding y u e) ∧ lookup_type b x = some (.TypeBinding y' u' e') ∧
        O.resolve e u = O.resolve e' u') : ∀ t : Ty, O.resolve a t = O.resolve b t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by
    rw [hO.resolve a, hO.resolve b]
  | .TypeParameter x => by
    rw [hO.resolve a, hO.resolve b]
    rcases h x with ⟨h1, h2⟩ | ⟨y, u, e, y', u', e', h1, h2, h3⟩
    · simp only [h1, h2]
    · simp only [h1, h2, h3]
  | .TupleType ts | .ADTType _ ts => by
    rw [hO.resolve a, hO.resolve b]; simp only [sameTys_all h ts]
  | .SetType u | .BagType u | .RefinementType _ u _ => by
    rw [hO.resolve a, hO.resolve b]; simp only [sameTys_of h u]
  | .MapType u w => by
    rw [hO.resolve a, hO.resolve b]; simp only [sameTys_of h u, sameTys_of h w]
  | .FunctionType ts u => by
    rw [hO.resolve a, hO.resolve b]; simp only [sameTys_all h ts, sameTys_of h u]
  | .PiType ps u | .SigmaType ps u => by
    rw [hO.resolve a, hO.resolve b]; simp only [sameTys_params h ps, sameTys_of h u]
theorem sameTys_all {a b : List TypeBinding} (h : ∀ x,
    (lookup_type a x = none ∧ lookup_type b x = none) ∨ ∃ y u e y' u' e',
      lookup_type a x = some (.TypeBinding y u e) ∧ lookup_type b x = some (.TypeBinding y' u' e') ∧
        O.resolve e u = O.resolve e' u') :
    ∀ ts : List Ty, O.resolve_all a ts = O.resolve_all b ts
  | [] => by rw [hO.resolve_all a, hO.resolve_all b]
  | t :: ts => by
    rw [hO.resolve_all a, hO.resolve_all b]; simp only [sameTys_of h t, sameTys_all h ts]
theorem sameTys_params {a b : List TypeBinding} (h : ∀ x,
    (lookup_type a x = none ∧ lookup_type b x = none) ∨ ∃ y u e y' u' e',
      lookup_type a x = some (.TypeBinding y u e) ∧ lookup_type b x = some (.TypeBinding y' u' e') ∧
        O.resolve e u = O.resolve e' u') :
    ∀ ps : List Param, O.resolve_params a ps = O.resolve_params b ps
  | [] => by rw [hO.resolve_params a, hO.resolve_params b]
  | .Param x t :: ps => by
    rw [hO.resolve_params a, hO.resolve_params b]; simp only [sameTys_of h t, sameTys_params h ps]
end

/-- Type parameters bound to type arguments of the same meaning. -/
theorem sameTys_bind {tys tys' : List TypeBinding} : ∀ {xs : List Id} {ts ts' : List Ty},
    O.resolve_all tys ts = O.resolve_all tys' ts' →
      SameTys O (bind_types xs ts tys) (bind_types xs ts' tys') := by
  intro xs ts ts' h
  refine sameTys_of hO fun x => ?_
  induction xs generalizing ts ts' with
  | nil => exact .inl ⟨by simp [bind_types, lookup_type], by simp [bind_types, lookup_type]⟩
  | cons y xs ih =>
    rw [hO.resolve_all tys, hO.resolve_all tys'] at h
    cases ts with
    | nil =>
      cases ts' with
      | nil => exact .inl ⟨by simp [bind_types, lookup_type], by simp [bind_types, lookup_type]⟩
      | cons t' ts' => cases h
    | cons t ts =>
      cases ts' with
      | nil => cases h
      | cons t' ts' =>
        simp only [List.cons.injEq] at h
        simp only [bind_types, lookup_type]
        by_cases e : x = y
        · simp only [e, dite_true]
          exact .inr ⟨_, _, _, _, _, _, rfl, rfl, h.1⟩
        · simp only [e, dite_false]
          exact ih h.2

theorem SameTys.bind {tys tys' : List TypeBinding} (h : SameTys O tys tys') (xs : List Id)
    (ts : List Ty) : SameTys O (bind_types xs ts tys) (bind_types xs ts tys') :=
  sameTys_bind hO (h.all hO ts)

end

/-! ## Related values can't be told apart -/

/-- A type that holds no representation outside closures. -/
inductive ST.Plain : ST → Prop where
  | sh (S : Shape) : (ST.sh S).Plain
  | tup {Ts : List ST} : (∀ T ∈ Ts, T.Plain) → (ST.tup Ts).Plain
  | adt (s : Id) (θ : List Ty) : (ST.adt s θ).Plain
  | map (K : Shape) {V : ST} : V.Plain → (ST.map K V).Plain
  | fn (Ts : List ST) (U : ST) : (ST.fn Ts U).Plain
  | prop : ST.prop.Plain
  | both {T U : ST} : T.Plain → U.Plain → (ST.both T U).Plain

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop}

/-- The value of a binding. -/
def bindVal : Binding → Value
  | .Binding _ v => v

theorem pairs_same {C : Value → Value → Prop} {xs ys : List Value} (hl : xs.length = ys.length)
    (h : ∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → C a b) :
    ∃ ps : List (Value × Value), xs = ps.map (·.1) ∧ ys = ps.map (·.2) ∧ ∀ p ∈ ps, C p.1 p.2 :=
  ⟨xs.zip ys, (List.map_fst_zip (by omega)).symm, (List.map_snd_zip (by omega)).symm,
    fun p hp => let ⟨i, h1, h2⟩ := mem_zip_iff.1 hp; h i _ _ h1 h2⟩

theorem binds_same {C : Value → Value → Prop} : ∀ {vs vs' : List Binding},
    vs.map Canon.key = vs'.map Canon.key →
    (∀ (i : Nat) x y v w, vs[i]? = some (.Binding x v) → vs'[i]? = some (.Binding y w) → C v w) →
    ∃ ps : List (Id × (Value × Value)), vs = ps.map (fun p => .Binding p.1 p.2.1) ∧
      vs' = ps.map (fun p => .Binding p.1 p.2.2) ∧ ∀ p ∈ ps, C p.2.1 p.2.2
  | [], [], _, _ => ⟨[], rfl, rfl, nofun⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | .Binding x v :: vs, .Binding y w :: vs', hk, h => by
    simp only [List.map_cons, List.cons.injEq, Canon.key] at hk
    obtain ⟨rfl, hk⟩ := hk
    obtain ⟨ps, h1, h2, h3⟩ := binds_same hk fun i a b c d e1 e2 =>
      h (i + 1) a b c d (by simpa using e1) (by simpa using e2)
    refine ⟨(x, (v, w)) :: ps, by simp [h1], by simp [h2], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h 0 x x v w rfl rfl
    · exact h3 p hp

/-- Related values can't be told apart, but for those that hold representations. -/
theorem r_same (hO : O.Sound) (hL : Laws O P Rep) (hT : ∀ a b, Te a b → SameTys O a b)
    (hF : ∀ c θ Ts, D.FT c θ = some Ts → ∀ T ∈ Ts, T.Plain) (hC : ∀ T, D.Cap T → T.Plain)
    {T : ST} {a b : Value} (h : R D O P Rep Te T a b) : T.Plain → SameV O P a b := by
  induction h with
  | sh h => exact fun _ => .eq h.2.2
  | @tup Ts xs ys h1 h2 _ ih =>
    intro hp
    cases hp with | tup hp =>
    obtain ⟨ps, rfl, rfl, h⟩ := pairs_same (C := SameV O P) (h1.trans h2.symm)
      fun i a b e1 e2 => by
        have hi : i < Ts.length := h1 ▸ (List.getElem?_eq_some_iff.1 e1).1
        exact ih i _ a b (List.getElem?_eq_getElem hi) e1 e2 (hp _ (List.getElem_mem hi))
    exact .tuple h
  | raw => intro hp; cases hp
  | @adt s c θ Ts xs ys _ _ hf h1 h2 _ _ _ ih =>
    intro _
    obtain ⟨ps, rfl, rfl, h⟩ := pairs_same (C := SameV O P) (h1.trans h2.symm)
      fun i a b e1 e2 => by
        have hi : i < Ts.length := h1 ▸ (List.getElem?_eq_some_iff.1 e1).1
        exact ih i _ a b (List.getElem?_eq_getElem hi) e1 e2 (hF _ _ _ hf _ (List.getElem_mem hi))
    exact .adt h
  | @map K V _ _ _ _ _ _ _ _ _ _ hx hy _ _ _ _ _ _ i1 _ _ _ ihd _ _ ihg =>
    intro hp
    cases hp with | map _ hp =>
    exact .lookups (KeyH O P D.F Rep (keyTy K) K) (keyH_equiv hO hL (keyTy K) K)
      (fun x a m => ⟨(hx x a m).1.1, (hx x a m).2⟩) (fun x a m => ⟨(hy x a m).1.1, (hy x a m).2⟩) i1
      (fun hc => ihd hc hp)
      fun x hx => ihg x hx hp
  | clo Γ τ _ _ ht hk hc _ _ ih _ =>
    intro _
    obtain ⟨ps, rfl, rfl, h⟩ := binds_same (C := SameV O P) hk fun i x y v w e1 e2 => by
      by_cases e : v = w
      · exact e ▸ .refl _
      · exact ih i x y v w e1 e2 e (hC _ (hc i x y v w e1 e2 e))
    exact .closure (hT _ _ ht) h
  | opq _ => intro _; exact .refl _
  | prop Γ τ _ ht hk hc _ _ ih _ =>
    intro _
    obtain ⟨ps, rfl, rfl, h⟩ := binds_same (C := SameV O P) hk fun i x y v w e1 e2 => by
      by_cases e : v = w
      · exact e ▸ .refl _
      · exact ih i x y v w e1 e2 e (hC _ (hc i x y v w e1 e2 e))
    exact .prop (hT _ _ ht) h
  | rep _ => intro hp; cases hp
  | both _ _ ih _ => intro hp; cases hp with | both h _ => exact ih h

end

/-! ## The program with itself, and with the reads of the chosen members -/

section
variable (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
  (Te : List TypeBinding → List TypeBinding → Prop)

/-- The functions with a law have related results on related arguments, where they have a result on
both. -/
def LawRel : Prop :=
  ∀ {f n m tps tys tps' tys' Ts U vs vs' v w g tparams params ptypes r body},
    lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
    D.Law f (bind_types tparams tps tys) Ts U →
    Te (bind_types tparams tps tys) (bind_types tparams tps' tys') → RL D O P Rep Te Ts vs vs' →
    fcall noGraph O P n f tps tys vs = .Ok v → fcall noGraph O P m f tps' tys' vs' = .Ok w →
      R D O P Rep Te U v w

/-- The functions with a law have a result on arguments when they have one on related arguments. -/
def LawDef : Prop :=
  ∀ {f n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body},
    lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
    D.Law f (bind_types tparams tps tys) Ts U →
    Te (bind_types tparams tps tys) (bind_types tparams tps' tys') → RL D O P Rep Te Ts vs vs' →
    fcall noGraph O P n f tps tys vs = .Ok v → ∃ m w, fcall noGraph O P m f tps' tys' vs' = .Ok w

/-- The constructors with a law give representations of the same class, from related fields that
both satisfy the invariant. -/
def CtorRel : Prop :=
  ∀ {c θ g Ts xs ys}, D.CLaw c θ g Ts → RL D O P Rep Te Ts xs ys → InvHolds O P c θ xs →
    InvHolds O P c θ ys → RepR O P Rep g θ (.ADTV c θ xs) (.ADTV c θ ys)

/-- The invariants of the constructors with a law hold of fields when they hold of related ones. -/
def CtorDef : Prop :=
  ∀ {c θ g Ts xs ys}, D.CLaw c θ g Ts → RL D O P Rep Te Ts xs ys → InvHolds O P c θ xs →
    InvHolds O P c θ ys

end

/-- What is asked of a program whose functions `A` and function values `F` are answered by their
results. -/
structure Checked (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Te : List TypeBinding → List TypeBinding → Prop) (A : Id → Option (List Ty))
    (F : Value → Prop := fun _ => False) : Prop where
  ok : D.Ok O P Rep Te
  refl : ∀ tys, Te tys tys
  eucl : ∀ {a b c}, Te a b → Te a c → Te b c
  /-- The laws that are proved of the functions and the constructors. -/
  lawRel : LawRel D O P Rep Te
  ctorRel : CtorRel D O P Rep Te
  /-- The preconditions and the invariants hold of a whole class or of no member of it. -/
  lawDef : LawDef D O P Rep Te
  ctorDef : CtorDef D O P Rep Te
  /-- The representations are those of equivalences of the program. -/
  sort : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality P c = some f
  /-- The invariants of the constructors with a law, and of those that templates build values with,
  are answered, or read no representation where no function that they call is answered
  (`HeldBy`). -/
  inv : ∀ {c θ k s fs n tparams i eq}, (∃ g Ts, D.CLaw c θ g Ts) ∨ D.Con c θ →
    lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      lookup_sort (sorts P) s = .Ok (.Sort n tparams (some i) eq) →
        (∃ θ', A i = some θ' ∧ tag O [] θ' = θ) ∨ HeldBy P A i
  /-- The read functions are only called to read. -/
  noRead : ∀ {f sel}, readFn P f = some sel →
    A f = none ∧ ∀ tys Ts U, ¬ D.Body f tys Ts U ∧ ¬ D.Law f tys Ts U
  /-- The functions with a law are answered, or read no representation where no function that they
  call is answered (`HeldBy`). -/
  answered : ∀ {f tys Ts U}, D.Law f tys Ts U → A f ≠ none ∨ HeldBy P A f
  /-- The functions that are answered are called at the type arguments that `A` gives them. -/
  inst : ∀ {f θ g tparams params ptypes r body tys Ts U}, A f = some θ →
    lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
      (D.Body f tys Ts U → Te tys (bind_types tparams θ []) ∧ D.Body f (bind_types tparams θ []) Ts U) ∧
      (D.Law f tys Ts U → Te tys (bind_types tparams θ []) ∧ D.Law f (bind_types tparams θ []) Ts U)
  /-- The function values that are related to themselves whatever their code are answered, and have
  related results on related arguments. -/
  fnAns : ∀ {Ts U f}, ¬ D.Opaque → D.Fn Ts U f → F f
  fnRes : ∀ {Ts U f vs vs' n v}, ¬ D.Opaque → D.Fn Ts U f → RL D O P Rep Te Ts vs vs' →
    fapply noGraph O P n f vs = .Ok v →
      ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧ R D O P Rep Te U v w
  /-- The function values are answered as their class, where equivalent code has equivalent
  results. -/
  fnClass : D.Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w
  /-- Where a function value is answered, only closures are related to themselves whatever their code. -/
  fnClo : (∃ v, F v) → ¬ D.Opaque ∧ (∀ {Ts U f}, D.Fn Ts U f → ∃ ps b e, f = .ClosureV ps b e) ∧
    ∀ f θ v, Rep f θ v → mayRep P v = true

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop} {A : Id → Option (List Ty)}
  {F : Value → Prop} {ch : Value → Value}

theorem readRep_of {s sel g c : Id} {θ : List Ty} {x : Value} (hs : RepSel P s sel g)
    (hc : ctorSort P c = some s) : readRep P sel (.ADTV c θ [x]) = .Ok x := by
  obtain ⟨h1, k, t, h2⟩ := hs c hc
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [ctors] at h2
  simp only [readRep, h1, h2, select_field, dite_true]

/-- What the program reads of a value. -/
theorem read_actual (hO : O.Sound) {f sel : Id} (hf : readFn P f = some sel) {n : Int}
    {tps : List Ty} {tys : List TypeBinding} {a x y : Value} (hy : readRep P sel a = .Ok y)
    (h : fcall noGraph O P n f tps tys [a] = .Ok x) : x = y := by
  have h1 := (fcall_mono_all hO (Int.le_max_left n 2) _ _ _ _).ok h
  rw [call_readFn rfl hf (by omega) hy] at h1
  cases h1; rfl

/-- Equivalent values have equivalent representations read of them. -/
theorem readRep_ev (sel : Id) {v w : Value} (h : equiv_value v w = true) :
    Equivalent.RR Equivalent.EV (readRep P sel v) (readRep P sel w) := by
  cases P with
  | Program fs cs ss is eqm ft =>
  by_cases hv : ∃ c tps vs, v = .ADTV c tps vs
  · obtain ⟨c, tps, vs, rfl⟩ := hv
    obtain ⟨ws, rfl, h'⟩ := (Equivalent.eqv_iff _ _).1 h
    simp only [readRep]
    split
    · exact Equivalent.select_field_rr sel _ _ _ h'
    · trivial
  · have hw : ¬ ∃ c tps vs, w = .ADTV c tps vs := by
      rintro ⟨c, tps, vs, rfl⟩
      obtain ⟨ws, rfl, -⟩ := (Equivalent.eqv_iff _ _).1 (Equivalent.eqv_symm h)
      exact hv ⟨_, _, _, rfl⟩
    have e : ∀ u : Value, (¬ ∃ c tps vs, u = .ADTV c tps vs) →
        readRep (.Program fs cs ss is eqm ft) sel u = .Stuck := fun u hu => by
      cases u <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hu
    rw [e v hv, e w hw]
    trivial

/-- Equivalent values have equivalent fields selected of them. -/
theorem selectField_ev (sel : Id) {v w : Value} (h : equiv_value v w = true) :
    Equivalent.RR Equivalent.EV (selectField P v sel) (selectField P w sel) := by
  cases P with
  | Program fs cs ss is eqm ft =>
  by_cases hv : ∃ c tps vs, v = .ADTV c tps vs
  · obtain ⟨c, tps, vs, rfl⟩ := hv
    obtain ⟨ws, rfl, h'⟩ := (Equivalent.eqv_iff _ _).1 h
    simp only [selectField]
    split
    · exact Equivalent.select_field_rr sel _ _ _ h'
    · trivial
    · trivial
  · have hw : ¬ ∃ c tps vs, w = .ADTV c tps vs := by
      rintro ⟨c, tps, vs, rfl⟩
      obtain ⟨ws, rfl, -⟩ := (Equivalent.eqv_iff _ _).1 (Equivalent.eqv_symm h)
      exact hv ⟨_, _, _, rfl⟩
    have e : ∀ u : Value, (¬ ∃ c tps vs, u = .ADTV c tps vs) →
        selectField (.Program fs cs ss is eqm ft) u sel = .Stuck := fun u hu => by
      cases u <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hu
    rw [e v hv, e w hw]
    trivial

/-- The graph that reads the chosen members gives equivalent results to equivalent code, where the
program does. -/
theorem classGraph_code (hch : Choice O P D.F Rep ch) (h : Coded O P Rep)
    (hF : ∀ {v w}, equiv_value v w = true → F v → F w) :
    CodeOk (classGraph O P ch A F) O P := by
  have hO := h.code.sound
  have hC : FEquivalent.AsmRespects (asmC noGraph O P) (asmC noGraph O P) :=
    asmD_code h.code (dstar noGraph O P)
  have happ : ∀ f f', equiv_value f f' = true → ((classGraph O P ch A F).app f = none ∧
      (classGraph O P ch A F).app f' = none) ∨ ∃ g g', (classGraph O P ch A F).app f = some g ∧
        (classGraph O P ch A F).app f' = some g' ∧ ∀ vs ws, Equivalent.EVs vs ws →
          FEquivalent.RL Equivalent.EV (g vs) (g' ws) := by
    intro f f' hf
    by_cases ha : F f
    case neg =>
      have hb : ¬ F f' := fun hb => ha (hF (Equivalent.eqv_symm hf) hb)
      exact .inl ⟨by simp [classGraph, resultApps, ha], by simp [classGraph, resultApps, hb]⟩
    have hb := hF hf ha
    refine .inr ⟨_, _, resultApps_some ha, resultApps_some hb, fun vs ws hv => ?_⟩
    split
    · next h1 =>
      obtain ⟨n, hn⟩ := h1.choose_spec
      obtain ⟨w, hw, e⟩ := (FEquivalent.fapply_rl (A1 := asmC noGraph O P) (A2 := asmC noGraph O P)
        (n := n) (fun _ e f rho v1 v2 ta tb hm => (FEquivalent.feval_respects_k h.code.oracle
          h.code.graph hC h.code.ext _ (n - 1) (Nat.le_refl _) e f rho v1 v2 ta tb hm).1)
        h.code.graph hf hv).ok hn
      have h2 : ∃ v n, fapply noGraph O P n f' ws = .Ok v := ⟨w, n, hw⟩
      rw [dite_eq_left h2]
      obtain ⟨m, hm⟩ := h2.choose_spec
      have e1 := (fapply_mono_all hO (Int.le_max_left n m) _ _).ok hw
      rw [(fapply_mono_all hO (Int.le_max_right n m) _ _).ok hm] at e1
      cases e1
      exact .inr e
    · exact .inl rfl
  refine { h.code with graph := ⟨fun f g hg vs ws hv => ?_, happ, fun s g hg v w hv => ?_,
    fun f θ g hg vs ws hv => ?_, fun v w hv => ?_⟩ }
  case refine_4 =>
    have hw : ∀ v : Value, capMem P ch v = if isCap P v then capDeep P (capRep O P D.F Rep) v else v := fun v => by
      simp only [capMem, funext (capOf_with hch.cap)]
    have hm : ∀ {v w : Value}, equiv_value v w = true → equiv_value (capMem P ch v) (capMem P ch w) = true := by
      intro v w h1
      rw [hw, hw, isCap_ev h1]
      split
      · exact capDeep_ev (fun h2 => by
          rw [capRep_ev h.code.oracle h.ans h.rep h2]; exact Equivalent.eqv_refl _) h1
      · exact h1
    simp only [classGraph]
    by_cases hf : F v
    · rw [ite_eq_left hf, ite_eq_left (hF hv hf)]
      exact mapCaps_ev hm hv
    · rw [ite_eq_right hf, ite_eq_right fun hf' => hf (hF (Equivalent.eqv_symm hv) hf')]
      exact hv
  case refine_3 =>
    simp only [classGraph, resultUnints] at hg
    split at hg
    · next i _ =>
      rcases happ _ _ (Equivalent.eqv_refl (Inox.Joined.interpClo i)) with ⟨h1, -⟩ | ⟨g1, g2, h1, h2, h3⟩
      · cases h1.symm.trans hg
      · cases h1.symm.trans hg
        cases h2.symm.trans hg
        exact h3 _ _ hv
    · cases hg
  case refine_2 =>
    simp only [classGraph, readGraph] at hg
    split at hg <;> cases hg
    have h1 := readRep_ev (P := P) s hv
    simp only [selChosen, hch.code h.code.oracle h.ans h.rep hv]
    cases ha : readRep P s v <;> cases hb : readRep P s w <;> rw [ha, hb] at h1 <;>
      first | exact absurd h1 id | exact FEquivalent.RL.refl_ev _ | exact .inr (selectField_ev s hv)
  simp only [classGraph, Option.or_eq_some_iff] at hg
  rcases hg with hg | ⟨-, hg⟩
  · simp only [readGraph, Option.map_eq_some_iff] at hg
    obtain ⟨sel, -, rfl⟩ := hg
    match vs, ws, hv with
    | [], [], _ => exact .inr trivial
    | [v], [w], hv =>
      simp only [Equivalent.EVs, Equivalent.values_cons, Bool.and_eq_true] at hv
      have h1 := readRep_ev (P := P) sel hv.1
      simp only [readChosen, hch.code h.code.oracle h.ans h.rep hv.1]
      cases ha : readRep P sel v <;> cases hb : readRep P sel w <;> rw [ha, hb] at h1 <;>
        first | exact absurd h1 id | exact FEquivalent.RL.refl_ev _
    | _ :: _ :: _, _ :: _ :: _, _ => exact .inr trivial
    | [], _ :: _, hv | _ :: _, [], hv | [_], _ :: _ :: _, hv | _ :: _ :: _, [_], hv =>
      simp [Equivalent.EVs] at hv
  · obtain ⟨θ, hA, rfl⟩ : ∃ θ, A f = some θ ∧ _ := by
      simpa only [resultGraph, Option.map_eq_some_iff] using hg
    obtain ⟨g, hg', hr⟩ := resultGraph_ok (P := P) (A := A) hO hA
    have e : g = _ := Option.some.inj (hg'.symm.trans (resultGraph_some hA))
    rw [← e]
    -- a result on the first arguments is matched by one on the others
    have go : ∀ {vs ws : List Value} {v : Value}, Equivalent.EVs vs ws → g vs = .Ok v →
        ∃ w, g ws = .Ok w ∧ Equivalent.EV v w := by
      intro vs ws v hv h1
      obtain ⟨n, hn⟩ := (hr vs v).1 h1
      obtain ⟨ps, hps, -⟩ := Equivalent.refl_types
        (tys1 := []) (tys2 := []) θ [] Equivalent.Diag.nil fun t _ _ hd =>
          Equivalent.refl_type (Equivalent.TEq.self []) hd t
      obtain ⟨w, hw, e⟩ := (FEquivalent.fcall_rl (A1 := asmC noGraph O P) (A2 := asmC noGraph O P)
        (n := n) (fun _ e f rho v1 v2 ta tb hm => (FEquivalent.feval_respects_k h.code.oracle
          h.code.graph hC h.code.ext _ (n - 1) (Nat.le_refl _) e f rho v1 v2 ta tb hm).1)
        h.code.graph f hps hv).ok hn
      exact ⟨w, (hr ws w).2 ⟨n, hw⟩, e⟩
    cases h1 : g vs with
    | Ok v =>
      obtain ⟨w, h2, e⟩ := go hv h1
      rw [h2]; exact .inr e
    | OutOfFuel => exact .inl rfl
    | Stuck => rw [e] at h1; dsimp only at h1; split at h1 <;> cases h1

/-- Lists of equal values are equal. -/
theorem veq_all (hO : O.Sound) : ∀ {xs ys : List Value}, xs.length = ys.length →
    (∀ p ∈ xs.zip ys, Veq O P p.1 p.2 true) → Ev (fun n => O.values_eq P n xs ys) true
  | [], [], _, _ => ⟨0, fun n _ => by dsimp only; rw [hO.values_eq]⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hl, h => by
    obtain ⟨N, h1⟩ := h (x, y) (.head _)
    obtain ⟨M, h2⟩ := veq_all hO (xs := xs) (ys := ys) (by simpa using hl) fun p hp => h p (.tail _ hp)
    refine ⟨max N M, fun n hn => ?_⟩
    dsimp only at h1 h2 ⊢
    rw [hO.values_eq]
    simp only [h1 n (by omega), h2 n (by omega), dite_true]

/-- A value of a shape is alike the one where the members of the classes of the values that it holds replace
these. -/
theorem capDeep_alike (hO : O.Sound) (hL : Laws O P Rep) {F : Id → List Ty → Option (List Shape)} {r : Value → Value}
    (hr : ∀ {S v}, Good O P F Rep S v → Alike O P F Rep S v (r v)) : ∀ (n : Nat) {S : Shape} {v : Value}, sizeOf v < n →
      Good O P F Rep S v → Alike O P F Rep S v (capDeep P r v) := by
  intro n
  induction n with
  | zero => intro S v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro S v hn hv
  -- the values that a value holds
  have key : ∀ {xs : List Value} {ss : List Shape}, (∀ x ∈ xs, sizeOf x < n) → xs.length = ss.length →
      (∀ p ∈ xs.zip ss, Good O P F Rep p.2 p.1) → (∀ p ∈ (capDeeps P r xs).zip ss, Good O P F Rep p.2 p.1) ∧
        ∀ p ∈ xs.zip (capDeeps P r xs), Veq O P p.1 p.2 true := by
    intro xs
    induction xs with
    | nil => intro ss _ _ _; exact ⟨fun _ h => by simp [capDeeps] at h, fun _ h => by cases h⟩
    | cons x xs ihx =>
      intro ss h1 h2 h3
      cases ss with
      | nil => simp at h2
      | cons s ss =>
      have a := ih (h1 x (.head _)) (h3 (x, s) (.head _))
      obtain ⟨b1, b2⟩ := ihx (ss := ss) (fun y hy => h1 y (.tail _ hy)) (by simpa using h2)
        fun p hp => h3 p (.tail _ hp)
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> rcases List.mem_cons.1 hp with rfl | hp
      · exact a.2.1
      · exact b1 p hp
      · exact a.2.2
      · exact b2 p hp
  have hlen : ∀ xs, (capDeeps P r xs).length = xs.length := fun xs => by rw [capDeeps_eq, List.length_map]
  cases v with
  | SetV b xs => simpa only [capDeep] using hr hv
  | BagV b xs => simpa only [capDeep] using hr hv
  | TupleV xs =>
    simp only [capDeep]
    split
    · exact alike_refl hO hL hv
    obtain ⟨h1, h2⟩ := id hv
    cases h1 with
    | base h => cases h
    | @tuple ss _ hl h1 =>
    cases h2 with
    | base h => cases h
    | tuple h2 =>
    obtain ⟨a, b⟩ := key (xs := xs) (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp only [Value.TupleV.sizeOf_spec] at hn; omega) hl
      fun p hp => ⟨h1 p hp, h2 p hp⟩
    refine ⟨hv, ⟨.tuple (by rw [hlen, hl]) fun p hp => (a p hp).1, .tuple fun p hp => (a p hp).2⟩, ?_⟩
    obtain ⟨N, h⟩ := veq_all (P := P) hO (hlen xs).symm b
    exact ⟨N, fun n hn => by dsimp only; rw [ve_tuple hO.toSoundRest]; exact h n hn⟩
  | ADTV c θ xs =>
    simp only [capDeep]
    split
    · exact hr hv
    next hq =>
    split
    swap
    · exact alike_refl hO hL hv
    next hi =>
    simp only [Bool.and_eq_true] at hi
    obtain ⟨h1, h2⟩ := id hv
    cases h1 with
    | base h => cases h
    | quot _ h _ => rw [h] at hq; exact absurd rfl hq
    | @adt s _ _ ss _ hs he hF hl h1 =>
    cases h2 with
    | base h => cases h
    | quot h => rw [h] at hq; exact absurd rfl hq
    | adt _ h2 =>
    obtain ⟨a, b⟩ := key (xs := xs) (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp only [Value.ADTV.sizeOf_spec] at hn; omega) hl
      fun p hp => ⟨h1 p hp, h2 ss hF p hp⟩
    refine ⟨hv, ⟨.adt hs he hF (by rw [hlen, hl]) fun p hp => (a p hp).1,
      .adt (valid_noInv hi.1) fun ss' hF' p hp => ?_⟩, ?_⟩
    · rw [hF] at hF'; cases hF'; exact (a p hp).2
    · obtain ⟨N, h⟩ := veq_all (P := P) hO (hlen xs).symm b
      exact ⟨N, fun n hn => by dsimp only; rw [ve_adt_none hO.toSoundRest he, ite_eq_left rfl]; exact h n hn⟩
  | _ => simpa only [capDeep] using alike_refl hO hL hv

/-- Values that are related are so where members of the classes of the values that they hold replace these. -/
theorem r_capRep (hO : O.Sound) (hL : Laws O P Rep) (hs : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality P c = some f)
    (hm : ∀ f θ v, Rep f θ v → mayRep P v = true)
    (hn : ¬ D.Opaque) (hF : ∀ {Ts U f}, D.Fn Ts U f → ∃ ps b e, f = .ClosureV ps b e) {T : ST} {a b : Value}
    (h : R D O P Rep Te T a b) : ∀ {r r' : Value → Value},
      (∀ v, r v = v ∨ r v = capDeep P (capRep O P D.F Rep) v) →
      (∀ v, r' v = v ∨ r' v = capDeep P (capRep O P D.F Rep) v) → R D O P Rep Te T (r a) (r' b) := by
  have hG := hL.glaws hO
  have hB := hL.boolEqvs hO
  have hc : ∀ {S v}, Good O P D.F Rep S v → Alike O P D.F Rep S v (capRep O P D.F Rep v) := fun {S v} hv => by
    obtain ⟨-, h2, h3⟩ := capRep_alike hO hG (S := S) (v := v) ⟨hasS_boolRep hB hv.1, hv.2⟩
    exact ⟨hv, ⟨hasS_of_boolRep h2.1, h2.2⟩, h3⟩
  have hr : ∀ {q : Value → Value}, (∀ v, q v = v ∨ q v = capDeep P (capRep O P D.F Rep) v) →
      ∀ {S v}, Good O P D.F Rep S v → Alike O P D.F Rep S v (q v) := fun {q} hq {S v} hv => by
    rcases hq v with e | e <;> rw [e]
    · exact alike_refl hO hL hv
    · exact capDeep_alike hO hL hc _ (Nat.lt_succ_self _) hv
  have hp0 : ∀ {f θ v}, Rep f θ v → RepR O P Rep f θ v v := fun {f θ v} hv => by
    obtain ⟨c, hc⟩ := hs hv
    exact ⟨hv, hv, hL.refl c f θ v hc hv⟩
  have hp1 : ∀ {f θ v}, Rep f θ v → RepR O P Rep f θ v (capRep O P D.F Rep v) := fun {f θ v} hv => by
    obtain ⟨c, hc⟩ := hs hv
    have h := (capRep_same (F := D.F) hO hG v).2.2.2 c f θ hc
    exact ⟨hv, h.1.1 hv, (h.2 hv).bool (hB c f θ _ _ hc hv (h.1.1 hv))⟩
  have hp : ∀ {q : Value → Value}, (∀ v, q v = v ∨ q v = capDeep P (capRep O P D.F Rep) v) →
      ∀ {f θ v}, Rep f θ v → RepR O P Rep f θ v (q v) := fun {q} hq {f θ v} hv => by
    rcases hq v with e | e <;> rw [e]
    · exact hp0 hv
    · have hm := hm f θ v hv
      cases v with
      | SetV => simpa only [capDeep] using hp1 hv
      | BagV => simpa only [capDeep] using hp1 hv
      | TupleV => simpa only [capDeep, hm, ite_true] using hp0 hv
      | ADTV =>
        simp only [capDeep, hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
        split
        · exact hp1 hv
        · exact hp0 hv
      | _ => simpa only [capDeep] using hp0 hv
  have hid : ∀ v : Value, (fun w => w) v = v ∨ (fun w => w) v = capDeep P (capRep O P D.F Rep) v := fun _ => .inl rfl
  have hdp : ∀ v : Value, capDeep P (capRep O P D.F Rep) v = v ∨
      capDeep P (capRep O P D.F Rep) v = capDeep P (capRep O P D.F Rep) v := fun _ => .inr rfl
  -- where values are related position by position, the members of those that one holds replace these or not
  have all : ∀ {Ts : List ST} {xs ys : List Value} {r r' : Value → Value},
      (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a → ys[i]? = some b → R D O P Rep Te T (r a) (r' b)) →
      ∀ (i : Nat) T a b, Ts[i]? = some T → (xs.map r)[i]? = some a → (ys.map r')[i]? = some b → R D O P Rep Te T a b := by
    intro Ts xs ys r r' h i T a b h1 h2 h3
    rw [List.getElem?_map, Option.map_eq_some_iff] at h2 h3
    obtain ⟨a', h2, rfl⟩ := h2
    obtain ⟨b', h3, rfl⟩ := h3
    exact h i T a' b' h1 h2 h3
  -- a tuple or a construction is replaced as the values that it holds are, or stays
  have tup : ∀ {q : Value → Value}, (∀ v, q v = v ∨ q v = capDeep P (capRep O P D.F Rep) v) → ∀ xs,
      ∃ q' : Value → Value, (∀ v, q' v = v ∨ q' v = capDeep P (capRep O P D.F Rep) v) ∧ q (.TupleV xs) = .TupleV (xs.map q') :=
    fun {q} hq xs => by
      rcases hq (.TupleV xs) with e | e
      · exact ⟨_, hid, by rw [e]; simp⟩
      · simp only [capDeep] at e
        split at e
        · exact ⟨_, hid, by rw [e]; simp⟩
        · exact ⟨_, hdp, by rw [e, capDeeps_eq]⟩
  have adt : ∀ {q : Value → Value}, (∀ v, q v = v ∨ q v = capDeep P (capRep O P D.F Rep) v) → ∀ {c θ xs},
      sort_equality P c = none → ∃ q' : Value → Value, (∀ v, q' v = v ∨ q' v = capDeep P (capRep O P D.F Rep) v) ∧
        q (.ADTV c θ xs) = .ADTV c θ (xs.map q') ∧ (noInvCtor P c = true ∨ xs.map q' = xs) :=
    fun {q} hq {c θ xs} hc => by
      rcases hq (.ADTV c θ xs) with e | e
      · exact ⟨_, hid, by rw [e]; simp, .inr (by simp)⟩
      · simp only [capDeep, hc, Option.isSome_none, Bool.false_eq_true, ite_false] at e
        split at e
        · next hi =>
          simp only [Bool.and_eq_true] at hi
          exact ⟨_, hdp, by rw [e, capDeeps_eq], .inl hi.1⟩
        · exact ⟨_, hid, by rw [e]; simp, .inr (by simp)⟩
  induction h with
  | sh h =>
    intro r r' h1 h2
    exact .sh (alike_trans hO hL (alike_symm hO hL (hr h1 h.1)) (alike_trans hO hL h (hr h2 h.2.1)))
  | tup a1 a2 a3 ih =>
    intro r r' h1 h2
    obtain ⟨q, b1, e1⟩ := tup h1 _
    obtain ⟨q', b2, e2⟩ := tup h2 _
    rw [e1, e2]
    exact .tup (by rw [List.length_map, a1]) (by rw [List.length_map, a2])
      (all fun i T a b c1 c2 c3 => ih i T a b c1 c2 c3 b1 b2)
  | adt a0 a1 a2 a3 a4 a5 a6 a7 ih =>
    intro r r' h1 h2
    obtain ⟨q, b1, e1, i1⟩ := adt h1 a1
    obtain ⟨q', b2, e2, i2⟩ := adt h2 a1
    rw [e1, e2]
    exact .adt a0 a1 a2 (by rw [List.length_map, a3]) (by rw [List.length_map, a4])
      (all fun i T a b c1 c2 c3 => ih i T a b c1 c2 c3 b1 b2)
      (i1.elim valid_noInv fun e => e.symm ▸ a6) (i2.elim valid_noInv fun e => e.symm ▸ a7)
  | raw a0 a1 a2 a3 a4 a5 ih =>
    intro r r' h1 h2
    obtain ⟨q, b1, e1, -⟩ := adt h1 a1
    obtain ⟨q', b2, e2, -⟩ := adt h2 a1
    rw [e1, e2]
    exact .raw a0 a1 a2 (by rw [List.length_map, a3]) (by rw [List.length_map, a4])
      (all fun i T a b c1 c2 c3 => ih i T a b c1 c2 c3 b1 b2)
  | map l q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    intro r r' h1 h2
    rw [show r _ = _ from (h1 _).elim id id, show r' _ = _ from (h2 _).elim id id]
    exact .map l q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | clo Γ τ a1 a2 a3 a4 a5 a6 a7 =>
    intro r r' h1 h2
    rw [show r _ = _ from (h1 _).elim id id, show r' _ = _ from (h2 _).elim id id]
    exact .clo Γ τ a1 a2 a3 a4 a5 a6 a7
  | opq h =>
    intro r r' h1 h2
    obtain ⟨ps, b, e, rfl⟩ := hF (h.resolve_left hn)
    rw [show r _ = _ from (h1 _).elim id id, show r' _ = _ from (h2 _).elim id id]
    exact .opq h
  | prop Γ τ a1 a2 a3 a4 a5 a6 =>
    intro r r' h1 h2
    rw [show r _ = _ from (h1 _).elim id id, show r' _ = _ from (h2 _).elim id id]
    exact .prop Γ τ a1 a2 a3 a4 a5 a6
  | rep h =>
    intro r r' h1 h2
    obtain ⟨c, hc⟩ := hs h.1
    obtain ⟨p1, p2, n, p3⟩ := hp h1 h.1
    obtain ⟨-, q2, k, q3⟩ := hp h2 h.2.1
    obtain ⟨m, p4⟩ := hL.symm c _ _ _ _ _ hc p1 p2 p3
    obtain ⟨-, hb, i, h3⟩ := h
    obtain ⟨j, h4⟩ := hL.trans c _ _ _ _ _ _ _ hc p2 p1 hb p4 h3
    exact .rep ⟨p2, q2, hL.trans c _ _ _ _ _ _ _ hc p2 hb q2 h4 q3⟩
  | both _ _ i1 i2 =>
    intro r r' h1 h2
    exact .both (i1 h1 h2) (i2 h1 h2)

/-- The closures of the graph capture values that are related where those of the environment are. -/
theorem clo_class (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A F) (hch : Choice O P D.F Rep ch)
    {G G' : Graph} (hG : G = noGraph ∨ G = classGraph O P ch A F) (hG' : G' = noGraph ∨ G' = classGraph O P ch A F)
    (ps : List Param) (b : Expr) (e e' : Env) :
    ∃ r r' : Value → Value, G.clo (.ClosureV ps b e) = mapCaps r (.ClosureV ps b e) ∧
      G'.clo (.ClosureV ps b e') = mapCaps r' (.ClosureV ps b e') ∧
        ∀ T v w, R D O P Rep Te T v w → R D O P Rep Te T (r v) (r' w) := by
  by_cases hF : ∃ v, F v
  · have key : ∀ {G : Graph}, (G = noGraph ∨ G = classGraph O P ch A F) → ∀ v, ∃ r : Value → Value,
        G.clo v = mapCaps r v ∧ ∀ w, r w = w ∨ r w = capDeep P (capRep O P D.F Rep) w := by
      intro G hG v
      have hid : ∃ r : Value → Value, v = mapCaps r v ∧
          ∀ w, r w = w ∨ r w = capDeep P (capRep O P D.F Rep) w :=
        ⟨fun w => w, (mapCaps_id v).symm, fun _ => .inl rfl⟩
      rcases hG with rfl | rfl
      · exact hid
      · by_cases hv : F v
        · refine ⟨capMem P ch, by simp only [classGraph, ite_eq_left hv], fun w => ?_⟩
          simp only [capMem, funext (capOf_with hch.cap)]
          cases isCap P w <;> simp
        · simp only [classGraph, ite_eq_right hv]; exact hid
    obtain ⟨r, e1, h1⟩ := key hG (.ClosureV ps b e)
    obtain ⟨r', e2, h2⟩ := key hG' (.ClosureV ps b e')
    obtain ⟨hn, hc, hm⟩ := h.fnClo hF
    exact ⟨r, r', e1, e2, fun T v w hr => r_capRep hO hL h.sort hm hn hc hr h1 h2⟩
  · have key : ∀ {G : Graph}, (G = noGraph ∨ G = classGraph O P ch A F) → ∀ v,
        G.clo v = mapCaps (fun w => w) v := by
      intro G hG v
      rw [mapCaps_id]
      rcases hG with rfl | rfl
      · rfl
      · simp only [classGraph, ite_eq_right fun hv => hF ⟨v, hv⟩]
    exact ⟨_, _, key hG _, key hG' _, fun _ _ _ hr => hr⟩

section
variable (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A F)
include hO h

/-- The functions with a law have related results on related arguments, and have one when they have
one on the others. -/
theorem Checked.law (f : Id) : Dir D O P Rep Te D.Law noGraph noGraph f := by
  intro n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hf hE ht hr hv
  obtain ⟨m, w, hw⟩ := h.lawDef hf hE ht hr hv
  exact ⟨w, ⟨m, fun m' hm => (fcall_mono_all hO hm _ _ _ _).ok hw⟩, h.lawRel hf hE ht hr hv hw⟩

omit hO in
theorem Checked.ctor {c : Id} {θ : List Ty} {g : Id} {Ts : List ST} {xs ys : List Value}
    (hc : D.CLaw c θ g Ts) (hr : RL D O P Rep Te Ts xs ys) (hi : InvHolds O P c θ xs) :
    RepR O P Rep g θ (.ADTV c θ xs) (.ADTV c θ ys) :=
  h.ctorRel hc hr hi (h.ctorDef hc hr hi)

omit hO h in
/-- The construction of a value finds that its invariant holds. -/
theorem inv_self {c : Id} {tps : List Ty} {tys : List TypeBinding} {vars : List Binding}
    {xs : List Value} {n : Int} {v : Value}
    (hv : fconstruct noGraph O P n (.Env tys vars) c tps xs = .Ok v) :
    InvHolds O P c (tag O tys tps) xs := by
  intro k s fs m tparams inv eq hk hs
  cases P with
  | Program fs' cs ss is eqm ft =>
  simp only [ctors, sorts] at hk hs
  rw [fconstructA] at hv
  simp only [hk, hs, env_types] at hv
  split at hv <;> try cases hv
  next r hr =>
  refine ⟨tps, tys, n, r, rfl, hr, ?_⟩
  split at hv
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl⟩
  · cases hv

omit hO h in
/-- A value is built where its invariant, if it has one, has a true result. -/
theorem construct_of {G : Graph} {c : Id} {tps : List Ty} {tys : List TypeBinding}
    {vars : List Binding} {xs : List Value} (h : InvAll O P c (tag O tys tps) xs)
    (hc : ∀ {k s fs n tparams i eq}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      lookup_sort (sorts P) s = .Ok (.Sort n tparams (some i) eq) →
        (∀ tps' tys', tag O tys' tps' = tag O tys tps → ∃ m r,
          fcall noGraph O P m i tps' tys' [.ADTV c (tag O tys tps) xs] = .Ok r ∧ r = .BoolV true) →
          ∃ r, Ev (fun m => fcall G O P m i tps tys [.ADTV c (tag O tys tps) xs]) r ∧
            r = .BoolV true) :
    Ev (fun m => fconstruct G O P m (.Env tys vars) c tps xs) (.ADTV c (tag O tys tps) xs) := by
  obtain ⟨k, s, fs, n, tparams, inv, eq, hk, hs, hi⟩ := h
  cases P with
  | Program fs' cs ss is eqm ft =>
  cases inv with
  | none =>
    refine ev_const fun m => ?_
    simp only [ctors, sorts] at hk hs
    rw [fconstructA]; simp only [hk, hs, env_types, tag]
  | some i =>
    obtain ⟨r, h1, h2⟩ := hc hk hs (hi i rfl)
    simp only [ctors, sorts] at hk hs
    refine h1.step1 fun m e => ?_
    simp only [tag] at e
    rw [fconstructA]
    simp only [hk, hs, env_types, tag, e]
    subst h2; rfl

omit h in
theorem build_self {c : Id} {tps : List Ty} {tys : List TypeBinding} {vars : List Binding}
    {xs : List Value} (h : InvAll O P c (tag O tys tps) xs) :
    Ev (fun m => fconstruct noGraph O P m (.Env tys vars) c tps xs) (.ADTV c (tag O tys tps) xs) :=
  construct_of h fun _ _ H =>
    let ⟨m, r, h1, h2⟩ := H _ _ rfl
    ⟨r, ⟨m, fun _ hm => (fcall_mono_all hO hm _ _ _ _).ok h1⟩, h2⟩

omit hO h in
theorem isRep_of_repSel {s sel g c : Id} (hs : RepSel P s sel g) (hc : ctorSort P c = some s) :
    IsRep P sel := by
  obtain ⟨h1, k, t, h2⟩ := hs c hc
  cases P with
  | Program fs cs ss is eqm ft =>
  exact ⟨c, k, s, t, by rw [h1]; rfl, h2⟩

omit hO h in
theorem readRep_plain {c : Id} (hq : sort_equality P c = none) (sel : Id) (tps : List Ty)
    (vs : List Value) : readRep P sel (.ADTV c tps vs) = .Stuck := by
  cases P with
  | Program fs cs ss is eqm ft => simp only [readRep, hq]

omit hO h in
theorem selectField_of_readRep {sel : Id} {v x : Value} (hr : readRep P sel v = .Ok x) :
    selectField P v sel = .Ok x := by
  cases P with
  | Program fs cs ss is eqm ft =>
  cases v <;> simp only [readRep, reduceCtorEq] at hr
  simp only [selectField]
  split at hr
  · next k hk => rw [hk]; exact hr
  · cases hr

omit hO h in
theorem select_classGraph {sel : Id} (hs : IsRep P sel) (v : Value) :
    (classGraph O P ch A F).select P sel v = selChosen P ch sel v := by
  simp only [Graph.select, classGraph, readGraph, hs, ite_true]

omit hO h in
theorem sel_classGraph_none {sel : Id} (hs : ¬ IsRep P sel) : (classGraph O P ch A F).sel sel = none := by
  simp only [classGraph, readGraph, hs, ite_false]

omit hO h in
theorem select_classGraph_plain {sel c : Id} (hq : sort_equality P c = none) (tps : List Ty)
    (vs : List Value) : (classGraph O P ch A F).select P sel (.ADTV c tps vs) =
      selectField P (.ADTV c tps vs) sel := by
  by_cases hs : IsRep P sel
  · rw [select_classGraph hs, selChosen, readRep_plain hq]
  · simp only [Graph.select, sel_classGraph_none hs]

include hL in
/-- The program relates with itself. -/
theorem calls_self : Calls D O P Rep Te noGraph noGraph where
  code h := ⟨h.2.code, h.2.code⟩
  law := h.law hO
  body _ := .inr ⟨rfl, rfl⟩
  ctor hc hr hv := h.ctor hc hr (inv_self hv)
  con _ hv := inv_self hv
  inv := .inl ⟨r_left hO hL h.sort h.refl, h.refl, inv_self⟩
  build _ hv := build_self hO hv
  app hn _ _ _ _ _ _ _ _ ha _ hr hv := by
    obtain ⟨hD, rfl⟩ := ha.resolve_right fun h => h.elim (fun h => h rfl) fun h => h rfl
    obtain ⟨m, w, hw, r⟩ := h.fnRes hn hD hr hv
    exact ⟨w, ⟨m, fun m' hm => (fapply_mono_all hO hm _ _).ok hw⟩, r⟩
  unint := ⟨.of_unfolds P, .of_unfolds P⟩
  clo _ _ _ _ := ⟨fun w => w, fun w => w, (mapCaps_id _).symm, (mapCaps_id _).symm, fun _ _ _ hr => hr⟩
  read := by
    intro f sel s g θ a b n tps tys tps' tys' x hf hs hr hx
    obtain ⟨c, d, x', y, rfl, rfl, hc, hd, r⟩ := r_rep_of hO hs hr
    cases read_actual hO hf (readRep_of hs hc) hx
    exact ⟨y, ⟨2, fun m hm => call_readFn rfl hf (by omega) (readRep_of hs hd)⟩, r⟩
  sel hs r hx := sel_reads hO hs r hx
  nonrep _ := ⟨rfl, rfl⟩
  plain _ := ⟨Graph.select_reads _ _ _ _, Graph.select_reads _ _ _ _⟩

omit hO h in
theorem classGraph_answered {f : Id} {θ : List Ty} (hr : readFn P f = none) (hA : A f = some θ)
    (hO : O.Sound) {X : Asm} {n : Int} {tps : List Ty} {tys : List TypeBinding} {vs : List Value}
    {v : Value} : fcallA X (classGraph O P ch A F) O P n f tps tys vs = .Ok v ↔
      0 < n ∧ ∃ m, fcall noGraph O P m f θ [] vs = .Ok v := by
  obtain ⟨g, hg, h⟩ := resultGraph_ok hO hA (P := P)
  have e : classGraph O P ch A F f = some g := by
    simp only [classGraph, readGraph, hr, Option.map_none, Option.none_or, hg]
  rw [fcallA, ← h]
  by_cases hn : n ≤ 0
  · simp [hn, show ¬ 0 < n by omega]
  · simp [hn, e, show 0 < n by omega]

omit hO h in
theorem classGraph_none' {f : Id} (hr : readFn P f = none) (hA : A f = none) :
    classGraph O P ch A F f = none := by
  simp [classGraph, readGraph, resultGraph, hr, hA]

omit hO in
theorem readFn_none {f : Id} {tys : List TypeBinding} {Ts : List ST} {U : ST}
    (hE : D.Body f tys Ts U ∨ D.Law f tys Ts U) : readFn P f = none := by
  cases hr : readFn P f with
  | none => rfl
  | some sel =>
    exact absurd hE (not_or.2 (((h.noRead hr).2 tys Ts U)))

/-- The construction of a value finds that its invariant holds in the program itself, where the
invariant is answered. -/
theorem inv_class {c : Id} {tps : List Ty} {tys : List TypeBinding} {vars : List Binding}
    {xs : List Value} {n : Int} {v : Value}
    (hc : (∃ g Ts, D.CLaw c (tag O tys tps) g Ts) ∨ D.Con c (tag O tys tps))
    (hv : fconstruct (classGraph O P ch A F) O P n (.Env tys vars) c tps xs = .Ok v) :
    InvHolds O P c (tag O tys tps) xs := by
  intro k s fs m tparams inv eq hk hs
  have ans : ∀ n' r, fcallA (asmC (classGraph O P ch A F) O P) (classGraph O P ch A F) O P n' inv tps tys
      [.ADTV c (tag O tys tps) xs] = .Ok r → ∃ θ' tys' m, tag O tys' θ' = tag O tys tps ∧
        fcall noGraph O P m inv θ' tys' [.ADTV c (tag O tys tps) xs] = .Ok r := by
    intro n' r hr
    rcases h.inv hc hk hs with ⟨θ', hA, ht⟩ | hH
    · have hnr : readFn P inv = none := by
        cases hr : readFn P inv with
        | none => rfl
        | some sel => rw [(h.noRead hr).1] at hA; cases hA
      obtain ⟨-, m, hm⟩ := (classGraph_answered (F := F) (ch := ch) hnr hA hO).1 hr
      exact ⟨θ', [], m, ht, hm⟩
    · exact ⟨tps, tys, n', rfl, (fcall_heldBy hH _ _ _ _).symm.trans hr⟩
  cases P with
  | Program fs' cs ss is eqm ft =>
  simp only [ctors, sorts] at hk hs
  rw [fconstructA] at hv
  simp only [hk, hs, env_types] at hv
  split at hv <;> try cases hv
  next r hr =>
  obtain ⟨θ', tys', m, ht, hm⟩ := ans _ _ hr
  refine ⟨θ', tys', m, r, ht, hm, ?_⟩
  split at hv
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl⟩
  · cases hv

theorem build_class {c : Id} {tps : List Ty} {tys : List TypeBinding} {vars : List Binding}
    {xs : List Value} (hc : D.Con c (tag O tys tps)) (hv : InvAll O P c (tag O tys tps) xs) :
    Ev (fun m => fconstruct (classGraph O P ch A F) O P m (.Env tys vars) c tps xs)
      (.ADTV c (tag O tys tps) xs) :=
  construct_of hv fun {k s fs n tparams i eq} hk hs H => by
    rcases h.inv (.inr hc) hk hs with ⟨θ', hA, ht⟩ | hH
    swap
    · obtain ⟨m, r, h1, h2⟩ := H tps tys rfl
      refine ⟨r, ⟨m, fun m' hm => ?_⟩, h2⟩
      dsimp only; rw [fcall_heldBy hH]
      exact (fcall_mono_all hO hm _ _ _ _).ok h1
    have hnr : readFn P i = none := by
      cases hr : readFn P i with
      | none => rfl
      | some sel => rw [(h.noRead hr).1] at hA; cases hA
    obtain ⟨m, r, h1, h2⟩ := H θ' [] ht
    exact ⟨r, ⟨1, fun m' hm => (classGraph_answered hnr hA hO).2 ⟨by omega, m, h1⟩⟩, h2⟩

include hL in
/-- The results of the program are related to those with the reads of the chosen members. -/
theorem calls_chosen (hch : Choice O P D.F Rep ch) :
    Calls D O P Rep Te noGraph (classGraph O P ch A F) := by
  have ans : ∀ {f θ n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body},
      A f = some θ → lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
      (D.Body f (bind_types tparams tps tys) Ts U ∨ D.Law f (bind_types tparams tps tys) Ts U) →
      RL D O P Rep Te Ts vs vs' → fcall noGraph O P n f tps tys vs = .Ok v →
      ∃ w, Ev (fun m => fcall (classGraph O P ch A F) O P m f tps' tys' vs') w ∧
        R D O P Rep Te U v w := by
    intro f θ n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hA hf hE hr hv
    have ht : Te (bind_types tparams tps tys) (bind_types tparams θ []) :=
      hE.elim (fun h' => ((h.inst hA hf).1 h').1) fun h' => ((h.inst hA hf).2 h').1
    obtain ⟨w, hw, r⟩ := calls_ok hO hL h.ok (calls_self hO hL h) f hf hE ht hr hv
    exact ⟨w, ⟨1, fun m hm => (classGraph_answered (readFn_none h hE) hA hO).2
      ⟨by omega, hw.at⟩⟩, r⟩
  refine ⟨fun hc => ⟨hc.2.code, classGraph_code hch hc.2 (h.fnClass hc)⟩, fun f => ?_, fun f => ?_,
    (calls_self hO hL h).ctor, fun _ hv => inv_self hv,
    fun hc hv => build_class hO h hc hv, .inr fun hi hr hv => ⟨inv_self hv, ?_⟩, ?_,
    ⟨.of_unfolds P, unints_classGraph O P ch A F⟩,
    clo_class hO hL h hch (.inl rfl) (.inr rfl), ?_, ?_,
    fun h => ⟨rfl, sel_classGraph_none h⟩,
    fun hq => ⟨Graph.select_reads _ _ _ _, select_classGraph_plain hq _ _⟩⟩
  · intro n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hf hE ht hr hv
    rcases h.answered hE with hA | hH
    · obtain ⟨θ, hA⟩ := Option.ne_none_iff_exists'.1 hA
      exact ans hA hf (.inr hE) hr hv
    · obtain ⟨w, hw, r⟩ := calls_ok hO hL h.ok (calls_self hO hL h) f hf (.inr hE) ht hr hv
      obtain ⟨N, hN⟩ := hw
      exact ⟨w, ⟨N, fun m hm => (fcall_heldBy hH _ _ _ _).trans (hN m hm)⟩, r⟩
  · cases hr : readFn P f with
    | some sel =>
      exact .inl fun _ hE _ _ _ => absurd hE ((h.noRead hr).2 _ _ _).1
    | none =>
      cases hA : A f with
      | none => exact .inr ⟨rfl, classGraph_none' hr hA⟩
      | some θ => exact .inl fun hf hE _ hr hv => ans hA hf (.inl hE) hr hv
  · obtain ⟨m, hm⟩ := (construct_ok (vs' := []) hO h.ok (calls_self hO hL h) (Asm.Le.refl _)
      (fun _ => fundamental hO hL h.ok (calls_self hO hL h) _)
      (truths_asmC hO hL h.ok (calls_self hO hL h)) (h.refl _) hi hr hv).2.at
    exact inv_self hm
  · intro hn Ts U f f' vs vs' n v ha hf hr hv
    have hF : F f' := by
      rcases ha with ⟨hD, rfl⟩ | ha | ha
      · exact h.fnAns hn hD
      · exact absurd rfl ha
      · by_contra hF; exact ha (by simp [classGraph, resultApps, hF])
    obtain ⟨w, hw, r⟩ := apply_ok hO (calls_self hO hL h) (Asm.Le.refl _)
      (fun _ => fundamental hO hL h.ok (calls_self hO hL h) _) hn hf hr hv
    exact ⟨w, ⟨1, fun m hm => (classGraph_applied hO hF).2 ⟨by omega, hw.at⟩⟩, r⟩
  · intro f sel s g θ a b n tps tys tps' tys' x hf hs hr hx
    obtain ⟨c, d, x', y, rfl, rfl, hc, hd, -⟩ := r_rep_of hO hs hr
    cases read_actual hO hf (readRep_of hs hc) hx
    have hb := (r_sh.1 hr).2.1
    obtain ⟨m1, m2⟩ := hch.mem _ _ _ hb.1
    have good : Good O P D.F Rep (.adt s θ) (ch (.ADTV d θ [y])) := by
      refine ⟨m1, ?_⟩
      generalize ch (.ADTV d θ [y]) = z at m1
      cases m1 with
      | adt h1 h2 => rw [(hs _ h1).1] at h2; cases h2
      | quot h1 h2 _ => exact .quot h2
    have hr' := alike_trans hO hL (r_sh.1 hr) ⟨hb, good, m2⟩
    obtain ⟨c', d', x'', z, e1, e2, -, hd', r⟩ := r_rep_of hO hs (.sh hr' : R D O P Rep Te _ _ _)
    cases e1
    refine ⟨z, ⟨1, fun m hm => ?_⟩, r⟩
    dsimp only
    rw [call_readGraph hf (by omega), readChosen, readRep_of hs hd]
    dsimp only
    rw [e2]; exact readRep_of hs hd'
  · intro sel s g θ a b x hs hr hx
    obtain ⟨c, d, x', y, rfl, rfl, hc, hd, -⟩ := r_rep_of hO hs hr
    rw [Graph.select_reads, selectField_of_readRep (readRep_of hs hc)] at hx
    cases hx
    have hb := (r_sh.1 hr).2.1
    obtain ⟨m1, m2⟩ := hch.mem _ _ _ hb.1
    have good : Good O P D.F Rep (.adt s θ) (ch (.ADTV d θ [y])) := by
      refine ⟨m1, ?_⟩
      generalize ch (.ADTV d θ [y]) = z at m1
      cases m1 with
      | adt h1 h2 => rw [(hs _ h1).1] at h2; cases h2
      | quot h1 h2 _ => exact .quot h2
    have hr' := alike_trans hO hL (r_sh.1 hr) ⟨hb, good, m2⟩
    obtain ⟨c', d', x'', z, e1, e2, -, hd', r⟩ := r_rep_of hO hs (.sh hr' : R D O P Rep Te _ _ _)
    cases e1
    refine ⟨z, ?_, r⟩
    rw [select_classGraph (isRep_of_repSel hs hd), selChosen, readRep_of hs hd]
    dsimp only
    rw [e2]; exact readRep_of hs hd'

include hL in
/-- The results with the reads of the chosen members are related to those of the program. -/
theorem calls_actual (hch : Choice O P D.F Rep ch) :
    Calls D O P Rep Te (classGraph O P ch A F) noGraph := by
  have ans : ∀ {f θ n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body},
      A f = some θ → lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
      (D.Body f (bind_types tparams tps tys) Ts U ∨ D.Law f (bind_types tparams tps tys) Ts U) →
      Te (bind_types tparams tps tys) (bind_types tparams tps' tys') →
      RL D O P Rep Te Ts vs vs' → fcall (classGraph O P ch A F) O P n f tps tys vs = .Ok v →
      ∃ w, Ev (fun m => fcall noGraph O P m f tps' tys' vs') w ∧ R D O P Rep Te U v w := by
    intro f θ n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hA hf hE ht hr hv
    obtain ⟨-, m, hm⟩ := (classGraph_answered (readFn_none h hE) hA hO).1 hv
    have ht' : Te (bind_types tparams tps tys) (bind_types tparams θ []) ∧
        (D.Body f (bind_types tparams θ []) Ts U ∨ D.Law f (bind_types tparams θ []) Ts U) :=
      hE.elim (fun h' => ((h.inst hA hf).1 h').imp id .inl)
        fun h' => ((h.inst hA hf).2 h').imp id .inr
    exact calls_ok hO hL h.ok (calls_self hO hL h) f hf ht'.2 (h.eucl ht'.1 ht) hr hm
  refine ⟨fun hc => ⟨classGraph_code hch hc.2 (h.fnClass hc), hc.2.code⟩, fun f => ?_, fun f => ?_, ?_, ?_,
    fun _ hv => build_self hO hv, ?_, ?_, ⟨unints_classGraph O P ch A F, .of_unfolds P⟩,
    clo_class hO hL h hch (.inr rfl) (.inl rfl), ?_, ?_,
    fun h => ⟨sel_classGraph_none h, rfl⟩,
    fun hq => ⟨select_classGraph_plain hq _ _, Graph.select_reads _ _ _ _⟩⟩
  · intro n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hf hE ht hr hv
    rcases h.answered hE with hA | hH
    · obtain ⟨θ, hA⟩ := Option.ne_none_iff_exists'.1 hA
      exact ans hA hf (.inr hE) ht hr hv
    · exact calls_ok hO hL h.ok (calls_self hO hL h) f hf (.inr hE) ht hr
        ((fcall_heldBy hH _ _ _ _).symm.trans hv)
  · cases hr : readFn P f with
    | some sel =>
      exact .inl fun _ hE _ _ _ => absurd hE ((h.noRead hr).2 _ _ _).1
    | none =>
      cases hA : A f with
      | none => exact .inr ⟨classGraph_none' hr hA, rfl⟩
      | some θ => exact .inl fun hf hE ht hr hv => ans hA hf (.inl hE) ht hr hv
  · intro c tps tys vars g Ts xs ys n v hc hr hv
    exact h.ctor hc hr (inv_class hO h (.inl ⟨_, _, hc⟩) hv)
  · exact fun hc hv => inv_class hO h (.inr hc) hv
  · exact .inl ⟨r_left hO hL h.sort h.refl, h.refl, inv_self⟩
  · intro hn Ts U f f' vs vs' n v ha hf hr hv
    have hF : F f := by
      rcases ha with ⟨hD, rfl⟩ | ha | ha
      · exact h.fnAns hn hD
      · by_contra hF; exact ha (by simp [classGraph, resultApps, hF])
      · exact absurd rfl ha
    obtain ⟨-, m, hm⟩ := (classGraph_applied hO hF).1 hv
    exact apply_ok hO (calls_self hO hL h) (Asm.Le.refl _)
      (fun _ => fundamental hO hL h.ok (calls_self hO hL h) _) hn hf hr hm
  · intro f sel s g θ a b n tps tys tps' tys' x hf hs hr hx
    obtain ⟨c, d, x', y, rfl, rfl, hc, hd, -⟩ := r_rep_of hO hs hr
    have ha := (r_sh.1 hr).1
    obtain ⟨m1, m2⟩ := hch.mem _ _ _ ha.1
    have good : Good O P D.F Rep (.adt s θ) (ch (.ADTV c θ [x'])) := by
      refine ⟨m1, ?_⟩
      generalize ch (.ADTV c θ [x']) = z at m1
      cases m1 with
      | adt h1 h2 => rw [(hs _ h1).1] at h2; cases h2
      | quot h1 h2 _ => exact .quot h2
    have hr' := alike_trans hO hL (alike_symm hO hL ⟨ha, good, m2⟩) (r_sh.1 hr)
    obtain ⟨c', d', z, y', e1, e2, hc', -, r⟩ := r_rep_of hO hs (.sh hr' : R D O P Rep Te _ _ _)
    cases e2
    have hn : 0 < n := by
      rcases Int.lt_or_le 0 n with hn | hn
      · exact hn
      · rw [fcallA] at hx; simp [hn] at hx
    rw [call_readGraph hf hn, readChosen, readRep_of hs hc] at hx
    dsimp only at hx
    rw [e1, readRep_of hs hc'] at hx
    cases hx
    exact ⟨y, ⟨2, fun m hm => call_readFn rfl hf (by omega) (readRep_of hs hd)⟩, r⟩
  · intro sel s g θ a b x hs hr hx
    obtain ⟨c, d, x', y, rfl, rfl, hc, hd, -⟩ := r_rep_of hO hs hr
    have ha := (r_sh.1 hr).1
    obtain ⟨m1, m2⟩ := hch.mem _ _ _ ha.1
    have good : Good O P D.F Rep (.adt s θ) (ch (.ADTV c θ [x'])) := by
      refine ⟨m1, ?_⟩
      generalize ch (.ADTV c θ [x']) = z at m1
      cases m1 with
      | adt h1 h2 => rw [(hs _ h1).1] at h2; cases h2
      | quot h1 h2 _ => exact .quot h2
    have hr' := alike_trans hO hL (alike_symm hO hL ⟨ha, good, m2⟩) (r_sh.1 hr)
    obtain ⟨c', d', z, y', e1, e2, hc', -, r⟩ := r_rep_of hO hs (.sh hr' : R D O P Rep Te _ _ _)
    cases e2
    rw [select_classGraph (isRep_of_repSel hs hc), selChosen, readRep_of hs hc] at hx
    dsimp only at hx
    rw [e1, readRep_of hs hc'] at hx
    cases hx
    exact ⟨y, by rw [Graph.select_reads, selectField_of_readRep (readRep_of hs hd)], r⟩

include hL in
/-- What is constructed where the chosen members are read satisfies its invariant in the program, as
do the values related to it, if the invariant has a type that is checked. The graph may answer it,
or unfold it. -/
theorem inv_unfolded (hch : Choice O P D.F Rep ch) {X : Asm}
    (hX : X.Le (asmC (classGraph O P ch A F) O P)) {n : Int} {c : Id} {tps : List Ty}
    {tys : List TypeBinding} {vars : List Binding} {xs ys : List Value} {T : ST} {v : Value}
    (hi : InvOk D P tys c tps T)
    (hr : R D O P Rep Te T (.ADTV c (tag O tys tps) xs) (.ADTV c (tag O tys tps) ys))
    (hv : fconstructA X (classGraph O P ch A F) O P n (.Env tys vars) c tps xs = .Ok v) :
    v = .ADTV c (tag O tys tps) xs ∧ InvHolds O P c (tag O tys tps) ys := by
  have hC := calls_actual hO hL h hch
  obtain ⟨e, h1⟩ := construct_ok (vs' := []) hO h.ok hC (Asm.Le.refl _)
    (fun _ => fundamental hO hL h.ok hC _) (truths_asmC hO hL h.ok hC) (h.refl _) hi hr (fconstruct_ok hO hX hv)
  obtain ⟨m, hm⟩ := h1.at
  exact ⟨e, inv_self hm⟩

include hL in
/-- The checked constraints have the same truth where the reads are of the chosen members. -/
theorem readsChosen_of (hch : Choice O P D.F Rep ch) {I : Value → Prop} {vars : List (Id × Ty)} {qs : List Expr}
    {Ts : List ST}
    (hv : ∀ vs bs, bind_all (vars.map Prod.fst) vs = .Ok bs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs (vars.map Prod.snd) →
        (∀ v ∈ vs, Within I v) → Near D O P Rep Te Ts vs)
    (hq : ∀ q ∈ qs, ∃ T : ST, T.Truthy ∧ J D O P [] ((vars.map Prod.fst).zip Ts) q T) :
    ReadsChosen O P ch A vars qs F I := by
  intro vs bs hbs ht hI q hm n b hb
  obtain ⟨T, hT, hj⟩ := hq q hm
  obtain ⟨us, hs, hu, hr⟩ := hv vs bs hbs ht hI
  have key : ∀ {bs}, bind_all (vars.map Prod.fst) us = .Ok bs →
      ftruth noGraph O P n (.Env [] bs) q = .Ok b →
        ∃ m, ftruth (classGraph O P ch A F) O P m (.Env [] bs) q = .Ok b := by
    intro bs hbs hb
    obtain ⟨bs', hbs', he⟩ := (EnvR.nil (D := D) (O := O) (P := P) (Rep := Rep) (Te := Te)).bind
      hr hbs
    rw [hbs] at hbs'; cases hbs'
    rw [append_env_nil, List.append_nil] at he
    exact ((fundamental hO hL h.ok (calls_chosen hO hL h hch) n hj (h.refl []) he).2 hT b hb).at
  rcases hu with rfl | hc
  · exact key hbs hb
  · obtain ⟨bu, hbu, e1⟩ := (bindSame_class hc.2.code [] _ hs).1 bs hbs
    obtain ⟨m, hm⟩ := key hbu ((e1 n q).2 b hb)
    obtain ⟨bs2, h2, e2⟩ := (bindSame_class (classGraph_code hch hc.2 (h.fnClass hc)) [] _ hs).2 bu hbu
    rw [hbs] at h2; cases h2
    exact ⟨m, (e2 m q).2 b hm⟩

include hL in
/-- The functions `A`, whose bodies are checked, have the results of their bodies where the reads
are of the chosen members, up to what the program can't tell apart. -/
theorem bodiesChosen_of (hch : Choice O P D.F Rep ch) {I : Value → Prop} (hT : ∀ a b, Te a b → SameTys O a b)
    (hF : ∀ c θ Ts, D.FT c θ = some Ts → ∀ T ∈ Ts, T.Plain) (hC : ∀ T, D.Cap T → T.Plain)
    (hB : ∀ f θ, A f = some θ → ∃ g tparams params ptypes r body Ts U,
      lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = θ.length ∧ D.Body f (bind_types tparams θ []) Ts U ∧ U.Plain ∧
          ∀ vs, TypedArgs O P f θ [] vs → (∀ v ∈ vs, Within I v) → Near D O P Rep Te Ts vs) :
    BodiesChosen O P ch A F I := by
  have c1 := calls_chosen hO hL h hch
  have c2 := calls_actual hO hL h hch
  have hok := h.ok
  cases P with
  | Program fs cs ss is eqm ft =>
  intro f θ hA
  obtain ⟨g, tparams, params, ptypes, r, body, Ts, U, hf, hl, hD, hU, hv⟩ := hB f θ hA
  refine ⟨g, tparams, params, ptypes, r, body, hf, hl, fun vs bs ht hI hbs => ?_⟩
  obtain ⟨-, hj⟩ := hok.body hD hf
  obtain ⟨us, hs, hu, hr⟩ := hv vs ht hI
  simp only [funs] at hf
  have he : ∀ {bs}, bind_all params us = .Ok bs →
      EnvR D O (.Program fs cs ss is eqm ft) Rep Te (params.zip Ts) bs bs := by
    intro bs hbs
    obtain ⟨bs', hbs', he⟩ := (EnvR.nil (D := D) (O := O) (P := .Program fs cs ss is eqm ft)
      (Rep := Rep) (Te := Te)).bind hr hbs
    rw [hbs] at hbs'; cases hbs'
    rwa [append_env_nil, List.append_nil] at he
  -- the body at values related to themselves
  have go : ∀ {bs}, bind_all params us = .Ok bs → ∀ m v,
      feval noGraph O (.Program fs cs ss is eqm ft) m (.Env (bind_types tparams θ []) bs) body = .Ok v →
      ∃ m w, feval (classGraph O (.Program fs cs ss is eqm ft) ch A F) O (.Program fs cs ss is eqm ft) m
        (.Env (bind_types tparams θ []) bs) body = .Ok w ∧
          SameV O (.Program fs cs ss is eqm ft) v w := by
    intro bs hbs m v hn
    obtain ⟨w, hw, hr⟩ := (fundamental hO hL hok c1 m hj (h.refl _) (he hbs)).1 v hn
    obtain ⟨m, hm⟩ := hw.at
    exact ⟨m, w, hm, r_same hO hL hT hF hC hr hU⟩
  have back : ∀ {bs}, bind_all params us = .Ok bs → ∀ m w,
      feval (classGraph O (.Program fs cs ss is eqm ft) ch A F) O (.Program fs cs ss is eqm ft) m
        (.Env (bind_types tparams θ []) bs) body = .Ok w →
      ∃ m v, feval noGraph O (.Program fs cs ss is eqm ft) m (.Env (bind_types tparams θ []) bs)
        body = .Ok v := by
    intro bs hbs m w hm
    obtain ⟨v, hv, -⟩ := (fundamental hO hL hok c2 m hj (h.refl _) (he hbs)).1 w hm
    exact ⟨_, v, hv.at.choose_spec⟩
  constructor
  · intro n v hn
    rw [fcallA] at hn
    split at hn
    · cases hn
    · simp only [hf, hbs] at hn
      rcases hu with rfl | hc
      · exact go hbs _ v hn
      · obtain ⟨bu, hbu, e1⟩ := (bindSame_class hc.2.code (bind_types tparams θ []) _ hs).1 bs hbs
        obtain ⟨v1, hv1, s1⟩ := (e1 _ _).1 v hn
        obtain ⟨m, w1, hw1, hw⟩ := go hbu _ v1 hv1
        obtain ⟨bs2, h2, e2⟩ :=
          (bindSame_class (classGraph_code hch hc.2 (h.fnClass hc)) (bind_types tparams θ []) _ hs).2 bu hbu
        rw [hbs] at h2; cases h2
        obtain ⟨w, hw2, s2⟩ := (e2 _ _).1 w1 hw1
        exact ⟨m, w, hw2, .code s1 hw s2⟩
  · intro m w hm
    have H : ∃ N v, feval noGraph O (.Program fs cs ss is eqm ft) N
        (.Env (bind_types tparams θ []) bs) body = .Ok v := by
      rcases hu with rfl | hc
      · exact back hbs m w hm
      · obtain ⟨bu, hbu, e1⟩ :=
          (bindSame_class (classGraph_code hch hc.2 (h.fnClass hc)) (bind_types tparams θ []) _ hs).1 bs hbs
        obtain ⟨w1, hw1, -⟩ := (e1 _ _).1 w hm
        obtain ⟨N, v1, hv1⟩ := back hbu m w1 hw1
        obtain ⟨bs2, h2, e2⟩ := (bindSame_class hc.2.code (bind_types tparams θ []) _ hs).2 bu hbu
        rw [hbs] at h2; cases h2
        obtain ⟨v, hv, -⟩ := (e2 _ _).1 v1 hv1
        exact ⟨N, v, hv⟩
    obtain ⟨N, v, hN⟩ := H
    refine ⟨max 1 (N + 1), v, ?_⟩
    rw [fcallA]
    simp only [show ¬ max 1 (N + 1) ≤ 0 by omega, dite_false, hf, hbs]
    exact (feval_mono_all hO (by omega) _ _).ok hN

end

end

end Inox.Quotient
