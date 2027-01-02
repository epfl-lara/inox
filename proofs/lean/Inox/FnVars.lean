/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CollPos
public import Inox.TidyDef
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of the function values of the variables of the input

A solution of the input gives values to its variables, which may be functions. The encoded input takes
an encoding of each, so this direction needs less of the types of functions than quantifiers do
(`fnTy_alike`): the encoded program may admit more functions than the encodings (`AdmitsFwd`), as
the program of every oracle that admits all functions does. The functions of these types (`PosTy`)
take values without functions, whose encodings are all the values of the encoded type, and give values
of such types. `posTy_enc` gives the encodings and `pos_fwd` that they are of the encoded type.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Joined Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- The values of the type `t` have encodings, and these are of the type that the encoder makes of it,
in any environments without type bindings, up to equivalence, where they type check. -/
structure EncPos (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop where
  pair : ∀ vars vars' v v', RelA O P N R E T0 S t k v v' → Tidy O P N (keptAt N S) t v' →
    O.has_type Ps (.Env [] vars) v t = true → O.has_type P (.Env [] vars') v' (encTy N t) = true
  fwd : ∀ vars v, O.has_type Ps (.Env [] vars) v t = true →
    ∃ w v', equiv_value v w = true ∧ RelA O P N R E T0 S t k w v' ∧ Tidy O P N (keptAt N S) t v'

/-- `EncPos` at a type whose values are all tidy. -/
theorem EncPos.of_free {t : Ty} {k : Kind} (ht : tidyFree (keptAt N S) t = true)
    (pair : ∀ vars vars' v v', RelA O P N R E T0 S t k v v' → O.has_type Ps (.Env [] vars) v t = true →
      O.has_type P (.Env [] vars') v' (encTy N t) = true)
    (fwd : ∀ vars v, O.has_type Ps (.Env [] vars) v t = true →
      ∃ w v', equiv_value v w = true ∧ RelA O P N R E T0 S t k w v') : EncPos O Ps P N R E T0 S t k :=
  ⟨fun vars vars' v v' hr _ => pair vars vars' v v' hr, fun vars v hv =>
    let ⟨w, v', q, hr⟩ := fwd vars v hv; ⟨w, v', q, hr, .free ht⟩⟩

theorem EncAlike.pos {t : Ty} {k : Kind} (h : EncAlike O Ps P N R E T0 S t k)
    (ht : tidyFree (keptAt N S) t = true) : EncPos O Ps P N R E T0 S t k :=
  .of_free ht (fun vars vars' => (h vars vars').pair) fun vars => (h vars []).fwd

/-- Whether a type is one of functions, dependent or not. -/
def IsFn : Ty → Prop
  | .FunctionType _ _ | .PiType _ _ => True
  | _ => False

/-- What the functions that encodings encode are, at the type `t` without refinements: of it, where bodies may assume
propositions, and otherwise maybe only of a type of functions that refines it. -/
structure FnFits (O : Oracle) (Ps : Program) (S : Sig) (t : Ty) (f : Value) : Prop where
  typed : S.asms = true → O.has_type Ps (.Env [] []) f t = true
  results : ∃ vars T, IsFn T ∧ erase T = t ∧ O.has_type Ps (.Env [] vars) f T = true

/-- The functions of a type are as `FnFits` says. -/
theorem FnFits.of_typed {O : Oracle} {Ps : Program} {S : Sig} {ts : List Ty} {u : Ty} {f : Value} (he : erase (.FunctionType ts u) = .FunctionType ts u)
    (h : O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true) : FnFits O Ps S (.FunctionType ts u) f :=
  ⟨fun _ => h, [], .FunctionType ts u, trivial, he, h⟩

/-- What the encodings of the functions of the input take of the encoded program: it admits those of functions
of the type `t` that type check at the encoded type, and each function that the input admits at the type `t` has one,
which is tidy (`Tidy`). -/
structure AdmitsFwd (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop where
  adm : ∀ f f', admitted O Ps t f = true → FnFits O Ps S t f →
    RelE O P N R E T0 S k f f' → admissible O P (O.lambdas P) (encTy N t) f' = true → admitted O P (encTy N t) f' = true
  fwd : ∀ f, admitted O Ps t f = true → ∃ w f', equiv_value f w = true ∧
    Rel O P N R E T0 S k w f' ∧ admissible O P (O.lambdas P) (encTy N t) f' = true ∧ Tidy O P N (keptAt N S) t f'

/-- A function that one of parameters of the types `ts` relates to has parameters of the encoded types. -/
theorem paramsAre_enc (hO : O.Sound) {ts : List Ty} {ks : List Kind} {k : Kind} {f f' : Value}
    (hr : RelE O P N R E T0 S (.fn ks k) f f') (hp : FnTyping.ParamsAre O (.Env [] []) ts f) :
    FnTyping.ParamsAre O (.Env [] []) (encTys N ts) f' := by
  obtain ⟨g', hr, hE⟩ := hr
  refine paramsAre_ev hO hE ?_
  obtain ⟨ps, b, tys, vars, ps', b', tys', vars', rfl, rfl, het, -⟩ := rel_fn_inv hO hr
  simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO] at hp ⊢
  rw [het, hp, erase_all_enc]

/-- A function of the input and one that it relates to have parameters of corresponding types. -/
theorem paramsAre_rel (hO : O.Sound) (hT : O.Answered) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hets : erase_all ts = ts) {vars vars' : List Binding} {f f' : Value}
    (hr : RelE O P N R E T0 S (.fn ks k) f f')
    (hf : O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true) :
    FnTyping.ParamsAre O (.Env [] vars') (encTys N ts) f' := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hf)] at hf
  obtain ⟨g', hr, hE⟩ := hr
  refine paramsAre_ev hO hE ?_
  obtain ⟨ps, b, tys, vars, ps', b', tys', vars', rfl, rfl, het, -⟩ := rel_fn_inv hO hr
  simp only [Bool.and_eq_true] at hf
  have e := by classical exact of_decide_eq_true hf.1.1
  simp only [env_types, Inox.Bridge.resolve_all_empty hO, hets] at e
  simp only [FnTyping.ParamsAre, env_types]
  rw [het, e, Inox.Bridge.resolve_all_empty hO, erase_all_enc, hets]

/-- The values that functions that correspond have at typed arguments are those whose typing that of the
function needs. -/
theorem _root_.Inox.FnTyping.ApplyAlike.needs (hO : O.Sound) (hT : O.Answered)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {f f' : Value}
    (h : FnTyping.ApplyAlike O Ps P RA RR f f') {env : Env} {ts : List Ty} {u : Ty} :
    FnTyping.ApplyAlike O Ps P (fun vs vs' => RA vs vs' ∧ O.have_types Ps env vs ts = true)
      (fun v v' => RR v v' ∧ Needs O (.function_has_type Ps env f ts u) (.has_type Ps env v u)) f f' where
  fwd vs vs' hv n r e qa hqa := by
    obtain ⟨m, r', e', h1⟩ := h.fwd vs vs' hv.1 n r e qa hqa
    exact ⟨m, r', e', h1, needs_result hT hO hT.doubtful_consistentC e hv.2⟩
  back vs vs' hv qa hqa n r' e' := by
    obtain ⟨m, r, e, h1⟩ := h.back vs vs' hv.1 qa hqa n r' e'
    exact ⟨m, r, e, h1, needs_result hT hO hT.hopeful_consistentC e hv.2⟩

/-- The results of functions that correspond, where the results of the second have the property `TR` at arguments of
`Ar`. -/
theorem _root_.Inox.FnTyping.ApplyAlike.res {RA : List Value → List Value → Prop} {RR : Value → Value → Prop}
    {f f' : Value} (h : FnTyping.ApplyAlike O Ps P RA RR f f') {TR : Value → Prop} {Ar : List Value → Prop}
    (ht : ∀ qa, O.ConsistentC qa → ∀ vs n r, Ar vs → apply_with O qa P true n f' vs = .Ok r → TR r) :
    FnTyping.ApplyAlike O Ps P (fun vs vs' => RA vs vs' ∧ Ar vs') (fun r r' => RR r r' ∧ TR r') f f' := by
  refine ⟨fun vs vs' hr n r e qa hqa => ?_, fun vs vs' hr qa hqa n r' e => ?_⟩
  · obtain ⟨m, r', e', h'⟩ := h.fwd vs vs' hr.1 n r e qa hqa
    exact ⟨m, r', e', h', ht qa hqa vs' m r' hr.2 e'⟩
  · obtain ⟨m, r, e', h'⟩ := h.back vs vs' hr.1 qa hqa n r' e
    exact ⟨m, r, e', h', ht qa hqa vs' n r' hr.2 e⟩

/-- Arguments that relate by `R` and that the encoded program types are of `Ar` where the typed ones are. -/
theorem _root_.Inox.FnTyping.BackAlike.withArgs {R : List Value → List Value → Prop} {env env' : Env}
    {ts ts' : List Ty} (h : FnTyping.BackAlike O Ps P R env env' ts ts') {Ar : List Value → Prop}
    (ha : ∀ vs', O.have_types P env' vs' ts' = true → Ar vs') :
    FnTyping.BackAlike O Ps P (fun vs vs' => R vs vs' ∧ Ar vs') env env' ts ts' :=
  ⟨h.wf, fun vs' hv => (h.back vs' hv).imp fun _ h' => ⟨h'.1, h'.2, ha vs' hv⟩⟩

/-- Arguments of the encodings of types without refinements are of `TArgs`. -/
theorem tArgs_of {ts : List Ty} (hets : erase_all ts = ts) {vars : List Binding}
    {vs : List Value} (h : O.have_types P (.Env [] vars) vs (encTys N ts) = true) : TArgs O P N ts vs :=
  ⟨vars, .inl ⟨encTys N ts, by rw [erase_all_enc, hets], h⟩⟩

/-- A function that relates to one of a type whose arguments correspond (`ArgAlike`) is of the encoded type,
where this holds of the values of the function that have the property `TR`, which those of the second function
have. `Z` are the questions that the typing of the function needs, for inductions on these (`needs_induct`). -/
theorem fn_pair (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
    {plain : Ty → Prop} (hK : Keeps O P plain) (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f')
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (heu : erase u = u) (hts : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hcg : CongrFwd O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k))
    (hadm : AdmitsFwd O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k))
    {Z : Question → Prop} (hZ : NeedsClosed O Z) {vars vars' : List Binding} {TR : Value → Prop}
    (hu : ∀ v v', Z (.has_type Ps (.Env [] vars) v u) → RelA O P N R E T0 S u k v v' → TR v' →
      O.has_type Ps (.Env [] vars) v u = true → O.has_type P (.Env [] vars') v' (encTy N u) = true)
    {f f' : Value} (hz : ∀ {r}, Needs O (.has_type Ps (.Env [] vars) f (.FunctionType ts u)) r → Z r)
    (hr : RelA O P N R E T0 S (.FunctionType ts u) (.fn ks k) f f')
    (htr : ∀ qa, O.ConsistentC qa → ∀ vs n r, TArgs O P N ts vs → apply_with O qa P true n f' vs = .Ok r → TR r)
    (hf : O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true) :
    O.has_type P (.Env [] vars') f' (encTy N (.FunctionType ts u)) = true := by
  have hO := hB.sound
  have hT := hB.typing
  have hef : erase (.FunctionType ts u) = .FunctionType ts u := by simp only [erase, hets, heu]
  have tup : ∀ (Q : Program) (env : Env) (vs : List Value) (ts : List Ty),
      O.WFC (.has_type Q env (.TupleV vs) (.TupleType ts)) → O.WFC (.have_types Q env vs ts) := by
    intro Q env vs ts
    exact hT.wfc_asked fun qa => by simp only [Oracle.rhsWith]
  have tupA : ∀ (Q : Program) (env : Env) (vs : List Value) (ts : List Ty),
      O.WFC (.has_type Q env (.TupleV vs) (.TupleType ts)) →
      O.has_type Q env (.TupleV vs) (.TupleType ts) = O.have_types Q env vs ts := by
    intro Q env vs ts h
    rw [(hT.so hO).has_type _ _ _ _ h]
  have args : FnTyping.BackAlike O Ps P
      (fun vs vs' => (RelA O P N R E T0 S (.TupleType ts) (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
          TArgs O P N ts vs') ∧ O.have_types Ps (.Env [] vars) vs ts = true)
      (.Env [] vars) (.Env [] vars') ts (encTys N ts) := by
    have h := hts vars vars'
    rw [encTy] at h
    refine ⟨fun vs' => tup _ _ _ _ (h.wf _), fun vs' hv => ?_⟩
    have hta := tArgs_of hets hv
    rw [← tupA _ _ _ _ (h.wf _)] at hv
    obtain ⟨v, hv, hr⟩ := h.back _ hv
    obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.1.choose_spec.1 rfl
    rw [tupA _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
    exact ⟨vs, hv, ⟨hr.1, hta⟩, hv⟩
  have res : FnTyping.PairAlike O Ps P (fun v v' => (RelA O P N R E T0 S u k v v' ∧ TR v') ∧
      Needs O (.function_has_type Ps (.Env [] vars) f ts u) (.has_type Ps (.Env [] vars) v u))
      (.Env [] vars) (.Env [] vars') u (encTy N u) :=
    ⟨fun v v' h => hu v v' (hZ.needs (hz (needs_fn hT)) h.2) h.1.1 h.1.2⟩
  have e1 : erase_all (O.resolve_all [] ts) = ts := by
    rw [Inox.Bridge.resolve_all_empty hO, hets]
  have e2 : erase_all (O.resolve_all [] (encTys N ts)) = encTys N ts := by
    rw [Inox.Bridge.resolve_all_empty hO, erase_all_enc, hets]
  have hF : FnTyping.FnTys O Ps P
      (fun vs vs' => (RelA O P N R E T0 S (.TupleType ts) (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
          TArgs O P N ts vs') ∧ O.have_types Ps (.Env [] vars) vs ts = true)
      (fun v v' => (RelA O P N R E T0 S u k v v' ∧ TR v') ∧
        Needs O (.function_has_type Ps (.Env [] vars) f ts u) (.has_type Ps (.Env [] vars) v u))
      (.Env [] vars) (.Env [] vars') ts (encTys N ts) u (encTy N u) := by
    refine ⟨?_, ?_, args, res⟩
    · simp only [env_types, env_vars, e1, e2]
      exact args
    · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, erase_enc, heu]
      exact res
  rw [encTy]
  refine hT.detC _ _ (FnTyping.fn_typed hO hT hs hF
    (((apply_alike_ad hR hK ha hr).res htr).needs hO hT)
    (paramsAre_rel hO hT hets hr.1 hf)
    (hcg f f' hr (by rwa [has_type_vars hO hT hef Ps vars []] at hf)) ?_ hf)
  simp only [env_types, Inox.Bridge.resolve_empty hO]
  rw [← encTy]
  rw [has_type_vars hO hT hef Ps vars []] at hf
  have ha0 := FnTyping.typed_admitted hO hT hf
  rw [env_types, Inox.Bridge.resolve_empty hO] at ha0
  exact hadm.adm f f' ha0 (.of_typed hef hf) hr.1 hr.2

/-- A function of a type is one that the program admits, of parameters of the types, and congruent. -/
theorem fn_parts (hO : O.Sound) (hT : O.Answered) {Q : Program} {vars : List Binding} {f : Value} {ts : List Ty}
    {u : Ty} (h : O.has_type Q (.Env [] vars) f (.FunctionType ts u) = true) :
    FnTyping.ParamsAre O (.Env [] []) (erase_all ts) f ∧ O.function_has_type Q (.Env [] vars) f ts u = true ∧
      O.function_terminates Q (.Env [] vars) f ts = true ∧ O.congruent Q f = true ∧
        admitted O Q (.FunctionType ts u) f = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases f with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, env_types, Inox.Bridge.resolve_all_empty hO,
      Inox.Bridge.resolve_empty hO] at h
    refine ⟨?_, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩
    simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_all]
    have e := by classical exact of_decide_eq_true h.1.1
    simpa only [Inox.Bridge.resolve_all_empty hO] using e
  | _ => simp at h

/-- The functions of a type whose arguments correspond (`ArgAlike`) and whose tidy results have encodings of the
encoded type have encodings. -/
theorem fn_enc_pos (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
    {plain : Ty → Prop} (hK : Keeps O P plain) (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f')
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (heu : erase u = u) (hts : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hu : ∀ vars vars' v v', RelA O P N R E T0 S u k v v' → Tidy O P N (keptAt N S) u v' →
      O.has_type Ps (.Env [] vars) v u = true → O.has_type P (.Env [] vars') v' (encTy N u) = true)
    (hcg : CongrFwd O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k))
    (hadm : AdmitsFwd O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k)) :
    EncPos O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  refine ⟨fun vars vars' f f' hr htf hf => ?_, fun vars f hf => ?_⟩
  · exact fn_pair hB hR hK hs ha hets heu hts hcg hadm (Z := fun _ => True) .true
      (fun v v' _ hr ht => hu vars vars' v v' hr ht) (fun _ => trivial) hr htf.results hf
  · obtain ⟨w, f', e, h1, h2, h3⟩ := hadm.fwd f (fn_parts hO hT hf).2.2.2.2
    exact ⟨w, f', e, ⟨h1.toE, h2⟩, h3⟩

/-- Tuples of values with encodings have encodings. -/
theorem tuple_enc_pos (hO : O.Sound) (hT : O.Answered)
    {plain : Ty → Prop} (hK : Keeps O P plain) {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind}
    (he : erase (.TupleType (t :: ts)) = .TupleType (t :: ts))
    (hp : plain (encTy N (.TupleType (t :: ts)))) (h : EncPos O Ps P N R E T0 S t k)
    (hr : EncPos O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) :
    EncPos O Ps P N R E T0 S (.TupleType (t :: ts)) (.tuple (k :: ks)) := by
  have pair : ∀ vars vars' v v' vs vs', RelA O P N R E T0 S t k v v' →
      RelA O P N R E T0 S (.TupleType ts) (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Tidy O P N (keptAt N S) t v' → Tidy O P N (keptAt N S) (.TupleType ts) (.TupleV vs') →
      O.has_type Ps (.Env [] vars) v t = true →
      O.has_type Ps (.Env [] vars) (.TupleV vs) (.TupleType ts) = true →
      O.has_type P (.Env [] vars') (.TupleV (v' :: vs')) (encTy N (.TupleType (t :: ts))) = true := by
    intro vars vars' v v' vs vs' r1 r2 t1 t2 h1 h2
    have g := hr.pair vars vars' _ _ r2 t2 h2
    rw [encTy] at g ⊢
    rw [encTys]
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h.pair _ _ _ _ r1 t1 h1, g⟩
  have he' : erase (encTy N (.TupleType (t :: ts))) = encTy N (.TupleType (t :: ts)) := by
    rw [erase_enc, he]
  refine ⟨fun vars vars' w w' hw htw hv => ?_, fun vars w hv => ?_⟩
  · obtain ⟨v, vs, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨⟨w1, hw, hE⟩, hc⟩ := hw
    cases hw with
    | tupleCons r1 r2 =>
      obtain ⟨ys, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
      cases ys with
      | nil => simp at q
      | cons y ys =>
      simp only [equiv_values, Bool.and_eq_true] at q
      rw [encTy, encTys] at hc
      have c := admissible_cons hc
      rw [← encTy] at c
      have ht := htw.tuple_inv
      exact pair _ _ _ _ _ _ ⟨⟨_, r1, q.1⟩, c.1⟩ ⟨⟨_, r2, Inox.Equivalent.ev_tuple q.2⟩, c.2⟩ ht.1 ht.2 h1 h2
  · obtain ⟨v, vs, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨w1, v1, q1, ⟨⟨v', r1, e1⟩, c1⟩, t1⟩ := h.fwd vars v h1
    obtain ⟨W, w1', q2, ⟨⟨w', r2, e2⟩, c2⟩, t2⟩ := hr.fwd vars _ h2
    obtain ⟨ws, vs', rfl, rfl⟩ := rel_tuple_inv r2 rfl
    obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
    cases e
    obtain ⟨ys, rfl, q3⟩ := (Inox.Equivalent.eqv_iff _ _).1 e2
    have g1 : O.has_type Ps (.Env [] vars) w1 t = true := by rw [← has_type_ev hT q1]; exact h1
    have g2 : O.has_type Ps (.Env [] vars) (.TupleV ws) (.TupleType ts) = true := by
      rw [← has_type_ev hT (Inox.Equivalent.ev_tuple q2)]; exact h2
    have hrE : RelE O P N R E T0 S (.tuple (k :: ks)) (.TupleV (w1 :: ws)) (.TupleV (v1 :: ys)) :=
      ⟨_, .tupleCons r1 r2, Inox.Equivalent.ev_tuple (show equiv_values (v' :: vs') (v1 :: ys) = true by
        simp [e1, q3])⟩
    exact ⟨.TupleV (w1 :: ws), _, Inox.Equivalent.ev_tuple
      (show equiv_values (v :: vs) (w1 :: ws) = true by simp [q1, q2]), ⟨hrE,
      hK.typed _ he' hp [] _ (pair vars [] _ _ _ _ ⟨⟨v', r1, e1⟩, c1⟩ ⟨⟨_, r2, e2⟩, c2⟩ t1 t2 g1 g2)⟩, .tupleCons t1 t2⟩

/-- The values of a type with encodings have them below each size. -/
theorem EncPos.below (hTP : O.Answered) {t : Ty} {k : Kind} (h : EncPos O Ps P N R E T0 S t k) (n : Nat) :
    FwdBelow O Ps P N R E T0 S t (encTy N t) k n := by
  intro v _ hv
  obtain ⟨w, v'', q, ⟨⟨v', hr, hE⟩, hc⟩, htd⟩ := h.fwd _ v hv
  have hw : O.has_type Ps (.Env [] []) w t = true := by rw [← has_type_ev hTP q]; exact hv
  have g := h.pair [] [] w v'' ⟨⟨v', hr, hE⟩, hc⟩ htd hw
  rw [← has_type_ev hTP hE] at g
  exact ⟨w, v', q, g, hr⟩

/-- The tidy values that relate to values of the type `t` are of the encoded type, as `EncPos` and `EncAlike` say. -/
def PosPair (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop :=
  ∀ vars vars' v v', RelA O P N R E T0 S t k v v' → Tidy O P N (keptAt N S) t v' →
    O.has_type Ps (.Env [] vars) v t = true → O.has_type P (.Env [] vars') v' (encTy N t) = true

theorem EncPos.toPair {t : Ty} {k : Kind} (h : EncPos O Ps P N R E T0 S t k) : PosPair O Ps P N R E T0 S t k :=
  h.pair

theorem EncAlike.toPair {t : Ty} {k : Kind} (h : EncAlike O Ps P N R E T0 S t k) : PosPair O Ps P N R E T0 S t k :=
  fun vars vars' v v' hr _ hv => (h vars vars').pair v v' hr hv

/-- The values of the type of an argument of functions have encodings of the encoded type. -/
theorem ArgAlike.below (hT : O.Answered) {t : Ty} {k : Kind} (h : ArgAlike O Ps P N R E T0 S t k) (n : Nat) :
    FwdBelow O Ps P N R E T0 S t (encTy N t) k n := by
  intro v _ hv
  obtain ⟨w, _, q, ⟨⟨v', hr, hE⟩, -⟩, ht⟩ := (h [] []).fwd v hv
  exact ⟨w, v', q, by rw [has_type_ev hT hE]; exact ht, hr⟩

/-- A type has encodings where its values have them below each size, and what relates to its values and is
admitted is typed. -/
theorem EncPos.of_below (hO : O.Sound) (hT : O.Answered) {plain : Ty → Prop} (hK : Keeps O P plain) {t : Ty}
    {k : Kind} (he : erase t = t) (hp : plain (encTy N t)) (htf : tidyFree (keptAt N S) t = true)
    (pair : ∀ v v', RelA O P N R E T0 S t k v v' → O.has_type Ps (.Env [] []) v t = true →
      O.has_type P (.Env [] []) v' (encTy N t) = true)
    (fwd : ∀ n, FwdBelow O Ps P N R E T0 S t (encTy N t) k n) : EncPos O Ps P N R E T0 S t k := by
  have he' : erase (encTy N t) = encTy N t := by rw [erase_enc, he]
  refine ⟨fun vars vars' v v' hr _ hv => ?_, fun vars v hv => ?_⟩
  · rw [has_type_vars hO hT he' P vars' []]
    rw [has_type_vars hO hT he Ps vars []] at hv
    exact pair v v' hr hv
  · rw [has_type_vars hO hT he Ps vars []] at hv
    obtain ⟨w, v', q, h1, hr⟩ := fwd _ v (Nat.lt_succ_self _) hv
    exact ⟨w, v', q, ⟨hr.toE, hK.typed _ he' hp [] v' h1⟩, .free htf⟩

/-- Sets of values with encodings have encodings. -/
theorem set_enc_pos (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {plain : Ty → Prop}
    (hK : Keeps O P plain) {t : Ty} {k : Kind} (he : erase t = t) (hn : noBag N t = true)
    (htf : tidyFree (keptAt N S) t = true)
    (hp : plain (encTy N (.SetType t))) (h : EncPos O Ps P N R E T0 S t k) :
    EncPos O Ps P N R E T0 S (.SetType t) (.set k) := by
  have hO := hB.sound
  have hT := hB.typing
  refine .of_below hO hT hK (by simp only [erase, he]) hp (by simpa only [tidyFree] using htf)
    (fun v v' hr hv => ?_) fun n v hs hv =>
    set_fwdBelow hB he hn (h.below hT n) v (Nat.lt_succ_of_lt hs) hv
  obtain ⟨⟨w, r, hE⟩, c⟩ := hr
  rw [← Inox.QEquiv.admissible_ev P _ _ hE, encTy] at c
  rw [← has_type_ev hT hE]
  refine set_rel_typed hB r hv ?_
  rintro _ _ _ _ - rfl x - x' hx' r hx
  exact h.pair [] [] x x' ⟨r.toE, admissible_set c x' hx'⟩ (.free htf) hx

/-- Maps of keys and values with encodings have encodings. -/
theorem map_enc_pos (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {plain : Ty → Prop}
    (hK : Keeps O P plain) {t u : Ty} {kk kv : Kind} (he : erase t = t) (he' : erase u = u)
    (hn : noBag N t = true) (hn' : noBag N u = true) (htf : tidyFree (keptAt N S) t = true)
    (htf' : tidyFree (keptAt N S) u = true) (hkk : S.keyTy (fun i T => T = T0 i) kk t)
    (hp : plain (encTy N (.MapType t u)))
    (h : EncPos O Ps P N R E T0 S t kk) (h' : EncPos O Ps P N R E T0 S u kv) :
    EncPos O Ps P N R E T0 S (.MapType t u) (.map kk kv) := by
  have hO := hB.sound
  have hT := hB.typing
  refine .of_below hO hT hK (by simp only [erase, he, he']) hp (by simp only [tidyFree, htf, htf', Bool.and_self])
    (fun v v' hr hv => ?_) fun n v hs hv =>
    map_fwdBelow hB he he' hn hn' hkk (h.below hT n) (h'.below hT n) v (Nat.lt_succ_of_lt hs) hv
  obtain ⟨⟨w, r, hE⟩, c⟩ := hr
  rw [← Inox.QEquiv.admissible_ev P _ _ hE, encTy] at c
  rw [← has_type_ev hT hE]
  refine map_rel_typed hB r hv ?_
  rintro _ _ _ _ _ _ _ _ - rfl
  have c := admissible_map c
  exact ⟨fun r ht => h'.pair [] [] _ _ ⟨r.toE, c.1⟩ (.free htf') ht, fun k w k' w' _ hm r1 r2 t1 t2 =>
    ⟨h.pair [] [] _ _ ⟨r1.toE, (c.2 k' w' hm).1⟩ (.free htf) t1,
      h'.pair [] [] _ _ ⟨r2.toE, (c.2 k' w' hm).2⟩ (.free htf') t2⟩⟩

/-- Sets are the same where their elements are. -/
theorem set_sameTy (hO : O.Sound) (hT : O.Answered) {t : Ty} {k : Kind} (h : SameTy O Ps P N R E T0 S t k) :
    SameTy O Ps P N R E T0 S (.SetType t) (.set k) :=
  .of_at fun d => by
    by_cases hd : 0 < d
    · exact SameBelow.all fun n a a' b b' hs hs' => set_sameBelow hO hT hd ((h.at d).below n) a a' b b'
        (Nat.lt_succ_of_lt hs) (Nat.lt_succ_of_lt hs')
    · intro a a' b b' _ _ _ _ qa _
      rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]

/-- Maps are the same where their keys and values are. -/
theorem map_sameTy (hB : EqBase O Ps P N R E T0 S eq b1 b2) (hT : O.Answered) {t u : Ty} {kk kv : Kind}
    (h : SameTy O Ps P N R E T0 S t kk) (h' : SameTy O Ps P N R E T0 S u kv) :
    SameTy O Ps P N R E T0 S (.MapType t u) (.map kk kv) :=
  .of_at fun d => by
    by_cases hd : 0 < d
    · exact SameBelow.all fun n a a' b b' hs hs' => map_sameBelow hB hT hd ((h.at d).below n) ((h'.at d).below n)
        a a' b b' (Nat.lt_succ_of_lt hs) (Nat.lt_succ_of_lt hs')
    · intro a a' b b' _ _ _ _ qa _
      rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]

/-- The type `t` of a variable that may hold functions, and the kind of its values: a type of `FnsTy` with the
types of functions `X`, a sort of `D` at type arguments, functions that take values of types of `FnsTy` and give
values of these types, or tuples, sets or maps of these. The types of functions in it are of `G`, and the kinds of
the values of types of `FnsTy` are of `F`. The encoded program may admit more functions than the encodings of
those of the input at the types `G`, and no more than these at the types `X`: the functions that a function
takes are to have counterparts in the input. Its values are tidy (`tidyFree`), but for the results of the functions
whose encodings drop the keys of multiplicity 0 from the bags they give (`Inox.Bags.dropsAt`), which may be bags of
any elements that functions may take (`drop`). -/
inductive PosTy (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (ok : Ty → Prop) (F : Kind → Prop)
    (X : Ty → Kind → Prop) (Y : Bool → Id → List Ty → Kind → Prop) (G : Ty → Kind → Prop)
    (D : Id → List Ty → Kind → Prop) : Ty → Kind → Prop where
  | base {t : Ty} {k : Kind} (h : FnsTy S N Te ok X Y t k) (hF : F k) (ht : tidyFree (keptAt N S) t = true) :
      PosTy S N Te ok F X Y G D t k
  | sort {s : Id} {args : List Ty} {k : Kind} (h : D s args k) : PosTy S N Te ok F X Y G D (.ADTType s args) k
  | fn {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hg : G (.FunctionType ts u) (.fn ks k))
      (hts : FnsTyAt S N Te ok X Y false (.TupleType ts) (.tuple ks)) (hF : F (.tuple ks))
      (hu : PosTy S N Te ok F X Y G D u k)
      (htd : tidyFree (keptAt N S) u = true ∨ Inox.Bags.dropsAt N S (.FunctionType ts u) = true) :
      PosTy S N Te ok F X Y G D (.FunctionType ts u) (.fn ks k)
  /-- Functions whose encodings drop the keys of multiplicity 0 from the bags they give, of elements that functions
  may take. -/
  | drop {ts : List Ty} {A : Ty} {ks : List Kind} {i : Nat} {k : Kind}
      (hg : G (.FunctionType ts (.BagType A)) (.fn ks (.bag i)))
      (hts : FnsTyAt S N Te ok X Y false (.TupleType ts) (.tuple ks)) (hF : F (.tuple ks))
      (hu : FnsTyAt S N Te ok X Y false (.BagType A) (.bag i)) (hFu : F (.bag i)) (hi : Te i A)
      (ha : ArgTy S N Te A k) (hbk : BagKind S i k)
      (hd : Inox.Bags.dropsAt N S (.FunctionType ts (.BagType A)) = true) :
      PosTy S N Te ok F X Y G D (.FunctionType ts (.BagType A)) (.fn ks (.bag i))
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (hk : PosTy S N Te ok F X Y G D t k)
      (hr : PosTy S N Te ok F X Y G D (.TupleType ts) (.tuple ks)) :
      PosTy S N Te ok F X Y G D (.TupleType (t :: ts)) (.tuple (k :: ks))
  | set {t : Ty} {k : Kind} (hk : PosTy S N Te ok F X Y G D t k) (hn : noBag N t = true)
      (ht : tidyFree (keptAt N S) t = true) : PosTy S N Te ok F X Y G D (.SetType t) (.set k)
  | map {t u : Ty} {kk kv : Kind} (hk : PosTy S N Te ok F X Y G D t kk) (hv : PosTy S N Te ok F X Y G D u kv)
      (hn : noBag N t = true) (hn' : noBag N u = true) (ht : tidyFree (keptAt N S) t = true)
      (ht' : tidyFree (keptAt N S) u = true) (hkk : S.keyTy Te kk t) :
      PosTy S N Te ok F X Y G D (.MapType t u) (.map kk kv)

theorem PosTy.mono {Te : Nat → Ty → Prop} {ok : Ty → Prop} {F F' : Kind → Prop} {X G G' : Ty → Kind → Prop}
    {Y : Bool → Id → List Ty → Kind → Prop}
    {D D' : Id → List Ty → Kind → Prop} (hF : ∀ {k}, F k → F' k) (hG : ∀ {t k}, G t k → G' t k)
    (hD : ∀ {s args k}, D s args k → D' s args k) {t : Ty} {k : Kind} (h : PosTy S N Te ok F X Y G D t k) :
    PosTy S N Te ok F' X Y G' D' t k := by
  induction h with
  | base h hk ht => exact .base h (hF hk) ht
  | sort h => exact .sort (hD h)
  | fn hg hts hk _ htd ih => exact .fn (hG hg) hts (hF hk) ih htd
  | drop hg hts hk hu hku hi ha hb hd => exact .drop (hG hg) hts (hF hk) hu (hF hku) hi ha hb hd
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | set _ hn ht ih => exact .set ih hn ht
  | map _ _ hn hn' ht ht' hkk ih ihv => exact .map ih ihv hn hn' ht ht' hkk

mutual
/-- Whether no function in the type `t`, but in sorts and in the parameters of functions, drops the keys of
multiplicity 0 from the bags it gives (`Inox.Bags.dropsAt`): all values of the types of `PosTy` that have none are
tidy, where they are related. -/
def noDrops (N : Names) (S : Sig) : Ty → Bool
  | .FunctionType ts u => !Inox.Bags.dropsAt N S (.FunctionType ts u) && noDrops N S u
  | .TupleType ts => noDropsAll N S ts
  | .SetType t => noDrops N S t
  | .MapType t u => noDrops N S t && noDrops N S u
  | _ => true
def noDropsAll (N : Names) (S : Sig) : List Ty → Bool
  | [] => true
  | t :: ts => noDrops N S t && noDropsAll N S ts
end

mutual
/-- `noDrops` is the same at signatures that drop alike. -/
theorem noDrops_congr {S S' : Sig} (hd : S.drop = S'.drop) (ht : S.dropTys = S'.dropTys) :
    ∀ t, noDrops N S t = noDrops N S' t
  | .FunctionType ts u => by
    simp only [noDrops, Inox.Bags.dropsAt, hd, ht, noDrops_congr hd ht u]
  | .TupleType ts => by simp only [noDrops, noDropsAll_congr hd ht ts]
  | .SetType t => by simp only [noDrops, noDrops_congr hd ht t]
  | .MapType t u => by simp only [noDrops, noDrops_congr hd ht t, noDrops_congr hd ht u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _ | .ADTType _ _
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => rfl
theorem noDropsAll_congr {S S' : Sig} (hd : S.drop = S'.drop) (ht : S.dropTys = S'.dropTys) :
    ∀ ts, noDropsAll N S ts = noDropsAll N S' ts
  | [] => rfl
  | t :: ts => by simp only [noDropsAll, noDrops_congr hd ht t, noDropsAll_congr hd ht ts]
end

/-- The functions of a type of `PosTy` give tidy values, or bags whose encodings drop their keys of multiplicity 0. -/
theorem PosTy.fn_tidy {Te : Nat → Ty → Prop} {ok : Ty → Prop} {F : Kind → Prop} {X G : Ty → Kind → Prop}
    {Y : Bool → Id → List Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop} {ts : List Ty} {u : Ty} {k : Kind}
    (h : PosTy S N Te ok F X Y G D (.FunctionType ts u) k) :
    tidyFree (keptAt N S) (.FunctionType ts u) = true ∨ Inox.Bags.dropsAt N S (.FunctionType ts u) = true := by
  cases h with
  | base _ _ ht => exact .inl ht
  | fn _ _ _ _ htd => simpa only [tidyFree] using htd
  | drop _ _ _ _ _ _ _ _ hd => exact .inr hd

/-- The tidy encodings of the bags of the elements `i` of the type `A` that relate to typed bags are of the encoded
type. -/
def DropTyped (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (A : Ty) (i : Nat) : Prop :=
  ∀ vars vars' v v', RelA O P N R E T0 S (.BagType A) (.bag i) v v' → Tidy O P N (keptAt N S) (.BagType A) v' →
    O.has_type Ps (.Env [] vars) v (.BagType A) = true → O.has_type P (.Env [] vars') v' (encTy N (.BagType A)) = true

/-- The values of a type of `PosTy` without refinements have encodings of the encoded type, where the
encoded program admits the encodings of the functions of the types that it holds, and no others at the types `X`; and the values of the
input are the same where their encodings are. The sorts of `D` are taken to have both (`dataSorts_pos`). -/
theorem posTy_enc (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
    {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    {X G : Ty → Kind → Prop} (hA : AsmsFns S Ps fun t k => X t k ∨ G t k) {A : Id → Bool} (hfo : S.fo A)
    (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
    (hpk : S.ParamFo A)
    (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f') {Y : Bool → Id → List Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop}
    (hY : SortsAlike O Ps P N R E T0 S Y)
    {t : Ty} {k : Kind}
    (h : PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D t k)
    (hp : ∀ t k, PosTy S N Te (PartsC O Ps P N R T0 S Te) (fun _ => True) X Y G D t k →
      erase t = t → plain (encTy N (O.resolve tys t)))
    (hpA : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) X Y false t k → erase t = t →
      plain (encTy N (O.resolve tys t)))
    (hX : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) X Y
        (.FunctionType ts u) (.fn ks k) → X (.FunctionType ts u) (.fn ks k) →
      (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
    (hadm : ∀ ts u ks k,
      PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D
        (.FunctionType ts u) (.fn ks k) →
      G (.FunctionType ts u) (.fn ks k) →
      erase (O.resolve tys (.FunctionType ts u)) = O.resolve tys (.FunctionType ts u) →
      AdmitsFwd O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
    (hD : ∀ s args k, D s args k → O.resolve tys (.ADTType s args) = .ADTType s args ∧
      EncPos O Ps P N R E T0 S (.ADTType s args) k ∧ SameTy O Ps P N R E T0 S (.ADTType s args) k)
    (hkt : ∀ t, tidyFree (keptAt N S) t = true → tidyFree (keptAt N S) (O.resolve tys t) = true)
    (hdrop : ∀ A i, Te i A → S.drop.isSome = true → S.dropTys (encTy N A) = true →
      ∀ k, ArgTy S N Te A k → BagKind S i k → erase A = A →
      DropTyped O Ps P N R E T0 S (O.resolve tys A) i)
    (ht : erase t = t) :
    erase (O.resolve tys t) = O.resolve tys t ∧
      EncPos O Ps P N R E T0 S (O.resolve tys t) k ∧
        SameTy O Ps P N R E T0 S (O.resolve tys t) k := by
  have hO := hB.sound
  have hTP := hB.typing
  -- the types of `FnsTyAt` correspond in both directions
  have base : ∀ {b : Bool} {t : Ty} {k : Kind},
      FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) X Y b t k → erase t = t → argFo A k = true →
      erase (O.resolve tys t) = O.resolve tys t ∧
        (b = true → EncAlike O Ps P N R E T0 S (O.resolve tys t) k) ∧
          ArgAlike O Ps P N R E T0 S (O.resolve tys t) k ∧
            SameTy O Ps P N R E T0 S (O.resolve tys t) k := fun h ht hkf =>
    fnTyAt_alike hB hR hK hSo hF htot hFt (hA.mono fun _ _ h => .inl h) hfo hq hpk hC hs hT ha hY h
      hpA hX ht hkf
  induction h with
  | base h hkf htf =>
    obtain ⟨h1, h2, -, h3⟩ := base h ht hkf
    exact ⟨h1, (h2 rfl).pos (hkt _ htf), h3⟩
  | sort h =>
    obtain ⟨h1, h2⟩ := hD _ _ _ h
    rw [h1]
    exact ⟨ht, h2⟩
  | @fn ts u ks k hg hts hkf hu htd ihu =>
    have ad := hadm _ _ _ _ (.fn hg hts hkf hu htd) hg
    simp only [erase, Ty.FunctionType.injEq] at ht
    have ht1 := base hts (by simp only [erase, ht.1]) hkf
    have hu1 := ihu ht.2
    rw [hO.resolve] at ht1 ad ⊢
    simp only [erase, Ty.TupleType.injEq] at ht1
    have e : erase (.FunctionType (O.resolve_all tys ts) (O.resolve tys u)) =
        .FunctionType (O.resolve_all tys ts) (O.resolve tys u) := by simp only [erase, ht1.1, hu1.1]
    have ad := ad e
    exact ⟨e,
      fn_enc_pos hB.toBaseCore hR hK hs ha ht1.1 hu1.1 ht1.2.2.1 hu1.2.1.pair
        (congr_fwd hB hSo hF htot hR hFt (hA ⟨_, _, _, .inr hg⟩) ht1.1 ht1.2.2.1 ht1.2.2.2 hu1.2.2) ad,
      fn_sameTy hB hSo hF htot hR hFt (hA ⟨_, _, _, .inr hg⟩) ht1.1 ht1.2.2.1 hu1.2.2⟩
  | @drop ts A ks i k' hg hts hkf hu hku hi hae hbk hd =>
    have ad := hadm _ _ _ _ (.drop hg hts hkf hu hku hi hae hbk hd) hg
    simp only [erase, Ty.FunctionType.injEq] at ht
    have ht1 := base hts (by simp only [erase, ht.1]) hkf
    have hu1 := base hu (by simpa only [erase] using ht.2) hku
    simp only [Inox.Bags.dropsAt, Bool.and_eq_true] at hd
    have hdr := hdrop A i hi hd.1.1 hd.1.2 k' hae hbk (by simpa only [erase, Ty.BagType.injEq] using ht.2)
    have er : O.resolve tys (.BagType A) = .BagType (O.resolve tys A) := by rw [hO.resolve]
    have ef : O.resolve tys (.FunctionType ts (.BagType A)) =
        .FunctionType (O.resolve_all tys ts) (.BagType (O.resolve tys A)) := by
      rw [hO.resolve]; exact congrArg (Ty.FunctionType (O.resolve_all tys ts)) er
    have eT : O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := by rw [hO.resolve]
    rw [eT] at ht1
    rw [ef] at ad ⊢
    rw [er] at hu1
    simp only [erase, Ty.TupleType.injEq] at ht1
    have e : erase (.FunctionType (O.resolve_all tys ts) (.BagType (O.resolve tys A))) =
        .FunctionType (O.resolve_all tys ts) (.BagType (O.resolve tys A)) := by
      simp only [erase] at hu1 ⊢; rw [ht1.1, hu1.1]
    have ad := ad e
    exact ⟨e,
      fn_enc_pos hB.toBaseCore hR hK hs ha ht1.1 hu1.1 ht1.2.2.1 hdr
        (congr_fwd hB hSo hF htot hR hFt (hA ⟨_, _, _, .inr hg⟩) ht1.1 ht1.2.2.1 ht1.2.2.2 hu1.2.2.2) ad,
      fn_sameTy hB hSo hF htot hR hFt (hA ⟨_, _, _, .inr hg⟩) ht1.1 ht1.2.2.1 hu1.2.2.2⟩
  | @tupleCons t ts k ks hk hr ih ihr =>
    have pl := hp _ _ ((PosTy.tupleCons hk hr).mono (fun _ => trivial) id id) ht
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h1 := ih ht.1
    have h2 := ihr (by simp only [erase, ht.2])
    have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
      rw [hO.resolve]
    rw [e] at h2 pl ⊢
    simp only [erase, Ty.TupleType.injEq] at h2
    rw [hO.resolve_all] at pl ⊢
    have ee : erase (.TupleType (O.resolve tys t :: O.resolve_all tys ts)) =
        .TupleType (O.resolve tys t :: O.resolve_all tys ts) := by
      simp only [erase, erase_all, h1.1, h2.1]
    exact ⟨ee, tuple_enc_pos hO hTP hK ee pl h1.2.1 h2.2.1, tuple_sameTy hO hTP h1.2.2 h2.2.2⟩
  | set hk hn htf ih =>
    have pl := hp _ _ ((PosTy.set hk hn htf).mono (fun _ => trivial) id id) ht
    simp only [erase, Ty.SetType.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ih ht
    rw [hO.resolve] at pl ⊢
    have nb := noBag_resolve hO N tys _ (hT.2.2.1.2 _ hO) hn
    exact ⟨by simp only [erase, h1], set_enc_pos hB.toBaseCore hK h1 nb (hkt _ htf) pl h2, set_sameTy hO hTP h3⟩
  | map hk hv hn hn' htf htf' hkk ih ihv =>
    have pl := hp _ _ ((PosTy.map hk hv hn hn' htf htf' hkk).mono (fun _ => trivial) id id) ht
    simp only [erase, Ty.MapType.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ih ht.1
    obtain ⟨g1, g2, g3⟩ := ihv ht.2
    rw [hO.resolve] at pl ⊢
    have nb := fun {t} => noBag_resolve hO N tys t (hT.2.2.1.2 _ hO)
    exact ⟨by simp only [erase, h1, g1],
      map_enc_pos hB.toBaseCore hK h1 g1 (nb hn) (nb hn') (hkt _ htf) (hkt _ htf')
        (by have := hB.keyAt _ _ _ _ hkk _ _ hT; rwa [h1] at this) pl h2 g2, map_sameTy hB.toBaseCore.eqs hTP h3 g3⟩

/-- The values of a type whose values have encodings below each size have encodings of the encoded type,
in any environments with the type bindings of `TysAt`, as `TypedFwd` asks of the values of variables. -/
theorem FwdBelow.typed (hO : O.Sound) (hTP : O.Answered)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys') {t : Ty} {k : Kind}
    (e : erase (O.resolve tys t) = O.resolve tys t)
    (h : ∀ n, FwdBelow O Ps P N R E T0 S (O.resolve tys t) (encTy N (O.resolve tys t)) k n)
    (vars vars' : List Binding) {v : Value} (hv : O.has_type Ps (.Env tys vars) v t = true) :
    ∃ w v', equiv_value v w = true ∧ O.has_type P (.Env tys' vars') v' (encTy N t) = true ∧
      Rel O P N R E T0 S k w v' := by
  have e' : O.resolve tys' (encTy N t) = encTy N (O.resolve tys t) := by
    rw [hT.2.2.1.1, resolve_enc hO]
  have e2 : erase (O.resolve tys' (encTy N t)) = O.resolve tys' (encTy N t) := by
    rw [e', erase_enc, e]
  rw [hTP.has_type_resolved hO e Ps vars [] v] at hv
  obtain ⟨w, v', q, h1, hr⟩ := h _ v (Nat.lt_succ_self _) hv
  exact ⟨w, v', q, by rw [hTP.has_type_resolved hO e2 P vars' [] v', e']; exact h1, hr⟩

end Inox.Encoded
