/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BoundTyping
import all Inox.Semantics

@[expose] public section

/-!
# Typing where type parameters stand for type arguments

`BoundTyping` moves a typing at a type `T` whose type parameters stand for types along `σ` to the
typing at `tsubst σ T`, where that type is closed. Here the types that the type parameters stand
for may be any types, with refinements and datatypes of type arguments, as long as the typing only
goes through them by their type parameters, through plain types (`plainTy`): type parameters,
tuples, sets, bags, maps, datatypes without type arguments, datatypes of sorts without invariant
whose fields are of plain types, and primitive types. A refinement or a function type is then only
reached at a type parameter, where the typing asks the typing at the type it is bound to in the
environment of that binding: the same question on both sides.

Two types in two environments are related (`TS`) where they are the same in the same environment,
the same primitive type or datatype without type arguments, a type parameter and what its binding
is related to (`TS.left`, `TS.right`), two type parameters bound to related types (`TS.both`), or the same
constructor of related parts. Typings at related types are determined alike (`det_has_type_ts`):
the questions they consult are related, the typing at a bound type parameter being that at its
binding (`has_type_comm`). The questions consulted at related types consult answers only
positively, but for invariants, which ask the same of both sides, so the same holds of
determination by answers that respect equivalent questions (`detC_arel`), which is what an oracle
of `Oracle.Answered` gives its true answers. A field of a datatype of a plain type `F`, in the
environment that binds the type parameters of its sort to the type arguments `tps`, is so of the
type `tsubst σ F` in the environment of those type arguments (`det_has_type_args`,
`has_type_args`, `has_type_argsC`).
-/

namespace Inox.Local
open Inox.Semantics Classical

/-! ## Plain types -/

/-- The type is a primitive type. -/
def primTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | _ => false

mutual
/-- The type is built of type parameters of `bd`, tuples, sets, bags, maps, datatypes of sorts of
`ok` and datatypes without type arguments, of primitive types at the leaves. -/
def plainTy (ok bd : Id → Bool) : Ty → Bool
  | .TypeParameter x => bd x
  | .TupleType ts => plainTys ok bd ts
  | .SetType u => plainTy ok bd u
  | .BagType u => plainTy ok bd u
  | .MapType u w => plainTy ok bd u && plainTy ok bd w
  | .ADTType s ts => ts.isEmpty || (ok s && plainTys ok bd ts)
  | t => primTy t
/-- `plainTy` of each type. -/
def plainTys (ok bd : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => plainTy ok bd t && plainTys ok bd ts
end

/-- `plainTy` of the type of each parameter, with any type parameter. -/
def plainPs (ok : Id → Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => plainTy ok (fun _ => true) t && plainPs ok ps

/-- The truth of the invariant `f` on the value `v` depends only on what its type arguments resolve to. -/
def InvMoves (O : Oracle) (P : Program) (f : Id) : Prop :=
  ∀ t1 t2 ts1 ts2, O.resolve_all t1 ts1 = O.resolve_all t2 ts2 → ∀ v qa,
    O.rhsWith qa (.invariant_holds P f ts1 t1 v) = O.rhsWith qa (.invariant_holds P f ts2 t2 v)

/-- Each type parameter is bound in both lists or in none, to types that resolve alike. -/
def TyAlike (O : Oracle) (e1 e2 : List TypeBinding) : Prop :=
  ∀ x, (lookup_type e1 x = none ∧ lookup_type e2 x = none) ∨
    ∃ y t u y' t' u', lookup_type e1 x = some (.TypeBinding y t u) ∧
      lookup_type e2 x = some (.TypeBinding y' t' u') ∧ O.resolve u t = O.resolve u' t'

/-- The truth of the predicate `p` depends only on what the type parameters resolve to. -/
def HoldsMove (O : Oracle) (P : Program) (p : Expr) : Prop :=
  ∀ e1 e2, TyAlike O e1 e2 → ∀ w qa,
    O.rhsWith qa (.holds P (.Env e1 w) p) = O.rhsWith qa (.holds P (.Env e2 w) p)

/-- The type is plain, or refines a plain type by predicates whose truth depends only on what the type
parameters resolve to. -/
inductive FieldPlain (O : Oracle) (P : Program) (ok : Id → Bool) : Ty → Prop where
  | plain {T : Ty} (h : plainTy ok (fun _ => true) T = true) : FieldPlain O P ok T
  | refine {x : Id} {T : Ty} {p : Expr} (h : FieldPlain O P ok T) (hp : HoldsMove O P p) :
      FieldPlain O P ok (.RefinementType x T p)

/-- `FieldPlain` of the type of each parameter. -/
def FieldsPlain (O : Oracle) (P : Program) (ok : Id → Bool) : List Param → Prop
  | [] => True
  | .Param _ T :: ps => FieldPlain O P ok T ∧ FieldsPlain O P ok ps

theorem fieldsPlain_of_plainPs {O : Oracle} {P : Program} {ok : Id → Bool} : ∀ {ps : List Param},
    plainPs ok ps = true → FieldsPlain O P ok ps
  | [], _ => trivial
  | .Param _ _ :: _, h => by
    simp only [plainPs, Bool.and_eq_true] at h
    exact ⟨.plain h.1, fieldsPlain_of_plainPs h.2⟩

/-- The sorts of `ok` have no invariant, or one whose truth depends only on what the type arguments resolve
to, and the fields of their constructors are of plain types of sorts of `ok`, which may be refined
(`FieldPlain`). -/
def PlainSorts (O : Oracle) (P : Program) (ok : Id → Bool) : Prop :=
  match P with
  | .Program _ cs ss _ _ _ =>
    (∀ s s0 tparams inv eq, ok s = true → lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) →
      ∀ f, inv = some f → InvMoves O P f) ∧
    ∀ c c' s fields, ok s = true → lookup_ctor cs c = .Ok (.Constructor c' s fields) →
      FieldsPlain O P ok fields

/-! ## Related types -/

mutual
/-- The type `T1` in the types `e1` and values `w1` stands for the type `T2` in `e2` and `w2`. -/
inductive TS (ok : Id → Bool) :
    List TypeBinding → List Binding → Ty → List TypeBinding → List Binding → Ty → Prop where
  | refl {e : List TypeBinding} {w : List Binding} {T : Ty} : TS ok e w T e w T
  | prim {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {T : Ty} (h : primTy T = true) :
      TS ok e1 w1 T e2 w2 T
  | adt0 {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {s : Id} :
      TS ok e1 w1 (.ADTType s []) e2 w2 (.ADTType s [])
  | left {e1 e2 u : List TypeBinding} {w1 w2 : List Binding} {x y : Id} {t T2 : Ty}
      (hl : lookup_type e1 x = some (.TypeBinding y t u)) (h : TS ok u [] t e2 w2 T2) :
      TS ok e1 w1 (.TypeParameter x) e2 w2 T2
  | right {e1 e2 u : List TypeBinding} {w1 w2 : List Binding} {x y : Id} {t T1 : Ty}
      (hl : lookup_type e2 x = some (.TypeBinding y t u)) (h : TS ok e1 w1 T1 u [] t) :
      TS ok e1 w1 T1 e2 w2 (.TypeParameter x)
  | both {e1 e2 u u' : List TypeBinding} {w1 w2 : List Binding} {x y x' y' : Id} {t t' : Ty}
      (hl : lookup_type e1 x = some (.TypeBinding y t u))
      (hl' : lookup_type e2 x' = some (.TypeBinding y' t' u')) (h : TS ok u [] t u' [] t') :
      TS ok e1 w1 (.TypeParameter x) e2 w2 (.TypeParameter x')
  | unbound {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {x : Id}
      (hl : lookup_type e1 x = none) (hl' : lookup_type e2 x = none) :
      TS ok e1 w1 (.TypeParameter x) e2 w2 (.TypeParameter x)
  | tuple {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {ts1 ts2 : List Ty}
      (h : TSs ok e1 w1 ts1 e2 w2 ts2) : TS ok e1 w1 (.TupleType ts1) e2 w2 (.TupleType ts2)
  | set {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {u1 u2 : Ty}
      (h : TS ok e1 w1 u1 e2 w2 u2) : TS ok e1 w1 (.SetType u1) e2 w2 (.SetType u2)
  | bag {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {u1 u2 : Ty}
      (h : TS ok e1 w1 u1 e2 w2 u2) : TS ok e1 w1 (.BagType u1) e2 w2 (.BagType u2)
  | map {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {k1 k2 v1 v2 : Ty}
      (hk : TS ok e1 w1 k1 e2 w2 k2) (hv : TS ok e1 w1 v1 e2 w2 v2) :
      TS ok e1 w1 (.MapType k1 v1) e2 w2 (.MapType k2 v2)
  | adt {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {s : Id} {ts1 ts2 : List Ty}
      (hs : ok s = true) (h : TSs ok e1 [] ts1 e2 [] ts2) :
      TS ok e1 w1 (.ADTType s ts1) e2 w2 (.ADTType s ts2)
/-- `TS` of each type. -/
inductive TSs (ok : Id → Bool) :
    List TypeBinding → List Binding → List Ty → List TypeBinding → List Binding → List Ty → Prop
    where
  | nil {e1 e2 : List TypeBinding} {w1 w2 : List Binding} : TSs ok e1 w1 [] e2 w2 []
  | cons {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {t1 t2 : Ty} {ts1 ts2 : List Ty}
      (h : TS ok e1 w1 t1 e2 w2 t2) (hs : TSs ok e1 w1 ts1 e2 w2 ts2) :
      TSs ok e1 w1 (t1 :: ts1) e2 w2 (t2 :: ts2)
end

/-- The types `e1` and `e2` bind the same type parameters, to related types. -/
def ES (ok : Id → Bool) (e1 e2 : List TypeBinding) : Prop :=
  ∀ x, (lookup_type e1 x = none ∧ lookup_type e2 x = none) ∨
    ∃ y t u y' t' u', lookup_type e1 x = some (.TypeBinding y t u) ∧
      lookup_type e2 x = some (.TypeBinding y' t' u') ∧ TS ok u [] t u' [] t'

theorem es_bind (ok : Id → Bool) {e1 e2 : List TypeBinding} :
    ∀ (ids : List Id) {ts1 ts2 : List Ty}, TSs ok e1 [] ts1 e2 [] ts2 →
      ES ok (bind_types ids ts1 e1) (bind_types ids ts2 e2)
  | [], _, _, _ => fun x => .inl ⟨by simp [bind_types, lookup_type], by simp [bind_types, lookup_type]⟩
  | _ :: _, _, _, .nil => fun x => .inl ⟨by simp [bind_types, lookup_type], by simp [bind_types, lookup_type]⟩
  | i :: ids, t1 :: ts1, t2 :: ts2, .cons h hs => fun x => by
    simp only [bind_types, lookup_type]
    by_cases hx : x = i
    · exact .inr ⟨i, t1, e1, i, t2, e2, by simp [hx], by simp [hx], h⟩
    · simp only [hx, ↓reduceDIte]
      exact es_bind ok ids hs x

mutual
/-- Plain types are related to themselves in environments that bind related types. -/
theorem ts_plain {ok : Id → Bool} {e1 e2 : List TypeBinding} (hE : ES ok e1 e2) :
    ∀ {T : Ty} (w1 w2 : List Binding), plainTy ok (fun _ => true) T = true →
      TS ok e1 w1 T e2 w2 T
  | .TypeParameter x, _, _, _ => by
    rcases hE x with ⟨h1, h2⟩ | ⟨y, t, u, y', t', u', h1, h2, h⟩
    · exact .unbound h1 h2
    · exact .both h1 h2 h
  | .TupleType ts, w1, w2, h => by
    simp only [plainTy] at h; exact .tuple (tss_plain hE w1 w2 h)
  | .SetType u, w1, w2, h => by simp only [plainTy] at h; exact .set (ts_plain hE w1 w2 h)
  | .BagType u, w1, w2, h => by simp only [plainTy] at h; exact .bag (ts_plain hE w1 w2 h)
  | .MapType u v, w1, w2, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    exact .map (ts_plain hE w1 w2 h.1) (ts_plain hE w1 w2 h.2)
  | .ADTType s [], _, _, _ => .adt0
  | .ADTType s (t :: ts), _, _, h => by
    simp only [plainTy, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at h
    exact .adt h.1 (tss_plain hE [] [] h.2)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .FunctionType _ _, _, _, h | .RefinementType _ _ _, _, _, h
  | .PropType, _, _, h | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h => by
    simp only [plainTy] at h; exact .prim h
/-- `ts_plain` of each type. -/
theorem tss_plain {ok : Id → Bool} {e1 e2 : List TypeBinding} (hE : ES ok e1 e2) :
    ∀ {ts : List Ty} (w1 w2 : List Binding), plainTys ok (fun _ => true) ts = true →
      TSs ok e1 w1 ts e2 w2 ts
  | [], _, _, _ => .nil
  | t :: ts, w1, w2, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    exact .cons (ts_plain hE w1 w2 h.1) (tss_plain hE w1 w2 h.2)
end

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
/-- Related types resolve to the same type. -/
theorem ts_resolve {ok : Id → Bool} : ∀ {e1 e2 : List TypeBinding} {w1 w2 : List Binding}
    {T1 T2 : Ty}, TS ok e1 w1 T1 e2 w2 T2 → O.resolve e1 T1 = O.resolve e2 T2
  | _, _, _, _, _, _, .refl => rfl
  | e1, e2, _, _, _, _, .prim (T := T) h => by
    cases T <;> simp [primTy] at h <;> rw [hO.resolve e1, hO.resolve e2]
  | e1, e2, _, _, _, _, .adt0 => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [hO.resolve_all e1, hO.resolve_all e2]
  | e1, _, _, _, _, _, .left hl h => by
    rw [hO.resolve e1]; simp only [hl]; exact ts_resolve h
  | _, e2, _, _, _, _, .right hl h => by
    rw [hO.resolve e2]; simp only [hl]; exact ts_resolve h
  | e1, e2, _, _, _, _, .both hl hl' h => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [hl, hl']; exact ts_resolve h
  | e1, e2, _, _, _, _, .unbound hl hl' => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [hl, hl']
  | e1, e2, _, _, _, _, .tuple h => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [tss_resolve h]
  | e1, e2, _, _, _, _, .set h => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [ts_resolve h]
  | e1, e2, _, _, _, _, .bag h => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [ts_resolve h]
  | e1, e2, _, _, _, _, .map hk hv => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [ts_resolve hk, ts_resolve hv]
  | e1, e2, _, _, _, _, .adt _ h => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [tss_resolve h]
/-- `ts_resolve` of each type. -/
theorem tss_resolve {ok : Id → Bool} : ∀ {e1 e2 : List TypeBinding} {w1 w2 : List Binding}
    {ts1 ts2 : List Ty}, TSs ok e1 w1 ts1 e2 w2 ts2 → O.resolve_all e1 ts1 = O.resolve_all e2 ts2
  | e1, e2, _, _, _, _, .nil => by rw [hO.resolve_all e1, hO.resolve_all e2]
  | e1, e2, _, _, _, _, .cons h hs => by
    rw [hO.resolve_all e1, hO.resolve_all e2]; simp only [ts_resolve h, tss_resolve hs]
end

/-- Environments that bind related types bind types that resolve alike. -/
theorem ES.alike {ok : Id → Bool} {e1 e2 : List TypeBinding} (h : ES ok e1 e2) : TyAlike O e1 e2 :=
  fun x => (h x).imp id fun ⟨y, t, u, y', t', u', h1, h2, h3⟩ =>
    ⟨y, t, u, y', t', u', h1, h2, ts_resolve hO h3⟩

end

/-! ## Questions at related types -/

/-- Questions at related types, of a program whose sorts of `ok` are plain. -/
inductive SRel (O : Oracle) (ok : Id → Bool) (P : Program) : Question → Question → Prop where
  | has_type {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {v : Value} {T1 T2 : Ty}
      (h : TS ok e1 w1 T1 e2 w2 T2) :
      SRel O ok P (.has_type P (.Env e1 w1) v T1) (.has_type P (.Env e2 w2) v T2)
  | have_types {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {vs : List Value}
      {ts1 ts2 : List Ty} (h : TSs ok e1 w1 ts1 e2 w2 ts2) :
      SRel O ok P (.have_types P (.Env e1 w1) vs ts1) (.have_types P (.Env e2 w2) vs ts2)
  | all_have_type {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {vs : List Value}
      {T1 T2 : Ty} (h : TS ok e1 w1 T1 e2 w2 T2) :
      SRel O ok P (.all_have_type P (.Env e1 w1) vs T1) (.all_have_type P (.Env e2 w2) vs T2)
  | bag_has_type {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {xs : List BagEntry}
      {T1 T2 : Ty} (h : TS ok e1 w1 T1 e2 w2 T2) :
      SRel O ok P (.bag_has_type P (.Env e1 w1) xs T1) (.bag_has_type P (.Env e2 w2) xs T2)
  | map_has_type {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {xs : List MapEntry}
      {K1 K2 V1 V2 : Ty} (hk : TS ok e1 w1 K1 e2 w2 K2) (hv : TS ok e1 w1 V1 e2 w2 V2) :
      SRel O ok P (.map_has_type P (.Env e1 w1) xs K1 V1) (.map_has_type P (.Env e2 w2) xs K2 V2)
  | params {e1 e2 : List TypeBinding} {w : List Binding} {vs : List Value} {ps : List Param}
      (hE : ES ok e1 e2) (hp : FieldsPlain O P ok ps) :
      SRel O ok P (.params_have_types P (.Env e1 w) vs ps) (.params_have_types P (.Env e2 w) vs ps)
  | inv {f : Id} {t1 t2 : List TypeBinding} {ts1 ts2 : List Ty} {v : Value}
      (h : ∀ qa, O.rhsWith qa (.invariant_holds P f ts1 t1 v) = O.rhsWith qa (.invariant_holds P f ts2 t2 v)) :
      SRel O ok P (.invariant_holds P f ts1 t1 v) (.invariant_holds P f ts2 t2 v)
  | field {e1 e2 : List TypeBinding} {w : List Binding} {v : Value} {T : Ty} (hE : ES ok e1 e2)
      (hT : FieldPlain O P ok T) :
      SRel O ok P (.has_type P (.Env e1 w) v T) (.has_type P (.Env e2 w) v T)
  | holds {env1 env2 : Env} {p : Expr}
      (h : ∀ qa, O.rhsWith qa (.holds P env1 p) = O.rhsWith qa (.holds P env2 p)) :
      SRel O ok P (.holds P env1 p) (.holds P env2 p)

/-- The same question, or questions at related types. -/
def ARel (O : Oracle) (ok : Id → Bool) (P : Program) (q q' : Question) : Prop := q' = q ∨ SRel O ok P q q'

/-- The map of questions that sends `a` to `b` and the others along `k`. -/
noncomputable def upd (a b : Question) (k : Question → Question) (r : Question) : Question :=
  if r = a then b else k r

theorem upd_rel {R : Question → Question → Prop} {a b : Question} {k : Question → Question}
    (hab : R a b) (hk : ∀ r, R r (k r)) : ∀ r, R r (upd a b k r) := by
  intro r
  unfold upd
  split
  · next h => subst h; exact hab
  · exact hk r

theorem arel_id {O : Oracle} {ok : Id → Bool} {P : Program} : ∀ r, ARel O ok P r (id r) :=
  fun _ => .inl rfl

/-- `det_rel_st`, where the map of the questions that the definition of a question consults may
depend on the answers. -/
theorem det_rel_st' {O : Oracle} (R : Question → Question → Prop)
    (hcomm : ∀ q q', R q q' →
      (∀ qa : Question → Bool, ∃ g : Question → Question, (∀ r, R r (g r)) ∧
        O.rhsWith qa q' = O.rhsWith (qa ∘ g) q) ∨
      ∃ r, (∀ qa, O.rhsWith qa q = qa r) ∧ R r q')
    {q : Question} {β : Bool} (h : O.Det q β) : ∀ q', R q q' → O.Det q' β := by
  refine Oracle.Det.induct (fun q β => ∀ q', R q q' → O.Det q' β) ?_ h
  rintro q β ⟨E, hE, hf, hs⟩ q' hq
  -- the answers that `E` determines, and `b` elsewhere
  let qa : Bool → Question → Bool := fun b x => if h : ∃ γ, E x γ then h.choose else b
  have hqa : ∀ b r γ, E r γ → qa b r = γ := by
    intro b r γ e
    have h : ∃ γ, E r γ := ⟨γ, e⟩
    simp only [qa, h, dite_true]
    exact hf _ _ _ h.choose_spec e
  rcases hcomm q q' hq with hc | ⟨r, hr, hrq⟩
  · exact Oracle.Det.step fun qa' hqa' => by
      obtain ⟨g, hg, e⟩ := hc qa'
      rw [e]
      exact hs (qa' ∘ g) fun r γ e => hqa' (g r) γ (hE r γ e (g r) (hg r))
  · by_cases h : ∃ γ, E r γ
    · obtain ⟨γ, e⟩ := h
      have hβ : β = γ := by
        have := hs (qa false) (hqa false)
        rw [hr, hqa false r γ e] at this
        exact this.symm
      subst hβ
      exact hE r β e q' hrq
    · have h1 := hs (qa true) (hqa true)
      have h2 := hs (qa false) (hqa false)
      rw [hr] at h1 h2
      simp only [qa, h, dite_false] at h1 h2
      exact absurd (h1.trans h2.symm) (by simp)

set_option maxHeartbeats 1000000 in
mutual
/-- The typings at related types agree, with the questions they consult related. At a bound type
parameter, the typing is that at the type it is bound to, related in turn. -/
theorem has_type_comm {O : Oracle} (hO : O.Sound) {ok : Id → Bool} {P : Program}
    (hP : PlainSorts O P ok) : ∀ {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {T1 T2 : Ty}
    (v : Value), TS ok e1 w1 T1 e2 w2 T2 → ∀ qa : Question → Bool,
    ∃ g : Question → Question, (∀ r, ARel O ok P r (g r)) ∧
      O.rhsWith qa (.has_type P (.Env e2 w2) v T2) =
        O.rhsWith (qa ∘ g) (.has_type P (.Env e1 w1) v T1)
  | _, _, _, _, _, _, _, .refl, qa => ⟨id, arel_id, rfl⟩
  | _, _, _, _, _, _, _, .prim (T := T1) hp, qa => by
    exact ⟨id, arel_id, by cases T1 <;> simp [primTy] at hp <;> rfl⟩
  | e1, e2, _, _, _, _, v, .adt0 (s := s), qa => by
    cases v with
    | ADTV c tps vs =>
      obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
      cases hc : lookup_ctor cs c with
      | Ok ctor =>
        obtain ⟨c', s2, fields⟩ := ctor
        cases hsr : lookup_sort ss s with
        | Ok sort =>
          obtain ⟨s0, tparams, inv, eq⟩ := sort
          cases inv with
          | none =>
            exact ⟨id, arel_id, by
              simp [Oracle.rhsWith, env_types, hc, hsr, bind_types_nil, hO.resolve_all]⟩
          | some f =>
            refine ⟨upd
              (.invariant_holds (.Program fns cs ss is eqs ft) f [] e1 (.ADTV c tps vs))
              (.invariant_holds (.Program fns cs ss is eqs ft) f [] e2 (.ADTV c tps vs)) id,
              upd_rel (.inr (.inv fun qa => by simp only [Oracle.rhsWith, call_with_tys f e2 e1])) arel_id, ?_⟩
            simp [Oracle.rhsWith, upd, env_types, hc, hsr, bind_types_nil, hO.resolve_all]
        | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith, hc, hsr]⟩
      | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith, hc]⟩
    | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
  | e1, _, w1, _, _, _, v, .left hl h, qa => by
    obtain ⟨g, hg, e⟩ := has_type_comm hO hP v h qa
    exact ⟨g, hg, by rw [e, Oracle.rhsWith_tparam (qa ∘ g) (env := .Env e1 w1) hl]⟩
  | _, e2, _, w2, _, _, v, .right hl h, qa => by
    obtain ⟨g, hg, e⟩ := has_type_comm hO hP v h qa
    exact ⟨g, hg, by rw [Oracle.rhsWith_tparam qa (env := .Env e2 w2) hl, e]⟩
  | e1, e2, w1, w2, _, _, v, .both hl hl' h, qa => by
    obtain ⟨g, hg, e⟩ := has_type_comm hO hP v h qa
    exact ⟨g, hg, by
      rw [Oracle.rhsWith_tparam qa (env := .Env e2 w2) hl', e,
        Oracle.rhsWith_tparam (qa ∘ g) (env := .Env e1 w1) hl]⟩
  | e1, e2, w1, w2, _, _, v, .unbound hl hl', qa => by
    exact ⟨id, arel_id, by
      rw [Oracle.rhsWith_tparam_none qa (env := .Env e2 w2) hl',
        Oracle.rhsWith_tparam_none (qa ∘ id) (env := .Env e1 w1) hl]⟩
  | e1, e2, w1, w2, _, _, v, .tuple (ts1 := ts1) (ts2 := ts2) h, qa => by
    cases v with
    | TupleV vs =>
      refine ⟨upd (.have_types P (.Env e1 w1) vs ts1) (.have_types P (.Env e2 w2) vs ts2)
        id, upd_rel (.inr (.have_types h)) arel_id, ?_⟩
      simp [Oracle.rhsWith, upd]
    | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
  | e1, e2, w1, w2, _, _, v, .set (u1 := u1) (u2 := u2) h, qa => by
    cases v with
    | SetV base xs =>
      refine ⟨upd (.all_have_type P (.Env e1 w1) xs u1)
        (.all_have_type P (.Env e2 w2) xs u2) id,
        upd_rel (.inr (.all_have_type h)) arel_id, ?_⟩
      simp [Oracle.rhsWith, upd, env_types, ts_resolve hO h]; rfl
    | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
  | e1, e2, w1, w2, _, _, v, .bag (u1 := u1) (u2 := u2) h, qa => by
    cases v with
    | BagV base xs =>
      refine ⟨upd (.bag_has_type P (.Env e1 w1) xs u1)
        (.bag_has_type P (.Env e2 w2) xs u2) id,
        upd_rel (.inr (.bag_has_type h)) arel_id, ?_⟩
      simp [Oracle.rhsWith, upd, env_types, ts_resolve hO h]; rfl
    | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
  | e1, e2, w1, w2, _, _, v, .map (k1 := k1) (k2 := k2) (v1 := v1) (v2 := v2) hk hv, qa => by
    cases v with
    | MapV kt vt xs d =>
      refine ⟨upd (.has_type P (.Env e1 w1) d v1) (.has_type P (.Env e2 w2) d v2)
        (upd (.map_has_type P (.Env e1 w1) xs k1 v1) (.map_has_type P (.Env e2 w2) xs k2 v2)
          id), upd_rel (.inr (.has_type hv)) (upd_rel (.inr (.map_has_type hk hv)) arel_id), ?_⟩
      simp [Oracle.rhsWith, upd, env_types, ts_resolve hO hk, ts_resolve hO hv]; rfl
    | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
  | e1, e2, w1, w2, _, _, v, .adt (s := s) (ts1 := ts1) (ts2 := ts2) hok h, qa => by
    cases v with
    | ADTV c tps vs =>
      obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
      obtain ⟨hinv, hfs⟩ := hP
      cases hc : lookup_ctor cs c with
      | Ok ctor =>
        obtain ⟨c', s2, fields⟩ := ctor
        cases hsr : lookup_sort ss s with
        | Ok sort =>
          obtain ⟨s0, tparams, inv, eq⟩ := sort
          by_cases hs2 : s = s2
          · subst hs2
            have hi := hinv s s0 tparams inv eq hok hsr
            have hpar := SRel.params (O := O) (P := .Program fns cs ss is eqs ft) (vs := vs) (w := [])
              (es_bind ok tparams h) (hfs c c' s fields hok hc)
            cases inv with
            | none =>
              refine ⟨upd
                (.params_have_types (.Program fns cs ss is eqs ft)
                  (.Env (bind_types tparams ts1 e1) []) vs fields)
                (.params_have_types (.Program fns cs ss is eqs ft)
                  (.Env (bind_types tparams ts2 e2) []) vs fields) id,
                upd_rel (.inr hpar) arel_id, ?_⟩
              simp [Oracle.rhsWith, upd, env_types, hc, hsr, tss_resolve hO h]; rfl
            | some f =>
              refine ⟨upd
                (.params_have_types (.Program fns cs ss is eqs ft)
                  (.Env (bind_types tparams ts1 e1) []) vs fields)
                (.params_have_types (.Program fns cs ss is eqs ft)
                  (.Env (bind_types tparams ts2 e2) []) vs fields)
                (upd (.invariant_holds (.Program fns cs ss is eqs ft) f ts1 e1 (.ADTV c tps vs))
                  (.invariant_holds (.Program fns cs ss is eqs ft) f ts2 e2 (.ADTV c tps vs)) id),
                upd_rel (.inr hpar) (upd_rel (.inr (.inv (hi f rfl _ _ _ _ (tss_resolve hO h) _))) arel_id), ?_⟩
              simp [Oracle.rhsWith, upd, env_types, hc, hsr, tss_resolve hO h]; rfl
          · exact ⟨id, arel_id, by simp [Oracle.rhsWith, hc, hsr, hs2]⟩
        | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith, hc, hsr]⟩
      | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith, hc]⟩
    | _ => exact ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
/-- The companion of `has_type_comm` over lists of related types, for the recursion. -/
theorem has_types_comm {O : Oracle} (_hO : O.Sound) {ok : Id → Bool} {P : Program}
    (_hP : PlainSorts O P ok) : ∀ {e1 e2 : List TypeBinding} {w1 w2 : List Binding}
    {ts1 ts2 : List Ty}, TSs ok e1 w1 ts1 e2 w2 ts2 → True
  | _, _, _, _, _, _, _ => trivial
end

set_option maxHeartbeats 1000000 in
/-- The definitions of questions at related types agree, with the questions they consult related. -/
theorem rel_comm_args {O : Oracle} (hO : O.Sound) {ok : Id → Bool} {P : Program}
    (hP : PlainSorts O P ok) : ∀ q q', ARel O ok P q q' →
    (∀ qa : Question → Bool, ∃ g : Question → Question, (∀ r, ARel O ok P r (g r)) ∧
      O.rhsWith qa q' = O.rhsWith (qa ∘ g) q) ∨
    ∃ r, (∀ qa, O.rhsWith qa q = qa r) ∧ ARel O ok P r q' := by
  rintro q q' (rfl | hs)
  · exact .inl fun _ => ⟨id, arel_id, rfl⟩
  cases hs with
  | @has_type e1 e2 w1 w2 v T1 T2 h => exact .inl (has_type_comm hO hP v h)
  | @have_types e1 e2 w1 w2 vs ts1 ts2 h =>
    cases h with
    | nil => exact .inl fun qa => ⟨id, arel_id, by cases vs <;> simp [Oracle.rhsWith]⟩
    | @cons _ _ _ _ t1 t2 ts1 ts2 h hs =>
      cases vs with
      | nil => exact .inl fun qa => ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
      | cons v vs =>
        refine .inl fun qa => ⟨upd (.has_type P (.Env e1 w1) v t1) (.has_type P (.Env e2 w2) v t2)
          (upd (.have_types P (.Env e1 w1) vs ts1) (.have_types P (.Env e2 w2) vs ts2) id),
          upd_rel (.inr (.has_type h)) (upd_rel (.inr (.have_types hs)) arel_id), ?_⟩
        simp [Oracle.rhsWith, upd]
  | @all_have_type e1 e2 w1 w2 vs T1 T2 h =>
    cases vs with
    | nil => exact .inl fun qa => ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
    | cons v vs =>
      refine .inl fun qa => ⟨upd (.has_type P (.Env e1 w1) v T1) (.has_type P (.Env e2 w2) v T2)
        (upd (.all_have_type P (.Env e1 w1) vs T1) (.all_have_type P (.Env e2 w2) vs T2) id),
        upd_rel (.inr (.has_type h)) (upd_rel (.inr (.all_have_type h)) arel_id), ?_⟩
      simp [Oracle.rhsWith, upd]
  | @bag_has_type e1 e2 w1 w2 xs T1 T2 h =>
    cases xs with
    | nil => exact .inl fun qa => ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      refine .inl fun qa => ⟨upd (.has_type P (.Env e1 w1) x T1) (.has_type P (.Env e2 w2) x T2)
        (upd (.bag_has_type P (.Env e1 w1) xs T1) (.bag_has_type P (.Env e2 w2) xs T2) id),
        upd_rel (.inr (.has_type h)) (upd_rel (.inr (.bag_has_type h)) arel_id), ?_⟩
      simp [Oracle.rhsWith, upd]
  | @map_has_type e1 e2 w1 w2 xs K1 K2 V1 V2 hk hv =>
    cases xs with
    | nil => exact .inl fun qa => ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
    | cons b xs =>
      obtain ⟨k, v⟩ := b
      refine .inl fun qa => ?_
      by_cases he : k = v ∧ K1 = V1
      · -- the key and the value ask the same question: read it as the one of the two whose
        -- answer decides the conjunction
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨upd (.has_type P (.Env e1 w1) k K1)
          (if qa (.has_type P (.Env e2 w2) k K2) then .has_type P (.Env e2 w2) k V2
            else .has_type P (.Env e2 w2) k K2)
          (upd (.map_has_type P (.Env e1 w1) xs K1 K1) (.map_has_type P (.Env e2 w2) xs K2 V2)
            id), upd_rel ?_ (upd_rel (.inr (.map_has_type hk hv)) arel_id), ?_⟩
        · split
          · exact .inr (.has_type hv)
          · exact .inr (.has_type hk)
        · cases hq : qa (.has_type P (.Env e2 w2) k K2) <;> simp [Oracle.rhsWith, upd, hq]
      · have he' : ¬(v = k ∧ V1 = K1) := fun ⟨a, b⟩ => he ⟨a.symm, b.symm⟩
        refine ⟨upd (.has_type P (.Env e1 w1) k K1) (.has_type P (.Env e2 w2) k K2)
          (upd (.has_type P (.Env e1 w1) v V1) (.has_type P (.Env e2 w2) v V2)
            (upd (.map_has_type P (.Env e1 w1) xs K1 V1) (.map_has_type P (.Env e2 w2) xs K2 V2)
              id)),
          upd_rel (.inr (.has_type hk)) (upd_rel (.inr (.has_type hv))
            (upd_rel (.inr (.map_has_type hk hv)) arel_id)), ?_⟩
        simp [Oracle.rhsWith, upd, he']
  | @params e1 e2 w vs ps hE hp =>
    cases vs with
    | nil => exact .inl fun qa => ⟨id, arel_id, by cases ps <;> simp [Oracle.rhsWith]⟩
    | cons v vs =>
      cases ps with
      | nil => exact .inl fun qa => ⟨id, arel_id, by simp [Oracle.rhsWith]⟩
      | cons p ps =>
        obtain ⟨x, F⟩ := p
        refine .inl fun qa => ⟨upd (.has_type P (.Env e1 w) v F) (.has_type P (.Env e2 w) v F)
          (upd (.params_have_types P (.Env e1 (.Binding x v :: w)) vs ps)
            (.params_have_types P (.Env e2 (.Binding x v :: w)) vs ps) id),
          upd_rel (.inr (.field hE hp.1))
            (upd_rel (.inr (.params hE hp.2)) arel_id), ?_⟩
        simp [Oracle.rhsWith, upd, env_bind]
  | inv h => exact .inl fun qa => ⟨id, arel_id, (h qa).symm⟩
  | holds h => exact .inl fun qa => ⟨id, arel_id, (h qa).symm⟩
  | @field e1 e2 w v T hE hT =>
    cases hT with
    | plain h => exact .inl (has_type_comm hO hP v (ts_plain hE w w h))
    | @refine x T p hT hp =>
      refine .inl fun qa => ⟨upd (.has_type P (.Env e1 w) v T) (.has_type P (.Env e2 w) v T)
        (upd (.holds P (.Env e1 (.Binding x v :: w)) p) (.holds P (.Env e2 (.Binding x v :: w)) p) id),
        upd_rel (.inr (.field hE hT)) (upd_rel (.inr (.holds (hp e1 e2 (hE.alike hO) _))) arel_id), ?_⟩
      simp [Oracle.rhsWith, upd, env_bind]

/-- A typing at a type is determined as the typing at a related type. -/
theorem det_has_type_ts {O : Oracle} (hO : O.Sound) {ok : Id → Bool} {P : Program}
    (hP : PlainSorts O P ok) {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {v : Value}
    {T1 T2 : Ty} {β : Bool} (hT : TS ok e1 w1 T1 e2 w2 T2)
    (h : O.Det (.has_type P (.Env e1 w1) v T1) β) : O.Det (.has_type P (.Env e2 w2) v T2) β :=
  det_rel_st' (ARel O ok P) (rel_comm_args hO hP) h _ (.inr (.has_type hT))

/-! ## Determination with answers that respect equivalent questions -/

theorem arel_not_ext {O : Oracle} {ok : Id → Bool} {P : Program} {r r' : Question} (h : ARel O ok P r r')
    (hx : ¬r.IsExt) : ¬r'.IsExt := by
  rcases h with rfl | h
  · exact hx
  · cases h <;> simp [Question.IsExt]

/-- The definitions of the questions of `SRel` but invariants and predicates consult the answers
positively. -/
theorem srel_mono {ok : Id → Bool} {P : Program} {O : Oracle} {q q' : Question}
    (h : SRel O ok P q q') (hq : ∀ f ts t1 v, q ≠ .invariant_holds P f ts t1 v)
    (hp : ∀ env p, q ≠ .holds P env p)
    {qa qa' : Question → Bool} (hm : ∀ r, ¬r.IsExt → qa r = true → qa' r = true)
    (h1 : O.rhsWith qa q = true) : O.rhsWith qa' q = true := by
  cases h with
  | has_type => exact Oracle.rhs_has_type_mono hm h1
  | have_types => exact Oracle.rhs_list_mono hm (.inl ⟨_, _, _, _, rfl⟩) h1
  | params => exact Oracle.rhs_list_mono hm (.inr (.inl ⟨_, _, _, _, rfl⟩)) h1
  | all_have_type => exact Oracle.rhs_list_mono hm (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) h1
  | bag_has_type =>
    exact Oracle.rhs_list_mono hm (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) h1
  | map_has_type =>
    exact Oracle.rhs_list_mono hm (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))) h1
  | inv => exact absurd rfl (hq _ _ _ _)
  | field => exact Oracle.rhs_has_type_mono hm h1
  | holds => exact absurd rfl (hp _ _)

/-- `det_has_type_ts` for an oracle that answers equivalent questions alike: a question related
to one equivalent to a question determined `true` is determined `true`, by answers that respect
equivalent questions. -/
theorem detC_arel {O : Oracle} (hO : O.Sound) (hT : O.Answered)
    {ok : Id → Bool} {P : Program} (hP : PlainSorts O P ok) {q : Question}
    (h : O.DetC QEquiv.SQ q true) :
    ∀ q1, QEquiv.SQ q q1 → ∀ q', ARel O ok P q1 q' → O.DetC QEquiv.SQ q' true := by
  have key := Oracle.DetC.induct (S := QEquiv.SQ)
    (fun q β => O.DetC QEquiv.SQ q β ∧ (β = true →
      ∀ q1, QEquiv.SQ q q1 → ∀ q', ARel O ok P q1 q' → O.DetC QEquiv.SQ q' true)) ?_ h
  · exact key.2 rfl
  rintro q β ⟨E, hE, hf, hs⟩
  have hdq : O.DetC QEquiv.SQ q β := Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩
  refine ⟨hdq, ?_⟩
  rintro rfl q1 hq1 q' hrel
  have hd1 : O.DetC QEquiv.SQ q1 true := hdq.inv hT.rhs_sq hq1
  -- the answers `true` on the classes of the questions that `E` determines `true`
  let qaE : Question → Bool := fun r => decide (∃ r0, QEquiv.SQ r0 r ∧ E r0 true)
  have hres : Respecting QEquiv.SQ qaE := fun r r' hr => by
    simp only [qaE]
    congr 1
    exact propext ⟨fun ⟨r0, h0, e⟩ => ⟨r0, QEquiv.sq_equivalence.trans h0 hr, e⟩,
      fun ⟨r0, h0, e⟩ => ⟨r0, QEquiv.sq_equivalence.trans h0 (QEquiv.sq_equivalence.symm hr), e⟩⟩
  have hcons : ∀ r γ, E r γ → qaE r = γ := by
    intro r γ e
    cases γ
    · simp only [qaE, decide_eq_false_iff_not]
      rintro ⟨r0, h0, e0⟩
      exact absurd (hf r0 r true false h0 e0 e) (by simp)
    · simp only [qaE, decide_eq_true_eq]
      exact ⟨r, QEquiv.sq_equivalence.refl r, e⟩
  have h1 : O.rhsWith qaE q1 = true :=
    (hT.rhs_sq q q1 qaE hq1 hres).symm.trans (hs qaE hres hcons)
  have ih : ∀ r r', qaE r = true → ARel O ok P r r' → O.DetC QEquiv.SQ r' true := by
    intro r r' hr hrr
    simp only [qaE, decide_eq_true_eq] at hr
    obtain ⟨r0, h0, e0⟩ := hr
    exact (hE r0 true e0).2 rfl r h0 r' hrr
  rcases hrel with rfl | hs1
  · exact hd1
  by_cases hinv : ∃ f ts t1 v, q1 = .invariant_holds P f ts t1 v
  · obtain ⟨f, ts, t1, v, rfl⟩ := hinv
    cases hs1 with
    | inv h => exact hd1.of_rhs fun qa => (h qa).symm
  have hinv' : ∀ f ts t1 v, q1 ≠ .invariant_holds P f ts t1 v :=
    fun f ts t1 v he => hinv ⟨f, ts, t1, v, he⟩
  by_cases hpred : ∃ env p, q1 = .holds P env p
  · obtain ⟨env, p, rfl⟩ := hpred
    cases hs1 with
    | holds h => exact hd1.of_rhs fun qa => (h qa).symm
  have hpred' : ∀ env p, q1 ≠ .holds P env p := fun env p he => hpred ⟨env, p, he⟩
  rcases rel_comm_args hO hP q1 q' (.inr hs1) with hc | ⟨r, hr, hrq⟩
  · refine hT.det_of_rhs hO fun qa hqa => ?_
    obtain ⟨g, hg, e⟩ := hc qa
    rw [e]
    exact srel_mono hs1 hinv' hpred' (fun r hx hr =>
      hqa (g r) (hT.detC _ _ (ih r (g r) hr (hg r))) (arel_not_ext (hg r) hx)) h1
  · rw [hr] at h1
    exact ih r q' h1 hrq

/-! ## Checking that sorts are plain -/

/-- The sorts `S` have no invariant, and the fields of their constructors are of plain types of
sorts of `S`. -/
def plainSortsCheck (P : Program) (S : List Id) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ =>
    ss.all (fun | .Sort t _ inv _ => !S.contains t || inv.isNone) &&
    cs.all (fun | .Constructor _ s fields => !S.contains s || plainPs (S.contains ·) fields)

theorem ctor_of_lookup : ∀ {cs : List Constructor} {c c' s : Id} {fields : List Param},
    lookup_ctor cs c = .Ok (.Constructor c' s fields) → .Constructor c' s fields ∈ cs
  | [], _, _, _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s0 f0 :: rest, c, _, _, _, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctor_of_lookup h)

theorem sort_of_lookup : ∀ {ss : List ADTSort} {s s0 : Id} {tparams : List Id}
    {inv eq : Option Id}, lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) →
      s = s0 ∧ .Sort s0 tparams inv eq ∈ ss
  | [], _, _, _, _, _, h => by simp [lookup_sort] at h
  | .Sort t tp0 inv0 eq0 :: rest, s, _, _, _, _, h => by
    simp only [lookup_sort] at h
    split at h
    · next hs => cases h; exact ⟨hs, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := sort_of_lookup h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- The check reads only the constructors and the sorts of a program, so that it gives the plain
sorts of each program with these. -/
theorem plainSorts_of_check {O : Oracle} {fns fns' cs ss is is' eqs eqs' ft ft'} {S : List Id}
    (h : plainSortsCheck (.Program fns cs ss is eqs ft) S = true) :
    PlainSorts O (.Program fns' cs ss is' eqs' ft') (S.contains ·) := by
  simp only [plainSortsCheck, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun s s0 tparams inv eq hs hl => ?_, fun c c' s fields hs hl => ?_⟩
  · obtain ⟨rfl, hm⟩ := sort_of_lookup hl
    have := h.1 _ hm
    simp only [hs, Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at this
    subst this
    exact nofun
  · have := h.2 _ (ctor_of_lookup hl)
    simp only [hs, Bool.not_true, Bool.false_or] at this
    exact fieldsPlain_of_plainPs this

/-! ## Fields at type arguments -/

/-- The type arguments `tps` of the type parameters `tparams`. -/
def argS (tparams : List Id) (tps : List Ty) : Id → Option Ty :=
  fun a => (tparams.zip tps).lookup a

theorem lookup_bind_args (t2 : List TypeBinding) : ∀ (tparams : List Id) (tps : List Ty) {a : Id}
    {T : Ty}, (tparams.zip tps).lookup a = some T →
      lookup_type (bind_types tparams tps t2) a = some (.TypeBinding a T t2)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, t :: ts, a, T, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    simp only [bind_types, lookup_type]
    by_cases hx : a = x
    · subst hx
      simp only [BEq.rfl] at h
      cases h
      simp
    · have : (a == x) = false := by simpa using hx
      simp only [this] at h
      simp only [hx, ↓reduceDIte]
      exact lookup_bind_args t2 xs ts h

mutual
/-- A plain type whose type parameters have type arguments, in the environment that binds them,
stands for the type with the type arguments in place of the type parameters, in the environment
of the type arguments. -/
theorem ts_args {ok : Id → Bool} {tparams : List Id} {tps : List Ty} {t2 : List TypeBinding} :
    ∀ {F : Ty} (w : List Binding),
      plainTy ok (fun a => ((tparams.zip tps).lookup a).isSome) F = true →
      TS ok (bind_types tparams tps t2) w F t2 [] (tsubst (argS tparams tps) F)
  | .TypeParameter a, _, h => by
    simp only [plainTy, Option.isSome_iff_exists] at h
    obtain ⟨T, hT⟩ := h
    have : tsubst (argS tparams tps) (.TypeParameter a) = T := by simp [tsubst, argS, hT]
    rw [this]
    exact .left (lookup_bind_args t2 tparams tps hT) .refl
  | .TupleType ts, w, h => by
    simp only [plainTy] at h; simp only [tsubst]; exact .tuple (tss_args w h)
  | .SetType u, w, h => by
    simp only [plainTy] at h; simp only [tsubst]; exact .set (ts_args w h)
  | .BagType u, w, h => by
    simp only [plainTy] at h; simp only [tsubst]; exact .bag (ts_args w h)
  | .MapType u v, w, h => by
    simp only [plainTy, Bool.and_eq_true] at h; simp only [tsubst]
    exact .map (ts_args w h.1) (ts_args w h.2)
  | .ADTType s [], _, _ => by simp only [tsubst, tsubsts]; exact .adt0
  | .ADTType s (t :: ts), _, h => by
    simp only [plainTy, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at h
    simp only [tsubst]
    exact .adt h.1 (tss_args [] h.2)
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .FunctionType _ _, _, h | .RefinementType _ _ _, _, h
  | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp only [plainTy] at h
    first | (simp only [tsubst]; exact .prim h) | simp [primTy] at h
/-- `ts_args` of each type. -/
theorem tss_args {ok : Id → Bool} {tparams : List Id} {tps : List Ty} {t2 : List TypeBinding} :
    ∀ {ts : List Ty} (w : List Binding),
      plainTys ok (fun a => ((tparams.zip tps).lookup a).isSome) ts = true →
      TSs ok (bind_types tparams tps t2) w ts t2 [] (tsubsts (argS tparams tps) ts)
  | [], _, _ => by simp only [tsubsts]; exact .nil
  | t :: ts, w, h => by
    simp only [plainTys, Bool.and_eq_true] at h; simp only [tsubsts]
    exact .cons (ts_args w h.1) (tss_args w h.2)
end

/-- `has_type_args` for an oracle that answers equivalent questions alike, without the
well-foundedness of the typing. -/
theorem has_type_argsC {O : Oracle} (hO : O.Sound) (hT : O.Answered)
    {ok : Id → Bool} {P : Program} (hP : PlainSorts O P ok) {tparams : List Id} {tps : List Ty}
    {t2 : List TypeBinding} {w : List Binding} {v : Value} {F : Ty}
    (hF : plainTy ok (fun a => ((tparams.zip tps).lookup a).isSome) F = true)
    (h : O.has_type P (.Env (bind_types tparams tps t2) w) v F = true) :
    O.has_type P (.Env t2 []) v (tsubst (argS tparams tps) F) = true :=
  hT.detC _ _ (detC_arel hO hT hP (hT.det_has_type hO h) _ (QEquiv.sq_equivalence.refl _) _
    (.inr (.has_type (ts_args w hF))))

/-! ## Types that resolve to a plain type -/

mutual
/-- A type that resolves to a plain type is related to it, in any environments, both ways. -/
theorem ts_resolved {O : Oracle} (hO : O.Sound) {ok : Id → Bool} : ∀ {e : List TypeBinding} {T : Ty}
    (w w' : List Binding), plainTy ok (fun _ => true) (O.resolve e T) = true →
      TS ok e w T [] w' (O.resolve e T) ∧ TS ok [] w' (O.resolve e T) e w T
  | e, .TypeParameter x, w, w', h => by
    have hr := hO.resolve e (.TypeParameter x)
    simp only at hr
    cases hl : lookup_type e x with
    | none =>
      rw [hl] at hr
      rw [hr]
      exact ⟨.unbound hl (by simp [lookup_type]), .unbound (by simp [lookup_type]) hl⟩
    | some b =>
      cases b with
      | TypeBinding y t u =>
      rw [hl] at hr
      simp only at hr
      have := lookup_type_size hl
      rw [hr] at h ⊢
      have ih := ts_resolved hO [] w' h
      exact ⟨.left hl ih.1, .right hl ih.2⟩
  | e, .TupleType ts, w, w', h => by
    rw [hO.resolve] at h ⊢
    simp only [plainTy] at h
    have ih := tss_resolved hO w w' h
    exact ⟨.tuple ih.1, .tuple ih.2⟩
  | e, .SetType t, w, w', h => by
    rw [hO.resolve] at h ⊢
    simp only [plainTy] at h
    have ih := ts_resolved hO w w' h
    exact ⟨.set ih.1, .set ih.2⟩
  | e, .BagType t, w, w', h => by
    rw [hO.resolve] at h ⊢
    simp only [plainTy] at h
    have ih := ts_resolved hO w w' h
    exact ⟨.bag ih.1, .bag ih.2⟩
  | e, .MapType k t, w, w', h => by
    rw [hO.resolve] at h ⊢
    simp only [plainTy, Bool.and_eq_true] at h
    have ih1 := ts_resolved hO w w' h.1
    have ih2 := ts_resolved hO w w' h.2
    exact ⟨.map ih1.1 ih2.1, .map ih1.2 ih2.2⟩
  | e, .ADTType s [], w, w', h => by
    rw [hO.resolve]
    simp only
    rw [hO.resolve_all]
    exact ⟨.adt0, .adt0⟩
  | e, .ADTType s (t :: ts), w, w', h => by
    rw [hO.resolve] at h ⊢
    simp only [plainTy, Bool.or_eq_true, Bool.and_eq_true] at h
    have h := h.resolve_left (by rw [hO.resolve_all]; simp)
    have ih := tss_resolved hO [] [] h.2
    exact ⟨.adt h.1 ih.1, .adt h.1 ih.2⟩
  | e, .IntegerType, w, w', h | e, .BooleanType, w, w', h | e, .UnitType, w, w', h
  | e, .CharType, w, w', h | e, .RealType, w, w', h | e, .StringType, w, w', h
  | e, .BVType _ _, w, w', h | e, .FPType _ _, w, w', h | e, .RoundingModeType, w, w', h => by
    rw [hO.resolve]
    exact ⟨.prim rfl, .prim rfl⟩
  | e, .FunctionType _ _, w, w', h | e, .RefinementType _ _ _, w, w', h | e, .PropType, w, w', h
  | e, .PiType _ _, w, w', h | e, .SigmaType _ _, w, w', h => by
    rw [hO.resolve] at h
    simp [plainTy, primTy] at h
termination_by e T => (sizeOf e, sizeOf T)
/-- `ts_resolved` of each type. -/
theorem tss_resolved {O : Oracle} (hO : O.Sound) {ok : Id → Bool} : ∀ {e : List TypeBinding} {ts : List Ty}
    (w w' : List Binding), plainTys ok (fun _ => true) (O.resolve_all e ts) = true →
      TSs ok e w ts [] w' (O.resolve_all e ts) ∧ TSs ok [] w' (O.resolve_all e ts) e w ts
  | e, [], w, w', h => by rw [hO.resolve_all]; exact ⟨.nil, .nil⟩
  | e, t :: ts, w, w', h => by
    rw [hO.resolve_all] at h ⊢
    simp only [plainTys, Bool.and_eq_true] at h
    have ih1 := ts_resolved hO w w' h.1
    have ih2 := tss_resolved hO w w' h.2
    exact ⟨.cons ih1.1 ih2.1, .cons ih1.2 ih2.2⟩
termination_by e ts => (sizeOf e, sizeOf ts)
end

/-- The typing at a type that resolves to a plain type is determined as that at the plain type,
in any environment. -/
theorem det_has_type_resolved {O : Oracle} (hO : O.Sound) {ok : Id → Bool} {P : Program}
    (hP : PlainSorts O P ok) {e : List TypeBinding} {w w' : List Binding} {T T0 : Ty} {v : Value}
    (hr : O.resolve e T = T0) (hp : plainTy ok (fun _ => true) T0 = true) (β : Bool) :
    O.Det (.has_type P (.Env e w) v T) β ↔ O.Det (.has_type P (.Env [] w') v T0) β := by
  subst hr
  have h := ts_resolved hO w w' hp
  exact ⟨det_has_type_ts hO hP h.1, det_has_type_ts hO hP h.2⟩

end Inox.Local
