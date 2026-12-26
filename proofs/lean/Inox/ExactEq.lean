/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
public import Inox.PairTyping
public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section


/-!
# Equality at exact types

At an exact type (`exactTy`), the equality of the semantics holds only between equal values: integers,
Booleans, the unit, characters, reals, strings, bit-vectors, floating-point numbers and rounding modes,
under refinements, in tuples and in sorts without an equality of their own whose fields are of exact
types. The sorts may be recursive: `exactTy` finds the datatypes of the fields and checks each once. A value that equals a typed value there is that value, so it has its type (`exactTy_typed`).

The values that Inox types have the erasure of their type (`Inox.Quotient.HasE`); `hasE_of_typed`
gives it for an oracle that only answers as determined (`Oracle.Answered`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bridge Inox.Quotient
open Inox.Semantics.Intended (resolveT resolveA resolveP)
open Inox.QEquiv (resolveT_nil resolveA_nil)

/-! ## Exact types -/

mutual
/-- The types where the equality of the semantics is that of the values, if it is at the datatypes `E`: base types
of a `decide` equality, refinements and tuples of such types, and the types of `E`. -/
def exactIn (E : List Ty) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .RefinementType _ t _ => exactIn E t
  | .TupleType ts => exactsIn E ts
  | .ADTType s tps => E.any (Input.tyEq (.ADTType s tps))
  | _ => false
/-- The types of a list are so. -/
def exactsIn (E : List Ty) : List Ty → Bool
  | [] => true
  | t :: ts => exactIn E t && exactsIn E ts
end

/-- The equality of the semantics is that of the values at a datatype, if it is at those of `E`: it has no equality
of its own, and the fields of all its constructors are of types of `exactIn`. -/
def exactData (cs : List Constructor) (ss : List ADTSort) (E : List Ty) : Ty → Bool
  | .ADTType s tps => !sort_has_equality ss s && cs.all fun k => match k with
    | .Constructor c _ _ =>
      match field_types cs ss s tps c with
      | some fs => exactsIn E (erase_all fs)
      | none => true
  | _ => false

mutual
/-- The datatypes that values of the type `T` hold directly, under refinements and tuples. -/
def dataIn : Ty → List Ty
  | .RefinementType _ t _ => dataIn t
  | .TupleType ts => datasIn ts
  | .ADTType s tps => [.ADTType s tps]
  | _ => []
def datasIn : List Ty → List Ty
  | [] => []
  | t :: ts => dataIn t ++ datasIn ts
end

/-- The datatypes `E` and those of their fields, `n` fields deep. -/
def dataReach (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty
  | 0, E => E
  | n + 1, E =>
    let fields := E.flatMap fun
      | .ADTType s tps => cs.flatMap fun
        | .Constructor c _ _ => match field_types cs ss s tps c with
          | some fs => datasIn (erase_all fs)
          | none => []
      | _ => []
    let new := fields.foldl (fun l T => if l.any (Input.tyEq T) || E.any (Input.tyEq T) then l else T :: l) []
    if new.isEmpty then E else dataReach cs ss n (new ++ E)

/-- The types where the equality of the semantics is that of the values: base types of a `decide` equality,
refinements and tuples of such types, and datatypes without an equality of their own whose fields, `n` fields deep,
are of such types. The datatypes may be recursive. -/
def exactTy (P : Program) (n : Nat) (T : Ty) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ =>
    let E := dataReach cs ss n (dataIn T)
    E.all (exactData cs ss E) && exactIn E T

/-- `exactTy` only reads the constructors and the sorts of the program. -/
theorem exactTy_of_same {fs fs' : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {e e' : FunctionEquality} {f f' : FunctionTypes}
    (n : Nat) (T : Ty) (h : exactTy (.Program fs cs ss is e f) n T = true) :
    exactTy (.Program fs' cs ss is' e' f') n T = true := h

/-! ## The erased types of typed values, for an oracle that answers as determined

As `Inox.Quotient.hasE_of_type`, which takes `Oracle.TypingWF`, of which these only use `Oracle.Answered`. -/

section Erased
variable {O : Oracle} {P : Program} (hT : O.Answered) (hO : O.Sound)
include hT hO

theorem exE_types {H : Ty → Value → Prop} {tys : List TypeBinding} : ∀ {vs : List Value} {ts : List Ty} {env : Env},
    env_types env = tys → ErasesAll H O P tys vs → O.have_types P env vs ts = true →
    vs.length = (erase_all (resolveA tys ts)).length ∧
      ∀ p ∈ vs.zip (erase_all (resolveA tys ts)), H p.2 p.1
  | [], ts, env, _, _, h => by
    rw [(hT.sound hO.toSoundRest).have_types _ _ _ _ (hT.wf (q := .have_types P env [] ts) h)] at h
    cases ts with
    | nil => rw [resolveA]; exact ⟨rfl, fun _ hp => by cases hp⟩
    | cons => cases h
  | v :: vs, ts, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).have_types _ _ _ _
      (hT.wf (q := .have_types P env (v :: vs) ts) h)] at h
    cases ts with
    | nil => cases h
    | cons t ts =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := exE_types he (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h.2
      rw [resolveA]
      refine ⟨by simp [erase_all, h1], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env t he h.1
      · exact h2 p hp

theorem exE_params {H : Ty → Value → Prop} {tys : List TypeBinding} : ∀ {vs : List Value} {ps : List Param} {env : Env},
    env_types env = tys → ErasesAll H O P tys vs → O.params_have_types P env vs ps = true →
    vs.length = (erase_params (resolveP tys ps)).length ∧
      ∀ p ∈ vs.zip (erase_params (resolveP tys ps)), H p.2 p.1
  | [], ps, env, _, _, h => by
    rw [(hT.sound hO.toSoundRest).params_have_types _ _ _ _
      (hT.wf (q := .params_have_types P env [] ps) h)] at h
    cases ps with
    | nil => rw [resolveP]; exact ⟨rfl, fun _ hp => by cases hp⟩
    | cons => cases h
  | v :: vs, ps, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).params_have_types _ _ _ _
      (hT.wf (q := .params_have_types P env (v :: vs) ps) h)] at h
    cases ps with
    | nil => cases h
    | cons p ps =>
      obtain ⟨x, t⟩ := p
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := exE_params (env := env_bind env x v) (by simpa using he)
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h.2
      rw [resolveP]
      refine ⟨by simp [erase_params, h1], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env t he h.1
      · exact h2 p hp

theorem exE_sigma {H : Ty → Value → Prop} {tys : List TypeBinding} {u : Ty} :
    ∀ {ps : List Param} {vs : List Value} {env : Env},
    env_types env = tys → ErasesAll H O P tys vs → O.sigma_has_type P env vs ps u = true →
    vs.length = (append_types (erase_params (resolveP tys ps)) [erase (resolveT tys u)]).length ∧
      ∀ p ∈ vs.zip (append_types (erase_params (resolveP tys ps)) [erase (resolveT tys u)]),
        H p.2 p.1
  | [], vs, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).sigma_has_type _ _ _ _ _
      (hT.wf (q := .sigma_has_type P env vs [] u) h)] at h
    rw [resolveP]
    match vs, h with
    | [v], h =>
      refine ⟨rfl, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env u he h
      · cases hp
  | .Param x t :: ps, vs, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).sigma_has_type _ _ _ _ _
      (hT.wf (q := .sigma_has_type P env vs (.Param x t :: ps) u) h)] at h
    match vs, hv, h with
    | v :: vs, hv, h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := exE_sigma (env := env_bind env x v) (by simpa using he)
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h.2
      rw [resolveP]
      refine ⟨by simp [erase_params, append_types, h1], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env t he h.1
      · exact h2 p hp

theorem exE_all {env : Env} {u : Ty} : ∀ {xs : List Value}, O.all_have_type P env xs u = true →
    ∀ x ∈ xs, O.has_type P env x u = true
  | [], _, _, hx => by cases hx
  | y :: xs, h, x, hx => by
    rw [(hT.sound hO.toSoundRest).all_have_type _ _ _ _
      (hT.wf (q := .all_have_type P env (y :: xs) u) h)] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact exE_all h.2 x hx

theorem exE_bag {env : Env} {u : Ty} : ∀ {xs : List BagEntry}, O.bag_has_type P env xs u = true →
    ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type P env x u = true
  | [], _, _, _, hx => by cases hx
  | .BagEntry y k :: xs, h, x, n, hx => by
    rw [(hT.sound hO.toSoundRest).bag_has_type _ _ _ _
      (hT.wf (q := .bag_has_type P env (.BagEntry y k :: xs) u) h)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with e | hx
    · cases e; exact h.1
    · exact exE_bag h.2 x n hx

theorem exE_map {env : Env} {u w : Ty} : ∀ {xs : List MapEntry},
    O.map_has_type P env xs u w = true → ∀ x v, MapEntry.MapEntry x v ∈ xs →
      O.has_type P env x u = true ∧ O.has_type P env v w = true
  | [], _, _, _, hx => by cases hx
  | .MapEntry y k :: xs, h, x, v, hx => by
    rw [(hT.sound hO.toSoundRest).map_has_type _ _ _ _ _
      (hT.wf (q := .map_has_type P env (.MapEntry y k :: xs) u w) h)] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with e | hx
    · cases e; exact h.1
    · exact exE_map h.2 x v hx

/-- A typed value has the erasure of its type, its type parameters resolved. -/
theorem hasE_of_typed : ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (env : Env) (T : Ty),
    sizeOf (env_types env) + sizeOf T < m → O.has_type P env v T = true →
      HasE O P (erase (resolveT (env_types env) T)) v := by
  intro n
  induction n with
  | zero => intro v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
  intro v hv m
  induction m with
  | zero => intro env T h; exact absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro env T hm h
  -- the values in `v` have the erasures of their types
  have sub : ∀ w : Value, sizeOf w < sizeOf v → ∀ (env : Env) (T : Ty),
      O.has_type P env w T = true → HasE O P (erase (resolveT (env_types env) T)) w :=
    fun w hw env T h => ihn w (by omega) _ env T (Nat.lt_succ_self _) h
  have all : ∀ {vs : List Value} (tys : List TypeBinding), (∀ w ∈ vs, sizeOf w < sizeOf v) →
      ErasesAll (HasE O P) O P tys vs := fun tys hs w hw env T he h => he ▸ sub w (hs w hw) env T h
  have h0 := h
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType | FPType
  | RoundingModeType => unfold resolveT; exact .prim h
  | PropType =>
    dsimp only at h
    split at h
    · unfold resolveT; exact .prop (.inl ⟨_, rfl⟩)
    · unfold resolveT; exact .prop (.inr ⟨_, _, rfl⟩)
    · cases h
  | FunctionType | «PiType» =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true] at h
      have ha := h.2.2
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at ha
      rw [resolveT] at ha ⊢
      exact .clo rfl ha
    · cases h
  | TypeParameter x =>
    dsimp only at h
    split at h
    · next y u uenv hl =>
      rw [Intended.resolveT_tp_some hl]
      have := lookup_type_sizeOf hl
      exact ihm (.Env uenv []) u (by simp only [env_types]; omega) h
    · next hl =>
      rw [Intended.resolveT_tp_none hl]
      split at h
      · cases of_decide_eq_true h; exact .generic
      · cases h
  | RefinementType x u p =>
    simp only [Bool.and_eq_true] at h
    rw [resolveT]
    exact ihm env u (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1
  | TupleType ts =>
    dsimp only at h
    split at h
    · obtain ⟨h1, h2⟩ := exE_types hT hO rfl (all _ fun w hw => size_tuple hw) h
      rw [resolveT]; exact .tuple h1 h2
    · cases h
  | SigmaType ps u =>
    dsimp only at h
    split at h
    · obtain ⟨h1, h2⟩ := exE_sigma hT hO rfl (all _ fun w hw => size_tuple hw) h
      rw [resolveT]; exact .tuple h1 h2
    · cases h
  | SetType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true] at h
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at h
      rw [resolveT]
      obtain ⟨hb, ha, hk⟩ := h
      obtain ⟨k, hk⟩ : ∃ k, _ := by classical exact of_decide_eq_true hk
      have hb := by classical exact of_decide_eq_true hb
      have hk := by classical exact of_decide_eq_true hk
      exact .set hb (prims_distinct_of_values hO.toSoundRest hk) fun x hx => sub x (size_set hx) env u (exE_all hT hO ha x hx)
    · cases h
  | BagType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT]
      exact .bag (fun x n hx => sub x (size_bag hx) env u (exE_bag hT hO h.2.1 x n hx).2) h.2.2
        fun x n hx => (exE_bag hT hO h.2.1 x n hx).1
    · cases h
  | MapType u w =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true] at h
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at h
      rw [resolveT]
      obtain ⟨⟨hk, hv⟩, hd, hes, hks⟩ := h
      obtain ⟨n, hn⟩ : ∃ n, _ := by classical exact of_decide_eq_true hks
      have t := exE_map hT hO hes
      have hk := by classical exact of_decide_eq_true hk
      have hv := by classical exact of_decide_eq_true hv
      have hn := by classical exact of_decide_eq_true hn
      exact .map (fun x v hx => sub x (size_map_key hx) env u (t x v hx).1)
        (fun x v hx => sub v (size_map_val hx) env w (t x v hx).2)
        (sub _ size_map_default env w hd)
        hk hv (prims_distinct_of_values hO.toSoundRest hn)
    · cases h
  | ADTType s args =>
    cases P with
    | Program fs cs ss is eqm ft =>
    dsimp only at h
    split at h
    · next c tps vs =>
      split at h
      · next c1 s2 fields hc =>
        split at h
        · next s3 tparams inv eqv hs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, htps⟩, h1, -⟩ := h
          rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at htps
          obtain ⟨e1, e2⟩ := exE_params hT hO rfl (all _ fun w hw => size_adt hw) h1
          simp only [env_types] at e1 e2
          rw [← Intended.erase_resolveA_param_types, erase_bindA, ← env_types.eq_def, ← htps] at e1 e2
          rw [resolveT]
          show HasE O _ (.ADTType s (erase_all (resolveA (env_types env) args))) _
          rw [← htps]
          exact .adt (by simp [ctorSort, hc]) (by simp only [fieldTys, hc, hs]) e1 e2 ⟨env, args, h0⟩
        · cases h
      · cases h
    · cases h

end Erased

/-! ## The fields of sorts -/

/-- The constructor that `lookup_ctor` finds is one of the list, of the name looked up. -/
theorem exact_lookup_ctor : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs ∧ ∃ s fs, k = .Constructor c s fs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d a b :: cs, c, k, h => by
    rw [lookup_ctor] at h
    by_cases e : c = d
    · subst e; simp only [dite_true, Result.Ok.injEq] at h; subst h
      exact ⟨List.mem_cons_self, _, _, rfl⟩
    · simp only [e, dite_false] at h
      obtain ⟨h1, h2⟩ := exact_lookup_ctor h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- The constructors that have field types are of the list. -/
theorem field_types_mem {cs : List Constructor} {ss : List ADTSort} {s c : Id} {tps fs : List Ty}
    (h : field_types cs ss s tps c = some fs) : ∃ s' fields, Constructor.Constructor c s' fields ∈ cs := by
  unfold field_types at h
  split at h
  · next d s2 fields hc =>
    obtain ⟨hm, s', fs', e⟩ := exact_lookup_ctor hc
    cases e
    exact ⟨_, _, hm⟩
  · cases h

/-- The substitution of the checks of the type parameters of a sort bound to closed types is the
binding of the type arguments. -/
theorem env_subst_bind {O : Oracle} (hO : O.SoundRest) : ∀ (xs : List Id) (ts : List Ty),
    env_subst O (bind_types xs ts []) = zip_params xs ts
  | [], _ => by simp [bind_types, env_subst, zip_params]
  | _ :: _, [] => by simp [bind_types, env_subst, zip_params]
  | x :: xs, t :: ts => by
    simp only [bind_types, env_subst, zip_params, Intended.soundRest_resolve_eq hO, resolveT_nil,
      env_subst_bind hO xs ts]

/-- The erased types of the fields that the checks of values give are those of the typing. -/
theorem fieldTys_of_field_types {O : Oracle} (hO : O.SoundRest) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality}
    {ft : FunctionTypes} {s c : Id} {tps fs : List Ty} (h : field_types cs ss s tps c = some fs) :
    fieldTys (.Program fns cs ss is eqs ft) c (erase_all tps) = some (erase_all fs) := by
  unfold field_types at h
  split at h
  · next d s2 fields hc =>
    split at h
    · next s3 tparams inv eq hs =>
      split at h
      · next hh =>
        obtain ⟨rfl, -⟩ := hh
        cases h
        simp only [fieldTys, hc, hs, Option.some.injEq]
        have e := erase_bindA [] tparams tps (param_types fields)
        rw [resolveA_nil] at e
        rw [← e, ← Inox.QEquiv.erase_subst_resolveA _ hO, env_subst_bind hO]
      · cases h
    · cases h
  · cases h

/-- A constructor of a sort without an equality of its own has no equality. -/
theorem sort_equality_none {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {s c : Id}
    (hc : ctorSort (.Program fns cs ss is eqs ft) c = some s) (hs : sort_has_equality ss s = false) :
    sort_equality (.Program fns cs ss is eqs ft) c = none := by
  simp only [ctorSort] at hc
  simp only [sort_equality]
  split at hc
  · next d s2 fields hk =>
    cases hc
    rw [hk]; dsimp only
    unfold sort_has_equality at hs
    split at hs
    · next eq h => cases eq <;> simp_all
    · next h => rfl
  · cases hc

/-! ## Equal values at exact types -/

section
variable {O : Oracle} (hO : O.SoundRest) {P : Program} {gt : List Inst} {fuel : Int} {E' : List Ty}
include hO

/-- The equality of the semantics at a value of a base type is that of the values. -/
theorem exact_prim_eq {T : Ty} {x y : Value} (hp : prim_has_type x T = true)
    (he : O.value_eq P fuel x y = .Ok true) : x = y := by
  rw [hO.value_eq] at he
  cases x <;> (try (cases T <;> simp [prim_has_type] at hp; done)) <;> cases y <;> simp_all

mutual
/-- A value that the equality of the semantics compares equal to a value of the erasure of an exact type,
and that is equivalent to a value that checks at the type, is that value. -/
theorem exact_eq_of {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqs ft)
    (hE' : ∀ T ∈ E', exactData cs ss E' T = true) :
    ∀ (T : Ty), exactIn E' T = true → ∀ {x y w : Value} {L : List LambdaEntry},
    HasE O P (erase T) x → equiv_value y w = true → value_checks O P gt L T w = true →
    O.value_eq P fuel x y = .Ok true → x = y
  | .RefinementType _ u _, h, x, y, w, L, hx, hyw, hw, he => by
    rw [exactIn] at h; simp only [erase] at hx; rw [value_checks] at hw
    exact exact_eq_of hP hE' u h hx hyw hw he
  | .TupleType ts, h, x, y, w, L, hx, hyw, hw, he => by
    rw [exactIn] at h
    simp only [erase] at hx
    cases hx with
    | prim hp => simp [prim_has_type] at hp
    | @tuple _ xs _ hz =>
      obtain ⟨ys, rfl⟩ : ∃ ys, y = .TupleV ys := by rw [hO.value_eq] at he; cases y <;> simp_all
      obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hyw
      rw [hO.value_eq] at he
      rw [value_checks] at hw
      rw [exact_eqs hP hE' ts h hz hE hw he]
  | .ADTType s tps, h, x, y, w, L, hx, hyw, hw, he => by
    rw [exactIn] at h
    obtain ⟨T', hm', he'⟩ := List.any_eq_true.1 h
    cases Input.tyEq_eq he'
    have h := hE' _ hm'
    simp only [exactData, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    simp only [erase] at hx
    cases hx with
    | prim hp => simp [prim_has_type] at hp
    | @adt _ c _ ts xs hc hf _ hz _ =>
      obtain ⟨d, vt, ys, rfl⟩ : ∃ d vt ys, y = .ADTV d vt ys := by
        rw [hO.value_eq] at he; cases y <;> simp_all
      obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hyw
      rw [hP, value_checks] at hw
      split at hw
      · next fs hF =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨rfl, -⟩, hws⟩ := hw
        rw [hO.value_eq] at he
        dsimp only at he
        rw [hP] at hc hf
        rw [hP, sort_equality_none hc h.1] at he
        dsimp only at he
        by_cases e : c = d
        · subst e
          simp only [dite_true] at he
          obtain ⟨s', fields, hm⟩ := field_types_mem hF
          have hx := h.2 _ hm
          simp only [hF] at hx
          rw [fieldTys_of_field_types hO hF, Option.some.injEq] at hf
          subst hf
          rw [← Inox.Semantics.erase_all_erase_all fs] at hz
          rw [← hP] at he hws
          rw [exact_eqs hP hE' (erase_all fs) hx hz hE hws he]
        · simp [e] at he
      · cases hw
  | .IntegerType, _, _, _, _, _, hx, _, _, he | .BooleanType, _, _, _, _, _, hx, _, _, he
  | .UnitType, _, _, _, _, _, hx, _, _, he | .CharType, _, _, _, _, _, hx, _, _, he
  | .RealType, _, _, _, _, _, hx, _, _, he | .StringType, _, _, _, _, _, hx, _, _, he
  | .BVType _ _, _, _, _, _, _, hx, _, _, he | .FPType _ _, _, _, _, _, _, hx, _, _, he
  | .RoundingModeType, _, _, _, _, _, hx, _, _, he => by
    simp only [erase] at hx
    cases hx with
    | prim hp => exact exact_prim_eq hO hp he
  | .TypeParameter _, h, _, _, _, _, _, _, _, _ | .SetType _, h, _, _, _, _, _, _, _, _
  | .BagType _, h, _, _, _, _, _, _, _, _ | .MapType _ _, h, _, _, _, _, _, _, _, _
  | .FunctionType _ _, h, _, _, _, _, _, _, _, _ | .PiType _ _, h, _, _, _, _, _, _, _, _
  | .SigmaType _ _, h, _, _, _, _, _, _, _, _ | .PropType, h, _, _, _, _, _, _, _, _ => by
    simp [exactIn] at h
termination_by T _ x => (sizeOf x, sizeOf T)

/-- The lists that the equality of the semantics compares equal, of the erasures of exact types and
equivalent to lists that check at the types, are equal. -/
theorem exact_eqs {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqs ft)
    (hE' : ∀ T ∈ E', exactData cs ss E' T = true) :
    ∀ (ts : List Ty), exactsIn E' ts = true →
    ∀ {xs ys ws : List Value} {L : List LambdaEntry},
    (∀ p ∈ xs.zip (erase_all ts), HasE O P p.2 p.1) → equiv_values ys ws = true →
    values_check O P gt L ts ws = true → O.values_eq P fuel xs ys = .Ok true → xs = ys
  | [], _, xs, ys, ws, L, _, hE, hw, he => by
    cases ws with
    | cons => simp [values_check] at hw
    | nil =>
      cases ys with
      | cons => simp at hE
      | nil => rw [hO.values_eq] at he; cases xs <;> simp_all
  | t :: ts, h, xs, ys, ws, L, hz, hE, hw, he => by
    rw [exactsIn, Bool.and_eq_true] at h
    cases ws with
    | nil => simp [values_check] at hw
    | cons w ws =>
      cases ys with
      | nil => simp at hE
      | cons y ys =>
        simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at hE
        rw [values_check, Bool.and_eq_true] at hw
        rw [hO.values_eq] at he
        cases xs with
        | nil => simp at he
        | cons x xs =>
          simp only [erase_all, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hz
          cases hv : O.value_eq P fuel x y with
          | Ok b =>
            cases b with
            | false => simp [hv] at he
            | true =>
              simp only [hv, dite_true] at he
              rw [exact_eq_of hP hE' t h.1 hz.1 hE.1 hw.1 hv, exact_eqs hP hE' ts h.2 hz.2 hE.2 hw.2 he]
          | Stuck => simp [hv] at he
          | OutOfFuel => simp [hv] at he
termination_by ts _ xs => (sizeOf xs, sizeOf ts)
end

end

/-! ## Typing across the equality -/

section
variable {O : Oracle} (hO : O.Sound) (hT : O.Answered) {P : Program} {gt : List Inst} {n : Nat} {T : Ty}
include hO hT

/-- At an exact type, a value that the equality of the semantics compares equal to a typed value, and
that checks at the type up to the names of the variables of closures, is that value. -/
theorem exactTy_eq (h : exactTy P n T = true) {fuel : Int} {vars : List Binding} {x y : Value}
    (hx : O.has_type P (.Env [] vars) x T = true) (hy : ValChecks O P gt T y)
    (he : O.value_eq P fuel x y = .Ok true) : x = y := by
  obtain ⟨L, w, hyw, hw⟩ := hy
  have hE := hasE_of_typed hT hO _ x (Nat.lt_succ_self _) _ (.Env [] vars) T (Nat.lt_succ_self _) hx
  simp only [env_types, resolveT_nil] at hE
  cases P with
  | Program fns cs ss is eqs ft =>
    simp only [exactTy, Bool.and_eq_true, List.all_eq_true] at h
    exact exact_eq_of hO.toSoundRest rfl h.1 T h.2 hE hyw hw he

/-- At an exact type, a value that the equality of the semantics compares equal to a typed value, and
that checks at the type up to the names of the variables of closures, has the type. -/
theorem exactTy_typed (h : exactTy P n T = true) {fuel : Int} {vars : List Binding} {x y : Value}
    (hx : O.has_type P (.Env [] vars) x T = true) (hy : ValChecks O P gt T y)
    (he : O.value_eq P fuel x y = .Ok true) : O.has_type P (.Env [] vars) y T = true :=
  exactTy_eq hO hT h hx hy he ▸ hx

end

end Inox.Encoded
