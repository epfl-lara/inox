/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
public import Inox.TypingClass
public import Inox.Quotient.Match
public import Inox.Quotient.Reflexive
import all Inox.Semantics

@[expose] public section


/-!
# The values that quantifiers range over

A quantifier ranges over the values that aren't determined to lack the types of its parameters. The
check accepts it when these values are related to themselves (`rl_bound`) and are the same in related
environments (`sq_bound`):

- the values of a type without functions, whose sorts have fields of such types and invariants that hold or
  not for all oracles (`DetFields`, `InvDet`), as those of sorts without invariant, either have the type or
  don't (`wfc_det`), and those that have it are related to themselves (`r_near_type`);
- the function values of a function type obey the discipline, which the oracle asks of those that it
  admits (`ReadDiscipline`), whether or not their typing is determined.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Accepted types -/

mutual
/-- Decides `okT`, for the sorts at type arguments of a list. -/
def okB (E : Bool → Id → Bool) (W : List (Id × List Ty)) : Ty → Bool
  | .TupleType ts => okBs E W ts
  | .MapType u w => cmpT E false u && keyT u && okB E W w
  | .ADTType s ts =>
    cmpT E false (.ADTType s ts) || W.any fun p => s == p.1 && tysBeq ts p.2
  | .FunctionType _ _ => true
  | T => cmpT E false T
def okBs (E : Bool → Id → Bool) (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => okB E W t && okBs E W ts
end

section
variable {E : Bool → Id → Bool} {W : List (Id × List Ty)}

mutual
theorem okB_ok : ∀ {t : Ty}, okB E W t = true → okT E (fun s ts => (s, ts) ∈ W) t
  | .TupleType ts, h => okBs_ok (by simpa only [okB] using h)
  | .MapType u w, h => by
    simp only [okB, Bool.and_eq_true] at h
    exact ⟨h.1, okB_ok h.2⟩
  | .ADTType s ts, h => by
    simp only [okB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    refine h.imp id fun ⟨p, hp, h1, h2⟩ => ?_
    rw [h1, tysBeq_eq _ _ h2]; exact hp
  | .FunctionType _ _, _ => trivial
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .PropType, h
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simpa only [okB, okT] using h
theorem okBs_ok : ∀ {ts : List Ty}, okBs E W ts = true → okT.okA E (fun s ts => (s, ts) ∈ W) ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [okBs, Bool.and_eq_true] at h
    exact ⟨okB_ok h.1, okBs_ok h.2⟩
end
end


mutual
/-- The values of the type are of data, and its sorts are of `W` at their type arguments. -/
def detB (W : Id → List Ty → Bool) : Ty → Bool
  | .TupleType ts => detBs W ts
  | .SetType t | .BagType t => detB W t
  | .MapType t u => detB W t && detB W u
  | .ADTType s ts => simpleA ts && W s ts
  | .FunctionType _ _ | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ | .PropType => false
  | _ => true
def detBs (W : Id → List Ty → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => detB W t && detBs W ts
end

/-- The sorts at type arguments of a list. -/
def inList (W : List (Id × List Ty)) (s : Id) (ts : List Ty) : Bool :=
  W.any fun p => s == p.1 && tysBeq ts p.2

theorem inList_mem {W : List (Id × List Ty)} {s : Id} {ts : List Ty} (h : inList W s ts = true) :
    (s, ts) ∈ W := by
  obtain ⟨⟨s', ts'⟩, hp, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, he⟩ := he
  cases tysBeq_eq _ _ he; exact hp

section
variable {W : Id → List Ty → Bool}

mutual
theorem detB_simple : ∀ {t : Ty}, detB W t = true → simpleT t = true
  | .TupleType ts, h => by simp only [detB] at h; simpa only [simpleT] using detBs_simple h
  | .SetType t, h | .BagType t, h => by
    simp only [detB] at h; simpa only [simpleT] using detB_simple h
  | .MapType t u, h => by
    simp only [detB, Bool.and_eq_true] at h
    simp [simpleT, detB_simple h.1, detB_simple h.2]
  | .ADTType _ ts, h => by simp only [detB, Bool.and_eq_true] at h; simpa only [simpleT] using h.1
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [detB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => rfl
theorem detBs_simple : ∀ {ts : List Ty}, detBs W ts = true → simpleA ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [detBs, Bool.and_eq_true] at h
    simp [simpleA, detB_simple h.1, detBs_simple h.2]
end

theorem detBs_mem : ∀ {ts : List Ty}, detBs W ts = true → ∀ t ∈ ts, detB W t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [detBs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact detBs_mem h.2 t ht

variable {W' : Id → List Ty → Bool}

mutual
/-- The types of data whose sorts are of `W` are of data whose sorts are of a larger `W'`. -/
theorem detB_mono (hW : ∀ s ts, W s ts = true → W' s ts = true) : ∀ {t : Ty}, detB W t = true → detB W' t = true
  | .TupleType ts, h => by simp only [detB] at h ⊢; exact detBs_mono hW h
  | .SetType t, h | .BagType t, h => by simp only [detB] at h ⊢; exact detB_mono hW h
  | .MapType t u, h => by
    simp only [detB, Bool.and_eq_true] at h ⊢
    exact ⟨detB_mono hW h.1, detB_mono hW h.2⟩
  | .ADTType s ts, h => by
    simp only [detB, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hW s ts h.2⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [detB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => rfl
theorem detBs_mono (hW : ∀ s ts, W s ts = true → W' s ts = true) :
    ∀ {ts : List Ty}, detBs W ts = true → detBs W' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [detBs, Bool.and_eq_true] at h ⊢
    exact ⟨detB_mono hW h.1, detBs_mono hW h.2⟩
end
end

theorem simpleA_mem : ∀ {ts : List Ty}, simpleA ts = true → ∀ t ∈ ts, simpleT t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [simpleA, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact simpleA_mem h.2 t ht

/-- The type is one of functions. -/
def isFn : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- The types of the variables of the quantifiers that the check accepts, those of functions where
`q` is set. -/
def bndB (E : Bool → Id → Bool) (W : List (Id × List Ty)) (V : Id → List Ty → Bool) (q : Bool)
    (t : Ty) : Bool :=
  simpleT t && okB E W t && (detB V t || q && isFn t)

/-- The sorts of `W` have no invariant, and fields of accepted types. -/
def DetSorts (P : Program) (W : Id → List Ty → Bool) : Prop :=
  ∀ s θ c k fs, W s θ = true → lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    (∀ n xs inv eq, lookup_sort (sorts P) s = .Ok (.Sort n xs inv eq) → inv = none) ∧
      simpleA (param_types fs) = true ∧ ∀ ts, fieldTys P c θ = some ts → detBs W ts = true

/-- Two type environments give each type the same erasure. -/
def SameEr (t t' : List TypeBinding) : Prop :=
  ∀ ts, erase_all (resolveA t ts) = erase_all (resolveA t' ts)

/-- The value holds no function and no proposition. -/
inductive NoFn : Value → Prop where
  | scalar {v : Value} : Equivalent.scalar v = true → NoFn v
  | tup {xs : List Value} : (∀ x ∈ xs, NoFn x) → NoFn (.TupleV xs)
  | set {t : Ty} {xs : List Value} : (∀ x ∈ xs, NoFn x) → NoFn (.SetV t xs)
  | bag {t : Ty} {xs : List BagEntry} : (∀ x n, BagEntry.BagEntry x n ∈ xs → NoFn x) →
      NoFn (.BagV t xs)
  | map {k t : Ty} {xs : List MapEntry} {d : Value} : (∀ x v, MapEntry.MapEntry x v ∈ xs → NoFn x) →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → NoFn v) → NoFn d → NoFn (.MapV k t xs d)
  | adt {c : Id} {tps : List Ty} {xs : List Value} : (∀ x ∈ xs, NoFn x) → NoFn (.ADTV c tps xs)

/-- Values equivalent to one that holds no function hold none. -/
theorem noFn_ev {v w : Value} (h : NoFn v) (hw : equiv_value v w = true) : NoFn w := by
  induction h generalizing w with
  | scalar h =>
    rcases Equivalent.eqv_scalar_or hw with rfl | ⟨h', -⟩
    · exact .scalar h
    · rw [h] at h'; cases h'
  | tup _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .tup fun y hy => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨x, hx, e⟩ := (values_at h).2 i y hi
    exact ih x (List.mem_of_getElem? hx) e
  | set _ ih =>
    obtain ⟨u, ws, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .set fun y hy => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨x, hx, e⟩ := (values_at h).2 i y hi
    exact ih x (List.mem_of_getElem? hx) e
  | bag _ ih =>
    obtain ⟨u, ws, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .bag fun y n hy => ?_
    obtain ⟨x, hx, e⟩ := bag_ev_mem h y n hy
    exact ih x n hx e
  | map _ _ _ ih1 ih2 ih3 =>
    obtain ⟨k2, t2, ys, e, rfl, -, -, h, hd⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .map (fun k v hm => ?_) (fun k v hm => ?_) (ih3 hd)
    · obtain ⟨k', v', m, e1, e2⟩ := map_ev_mem h k v hm
      exact ih1 k' v' m e1
    · obtain ⟨k', v', m, e1, e2⟩ := map_ev_mem h k v hm
      exact ih2 k' v' m e2
  | adt _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .adt fun y hy => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨x, hx, e⟩ := (values_at h).2 i y hi
    exact ih x (List.mem_of_getElem? hx) e

theorem noFn_class {v w : Value} (h : Classes.Same v w) : NoFn v ↔ NoFn w := by
  induction h with
  | step h => exact ⟨fun hv => noFn_ev hv h, fun hw => noFn_ev hw (Equivalent.eqv_symm h)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2

/-- The values of the variables hold no function. -/
def NoFnEnv (vs : List Binding) : Prop := ∀ x v, Binding.Binding x v ∈ vs → NoFn v

theorem NoFnEnv.nil : NoFnEnv [] := fun _ _ h => nomatch h

theorem NoFnEnv.cons {x : Id} {v : Value} {vs : List Binding} (hv : NoFn v) (h : NoFnEnv vs) :
    NoFnEnv (.Binding x v :: vs) := fun y w m => by
  rcases List.mem_cons.1 m with e | m
  · cases e; exact hv
  · exact h y w m

/-- The expression has the same results whatever is assumed of propositions, where its variables
hold no function, in type environments that give types the same erasure, and these are Booleans. -/
def ExprAlike (O : Oracle) (P : Program) (e : Expr) : Prop :=
  ∀ {qa qa' : Question → Bool} {n : Int} {tys tys' : List TypeBinding} {vs : List Binding}
    {r : Value}, SameEr tys tys' → NoFnEnv vs → eval_with O qa P true n (.Env tys vs) e = .Ok r →
      ∃ b m, r = .BoolV b ∧ eval_with O qa' P true m (.Env tys' vs) e = .Ok r

mutual
/-- The type of a field: its refinements are predicates that have the same results whatever is
assumed. -/
def FieldOk (O : Oracle) (P : Program) : Ty → Prop
  | .RefinementType _ u p => FieldOk O P u ∧ ExprAlike O P p
  | .TupleType ts | .ADTType _ ts => FieldsOk O P ts
  | .SetType t | .BagType t => FieldOk O P t
  | .MapType t u => FieldOk O P t ∧ FieldOk O P u
  | .SigmaType _ _ => False
  | _ => True
def FieldsOk (O : Oracle) (P : Program) : List Ty → Prop
  | [] => True
  | t :: ts => FieldOk O P t ∧ FieldsOk O P ts
end

/-- The types that the environment gives to type parameters are accepted ones. -/
inductive EnvOk (O : Oracle) (P : Program) : List TypeBinding → Prop where
  | nil : EnvOk O P []
  | cons {x : Id} {u : Ty} {uenv es : List TypeBinding} : FieldOk O P u → EnvOk O P uenv →
      EnvOk O P es → EnvOk O P (.TypeBinding x u uenv :: es)

section
variable {O : Oracle} {P : Program}

theorem FieldsOk.mem : ∀ {ts : List Ty}, FieldsOk O P ts → ∀ t ∈ ts, FieldOk O P t
  | [], _, _, h => by cases h
  | u :: ts, h, t, m => by
    simp only [FieldsOk] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact FieldsOk.mem h.2 t m

mutual
theorem FieldOk.simple : ∀ {t : Ty}, simpleT t = true → FieldOk O P t
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [simpleT] at h; simpa only [FieldOk] using FieldsOk.simple h
  | .SetType t, h | .BagType t, h => by
    simp only [simpleT] at h; simpa only [FieldOk] using FieldOk.simple h
  | .MapType t u, h => by
    simp only [simpleT, Bool.and_eq_true] at h
    simp only [FieldOk]; exact ⟨FieldOk.simple h.1, FieldOk.simple h.2⟩
  | .RefinementType _ _ _, h | .SigmaType _ _, h | .PiType _ _, h => by simp [simpleT] at h
  | .FunctionType _ _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [FieldOk]
theorem FieldsOk.simple : ∀ {ts : List Ty}, simpleA ts = true → FieldsOk O P ts
  | [], _ => by simp only [FieldsOk]
  | t :: ts, h => by
    simp only [simpleA, Bool.and_eq_true] at h
    simp only [FieldsOk]; exact ⟨FieldOk.simple h.1, FieldsOk.simple h.2⟩
end

theorem EnvOk.lookup {tys : List TypeBinding} (h : EnvOk O P tys) {x y : Id} {u : Ty}
    {uenv : List TypeBinding} : lookup_type tys x = some (.TypeBinding y u uenv) →
      FieldOk O P u ∧ EnvOk O P uenv := by
  induction h with
  | nil => intro h; simp [lookup_type] at h
  | cons h1 h2 _ _ ih =>
    intro h
    simp only [lookup_type] at h
    split at h
    · cases h; exact ⟨h1, h2⟩
    · exact ih h

theorem EnvOk.bind {tys : List TypeBinding} (h : EnvOk O P tys) : ∀ {xs : List Id} {ts : List Ty},
    FieldsOk O P ts → EnvOk O P (bind_types xs ts tys)
  | [], _, _ | _ :: _, [], _ => by simp only [bind_types]; exact .nil
  | x :: xs, t :: ts, h' => by
    simp only [FieldsOk] at h'
    simp only [bind_types]; exact .cons h'.1 h (EnvOk.bind h h'.2)

end

/-- The sorts of `W` have fields of accepted types. -/
def DetFields (O : Oracle) (P : Program) (W : Id → List Ty → Bool) : Prop :=
  ∀ s θ c k fs, W s θ = true → lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    (∀ t ∈ param_types fs, FieldOk O P t) ∧ ∀ ts, fieldTys P c θ = some ts → detBs W ts = true

/-- The values of the types of data hold no function. -/
theorem noFn_hasE {O : Oracle} {P : Program} {W : Id → List Ty → Bool}
    (hW : ∀ s θ c k fs, W s θ = true → lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      ∀ ts, fieldTys P c θ = some ts → detBs W ts = true)
    {T : Ty} {v : Value} (h : HasE O P T v) : detB W T = true → NoFn v := by
  induction h with
  | @prim T v h =>
    intro _
    refine .scalar ?_
    cases T <;> simp only [prim_has_type] at h <;> try cases h
    all_goals (split at h <;> first | rfl | cases h)
  | generic => intro _; exact .scalar rfl
  | set _ _ _ ih => intro hd; exact .set fun x m => ih x m (by simpa only [detB] using hd)
  | bag _ _ _ ih => intro hd; exact .bag fun x n m => ih x n m (by simpa only [detB] using hd)
  | map _ _ _ _ _ _ i1 i2 i3 =>
    intro hd
    simp only [detB, Bool.and_eq_true] at hd
    exact .map (fun x v m => i1 x v m hd.1) (fun x v m => i2 x v m hd.2) (i3 hd.2)
  | tuple hl _ ih =>
    intro hd
    simp only [detB] at hd
    refine .tup fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm (detBs_mem hd t ht)
  | @adt s c tps ts vs hs hf hl _ _ ih =>
    intro hd
    simp only [detB, Bool.and_eq_true] at hd
    refine .adt fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    have hk : ∃ k fs, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) := by
      cases P
      simp only [ctorSort] at hs
      split at hs
      · next hk => cases hs; exact ⟨_, _, hk⟩
      · cases hs
    obtain ⟨k, fs, hk⟩ := hk
    exact ih _ hm (detBs_mem (hW s tps c k fs hd.2 hk ts hf) t ht)
  | clo => intro hd; simp [detB] at hd
  | prop h => intro hd; simp [detB] at hd

theorem noFn_typed {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.SoundRest)
    {W : Id → List Ty → Bool} (hW : DetFields O P W) {v : Value} {env : Env} {T : Ty}
    (h : O.has_type P env v T = true) (hd : detB W (erase (resolveT (env_types env) T)) = true) :
    NoFn v :=
  noFn_hasE (fun s θ c k fs h h' => (hW s θ c k fs h h').2) (hasE_of_type hT (hT.toSound hO) _ v (Nat.lt_succ_self _) _ env T
    (Nat.lt_succ_self _) h) hd

theorem DetSorts.fields {O : Oracle} {P : Program} {W : Id → List Ty → Bool} (h : DetSorts P W) :
    DetFields O P W := fun s θ c k fs hs hc =>
  ⟨fun t m => FieldOk.simple (simpleA_mem (h s θ c k fs hs hc).2.1 t m), (h s θ c k fs hs hc).2.2⟩

/-- The calls of `f` on `v`, at type arguments that resolve to `θ`, have the same results whatever
is assumed of propositions, and these are Booleans. -/
def CallsAlike (O : Oracle) (P : Program) (f : Id) (θ : List Ty) (v : Value) : Prop :=
  ∀ {qa qa' : Question → Bool} {n : Int} {tps tps' : List Ty} {tys tys' : List TypeBinding}
    {r : Value}, erase_all (O.resolve_all tys tps) = θ → erase_all (O.resolve_all tys' tps') = θ →
      call_with O qa P true n f tps tys [v] = .Ok r →
        ∃ b m, r = .BoolV b ∧ call_with O qa' P true m f tps' tys' [v] = .Ok r

mutual
theorem simple_resolve {tys : List TypeBinding}
    (h : ∀ x, simpleT (resolveT tys (.TypeParameter x)) = true) :
    ∀ {t : Ty}, simpleT t = true → simpleT (resolveT tys t) = true
  | .TypeParameter x, _ => h x
  | .TupleType ts, hs | .ADTType _ ts, hs => by
    simp only [simpleT] at hs; simpa only [resolveT, simpleT] using simple_resolveA h hs
  | .SetType t, hs | .BagType t, hs => by
    simp only [simpleT] at hs; simpa only [resolveT, simpleT] using simple_resolve h hs
  | .MapType t u, hs => by
    simp only [simpleT, Bool.and_eq_true] at hs
    simp [resolveT, simpleT, simple_resolve h hs.1, simple_resolve h hs.2]
  | .FunctionType ts u, hs => by
    simp only [simpleT, Bool.and_eq_true] at hs
    simp [resolveT, simpleT, simple_resolveA h hs.1, simple_resolve h hs.2]
  | .RefinementType _ _ _, hs | .PiType _ _, hs | .SigmaType _ _, hs => by simp [simpleT] at hs
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp only [resolveT, simpleT]
theorem simple_resolveA {tys : List TypeBinding}
    (h : ∀ x, simpleT (resolveT tys (.TypeParameter x)) = true) :
    ∀ {ts : List Ty}, simpleA ts = true → simpleA (resolveA tys ts) = true
  | [], _ => by simp only [resolveA, simpleA]
  | t :: ts, hs => by
    simp only [simpleA, Bool.and_eq_true] at hs
    simp [resolveA, simpleA, simple_resolve h hs.1, simple_resolveA h hs.2]
end

theorem erase_all_mem {t : Ty} : ∀ {ts : List Ty}, t ∈ ts → erase t ∈ erase_all ts
  | u :: ts, h => by
    rw [erase_all]
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (erase_all_mem h)

theorem resolveA_mem {tys : List TypeBinding} {t : Ty} : ∀ {ts : List Ty}, t ∈ ts →
    resolveT tys t ∈ resolveA tys ts
  | u :: ts, h => by
    rw [resolveA]
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (resolveA_mem h)

/-! ## Typing questions on resolved types -/

theorem rel_nil {vs vs' : List Binding} : Equivalent.Rel [] [] vs vs' := by
  intro x y qs h1 h2
  simp only [pair_var, Option.some.injEq] at h1
  subst h1
  cases h2 _ (.head _)

/-- Whether a value has a type without refinements only hangs on what the type resolves to. -/
theorem sq_closed {P : Program} {tys : List TypeBinding} {vs : List Binding} {v : Value} {t : Ty}
    (hs : simpleT (resolveT tys t) = true) :
    SQ (.has_type P (.Env tys vs) v t) (.has_type P (.Env [] []) v (resolveT tys t)) :=
  .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, [], vs, [], [], rfl, rfl, [],
    pair_of_resolve [] hs (resolveT_nil _).symm, rel_nil⟩))

theorem pair_params_of {ta tb : List TypeBinding} : ∀ {ps qs : List Param} {rho : List IdPair},
    simpleA (resolveA ta (param_types ps)) = true →
    resolveA ta (param_types ps) = resolveA tb (param_types qs) →
      pair_params ta tb rho ps qs = some []
  | [], [], _, _, _ => by simp [pair_params]
  | [], .Param _ _ :: _, _, _, h | .Param _ _ :: _, [], _, _, h => by
    simp [param_types, resolveA] at h
  | .Param x t :: ps, .Param y u :: qs, rho, hs, h => by
    simp only [param_types, resolveA, simpleA, Bool.and_eq_true, List.cons.injEq] at hs h
    simp only [pair_params]
    rw [pair_of_resolve _ hs.1 h.1, pair_params_of hs.2 h.2]; simp

/-- Quantifiers whose variables have types that resolve to the same range over the same values. -/
theorem sq_bound {P : Program} {ta tb : List TypeBinding} {vs vs' : List Binding}
    {ps qs : List Param} {xs : List Value} (hs : simpleA (resolveA ta (param_types ps)) = true)
    (h : resolveA ta (param_types ps) = resolveA tb (param_types qs)) :
    SQ (.params_have_types P (.Env ta vs) xs ps) (.params_have_types P (.Env tb vs') xs qs) :=
  .inr (.step (.params_have_types (Equivalent.values_refl' xs) ⟨ta, tb, vs, vs', [], rfl, rfl, [],
    pair_params_of hs h, rel_nil⟩))

/-! ## Determined typings -/

/-- Two oracles that resolve types and compare values alike. They may answer questions
differently, as when they admit other function values. -/
structure SameRest (O O' : Oracle) : Prop where
  resolve : O.resolve = O'.resolve
  resolve_all : O.resolve_all = O'.resolve_all
  distinct : distinct_values O = distinct_values O'
  calls : call_with O = call_with O'
  evals : eval_with O = eval_with O'

theorem SameRest.refl (O : Oracle) : SameRest O O := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exprAlike_same {O O' : Oracle} {P : Program} (h : SameRest O O') {e : Expr}
    (he : ExprAlike O P e) : ExprAlike O' P e := by
  unfold ExprAlike at he ⊢
  rwa [← h.evals]

mutual
theorem FieldOk.same {O O' : Oracle} {P : Program} (h : SameRest O O') : ∀ {t : Ty},
    FieldOk O P t → FieldOk O' P t
  | .TupleType ts, ht | .ADTType _ ts, ht => by
    simp only [FieldOk] at ht ⊢; exact FieldsOk.same h ht
  | .SetType t, ht | .BagType t, ht => by simp only [FieldOk] at ht ⊢; exact FieldOk.same h ht
  | .MapType t u, ht => by
    simp only [FieldOk] at ht ⊢; exact ⟨FieldOk.same h ht.1, FieldOk.same h ht.2⟩
  | .RefinementType _ u _, ht => by
    simp only [FieldOk] at ht ⊢; exact ⟨FieldOk.same h ht.1, exprAlike_same h ht.2⟩
  | .SigmaType _ _, ht => by simp only [FieldOk] at ht
  | .FunctionType _ _, _ | .PiType _ _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _
  | .CharType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _
  | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by simp only [FieldOk]
theorem FieldsOk.same {O O' : Oracle} {P : Program} (h : SameRest O O') : ∀ {ts : List Ty},
    FieldsOk O P ts → FieldsOk O' P ts
  | [], _ => by simp only [FieldsOk]
  | t :: ts, ht => by
    simp only [FieldsOk] at ht ⊢; exact ⟨FieldOk.same h ht.1, FieldsOk.same h ht.2⟩
end

theorem EnvOk.same {O O' : Oracle} {P : Program} (h : SameRest O O') {tys : List TypeBinding}
    (ht : EnvOk O P tys) : EnvOk O' P tys := by
  induction ht with
  | nil => exact .nil
  | cons h1 _ _ i1 i2 => exact .cons (h1.same h) i1 i2

theorem SameRest.symm {O O' : Oracle} (h : SameRest O O') : SameRest O' O :=
  ⟨h.resolve.symm, h.resolve_all.symm, h.distinct.symm, h.calls.symm, h.evals.symm⟩

theorem callsAlike_same {O O' : Oracle} {P : Program} (h : SameRest O O') {f : Id} {θ : List Ty} {v : Value}
    (hc : CallsAlike O P f θ v) : CallsAlike O' P f θ v := by
  unfold CallsAlike at hc ⊢
  rwa [← h.calls, ← h.resolve_all]

theorem SameRest.trans {O O' O'' : Oracle} (h : SameRest O O') (h' : SameRest O' O'') :
    SameRest O O'' :=
  ⟨h.resolve.trans h'.resolve, h.resolve_all.trans h'.resolve_all, h.distinct.trans h'.distinct,
    h.calls.trans h'.calls, h.evals.trans h'.evals⟩

/-- One oracle determines a question, another oracle the other one, and their answers are the
same. -/
def BothAt (O O' : Oracle) (q q' : Question) : Prop := ∃ β, O.DetC SQ q β ∧ O'.DetC SQ q' β

/-- Two oracles determine the question, and to be the same. -/
abbrev Both (O O' : Oracle) (q : Question) : Prop := BothAt O O' q q

/-- The invariant `f` holds of `v` for all the oracles that resolve types and compare values alike or
for none, at all type arguments that resolve to `θ`. Its results may be propositions, as those of
quantifiers. -/
def InvSame (O : Oracle) (P : Program) (f : Id) (θ : List Ty) (v : Value) : Prop :=
  ∀ {O' : Oracle} {P0 P0' : Program} {tps tps' : List Ty} {tys tys' : List TypeBinding},
    O.TypingWF P0 → O'.TypingWF P0' → SameRest O O' → erase_all (O.resolve_all tys tps) = θ →
      erase_all (O.resolve_all tys' tps') = θ →
        BothAt O O' (.invariant_holds P f tps tys v) (.invariant_holds P f tps' tys' v)

/-- The invariants of the sorts of `W` hold for all such oracles or for none, of the values whose
fields have their types. -/
def InvDet (O : Oracle) (P : Program) (W : Id → List Ty → Bool) : Prop :=
  ∀ {s θ c k fs n ys f eq xs args tys}, W s θ = true → simpleA θ = true →
    lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    lookup_sort (sorts P) s = .Ok (.Sort n ys (some f) eq) →
    FieldsOk O P args → EnvOk O P tys → erase_all (O.resolve_all tys args) = θ →
    O.DetC SQ (.params_have_types P (.Env (bind_types ys args tys) []) xs fs) true →
      InvSame O P f θ (.ADTV c θ xs)

theorem DetSorts.inv {O : Oracle} {P : Program} {W : Id → List Ty → Bool} (h : DetSorts P W) :
    InvDet O P W := fun hs _ hc hl _ _ _ _ => nomatch (h _ _ _ _ _ hs hc).1 _ _ _ _ hl

theorem Both.wfc {O O' : Oracle} {q : Question} (h : Both O O' q) : O.WFC q :=
  let ⟨β, d, _⟩ := h; ⟨β, d⟩

theorem BothAt.eq {O O' : Oracle} {q q' : Question} (h : BothAt O O' q q') {qa qa' : Question → Bool}
    (h1 : O.ConsistentC qa) (h2 : O'.ConsistentC qa') : qa q = qa' q' :=
  let ⟨_, d, d'⟩ := h; (h1.2 _ _ d).trans (h2.2 _ _ d').symm

section
variable {O O' : Oracle} {P P0 P0' : Program} (hT : O.TypingWF P0) (hT' : O'.TypingWF P0')
include hT hT'

/-- A question whose definition reads no answer but those of questions that both oracles determine
to be the same is one of these, and so are two that read answers that are the same. -/
theorem both_dep {q q' : Question} (h : ∀ qa qa', O.ConsistentC qa → O'.ConsistentC qa' →
    O.rhsWith qa q = O'.rhsWith qa' q') : BothAt O O' q q' :=
  ⟨O.rhsWith O.answer q, hT.step fun qa hq => (h qa O'.answer hq hT'.consistentC).trans
    (h O.answer O'.answer hT.consistentC hT'.consistentC).symm,
    hT'.step fun qa hq => (h O.answer qa hT.consistentC hq).symm⟩

theorem both_types {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    (∀ v ∈ vs, ∀ t ∈ ts, Both O O' (.has_type P env v t)) → Both O O' (.have_types P env vs ts)
  | [], _, _ | _ :: _, [], _ => both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, t :: ts, h => both_dep hT hT' fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [(h v (.head _) t (.head _)).eq h1 h2,
      (both_types fun v m t m' => h v (.tail _ m) t (.tail _ m')).eq h1 h2]

theorem both_all {env : Env} {t : Ty} : ∀ {vs : List Value},
    (∀ v ∈ vs, Both O O' (.has_type P env v t)) → Both O O' (.all_have_type P env vs t)
  | [], _ => both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, h => both_dep hT hT' fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [(h v (.head _)).eq h1 h2, (both_all fun v m => h v (.tail _ m)).eq h1 h2]

theorem both_bag {env : Env} {t : Ty} : ∀ {xs : List BagEntry},
    (∀ v n, BagEntry.BagEntry v n ∈ xs → Both O O' (.has_type P env v t)) →
      Both O O' (.bag_has_type P env xs t)
  | [], _ => both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | .BagEntry v n :: vs, h => both_dep hT hT' fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [(h v n (.head _)).eq h1 h2, (both_bag fun v n m => h v n (.tail _ m)).eq h1 h2]

theorem both_map {env : Env} {t u : Ty} : ∀ {xs : List MapEntry},
    (∀ k v, MapEntry.MapEntry k v ∈ xs →
      Both O O' (.has_type P env k t) ∧ Both O O' (.has_type P env v u)) →
      Both O O' (.map_has_type P env xs t u)
  | [], _ => both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | .MapEntry k v :: vs, h => both_dep hT hT' fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [(h k v (.head _)).1.eq h1 h2, (h k v (.head _)).2.eq h1 h2,
      (both_map fun k v m => h k v (.tail _ m)).eq h1 h2]

theorem both_params {tys : List TypeBinding} : ∀ {vs : List Value} {ps : List Param}
    {bs : List Binding}, (∀ v ∈ vs, ∀ t ∈ param_types ps, ∀ bs, NoFnEnv bs →
      Both O O' (.has_type P (.Env tys bs) v t)) → (∀ v ∈ vs, ∀ t ∈ param_types ps, ∀ bs,
        O.has_type P (.Env tys bs) v t = true → NoFn v) → NoFnEnv bs →
          Both O O' (.params_have_types P (.Env tys bs) vs ps)
  | [], _, _, _, _, _ | _ :: _, [], _, _, _, _ => both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, .Param x t :: ps, bs, h, hn, hb => by
    obtain ⟨β, d, d'⟩ := h v (.head _) t (.head _) bs hb
    cases β with
    | false =>
      exact both_dep hT hT' fun qa qa' h1 h2 => by
        simp only [Oracle.rhsWith, h1.2 _ _ d, h2.2 _ _ d', Bool.false_and]
    | true =>
      have h3 := both_params (vs := vs) (ps := ps) (fun v m t m' => h v (.tail _ m) t (.tail _ m'))
        (fun v m t m' => hn v (.tail _ m) t (.tail _ m'))
        (hb.cons (x := x) (hn v (.head _) t (.head _) bs (hT.detC _ _ d)))
      exact both_dep hT hT' fun qa qa' h1 h2 => by
        simp only [Oracle.rhsWith, env_bind, h1.2 _ _ d, h2.2 _ _ d', h3.eq h1 h2]

variable (hr : SameRest O O')
include hr

omit hT hT' hr in
/-- An invariant whose results are Booleans that don't hang on what is assumed holds for all oracles
or for none. -/
theorem CallsAlike.same {f : Id} {θ : List Ty} {v : Value} (h : CallsAlike O P f θ v) :
    InvSame O P f θ v := by
  intro O' P0 P0' tps tps' tys tys' hT hT' hr hθ hθ'
  refine both_dep hT hT' fun qa qa' _ _ => ?_
  have key : ∀ q q' : Question → Bool, ∀ {tps tps' : List Ty} {tys tys' : List TypeBinding},
      erase_all (O.resolve_all tys tps) = θ → erase_all (O.resolve_all tys' tps') = θ →
      (∃ (n : Int) (r : Value),
        call_with O q P true n f tps tys [v] = .Ok r ∧ value_holds_with O q P r = true) →
      ∃ (n : Int) (r : Value),
        call_with O q' P true n f tps' tys' [v] = .Ok r ∧ value_holds_with O q' P r = true := by
    rintro q q' _ _ _ _ hθ hθ' ⟨n, r, h1⟩
    obtain ⟨b, m, rfl, h2⟩ := h (qa' := q') hθ hθ' h1.1
    exact ⟨m, _, h2, h1.2⟩
  have e : ∀ q r, value_holds_with O' q P r = value_holds_with O q P r := fun q r => by
    cases r <;> rfl
  simp only [Oracle.rhsWith, ← hr.calls, e, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨key _ _ hθ hθ', key _ _ hθ' hθ⟩

/-- A value has a refined type for both oracles or for none, where it is so of the type that is
refined, and the predicate has the same results whatever is assumed. -/
theorem both_ref {tys : List TypeBinding} {bs : List Binding} {v : Value}
    {x : Id} {u : Ty} {p : Expr} (hp : ExprAlike O P p) (hb : NoFnEnv bs)
    (hn : O.has_type P (.Env tys bs) v u = true → NoFn v)
    (h : Both O O' (.has_type P (.Env tys bs) v u)) :
    Both O O' (.has_type P (.Env tys bs) v (.RefinementType x u p)) := by
  obtain ⟨β, d, d'⟩ := h
  cases β with
  | false =>
    exact both_dep hT hT' fun qa qa' h1 h2 => by
      simp only [Oracle.rhsWith, h1.2 _ _ d, h2.2 _ _ d', Bool.false_and]
  | true =>
  have hb' := hb.cons (x := x) (hn (hT.detC _ _ d))
  have h1 : Both O O' (.has_type P (.Env tys bs) v u) := ⟨_, d, d'⟩
  have h2 : Both O O' (.holds P (env_bind (.Env tys bs) x v) p) := by
    refine both_dep hT hT' fun qa qa' _ _ => ?_
    have key : ∀ q q' : Question → Bool, (∃ (n : Int) (r : Value),
        eval_with O q P true n (env_bind (.Env tys bs) x v) p = .Ok r ∧
          value_holds_with O q P r = true) →
        ∃ (n : Int) (r : Value), eval_with O q' P true n (env_bind (.Env tys bs) x v) p = .Ok r ∧
          value_holds_with O q' P r = true := by
      rintro q q' ⟨n, r, h1⟩
      obtain ⟨b, m, rfl, h2⟩ := hp (qa' := q') (fun _ => rfl) hb' h1.1
      exact ⟨m, _, h2, h1.2⟩
    have e : ∀ q r, value_holds_with O' q P r = value_holds_with O q P r := fun q r => by
      cases r <;> rfl
    simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
    simp only [← hr.evals, e]
    exact ⟨key _ _, key _ _⟩
  exact both_dep hT hT' fun qa qa' h3 h4 => by
    simp only [Oracle.rhsWith]; rw [h1.eq h3 h4, h2.eq h3 h4]

omit hr in
theorem both_fields_of {W : Id → List Ty → Bool} (hO : O.SoundRest) (hW : DetFields O P W)
    {s c k n : Id} {θ args : List Ty} {tys : List TypeBinding}
    {fs : List Param} {ys : List Id} {inv eq : Option Id} {xs : List Value}
    (hm : W s θ = true) (hθ : erase_all (O.resolve_all tys args) = θ)
    (ha : FieldsOk O P args) (hy : EnvOk O P tys)
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hl : lookup_sort (sorts P) s = .Ok (.Sort n ys inv eq))
    (ih : ∀ v ∈ xs, ∀ tys t, EnvOk O P tys → FieldOk O P t → detB W (erase (resolveT tys t)) = true →
      ∀ bs, NoFnEnv bs → Both O O' (.has_type P (.Env tys bs) v t)) :
    Both O O' (.params_have_types P (.Env (bind_types ys args tys) []) xs fs) := by
  obtain ⟨h2, h3⟩ := hW s θ c k fs hm hc
  have hd := h3 (erase_all (resolveA (bind_types ys args tys) (param_types fs))) (by
    rw [Intended.soundRest_resolve_all_eq hO] at hθ
    rw [erase_bindA, hθ]
    cases P; simp only [ctors, sorts] at hc hl
    simp only [fieldTys, hc, hl])
  have hd' := fun t m' => detBs_mem hd _ (erase_all_mem (resolveA_mem (t := t) m'))
  exact both_params hT hT' (fun v m t m' bs hb => ih v m _ t (hy.bind ha) (h2 t m') (hd' t m') bs hb)
    (fun v _ t m' bs h => noFn_typed hT hO hW h (hd' t m')) .nil

variable {W : Id → List Ty → Bool} (hO : O.SoundRest) (hW : DetFields O P W) (hI : InvDet O P W)
include hO hW hI

/-- Whether a value has a type whose refinements don't hang on what is assumed, and whose erasure is
of data, is determined, alike by two oracles that resolve types and compare values alike. -/
theorem both_ok_k : ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (tys : List TypeBinding)
    (t : Ty), sizeOf tys + sizeOf t < m → EnvOk O P tys → FieldOk O P t →
      detB W (erase (resolveT tys t)) = true → ∀ bs, NoFnEnv bs →
        Both O O' (.has_type P (.Env tys bs) v t)
  | 0, _, h, _, _, _, _, _, _, _, _, _ | _ + 1, _, _, 0, _, _, h, _, _, _, _, _ =>
    absurd h (Nat.not_lt_zero _)
  | n + 1, v, hn, m + 1, tys, t, hm, hy, ht, hd, bs, hb => by
    have ih := fun v h tys t => both_ok_k n v h _ tys t (Nat.lt_succ_self _)
    have hd0 := hd
    cases t <;> simp only [resolveT, erase, detB, Bool.false_eq_true, Bool.and_eq_true, FieldOk] at hd ht
    case TupleType ts =>
      cases v
      case TupleV xs =>
        simp only [Value.TupleV.sizeOf_spec] at hn
        have := both_types hT hT' (P := P) (env := .Env tys bs) (vs := xs) (ts := ts) fun v m t m' =>
          ih v (by have := List.sizeOf_lt_of_mem m; omega) tys t hy (ht.mem t m')
            (detBs_mem hd _ (erase_all_mem (resolveA_mem m'))) bs hb
        exact both_dep hT hT' fun qa qa' h1 h2 => by simp only [Oracle.rhsWith]; exact this.eq h1 h2
      all_goals exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case SetType u =>
      cases v
      case SetV b xs =>
        simp only [Value.SetV.sizeOf_spec] at hn
        have := both_all hT hT' (P := P) (env := .Env tys bs) (vs := xs) (t := u) fun v m =>
          ih v (by have := List.sizeOf_lt_of_mem m; omega) tys u hy ht hd bs hb
        exact both_dep hT hT' fun qa qa' h1 h2 => by
          simp only [Oracle.rhsWith]; rw [hr.resolve, hr.distinct, this.eq h1 h2]
      all_goals exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case BagType u =>
      cases v
      case BagV b xs =>
        simp only [Value.BagV.sizeOf_spec] at hn
        have := both_bag hT hT' (P := P) (env := .Env tys bs) (xs := xs) (t := u) fun v k m =>
          ih v (by
            have := List.sizeOf_lt_of_mem m
            simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega) tys u hy ht hd bs hb
        exact both_dep hT hT' fun qa qa' h1 h2 => by
          simp only [Oracle.rhsWith]; rw [hr.resolve, hr.distinct, this.eq h1 h2]
      all_goals exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case MapType u w =>
      cases v
      case MapV k b xs d =>
        simp only [Value.MapV.sizeOf_spec] at hn
        have h3 := ih d (by omega) tys w hy ht.2 hd.2 bs hb
        have := both_map hT hT' (P := P) (env := .Env tys bs) (xs := xs) (t := u) (u := w) fun k v m => by
          have := List.sizeOf_lt_of_mem m
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨ih k (by omega) tys u hy ht.1 hd.1 bs hb, ih v (by omega) tys w hy ht.2 hd.2 bs hb⟩
        exact both_dep hT hT' fun qa qa' h1 h2 => by
          simp only [Oracle.rhsWith]; rw [hr.resolve, hr.distinct, this.eq h1 h2, h3.eq h1 h2]
      all_goals exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case ADTType s args =>
      obtain ⟨hs, hw⟩ := hd
      cases v
      case ADTV c tps xs =>
        simp only [Value.ADTV.sizeOf_spec] at hn
        cases P with
        | Program fns cs ss is eqm ft =>
        cases hc : lookup_ctor cs c with
        | Ok k =>
          obtain ⟨k, s2, fs⟩ := k
          cases hl : lookup_sort ss s with
          | Ok d =>
            obtain ⟨n', ys, inv, eq⟩ := d
            by_cases e : s = s2
            · subst e
              have hθ : erase_all (O.resolve_all tys args) = erase_all (resolveA tys args) := by
                rw [Intended.soundRest_resolve_all_eq hO]
              have := both_fields_of hT hT' hO hW (P := .Program fns cs ss is eqm ft) (xs := xs) hw hθ ht hy hc
                hl fun v m tys t => ih v (by have := List.sizeOf_lt_of_mem m; omega) tys t
              cases inv with
              | none =>
                exact both_dep hT hT' fun qa qa' h1 h2 => by
                  simp only [Oracle.rhsWith, hc, hl, env_types]; rw [hr.resolve_all, this.eq h1 h2]
              | some f =>
                by_cases e : tps = erase_all (O.resolve_all tys args)
                swap
                · exact both_dep hT hT' fun qa qa' h1 h2 => by
                    simp only [Oracle.rhsWith, hc, hl, env_types]
                    rw [← hr.resolve_all]; simp [e]
                obtain ⟨β, d, d'⟩ := this
                cases β with
                | false =>
                  exact both_dep hT hT' fun qa qa' h1 h2 => by
                    simp only [Oracle.rhsWith, hc, hl, env_types]
                    rw [h1.2 _ _ d, h2.2 _ _ d']; simp
                | true =>
                  have hi := hI hw hs hc hl ht hy hθ d hT hT' hr hθ hθ
                  rw [← hθ, ← e] at hi
                  exact both_dep hT hT' fun qa qa' h1 h2 => by
                    simp only [Oracle.rhsWith, hc, hl, env_types]
                    rw [← hr.resolve_all, h1.2 _ _ d, h2.2 _ _ d', hi.eq h1 h2]
            · exact both_dep hT hT' fun _ _ _ _ => by simp [Oracle.rhsWith, hc, hl, e]
          | _ => exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith, hc, hl]
        | _ => exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith, hc]
      all_goals exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case RefinementType x u p =>
      refine both_ref hT hT' hr ht.2 hb (fun h => noFn_typed hT hO hW h hd)
        (both_ok_k (n + 1) v hn m tys u ?_ hy ht.1 hd bs hb)
      simp only [Ty.RefinementType.sizeOf_spec] at hm; omega
    case TypeParameter x =>
      cases hl : lookup_type tys x with
      | none =>
        exact both_dep hT hT' fun _ _ _ _ => by
          simp only [Oracle.rhsWith, env_types]
          split
          · next h => rw [hl] at h; cases h
          · rfl
      | some b =>
        obtain ⟨y, u, uenv⟩ := b
        rw [Intended.resolveT_tp_some hl] at hd0
        obtain ⟨h1, h2⟩ := hy.lookup hl
        have h3 := lookup_type_sizeOf hl
        obtain ⟨β, d, d'⟩ := both_ok_k (n + 1) v hn m uenv u (by omega) h2 h1 hd0 [] .nil
        exact ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam qa hl,
          d'.of_rhs fun qa => Oracle.rhsWith_tparam qa hl⟩
    all_goals exact both_dep hT hT' fun _ _ _ _ => by simp only [Oracle.rhsWith]

theorem both_ok {v : Value} {tys : List TypeBinding} {t : Ty} {bs : List Binding}
    (hy : EnvOk O P tys) (ht : FieldOk O P t) (hd : detB W (erase (resolveT tys t)) = true)
    (hb : NoFnEnv bs) : Both O O' (.has_type P (.Env tys bs) v t) :=
  both_ok_k hT hT' hr hO hW hI _ v (Nat.lt_succ_self _) _ tys t (Nat.lt_succ_self _) hy ht hd bs hb

theorem both_det {v : Value} {t : Ty} {vs : List Binding} (h : detB W t = true) :
    Both O O' (.has_type P (.Env [] vs) v t) := by
  have hs := detB_simple h
  obtain ⟨β, d, d'⟩ := both_ok hT hT' hr hO hW hI (v := v) (tys := []) (t := t) (bs := []) .nil
    (FieldOk.simple hs) (by rwa [resolveT_nil, erase_simple _ hs]) .nil
  have q : SQ (.has_type P (.Env [] []) v t) (.has_type P (.Env [] vs) v t) := by
    have := sq_equivalence.symm (sq_closed (P := P) (tys := []) (vs := vs) (v := v) (t := t)
      (by rwa [resolveT_nil]))
    rwa [resolveT_nil] at this
  exact ⟨β, d.inv hT.rhs_sq q, d'.inv hT'.rhs_sq q⟩

/-- The invariants have the same results with another oracle. -/
theorem InvDet.same : InvDet O' P W := by
  intro s θ c k fs n ys f eq xs args tys hm hs hc hl ha hy hθ d'
  have hθ : erase_all (O.resolve_all tys args) = θ := by rw [hr.resolve_all]; exact hθ
  have ha := ha.same hr.symm
  have hy := hy.same hr.symm
  obtain ⟨β, d1, d2⟩ := both_fields_of hT hT' hO hW (xs := xs) hm hθ ha hy hc hl
    fun v _ tys t h1 h2 h3 bs hb => both_ok hT hT' hr hO hW hI (v := v) h1 h2 h3 hb
  cases hT'.detC_functional d2 d'
  intro O2 P1 P2 tps tps' tys tys' h1 h2 hr' e e'
  rw [← hr.resolve_all] at e e'
  have hv : InvSame O P f θ (.ADTV c θ xs) := by
    intro _ _ _ _ _ _ _
    exact hI hm hs hc hl ha hy hθ d1
  obtain ⟨β, b, b'⟩ := hv hT h1 hr e e
  obtain ⟨γ, g, g'⟩ := hv hT h2 (hr.trans hr') e e'
  cases hT.detC_functional b g
  exact ⟨_, b', g'⟩

end

section
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0)
include hT

theorem wfc_det (hO : O.SoundRest) {W : Id → List Ty → Bool} (hWF : DetFields O P W) (hWI : InvDet O P W)
    {v : Value} {t : Ty} {vs : List Binding} (h : detB W t = true) : O.WFC (.has_type P (.Env [] vs) v t) :=
  (both_det hT hT (.refl O) hO hWF hWI h).wfc

/-- The values that the typing of parameters doesn't rule out are not ruled out by the types that
the parameters resolve to. -/
theorem open_params {tys : List TypeBinding} : ∀ {ps : List Param} {xs : List Value}
    {bs : List Binding}, simpleA (resolveA tys (param_types ps)) = true →
      ¬O.DetC SQ (.params_have_types P (.Env tys bs) xs ps) false →
        List.Forall₂ (fun x t => ¬O.DetC SQ (.has_type P (.Env [] []) x t) false) xs
          (resolveA tys (param_types ps))
  | [], [], _, _, _ => by simp only [param_types, resolveA]; exact .nil
  | [], _ :: _, _, _, h => absurd (hT.step fun _ _ => by simp only [Oracle.rhsWith]) h
  | _ :: _, [], _, _, h => absurd (hT.step fun _ _ => by simp only [Oracle.rhsWith]) h
  | .Param x t :: ps, v :: xs, bs, hs, h => by
    simp only [param_types, resolveA, simpleA, Bool.and_eq_true] at hs ⊢
    refine .cons (fun d => h ?_) (open_params hs.2 fun d => h (hT.params_cons_false_tail d))
    have d := d.inv hT.rhs_sq (sq_equivalence.symm (sq_closed (vs := bs) hs.1))
    exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d, Bool.false_and]

end

section
variable {E : Bool → Id → Bool} {W : List (Id × List Ty)} {V : Id → List Ty → Bool} {D : Rules} {O : Oracle}
  {P P0 : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop}
  (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
  (hS : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x) (hC : SortsCmp E P)
  (hW : SortsOk E P fun s ts => (s, ts) ∈ W) (hVF : DetFields O P V) (hVI : InvDet O P V)
  (hF : D.F = fieldShapes P)
  (hFT : ∀ c s θ ts, ctorSort P c = some s → (s, θ) ∈ W → fieldTys P c θ = some ts →
    D.FT c θ = some (stA E ts))
  (hQ : HasQuotients P) {C : Prop} {q : Bool}
  (hR : q = true → ClassDiscipline E C D O P Rep Te)
include hO hT hL hS hC hW hVF hVI hF hFT hQ hR

omit hO hT hL hS hC hW hVI hF hFT hQ hR in
/-- The values of the types whose typing is determined hold no function value. -/
theorem det_holds {t : Ty} {v f : Value} (h : HasE O P t v) (ht : detB V t = true)
    (hf : Holds v f) : False := by
  induction h with
  | @prim T v h => cases hf <;> cases T <;> simp [prim_has_type] at h
  | generic => cases hf
  | @tuple ts vs hl _ ih =>
    cases hf with | tuple hm hf =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have m : (vs[i], ts[i]) ∈ vs.zip ts :=
      mem_zip_iff.2 ⟨i, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)⟩
    exact ih _ m (detBs_mem (by simpa only [detB] using ht) _ (List.of_mem_zip m).2) hf
  | set => cases hf
  | bag => cases hf
  | map _ _ _ _ _ _ _ ih ih' =>
    simp only [detB, Bool.and_eq_true] at ht
    cases hf with
    | entry m hf => exact ih _ _ m ht.2 hf
    | default hf => exact ih' ht.2 hf
  | @adt s c θ ts vs hs hf' hl _ _ ih =>
    cases hf with | adt hm hf =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have m : (vs[i], ts[i]) ∈ vs.zip ts :=
      mem_zip_iff.2 ⟨i, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)⟩
    simp only [ctorSort] at hs
    obtain ⟨k, fs, hk⟩ : ∃ k fs, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) := by
      cases P; simp only [ctors] at hs ⊢; split at hs <;> simp_all
    exact ih _ m (detBs_mem ((hVF _ _ _ _ _ (by simp only [detB, Bool.and_eq_true] at ht; exact ht.2) hk).2 _ hf') _
      (List.of_mem_zip m).2) hf
  | clo => simp [detB] at ht
  | prop => simp [detB] at ht

/-- A value that an accepted type doesn't rule out is related to itself, or of the class of one that
is. -/
theorem r_open {v : Value} {t : Ty} (hb : bndB E W V q t = true)
    (h : ¬O.DetC SQ (.has_type P (.Env [] []) v t) false) :
    NearV C D O P Rep Te (stT E t) v := by
  simp only [bndB, Bool.and_eq_true, Bool.or_eq_true] at hb
  obtain ⟨⟨hs, hk⟩, hd | hf⟩ := hb
  · have e : erase (resolveT (env_types (.Env [] [])) t) = t := by
      simp only [env_types, resolveT_nil, erase_simple t hs]
    have := r_near_type (Te := Te) (V := C) (I := fun _ => False) hO hL hS hC hW hF hFT hQ
      (fun _ _ _ _ _ _ _ h => h.elim) hT (env := .Env [] []) (T := t) (v := v)
    rw [e] at this
    suffices h : O.has_type P (.Env [] []) v t = true from this (okB_ok hk) h fun f hf =>
      det_holds hVF (e ▸ hasE_of_type hT hO _ v (Nat.lt_succ_self _) _ _ t (Nat.lt_succ_self _) h)
        hd hf
    obtain ⟨β, d⟩ := wfc_det hT hO.toSoundRest hVF hVI (v := v) (vs := []) hd
    cases β
    · exact absurd d h
    · exact hT.detC _ _ d
  · obtain ⟨hq, hf⟩ := hf
    cases t <;> simp only [isFn, Bool.false_eq_true] at hf
    next ts u =>
    have hn : admitted O P (.FunctionType ts u) v = true := by
      refine Classical.byContradiction fun hn => h (hT.step fun qa _ => ?_)
      cases v <;> simp only [Oracle.rhsWith]
      simp only [env_types, resolve_nil hO.toSoundRest, Bool.eq_false_of_ne_true hn, Bool.and_false]
    exact hR hq hQ _ v ts u (erase_simple _ hs) hn trivial

/-- The values that a quantifier with variables of accepted types ranges over are related to
themselves, or of the classes of such values. -/
theorem rl_bound {tys : List TypeBinding} {bs : List Binding} {ps : List Param} {xs : List Value}
    (hb : ∀ t ∈ resolveA tys (param_types ps), bndB E W V q t = true)
    (hs : simpleA (resolveA tys (param_types ps)) = true)
    (h : O.WFC (.params_have_types P (.Env tys bs) xs ps) →
      O.params_have_types P (.Env tys bs) xs ps = true) :
    ∃ us, Classes.Sames xs us ∧ (us = xs ∨ C) ∧
      RL D O P Rep Te (stA E (resolveA tys (param_types ps))) us us := by
  have hn := open_params hT hs fun d => by
    have := h ⟨_, d⟩
    rw [show O.params_have_types P (.Env tys bs) xs ps = false from hT.detC _ _ d] at this
    cases this
  clear h hs
  generalize resolveA tys (param_types ps) = ts at hb hn
  rw [stA_eq_map]
  refine NearV.list hn.length_eq ?_
  induction hn with
  | nil => intro p hp; cases hp
  | cons h1 _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact r_open hO hT hL hS hC hW hVF hVI hF hFT hQ hR (hb _ (.head _)) h1
    · exact ih (fun t m => hb t (.tail _ m)) p hp

end

end Inox.Quotient
