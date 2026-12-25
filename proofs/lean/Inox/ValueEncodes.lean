/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosureEncodes
public import Inox.BagTyping
import all Inox.Semantics

@[expose] public section


/-!
# Every value that checks has an encoding

`value_rel`: a value `v` of the input that checks at the type `t` (`value_checks`, which
`admissible` asks for, and so `has_type` at the types of functions) relates by `Rel`, at the kind of
`t`, to some value of the encoded program. Closures relate to their encodings (`closure_value_rel`),
with the values that they capture encoded in turn, bags to the encodings of their entries.

What `value_checks` doesn't say is assumed (`Ann`): the types that sets, maps, bags and datatypes
carry don't mix bags with the datatypes of the encoder, the entries of bags are distinct and of
positive multiplicities, as `has_type` asks, the
bodies of closures have no gaps (`gapFree`) in a signature that fits the program (`Fit`), with type
bindings that relate (`TysAt`), and propositions (the values of quantifiers) relate.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## Lists of values -/

theorem list_choose {α β : Type} {Q : α → β → Prop} : ∀ (xs : List α), (∀ x ∈ xs, ∃ y, Q x y) →
    ∃ ys : List β, xs.length = ys.length ∧ ∀ x y, (x, y) ∈ xs.zip ys → Q x y
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hl, hys⟩ := list_choose xs fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, by simp [hl], fun a b hab => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | hab
    · exact hy
    · exact hys a b hab

theorem entries_choose {Q : Value → Value → Prop} : ∀ (xs : List BagEntry),
    (∀ x n, BagEntry.BagEntry x n ∈ xs → ∃ y, Q x y) → ∃ ys, EntriesRel Q xs ys
  | [], _ => ⟨[], .nil⟩
  | .BagEntry x n :: xs, h => by
    obtain ⟨y, hy⟩ := h x n List.mem_cons_self
    obtain ⟨ys, hys⟩ := entries_choose xs fun z m hz => h z m (List.mem_cons_of_mem _ hz)
    exact ⟨_, .cons n hy hys⟩

theorem entriesRel_mem {Q : Value → Value → Prop} {xs ys : List BagEntry} (h : EntriesRel Q xs ys)
    {y : Value} {n : Int} (hy : BagEntry.BagEntry y n ∈ ys) : ∃ x, BagEntry.BagEntry x n ∈ xs := by
  induction h with
  | nil => simp at hy
  | cons m _ _ ih =>
    simp only [List.mem_cons, BagEntry.BagEntry.injEq] at hy ⊢
    rcases hy with ⟨rfl, rfl⟩ | hy
    · exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨x, hx⟩ := ih hy; exact ⟨x, .inr hx⟩

theorem canon_pos {E : Value → Value → Bool} {D : Value → Prop} :
    ∀ {xs : List BagEntry}, Canon E D xs → ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n
  | [], _, _, _, h => by simp at h
  | .BagEntry y m :: rest, h, x, n, hx => by
    obtain ⟨_, hm, _, hr⟩ := h
    simp only [List.mem_cons, BagEntry.BagEntry.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | hx
    · exact hm
    · exact canon_pos hr x n hx

/-- Entries of positive multiplicities whose elements are distinct, of a kind whose equality is
decided by `E` and that has no closures, are canonical: the converse of `canon_distinct`. -/
theorem canon_of_distinct {O : Oracle} (hO : O.Sound) {Q : Program} {K : Value → Prop}
    {E : Value → Value → Bool} (hE : KeyEq O Q K E) (hnc : ∀ v, K v → contains_function v = false)
    {fuel : Int} : ∀ {xs : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs → K x ∧ 0 < n) →
    distinct_values O Q fuel (bag_elems xs) = .Ok true → Canon E K xs
  | [], _, _ => trivial
  | .BagEntry x n :: rest, hk, hd => by
    have hx := hk x n List.mem_cons_self
    have hr : ∀ y m, BagEntry.BagEntry y m ∈ rest → K y ∧ 0 < m :=
      fun y m hy => hk y m (List.mem_cons_of_mem _ hy)
    have key : ∀ {ys : List BagEntry}, (∀ y m, BagEntry.BagEntry y m ∈ ys → K y ∧ 0 < m) →
        O.set_contains Q fuel (bag_elems ys) x = .Ok false → mult E ys x = 0 := by
      intro ys
      induction ys with
      | nil => intro _ _; rfl
      | cons e ys ih =>
        obtain ⟨y, m⟩ := e
        intro hy h
        have hy0 := hy y m List.mem_cons_self
        rw [hO.set_contains] at h
        simp only [bag_elems] at h
        ends_at (hE.eq y x hy0.1 hx.1) fuel at h
        cases hyx : E y x with
        | true => simp [hyx] at h
        | false =>
          simp only [hyx, Bool.false_eq_true, ↓reduceDIte] at h
          simp only [mult, hyx, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun z k hz => hy z k (List.mem_cons_of_mem _ hz)) h
    have hcf : ∀ ys : List BagEntry, (∀ y m, BagEntry.BagEntry y m ∈ ys → K y ∧ 0 < m) →
        ∀ y ∈ bag_elems ys, contains_function y = false := by
      intro ys
      induction ys with
      | nil => intro _ y hy; cases hy
      | cons e ys ih =>
        obtain ⟨z, k⟩ := e
        intro h y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hnc _ (h _ k List.mem_cons_self).1
        · exact ih (fun a b hab => h a b (List.mem_cons_of_mem _ hab)) y hy
    simp only [bag_elems] at hd
    rw [distinct_values] at hd
    rw [Inox.without_functions_eq (hcf rest hr)] at hd
    simp only [hnc x hx.1, Bool.false_eq_true, ↓reduceDIte] at hd
    cases hs : O.set_contains Q fuel (bag_elems rest) x with
    | Ok b =>
      cases b with
      | true => simp [hs] at hd
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceDIte] at hd
        exact ⟨hx.1, hx.2, key hr hs, canon_of_distinct hO hE hnc hr hd⟩
    | Stuck => simp [hs] at hd
    | OutOfFuel => simp [hs] at hd

/-- An existing encoded type of the type that a set or map carries. -/
theorem tyEnc_ex {N : Names} {t : Ty} (h : encTy N (erase t) = erase t ∨ noBag N (erase t) = true) :
    ∃ t', TyEnc N t t' := by
  rcases h with h | h
  · exact ⟨t, h.symm, .inl rfl⟩
  · obtain ⟨t', -, ht'⟩ := tyEnc_right t h; exact ⟨t', ht'⟩

/-! ## What the checks of values give -/

section
variable {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry}

theorem all_checks_mem {t : Ty} : ∀ {xs : List Value}, all_check O P gt L t xs = true →
    ∀ x ∈ xs, value_checks O P gt L t x = true
  | [], _, _, h => by simp at h
  | y :: ys, h, x, hx => by
    simp only [all_check, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact all_checks_mem h.2 x hx

theorem bag_check_mem {t : Ty} : ∀ {xs : List BagEntry}, bag_check O P gt L t xs = true →
    ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ value_checks O P gt L t x = true
  | [], _, _, _, h => by simp at h
  | .BagEntry y m :: ys, h, x, n, hx => by
    simp only [bag_check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, BagEntry.BagEntry.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | hx
    · exact h.1
    · exact bag_check_mem h.2 x n hx

theorem map_checks_mem {k w : Ty} : ∀ {xs : List MapEntry}, map_check O P gt L k w xs = true →
    ∀ a b, MapEntry.MapEntry a b ∈ xs → value_checks O P gt L k a = true ∧ value_checks O P gt L w b = true
  | [], _, _, _, h => by simp at h
  | .MapEntry y z :: ys, h, a, b, hx => by
    simp only [map_check, Bool.and_eq_true] at h
    simp only [List.mem_cons, MapEntry.MapEntry.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | hx
    · exact h.1
    · exact map_checks_mem h.2 a b hx

theorem values_check_mem : ∀ {ts : List Ty} {xs : List Value}, values_check O P gt L ts xs = true →
    ts.length = xs.length ∧ ∀ p ∈ ts.zip xs, value_checks O P gt L p.1 p.2 = true
  | [], [], _ => ⟨rfl, by simp⟩
  | [], _ :: _, h => by simp [values_check] at h
  | _ :: _, [], h => by simp [values_check] at h
  | t :: ts, x :: xs, h => by
    simp only [values_check, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := values_check_mem h.2
    refine ⟨by simp [hl], fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact hr p hp

/-- The values that a closure captures check at the types that the context of the check gives
them. -/
theorem captured_typed_lookup {c : List Param} : ∀ {seen : List Id} {bs : List Binding},
    captured_typed O P gt L c seen bs = true → ∀ x v t, mem_id x seen = false →
    lookup_var bs x = .Ok v → ctx_type c x = some t → value_checks O P gt L (erase t) v = true
  | seen, [], _, x, v, _, _, hl, _ => by simp [lookup_var] at hl
  | seen, .Binding y w :: rest, h, x, v, t, hs, hl, ht => by
    simp only [captured_typed] at h
    have hs' : x ≠ y → mem_id x (y :: seen) = false := fun hxy => by
      simp [mem_id, hxy, hs]
    split at h
    · rename_i hc
      by_cases hxy : x = y
      · subst hxy; simp [hs] at hc
      · simp only [lookup_var, hxy, ↓reduceDIte] at hl
        exact captured_typed_lookup h x v t hs hl ht
    · simp only [Bool.and_eq_true] at h
      by_cases hxy : x = y
      · subst hxy
        simp only [lookup_var, ↓reduceDIte, Result.Ok.injEq] at hl; subst hl
        simpa [ht] using h.1
      · simp only [lookup_var, hxy, ↓reduceDIte] at hl
        exact captured_typed_lookup h.2 x v t (hs' hxy) hl ht

theorem ctor_sort_of_field_types {cs : List Constructor} {ss : List ADTSort} {s c : Id}
    {tps fts : List Ty} (h : field_types cs ss s tps c = some fts) : ctor_sort cs c = some s := by
  unfold field_types at h
  unfold ctor_sort
  split at h
  · split at h
    · split at h
      · rename_i hs; rw [hs.1]
      · cases h
    · cases h
  · cases h

end

/-! ## The encodings of values -/

/-- The program of the input, from its parts. -/
abbrev Pin (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (is' : List Interpretation)
    (eqv : FunctionEquality) (ft : FunctionTypes) : Program := .Program fs cs ss is' eqv ft

/-- The context in which `value_checks` checks the values that a closure of an entry `(ps, b, ctx)`
of the lambdas captures: that of the entry, resolved in the closure's type bindings, without refinements. -/
abbrev entryCtx (O : Oracle) (tys : List TypeBinding) (ctx : List Param) : List Param :=
  zip_params (param_ids ctx) (erase_all (subst_params (env_subst O tys) ctx))

/-- The type that the check gives the body `b` of a closure, with its parameters `ps` and the captured
values at the types of `c`. -/
noncomputable abbrev bodyTy (O : Oracle) (P : Program) (gt : List Inst) (ps : List Param) (b : Expr)
    (tys : List TypeBinding) (c : List Param) : Option Ty :=
  type_of P gt (env_subst O tys) (append_params (zip_params (param_ids ps)
    (erase_all (subst_types (env_subst O tys) (param_types ps)))) c) b

/-- A context `c` of the captured values with which `value_checks` accepts a pure closure of
result type `u`: the closure has no type bindings, and the types of `c` name sorts of the program. -/
def PureCtx (O : Oracle) (P : Program) (gt : List Inst) (L : List LambdaEntry) (u : Ty)
    (ps : List Param) (b : Expr) (tys : List TypeBinding) (vars : List Binding) (c : List Param) : Prop :=
  pure_expr (program_sorts P) b = true ∧ tys = [] ∧ declared_params (program_sorts P) c = true ∧
    ctx_bound c vars = true ∧ captured_typed O P gt L c [] vars = true ∧
    bodyTy O P gt ps b tys c = some (erase u)

/-- A context `c` of the captured values with which `value_checks` accepts a closure of result type
`u` of an entry of `L`: that of the entry, whose types are declared, in type bindings to types that
name sorts of the program. -/
def LamCtx (O : Oracle) (P : Program) (gt : List Inst) (L : List LambdaEntry) (u : Ty)
    (ps : List Param) (b : Expr) (tys : List TypeBinding) (vars : List Binding) (c : List Param) : Prop :=
  (∃ ctx, mem_lambda ps b ctx L = true ∧ declared_params (program_sorts P) ctx = true ∧
      c = entryCtx O tys ctx) ∧
    declared_params (program_sorts P) (env_subst O tys) = true ∧
    ctx_bound c vars = true ∧ captured_typed O P gt L c [] vars = true ∧
    bodyTy O P gt ps b tys c = some (erase u)

/-- What `closure_rel` asks of a pure closure that the check accepts, at types of elements `Te` of
the closure's own. -/
def PureEnc (O : Oracle) (N : Names) (S : Sig) (T0 : Nat → Ty) (K : EncCfg) (cs : List Constructor)
    (ss : List ADTSort) (P : Program) (gt : List Inst) (L : List LambdaEntry) (u : Ty)
    (ps : List Param) (b : Expr) (tys : List TypeBinding) (vars : List Binding) : Prop :=
  ∀ c, PureCtx O P gt L u ps b tys vars c →
    gapFree N K (.Lambda ps b) = true ∧
    bagsOk K P gt (env_subst O tys) c (.Lambda ps b) = true ∧
    ∃ Te : Nat → Ty → Prop, TysAt O N S.quant Te T0 tys (encTBs N tys) ∧ Fit N S Te K cs ss gt (env_subst O tys) ∧
    (S.cmpArgs (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
        (.tuple (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps))))))

/-- What the encodings of the closures of a lambda `.Lambda ps b` of the entries of `L`, with type
bindings `tys`, give: for an entry `(ps, b, ctx)` of declared types at which the body has the type `u`, an `Encodes`
derivation of the lambda whose context gives the captured variables the kinds of their types in
`entryCtx`, related type bindings, the typing of the arguments, and `QL`. -/
def LamEnc (O : Oracle) (N : Names) (S : Sig) (T0 : Nat → Ty) (K : EncCfg) (P : Program)
    (gt : List Inst) (L : List LambdaEntry)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop)
    (ps : List Param) (b : Expr) (tys : List TypeBinding) : Prop :=
  ∀ ctx (ts : List Ty) (u : Ty), mem_lambda ps b ctx L = true →
    declared_params (program_sorts P) ctx = true →
    erase_all (subst_types (env_subst O tys) (param_types ps)) = erase_all ts →
    type_of P gt (env_subst O tys) (append_params (zip_params (param_ids ps)
      (erase_all (subst_types (env_subst O tys) (param_types ps)))) (entryCtx O tys ctx)) b = some (erase u) →
    ∃ (Te' : Nat → Ty → Prop) (cl ub : Bool) (Γ : Id → Option Kind) (ps' : List Param) (b' : Expr)
      (tys' : List TypeBinding),
      Encodes N S Te' cl Γ (.Lambda ps b) (.Lambda ps' b') (kindOf K (.FunctionType ts u)) ub ∧
      TysAt O N S.quant Te' T0 tys tys' ∧
      (S.cmpArgs (kindsOf K ts) = true →
        ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
          (.tuple (kindsOf K ts))) ∧
      (∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps b) = true →
        ∃ t, ctx_type (entryCtx O tys ctx) x = some t ∧ kindOf K t = kx) ∧
      QL ps b ctx tys ps' b' tys'

/-- What the encodings of values assume beyond `value_checks`, at the type `t` of the value. `Q`
is what the encodings of propositions satisfy besides `Rel`. -/
inductive Ann (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (K : EncCfg) (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (is' : List Interpretation) (eqv : FunctionEquality) (ft : FunctionTypes)
    (gt : List Inst) (L : List LambdaEntry) (Q : Ty → Value → Prop)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop) :
    Ty → Value → Prop where
  | base (t : Ty) (v : Value) (h : base_value t v = true) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL t v
  | tuple (ts : List Ty) (xs : List Value)
      (h : ∀ p ∈ ts.zip xs, Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL p.1 p.2) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (.TupleType ts) (.TupleV xs)
  | adt (s : Id) (tps : List Ty) (c : Id) (vtps : List Ty) (xs : List Value)
      (hn : encTys N vtps = vtps ∨ noBags N vtps = true) (hg : K.gen s = true → noBags N vtps = true)
      (h : ∀ fts, field_types cs ss s tps c = some fts →
        ∀ p ∈ (erase_all fts).zip xs, Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL p.1 p.2) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (.ADTType s tps) (.ADTV c vtps xs)
  /-- Propositions, the values of quantifiers, which `enc` doesn't encode. -/
  | prop (e : Expr) (env : Env)
      (h : ∃ v', Rel O P N R E T0 S .prop (.PropV e env) v' ∧ Q .PropType v') :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL .PropType (.PropV e env)
  | set (u t : Ty) (xs : List Value) (ht : encTy N (erase t) = erase t ∨ noBag N (erase t) = true)
      (h : ∀ x ∈ xs, Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL u x) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (.SetType u) (.SetV t xs)
  | bag (u t : Ty) (xs : List BagEntry) (hok : K.elemOk u = true)
      (ht : erase t = erase (T0 (K.bag (erase u))))
      (h : ∀ x n, BagEntry.BagEntry x n ∈ xs → Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL u x) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (.BagType u) (.BagV t xs)
  | map (k w kt vt : Ty) (xs : List MapEntry) (d : Value)
      (hkt : encTy N (erase kt) = erase kt ∨ noBag N (erase kt) = true)
      (hvt : encTy N (erase vt) = erase vt ∨ noBag N (erase vt) = true)
      (hkk : S.keyTy (fun i T => T = T0 i) (kindOf K k) (erase kt))
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL k a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL w b)
      (hd : Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL w d) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (.MapType k w) (.MapV kt vt xs d)
  | refine (x : Id) (u : Ty) (p : Expr) (v : Value)
      (h : Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL u v) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (.RefinementType x u p) v
  /-- A closure. For a pure body, what `closure_rel` asks; for one of `L`, its encodings (`LamEnc`);
  and for every context with which the check accepts it, those of the captured values. -/
  | closure (ts : List Ty) (u : Ty) (ps : List Param) (b : Expr) (tys : List TypeBinding)
      (vars : List Binding)
      (hpure : PureEnc O N S T0 K cs ss (Pin fs cs ss is' eqv ft) gt L u ps b tys vars)
      (hlam : LamEnc O N S T0 K (Pin fs cs ss is' eqv ft) gt L QL ps b tys)
      (h : ∀ c x v t, PureCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c ∨
          LamCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c →
        lookup_var vars x = .Ok v → ctx_type c x = some t →
        Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (erase t) v) :
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars))

/-- The hooks of `value_rel` for `Q`: in each case of a value, `Q` of the encodings of the parts
and the relation of the whole give `Q` of the whole encoding. -/
structure QHooks (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (K : EncCfg)
    (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (is' : List Interpretation)
    (eqv : FunctionEquality) (ft : FunctionTypes) (gt : List Inst) (L : List LambdaEntry)
    (Q : Ty → Value → Prop)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop) :
    Prop where
  base : ∀ t v v', base_value t v = true →
    value_checks O (Pin fs cs ss is' eqv ft) gt L t v = true →
    Rel O P N R E T0 S (kindOf K t) v v' → Q t v'
  tuple : ∀ ts xs xs', values_check O (Pin fs cs ss is' eqv ft) gt L ts xs = true →
    Rel O P N R E T0 S (.tuple (kindsOf K ts)) (.TupleV xs) (.TupleV xs') →
    (∀ p ∈ ts.zip xs', Q p.1 p.2) → Q (.TupleType ts) (.TupleV xs')
  adt : ∀ s tps c vtps xs fts tps' xs', field_types cs ss s tps c = some fts →
    value_checks O (Pin fs cs ss is' eqv ft) gt L (.ADTType s tps) (.ADTV c vtps xs) = true →
    Rel O P N R E T0 S (kindOf K (.ADTType s tps)) (.ADTV c vtps xs) (.ADTV c tps' xs') →
    (∀ p ∈ (erase_all fts).zip xs', Q p.1 p.2) → Q (.ADTType s tps) (.ADTV c tps' xs')
  set : ∀ u t xs t' xs', value_checks O (Pin fs cs ss is' eqv ft) gt L (.SetType u) (.SetV t xs) = true →
    Rel O P N R E T0 S (kindOf K (.SetType u)) (.SetV t xs) (.SetV t' xs') →
    (∀ x' ∈ xs', Q u x') → Q (.SetType u) (.SetV t' xs')
  bag : ∀ u t xs ys, value_checks O (Pin fs cs ss is' eqv ft) gt L (.BagType u) (.BagV t xs) = true →
    EntriesRel (fun _ y => Q u y) xs ys →
    Rel O P N R E T0 S (kindOf K (.BagType u)) (.BagV t xs)
      (.ADTV N.wrap [encTy N (T0 (K.bag (erase u)))] [encodeEntries N (encTy N (T0 (K.bag (erase u)))) ys]) →
    Q (.BagType u)
      (.ADTV N.wrap [encTy N (T0 (K.bag (erase u)))] [encodeEntries N (encTy N (T0 (K.bag (erase u)))) ys])
  map : ∀ k w kt vt xs d kt' vt' xs' d',
    value_checks O (Pin fs cs ss is' eqv ft) gt L (.MapType k w) (.MapV kt vt xs d) = true →
    Rel O P N R E T0 S (kindOf K (.MapType k w)) (.MapV kt vt xs d) (.MapV kt' vt' xs' d') →
    (∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → Q k a' ∧ Q w b') → Q w d' →
    Q (.MapType k w) (.MapV kt' vt' xs' d')
  refine : ∀ x u p v', Q u v' → Q (.RefinementType x u p) v'
  /-- A closure, which the check accepts with its captured values at the types of `c`, which gives
  those that the closure reads a type; its encoding
  is that of `enc` for a pure body, or one that `QL` describes for an entry of `L`. -/
  closure : ∀ ts u ps b tys vars c ps' b' tys' vars',
    value_checks O (Pin fs cs ss is' eqv ft) gt L (.FunctionType ts u) (.ClosureV ps b (.Env tys vars)) = true →
    ctx_bound c vars = true → captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
    is_type (erase u) (type_of (Pin fs cs ss is' eqv ft) gt (env_subst O tys)
      (append_params (zip_params (param_ids ps) (erase_all (subst_types (env_subst O tys) (param_types ps)))) c) b) = true →
    Rel O P N R E T0 S (kindOf K (.FunctionType ts u)) (.ClosureV ps b (.Env tys vars))
      (.ClosureV ps' b' (.Env tys' vars')) →
    (∀ x v t, lookup_var vars x = .Ok v → ctx_type c x = some t →
      ∃ v', lookup_var vars' x = .Ok v' ∧ Q (erase t) v') →
    (∀ x v', lookup_var vars' x = .Ok v' → occurs_free x (.Lambda ps b) = true → ∃ t, ctx_type c x = some t) →
    ((pure_expr ss b = true ∧ tys = [] ∧ declared_params ss c = true ∧ gapFree N K (.Lambda ps b) = true ∧
        bagsOk K (Pin fs cs ss is' eqv ft) gt (env_subst O tys) c (.Lambda ps b) = true ∧
        ps' = encParams N ps ∧ tys' = encTBs N tys ∧
        b' = encLamBody N K (Pin fs cs ss is' eqv ft) gt (env_subst O tys) (bodyCtx (env_subst O tys) c ps) b) ∨
      (declared_params ss (env_subst O tys) = true ∧
        ∃ ctx, mem_lambda ps b ctx L = true ∧ declared_params ss ctx = true ∧
          c = entryCtx O tys ctx ∧ QL ps b ctx tys ps' b' tys')) →
    Q (.FunctionType ts u) (.ClosureV ps' b' (.Env tys' vars'))

/-- The values of bindings, as `g` makes those of each variable. -/
def encVarsBy (g : Id → Value → Value) : List Binding → List Binding
  | [] => []
  | .Binding x v :: rest => .Binding x (g x v) :: encVarsBy g rest

theorem lookup_encVarsBy (g : Id → Value → Value) {x : Id} {v : Value} :
    ∀ {vars : List Binding}, lookup_var vars x = .Ok v → lookup_var (encVarsBy g vars) x = .Ok (g x v)
  | [], h => by simp [lookup_var] at h
  | .Binding y w :: rest, h => by
    simp only [lookup_var, encVarsBy] at h ⊢
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceDIte, Result.Ok.injEq] at h ⊢; rw [h]
    · simp only [hxy, ↓reduceDIte] at h ⊢; exact lookup_encVarsBy g h

theorem lookup_encVarsBy_inv {g : Id → Value → Value} {x : Id} {v' : Value} :
    ∀ {vars : List Binding}, lookup_var (encVarsBy g vars) x = .Ok v' → ∃ v, lookup_var vars x = .Ok v
  | [], h => by simp [encVarsBy, lookup_var] at h
  | .Binding y w :: rest, h => by
    simp only [encVarsBy, lookup_var] at h ⊢
    split at h
    · rename_i hxy; simp [hxy]
    · rename_i hxy; simp only [hxy, ↓reduceDIte]; exact lookup_encVarsBy_inv h

/-- An encoding of `v` that `M` accepts, if there is one. -/
noncomputable def chooseEnc (M : Value → Value → Prop) (v : Value) : Value :=
  open Classical in
  if h : ∃ v', M v v' then h.choose else v

theorem chooseEnc_spec {M : Value → Value → Prop} {v v' : Value} (h : M v v') : M v (chooseEnc M v) := by
  have hex : ∃ v', M v v' := ⟨v', h⟩
  simp only [chooseEnc, hex, ↓reduceDIte]; exact hex.choose_spec

theorem entriesRel_and {Q1 Q2 : Value → Value → Prop} : ∀ {xs ys : List BagEntry},
    EntriesRel (fun x y => Q1 x y ∧ Q2 x y) xs ys → EntriesRel Q1 xs ys ∧ EntriesRel Q2 xs ys
  | _, _, .nil => ⟨.nil, .nil⟩
  | _, _, .cons n h hr => ⟨.cons n h.1 (entriesRel_and hr).1, .cons n h.2 (entriesRel_and hr).2⟩

section Main
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
  {gt : List Inst} {L : List LambdaEntry} {Q : Ty → Value → Prop}
  {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}

/-- A value of a scalar type that checks is valid, and relates to itself. -/
theorem base_rel (htp : ∀ a n, Rel O P N R E T0 S (K.tparam a) (.GenericV a n) (.GenericV a n))
    {t : Ty} {v : Value} (h : base_value t v = true)
    (hc : value_checks O (Pin fs cs ss is' eqv ft) gt L t v = true) :
    ∃ v', Rel O P N R E T0 S (kindOf K t) v v' := by
  cases t <;> cases v <;> simp only [base_value, Bool.false_eq_true] at h <;> simp only [kindOf] <;>
    first
    | exact ⟨_, .int _⟩
    | exact ⟨_, .bool _⟩
    | exact ⟨_, .prim _ _ rfl⟩
    | (cases of_decide_eq_true h; exact ⟨_, htp _ _⟩)
    | (simp only [value_checks, Bool.and_eq_true] at hc
       have hr := hc.2
       refine ⟨_, .prim _ _ ?_⟩
       simp only [value_in_range, fp_bits_ok, Bool.and_eq_true, decide_eq_true_eq] at hr
       simp only [Inox.Prim.PrimC.has, decide_eq_true_eq]
       first
       | exact hr
       | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          first | exact ⟨rfl, rfl, hr.2⟩ | exact ⟨rfl, rfl, by simpa [fp_format] using hr.1.1, hr.1.2, hr.2⟩))

theorem tuple_rel : ∀ {ts : List Ty} {xs : List Value}, ts.length = xs.length →
    (∀ p ∈ ts.zip xs, ∃ v', Rel O P N R E T0 S (kindOf K p.1) p.2 v' ∧ Q p.1 v') →
    ∃ xs', Rel O P N R E T0 S (.tuple (kindsOf K ts)) (.TupleV xs) (.TupleV xs') ∧
      ∀ p ∈ ts.zip xs', Q p.1 p.2
  | [], [], _, _ => ⟨[], .tupleNil, by simp⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, x :: xs, hl, h => by
    obtain ⟨x', hx, hq⟩ := h (t, x) (by simp)
    obtain ⟨xs', hxs, hqs⟩ := tuple_rel (ts := ts) (xs := xs) (by simpa using hl)
      fun p hp => h p (by simp [hp])
    refine ⟨x' :: xs', .tupleCons hx hxs, fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hq
    · exact hqs p hp

theorem mem_zip_right {α β : Type} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    ∀ {y : β}, y ∈ ys → ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _, _, hy => by simp at hy
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y' :: ys, h, y, hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨x, by simp⟩
    · obtain ⟨z, hz⟩ := mem_zip_right (xs := xs) (by simpa using h) hy
      exact ⟨z, by simp [hz]⟩

theorem ctx_bound_lookup {vars : List Binding} {x : Id} {t : Ty} : ∀ {c : List Param},
    ctx_bound c vars = true → ctx_type c x = some t → ∃ v, lookup_var vars x = .Ok v
  | [], _, ht => by simp [ctx_type] at ht
  | .Param y u :: c, hb, ht => by
    simp only [ctx_bound, Bool.and_eq_true] at hb
    simp only [ctx_type] at ht
    by_cases hxy : x = y
    · subst hxy
      split at hb
      · rename_i v hv; exact ⟨v, hv⟩
      · exact absurd hb.1 (by simp)
    · simp only [hxy, ↓reduceDIte] at ht
      exact ctx_bound_lookup hb.2 ht

/-- The values that a context covers, and that the expression reads, have types in it. -/
theorem ctx_covers_lookup {c : List Param} {e : Expr} {x : Id} : ∀ {bs : List Binding} {v : Value},
    ctx_covers c bs e = true → lookup_var bs x = .Ok v → occurs_free x e = true →
    ∃ t, ctx_type c x = some t
  | [], _, _, h, _ => by simp [lookup_var] at h
  | .Binding y w :: bs, v, hc, h, hf => by
    simp only [ctx_covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    simp only [lookup_var] at h
    split at h
    · rename_i hxy; subst hxy
      rcases hc.1 with h0 | h0
      · rw [hf] at h0; cases h0
      · cases ht : ctx_type c x with
        | none => rw [ht] at h0; cases h0
        | some t => exact ⟨t, rfl⟩
    · exact ctx_covers_lookup hc.2 h hf

/-- The encodings of the values that a closure captures, at the types of a context `c`. -/
noncomputable def capEnc (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (K : EncCfg)
    (Q : Ty → Value → Prop) (c : List Param) (x : Id) : Value → Value :=
  chooseEnc fun v v' => Rel O P N R E T0 S (kindOf K (erase ((ctx_type c x).getD .UnitType))) v v' ∧
    Q (erase ((ctx_type c x).getD .UnitType)) v'

/-- Every value that checks has an encoding: a value of the encoded program that relates to it at
the kind of its type, and that `Q` accepts, given the hooks of `Q` and the encodings of the
lambdas of `L`. -/
theorem value_rel (hC : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
      (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
        (substFields (argKinds K s tps) fs).map Prod.snd = kindsOf K fts))
    (hBK : ∀ t, K.elemOk t = true → BagKind S (K.bag (erase t)) (kindOf K t))
    (hKS : ∀ i, S.foElem i = true → KeyEq O (Pin fs cs ss is' eqv ft) (Dom (R i)) (E i))
    (hKP : ∀ i, S.foElem i = true → KeyRel O P (R i) (E i))
    (hkR : ∀ i, S.foElem i = true → ∀ v v', Rel O P N R E T0 S (S.elemKind i) v v' → R i v v')
    (hO : O.Sound) (hnc : ∀ i, S.foElem i = true → ∀ v v', R i v v' → contains_function v = false)
    (htp : ∀ a n, Rel O P N R E T0 S (K.tparam a) (.GenericV a n) (.GenericV a n))
    (hQ : QHooks O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL)
    {t : Ty} {v : Value} (ha : Ann O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL t v)
    (hc : value_checks O (Pin fs cs ss is' eqv ft) gt L t v = true) :
    ∃ v', Rel O P N R E T0 S (kindOf K t) v v' ∧ Q t v' := by
  induction ha with
  | base t v h =>
    obtain ⟨v', hr⟩ := base_rel htp h hc
    exact ⟨v', hr, hQ.base t v v' h hc hr⟩
  | tuple ts xs _ ih =>
    have hc0 := hc
    simp only [value_checks] at hc
    obtain ⟨hl, hcs⟩ := values_check_mem hc
    obtain ⟨xs', hr, hq⟩ := tuple_rel (K := K) (O := O) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
      (S := S) (Q := Q) hl fun p hp => ih p hp (hcs p hp)
    simp only [kindOf]
    exact ⟨_, hr, hQ.tuple ts xs xs' hc hr hq⟩
  | adt s tps c vtps xs hn hg _ ih =>
    have hc0 := hc
    simp only [value_checks] at hc
    cases hft : field_types cs ss s tps c with
    | none => simp [hft] at hc
    | some fts =>
      simp only [hft, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨-, hcs⟩ := hc
      obtain ⟨hl, hcs⟩ := values_check_mem hcs
      obtain ⟨xs', hxs, hq⟩ := tuple_rel (K := K) (O := O) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
        (S := S) (Q := Q) hl fun p hp => ih fts hft p hp (hcs p hp)
      rw [kindsOf_erase] at hxs
      have hcf := hC c s tps fts (ctor_sort_of_field_types hft) hft
      have key : ∃ tps', Rel O P N R E T0 S (kindOf K (.ADTType s tps)) (.ADTV c vtps xs) (.ADTV c tps' xs') := by
        simp only [kindOf]
        cases hgs : K.gen s
        · obtain ⟨fs', hs, hfs⟩ := hcf.1 hgs
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hfs] at hxs
          by_cases he : encTys N vtps = vtps
          · exact ⟨_, .adt hs hxs (.inl ⟨rfl, he⟩)⟩
          · exact ⟨_, .adt hs hxs (.inr ⟨rfl, hn.resolve_left he⟩)⟩
        · obtain ⟨fs', hs, hfs⟩ := hcf.2 hgs
          simp only [↓reduceIte]
          rw [← hfs] at hxs
          exact ⟨_, .app hs hxs rfl (hg hgs)⟩
      obtain ⟨tps', hr⟩ := key
      exact ⟨_, hr, hQ.adt s tps c vtps xs fts tps' xs' hft hc0 hr hq⟩
  | prop e env h => exact h
  | set u t xs ht _ ih =>
    have hc0 := hc
    simp only [value_checks, Bool.and_eq_true] at hc
    have hcs := all_checks_mem hc.2
    obtain ⟨xs', hl, hxs⟩ := list_choose
      (Q := fun x x' => Rel O P N R E T0 S (kindOf K u) x x' ∧ Q u x') xs
      fun x hx => ih x hx (hcs x hx)
    obtain ⟨t', ht'⟩ := tyEnc_ex ht
    have hr : Rel O P N R E T0 S (kindOf K (.SetType u)) (.SetV t xs) (.SetV t' xs') := by
      simp only [kindOf]; exact .set t t' xs xs' hl (fun x y h => (hxs x y h).1) ht'
    refine ⟨_, hr, hQ.set u t xs t' xs' hc0 hr fun x' hx' => ?_⟩
    obtain ⟨x, hx⟩ := mem_zip_right hl hx'
    exact (hxs x x' hx).2
  | bag u t xs hok ht _ ih =>
    have hc0 := hc
    simp only [value_checks, Bool.and_eq_true] at hc
    have hcs := bag_check_mem hc.1.2
    have hdis := hc.2
    simp only [decide_eq_true_eq] at hdis
    have hRel : ∀ x x', Rel O P N R E T0 S (kindOf K u) x x' → R (K.bag (erase u)) x x' := by
      intro x x' hx'
      rcases (hBK u hok).1 with h | h
      · rw [h] at hx'; cases hx'; assumption
      · rw [h] at hx'; exact hkR _ (hBK u hok).2 _ _ hx'
    obtain ⟨ys, hys⟩ := entries_choose (Q := fun x y => R (K.bag (erase u)) x y ∧ Q u y) xs
      fun x n hx => by
        obtain ⟨x', hx', hq⟩ := ih x n hx (hcs x n hx).2
        exact ⟨x', hRel x x' hx', hq⟩
    obtain ⟨hys, hysQ⟩ := entriesRel_and hys
    have hcn : Canon (E (K.bag (erase u))) (Dom (R (K.bag (erase u)))) xs := by
      obtain ⟨fuel, hd⟩ := hdis
      refine canon_of_distinct (fuel := fuel) hO (hKS _ (hBK u hok).2) (fun v ⟨v', hv⟩ => (hnc _ (hBK u hok).2 v v' hv)) ?_ hd
      intro x n hx
      obtain ⟨x', hx', -⟩ := ih x n hx (hcs x n hx).2
      exact ⟨⟨x', hRel x x' hx'⟩, (hcs x n hx).1⟩
    obtain ⟨c, args, he, hcc⟩ := encodeEntries_ctor (N := N) (encTy N (T0 (K.bag (erase u)))) ys
    have henc := enc_entries (N := N) (hKS (K.bag (erase u)) (hBK u hok).2) (hKP (K.bag (erase u)) (hBK u hok).2)
      (encTy N (T0 (K.bag (erase u)))) hys hcn
    have hto := treeOf_entries N (encTy N (T0 (K.bag (erase u)))) (xs := ys) fun y n hy => by
      obtain ⟨x, hx⟩ := entriesRel_mem hys hy
      exact Int.le_of_lt (canon_pos hcn x n hx)
    have hr : Rel O P N R E T0 S (kindOf K (.BagType u)) (.BagV t xs)
        (.ADTV N.wrap [encTy N (T0 (K.bag (erase u)))]
          [encodeEntries N (encTy N (T0 (K.bag (erase u)))) ys]) := by
      rw [he] at henc hto ⊢
      simp only [kindOf]
      exact .bag _ t xs c args hcn henc hcc ht hto (hBK u hok).2
    exact ⟨_, hr, hQ.bag u t xs ys hc0 hysQ hr⟩
  | map k w kt vt xs d hkt hvt hkk _ _ _ ihk ihw ihd =>
    have hc0 := hc
    simp only [value_checks, Bool.and_eq_true] at hc
    have hcs := map_checks_mem hc.2.1
    obtain ⟨xs', hl, hxs⟩ := list_choose
      (Q := fun e e' => match e, e' with
        | MapEntry.MapEntry a b, MapEntry.MapEntry a' b' =>
          (Rel O P N R E T0 S (kindOf K k) a a' ∧ Rel O P N R E T0 S (kindOf K w) b b') ∧
            (Q k a' ∧ Q w b')) xs
      fun e he => by
        obtain ⟨a, b⟩ := e
        obtain ⟨a', ha', qa⟩ := ihk a b he (hcs a b he).1
        obtain ⟨b', hb', qb⟩ := ihw a b he (hcs a b he).2
        exact ⟨MapEntry.MapEntry a' b', ⟨ha', hb'⟩, qa, qb⟩
    obtain ⟨d', hd', qd⟩ := ihd hc.2.2
    obtain ⟨kt', hkt'⟩ := tyEnc_ex hkt
    obtain ⟨vt', hvt'⟩ := tyEnc_ex hvt
    have hr : Rel O P N R E T0 S (kindOf K (.MapType k w)) (.MapV kt vt xs d) (.MapV kt' vt' xs' d') := by
      simp only [kindOf]
      exact .map kt kt' vt vt' xs xs' d d' hl (fun a b a' b' h => (hxs _ _ h).1.1)
        (fun a b a' b' h => (hxs _ _ h).1.2) hd' hkt' hvt' hkk
    refine ⟨_, hr, hQ.map k w kt vt xs d kt' vt' xs' d' hc0 hr (fun a' b' hm => ?_) qd⟩
    obtain ⟨⟨a, b⟩, hx⟩ := mem_zip_right hl hm
    exact (hxs _ _ hx).2
  | refine x u p v _ ih =>
    simp only [value_checks] at hc
    obtain ⟨v', hr, hq⟩ := ih hc
    simp only [kindOf]
    exact ⟨v', hr, hQ.refine x u p v' hq⟩
  | closure ts u ps b tys vars hpure hlam _ ih =>
    have hc0 := hc
    simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hpts, hbr⟩ := hc
    -- the encodings of the captured values at the types of a context of the check
    have hcap : ∀ c, PureCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c ∨
          LamCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c →
        ∀ x t, ctx_type c x = some t →
        ∃ v, lookup_var vars x = .Ok v ∧
          lookup_var (encVarsBy (capEnc O P N R E T0 S K Q c) vars) x = .Ok (capEnc O P N R E T0 S K Q c x v) ∧
          Rel O P N R E T0 S (kindOf K t) v (capEnc O P N R E T0 S K Q c x v) ∧
          Q (erase t) (capEnc O P N R E T0 S K Q c x v) := by
      intro c hcc x t ht
      obtain ⟨hcb, hct⟩ : ctx_bound c vars = true ∧
          captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true :=
        hcc.elim (fun h => ⟨h.2.2.2.1, h.2.2.2.2.1⟩) fun h => ⟨h.2.2.1, h.2.2.2.1⟩
      obtain ⟨v, hl⟩ := ctx_bound_lookup hcb ht
      obtain ⟨v', hr, hq⟩ := ih c x v t hcc hl ht (captured_typed_lookup hct x v t rfl hl ht)
      have hs : Rel O P N R E T0 S (kindOf K (erase t)) v (capEnc O P N R E T0 S K Q c x v) ∧
          Q (erase t) (capEnc O P N R E T0 S K Q c x v) := by
        simp only [capEnc, ht, Option.getD_some]
        exact chooseEnc_spec (M := fun v v' => Rel O P N R E T0 S (kindOf K (erase t)) v v' ∧
          Q (erase t) v') ⟨hr, hq⟩
      refine ⟨v, hl, lookup_encVarsBy _ hl, ?_, hs.2⟩
      rw [← kindOf_erase]; exact hs.1
    have hQc : ∀ c, PureCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c ∨
          LamCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c →
        ∀ x v t, lookup_var vars x = .Ok v → ctx_type c x = some t →
        ∃ v', lookup_var (encVarsBy (capEnc O P N R E T0 S K Q c) vars) x = .Ok v' ∧ Q (erase t) v' := by
      intro c hcc x v t hl ht
      obtain ⟨w, hw, hl', -, hq⟩ := hcap c hcc x t ht
      rw [hl] at hw; cases hw
      exact ⟨_, hl', hq⟩
    have hCov : ∀ c, ctx_covers c vars (.Lambda ps b) = true → ∀ x v',
        lookup_var (encVarsBy (capEnc O P N R E T0 S K Q c) vars) x = .Ok v' →
        occurs_free x (.Lambda ps b) = true → ∃ t, ctx_type c x = some t := fun c hcv x v' hl hf => by
      obtain ⟨v, hv⟩ := lookup_encVarsBy_inv hl
      exact ctx_covers_lookup hcv hv hf
    rcases hbr with ⟨⟨⟨hp, -⟩, htys⟩, c, ⟨⟨⟨hcb, hcv⟩, hd⟩, hct⟩, hty⟩ |
      ⟨ctx, ⟨⟨⟨hm, hdx⟩, hd⟩, ⟨hcb, hcv⟩, hct⟩, hty⟩
    · have htn : tys = [] := by cases tys <;> simp_all [no_type_bindings]
      have hcc : PureCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c :=
        ⟨hp, htn, hd, hcb, hct, is_type_inv hty⟩
      obtain ⟨hg, hbo, Te, hTy, hF, hArg⟩ := hpure c hcc
      have hT : type_of (Pin fs cs ss is' eqv ft) gt (env_subst O tys) c (.Lambda ps b) =
          some (.FunctionType (erase_all (subst_types (env_subst O tys) (param_types ps))) (erase u)) := by
        simp only [type_of, is_type_inv hty]
      have hr := closure_rel hF hT hg hbo hTy hArg fun x t _ ht => by
        obtain ⟨v, hl, hl', hr, -⟩ := hcap c (.inl hcc) x t ht
        exact ⟨v, _, hl, hl', hr⟩
      have hk : kindOf K (.FunctionType (erase_all (subst_types (env_subst O tys) (param_types ps))) (erase u)) =
          kindOf K (.FunctionType ts u) := by
        rw [hpts]; simp only [kindOf, kindsOf_erase, kindOf_erase]
      rw [hk] at hr
      exact ⟨_, hr, hQ.closure ts u ps b tys vars c _ _ _ _ hc0 hcb hct hty hr (hQc c (.inl hcc))
        (hCov c hcv) (.inl ⟨hp, htn, hd, hg, hbo, rfl, rfl, rfl⟩)⟩
    · have hcc : LamCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars (entryCtx O tys ctx) :=
        ⟨⟨ctx, hm, hdx, rfl⟩, hd, hcb, hct, is_type_inv hty⟩
      obtain ⟨Te', cl, ub, Γ, ps', b', tys', he, hTy, hArg, hΓ, hQL⟩ := hlam ctx ts u hm hdx hpts (is_type_inv hty)
      simp only [kindOf] at he
      have hr := lambda_closure_rel (vars := vars)
        (vars' := encVarsBy (capEnc O P N R E T0 S K Q (entryCtx O tys ctx)) vars) he hTy hArg
        fun x kx hx hfree => by
          obtain ⟨t, ht, hk⟩ := hΓ x kx hx hfree
          obtain ⟨v, hl, hl', hr, -⟩ := hcap _ (.inr hcc) x t ht
          exact ⟨v, _, hl, hl', hk ▸ hr⟩
      have hr' : Rel O P N R E T0 S (kindOf K (.FunctionType ts u)) (.ClosureV ps b (.Env tys vars))
          (.ClosureV ps' b' (.Env tys' (encVarsBy (capEnc O P N R E T0 S K Q (entryCtx O tys ctx)) vars))) := by
        simp only [kindOf]; exact hr
      exact ⟨_, hr', hQ.closure ts u ps b tys vars _ _ _ _ _ hc0 hcb hct hty hr' (hQc _ (.inr hcc))
        (hCov _ hcv) (.inr ⟨hd, ctx, hm, hdx, rfl, hQL⟩)⟩

/-- `value_rel` for a value admitted at `t`: an equivalent value checks, under instances that
`instances_ok` accepts, and has an encoding. -/
theorem admitted_rel (hC : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
      (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
        (substFields (argKinds K s tps) fs).map Prod.snd = kindsOf K fts))
    (hBK : ∀ t, K.elemOk t = true → BagKind S (K.bag (erase t)) (kindOf K t))
    (hKS : ∀ i, S.foElem i = true → KeyEq O (Pin fs cs ss is' eqv ft) (Dom (R i)) (E i))
    (hKP : ∀ i, S.foElem i = true → KeyRel O P (R i) (E i))
    (hkR : ∀ i, S.foElem i = true → ∀ v v', Rel O P N R E T0 S (S.elemKind i) v v' → R i v v')
    (hO : O.Sound) (hnc : ∀ i, S.foElem i = true → ∀ v v', R i v v' → contains_function v = false)
    (htp : ∀ a n, Rel O P N R E T0 S (K.tparam a) (.GenericV a n) (.GenericV a n))
    {Q : List Inst → Ty → Value → Prop}
    (hQ : ∀ gt, instances_ok (Pin fs cs ss is' eqv ft) gt gt = true →
      QHooks O P N R E T0 S K fs cs ss is' eqv ft gt (O.lambdas (Pin fs cs ss is' eqv ft)) (Q gt) QL)
    {t : Ty} {v : Value} (hv : admitted O (Pin fs cs ss is' eqv ft) t v = true)
    (ha : ∀ gt w, instances_ok (Pin fs cs ss is' eqv ft) gt gt = true → equiv_value v w = true →
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt (O.lambdas (Pin fs cs ss is' eqv ft)) (Q gt) QL
        (erase t) w) :
    ∃ w gt, equiv_value v w = true ∧ instances_ok (Pin fs cs ss is' eqv ft) gt gt = true ∧
      ∃ w', Rel O P N R E T0 S (kindOf K t) w w' ∧ Q gt (erase t) w' := by
  simp only [admitted, Bool.and_eq_true] at hv
  unfold admissible at hv
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hv
  obtain ⟨⟨w, gt, he, h1, h2⟩, -⟩ := hv
  rw [← kindOf_erase]
  exact ⟨w, gt, he, h1, value_rel hC hBK hKS hKP hkR hO hnc htp (hQ gt h1) (ha gt w h1 he) h2⟩

end Main

end Inox.Encoded
