/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Admissible
public import Inox.Joined.FreeVars
public import Inox.QEquiv
public import Inox.MonoWith
public import Inox.DeclaredErase
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Evaluation gives values of type-checked closures

A value of the type `T` is, for the proofs, one of `TCW` at `T` without its refinements: its
closures, at any depth, have bodies that type check (`tcE`), and capture such values. The
admissible values of `semantics.md` are such values (`tcv_of_admissible`), so the values of the
input are.

Evaluation keeps these values at every type (`tcva_eval`): a type-checked expression, in an
environment of such values, has, where it has a value, such a value of its type. `TCW` doesn't read
the oracle, so this holds with all the answers at once (`eval_with_tcv`, `apply_with_tcv`), where
the typed relation `TR` of an oracle relates values with the answers of that oracle only.

It also keeps what `TCVA` asks beyond the types (`eval_with_tcva`), if the closures that evaluation
makes are as asked (`EvalAdmits`, `LamsOk`): those of lambdas of the expression, of the bodies of
functions and of those of closures that are as asked.

A lambda whose body type checks, capturing such values, is then a function value of its type at
every type (`TCW.clo`): its results at arguments of the types of its parameters are values of the
type of its result (`apply_with_tcv`), and it has one code whatever the values of one class that
it captures (`clo_code`).
-/

namespace Inox.Joined
open Inox.Semantics

/-! ## Elements of the results of the operations on collections -/

section
variable {Ws : Oracle → Prop} {A : Ask} {O : Oracle} {P : Program} {n : Int}

theorem all_set_insert {p : Value → Prop} {xs ys : List Value} {v : Value}
    (h : set_insert O P n xs v = .Ok ys) (hx : ∀ x ∈ xs, p x) (hv : p v) : ∀ y ∈ ys, p y := by
  unfold set_insert at h
  repeat' split at h
  all_goals simp only [Result.Ok.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals first | exact hx | exact List.forall_mem_cons.2 ⟨hv, hx⟩

theorem all_set_insert_all {p : Value → Prop} : ∀ {vs xs ys : List Value},
    set_insert_all O P n xs vs = .Ok ys → (∀ x ∈ xs, p x) → (∀ v ∈ vs, p v) → ∀ y ∈ ys, p y
  | [], _, _, h, hx, _ => by rw [set_insert_all] at h; cases h; exact hx
  | v :: vs, xs, ys, h, hx, hv => by
    rw [set_insert_all] at h
    split at h
    · rename_i zs hz
      exact all_set_insert_all h (all_set_insert hz hx (hv v (.head _)))
        fun w hw => hv w (.tail _ hw)
    all_goals cases h

theorem all_set_filter {p : Value → Prop} {ws : List Value} {keep : Bool} :
    ∀ {xs ys : List Value}, set_filter O P n xs ws keep = .Ok ys → (∀ x ∈ xs, p x) → ∀ y ∈ ys, p y
  | [], _, h, hx => by rw [set_filter] at h; cases h; exact hx
  | x :: xs, ys, h, hx => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
    rw [set_filter] at h
    split at h
    · split at h
      · rename_i zs hz
        have := all_set_filter hz h2
        split at h <;> cases h
        · exact List.forall_mem_cons.2 ⟨h1, this⟩
        · exact this
      all_goals cases h
    all_goals cases h

theorem all_bag_remove {p : BagEntry → Prop} {v : Value} :
    ∀ {xs ys : List BagEntry}, bag_remove O P n xs v = .Ok ys → (∀ x ∈ xs, p x) → ∀ y ∈ ys, p y
  | [], _, h, hx => by rw [bag_remove] at h; cases h; exact hx
  | .BagEntry x k :: xs, ys, h, hx => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
    rw [bag_remove] at h
    split at h
    · split at h
      · exact all_bag_remove h h2
      · split at h
        · rename_i zs hz
          cases h
          exact List.forall_mem_cons.2 ⟨h1, all_bag_remove hz h2⟩
        all_goals cases h
    all_goals cases h

theorem all_bag_set {p : BagEntry → Prop} {v : Value} {k : Int} {xs ys : List BagEntry}
    (h : bag_set O P n xs v k = .Ok ys) (hx : ∀ x ∈ xs, p x) (hv : 0 < k → p (.BagEntry v k)) :
    ∀ y ∈ ys, p y := by
  rw [bag_set] at h
  split at h
  · rename_i zs hz
    have := all_bag_remove hz hx
    split at h <;> cases h
    · next hk => exact List.forall_mem_cons.2 ⟨hv hk, this⟩
    · exact this
  all_goals cases h

/-- `all_bag_set`, of the elements of the entries. -/
theorem all_bag_set_elems {p : Value → Prop} {v : Value} {k : Int} {xs ys : List BagEntry}
    (h : bag_set O P n xs v k = .Ok ys) (hx : ∀ v k, BagEntry.BagEntry v k ∈ xs → p v) (hv : p v) :
    ∀ v k, BagEntry.BagEntry v k ∈ ys → p v := fun _ _ hm =>
  all_bag_set (p := fun | .BagEntry v _ => p v) h (fun | .BagEntry v j, hm => hx v j hm) (fun _ => hv) _ hm

theorem all_bag_add_all {p : Value → Prop} : ∀ {xs acc ys : List BagEntry},
    bag_add_all O P n acc xs = .Ok ys → (∀ v k, BagEntry.BagEntry v k ∈ acc → p v) →
    (∀ v k, BagEntry.BagEntry v k ∈ xs → p v) → ∀ v k, BagEntry.BagEntry v k ∈ ys → p v
  | [], _, _, h, ha, _ => by rw [bag_add_all] at h; cases h; exact ha
  | .BagEntry x k :: xs, acc, ys, h, ha, hx => by
    rw [bag_add_all] at h
    split at h
    · split at h
      · rename_i zs hz
        refine all_bag_add_all h (fun v j hm => ?_) fun v j hm => hx v j (.tail _ hm)
        exact all_bag_set_elems hz ha (hx x k (.head _)) _ _ hm
      all_goals cases h
    all_goals cases h

theorem all_bag_merge {p : Value → Prop} {op : BagOp} {ws : List BagEntry} :
    ∀ {xs acc ys : List BagEntry}, bag_merge O P n op acc xs ws = .Ok ys →
    (∀ v k, BagEntry.BagEntry v k ∈ acc → p v) →
    (∀ v k, BagEntry.BagEntry v k ∈ xs → p v) → ∀ v k, BagEntry.BagEntry v k ∈ ys → p v
  | [], _, _, h, ha, _ => by rw [bag_merge] at h; cases h; exact ha
  | .BagEntry x k :: xs, acc, ys, h, ha, hx => by
    rw [bag_merge] at h
    split at h
    · split at h
      · rename_i zs hz
        refine all_bag_merge h (fun v j hm => ?_) fun v j hm => hx v j (.tail _ hm)
        exact all_bag_set_elems hz ha (hx x k (.head _)) _ _ hm
      all_goals cases h
    all_goals cases h

theorem all_map_remove {p : MapEntry → Prop} {k : Value} :
    ∀ {xs ys : List MapEntry}, map_remove O P n xs k = .Ok ys → (∀ x ∈ xs, p x) → ∀ y ∈ ys, p y
  | [], _, h, hx => by rw [map_remove] at h; cases h; exact hx
  | .MapEntry x w :: xs, ys, h, hx => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
    rw [map_remove] at h
    split at h
    · split at h
      · exact all_map_remove h h2
      · split at h
        · rename_i zs hz
          cases h
          exact List.forall_mem_cons.2 ⟨h1, all_map_remove hz h2⟩
        all_goals cases h
    all_goals cases h

theorem all_map_put {p : MapEntry → Prop} {k v : Value} {xs ys : List MapEntry}
    (h : map_put O P n xs k v = .Ok ys) (hx : ∀ x ∈ xs, p x) (hv : p (.MapEntry k v)) :
    ∀ y ∈ ys, p y := by
  rw [map_put] at h
  split at h
  · rename_i zs hz
    cases h
    exact List.forall_mem_cons.2 ⟨hv, all_map_remove hz hx⟩
  all_goals cases h

theorem all_map_without {p : MapEntry → Prop} {ks : List Value} :
    ∀ {xs ys : List MapEntry}, map_without O P n xs ks = .Ok ys → (∀ x ∈ xs, p x) → ∀ y ∈ ys, p y
  | [], _, h, hx => by rw [map_without] at h; cases h; exact hx
  | .MapEntry x w :: xs, ys, h, hx => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
    rw [map_without] at h
    split at h
    · split at h
      · rename_i zs hz
        have := all_map_without hz h2
        split at h <;> cases h
        · exact this
        · exact List.forall_mem_cons.2 ⟨h1, this⟩
      all_goals cases h
    all_goals cases h

/-- `all_map_put`, of the keys and the values of the entries. -/
theorem all_map_put_kv {p : Value → Value → Prop} {k v : Value} {xs ys : List MapEntry}
    (h : map_put O P n xs k v = .Ok ys) (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → p k w)
    (hv : p k v) : ∀ k w, MapEntry.MapEntry k w ∈ ys → p k w := fun _ _ hm =>
  all_map_put (p := fun | .MapEntry k w => p k w) h (fun | .MapEntry v j, hm => hx v j hm) hv _ hm

/-- `all_map_without`, of the keys and the values of the entries. -/
theorem all_map_without_kv {p : Value → Value → Prop} {ks : List Value} {xs ys : List MapEntry}
    (h : map_without O P n xs ks = .Ok ys) (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → p k w) :
    ∀ k w, MapEntry.MapEntry k w ∈ ys → p k w := fun _ _ hm =>
  all_map_without (p := fun | .MapEntry k w => p k w) h (fun | .MapEntry v j, hm => hx v j hm) _ hm

theorem all_map_get (hO : O.SoundRest) {p : Value → Prop} {k d r : Value} (hd : p d) :
    ∀ {xs : List MapEntry}, O.map_get P n xs k d = .Ok r →
      (∀ k w, MapEntry.MapEntry k w ∈ xs → p w) → p r
  | [], h, _ => by rw [hO.map_get] at h; cases h; exact hd
  | .MapEntry x w :: xs, h, hx => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact hx x _ (.head _)
      · exact all_map_get hO hd h fun k w hm => hx k w (.tail _ hm)
    all_goals cases h

theorem all_map_take (hO : O.SoundRest) {p q : Value → Prop} {d : Value} (hd : q d)
    {xs : List MapEntry} (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → q w) :
    ∀ {ks : List Value} {acc ys : List MapEntry}, map_take O P n acc ks xs d = .Ok ys →
      (∀ k ∈ ks, p k) → (∀ k w, MapEntry.MapEntry k w ∈ acc → p k ∧ q w) →
      ∀ k w, MapEntry.MapEntry k w ∈ ys → p k ∧ q w
  | [], _, _, h, _, ha => by rw [map_take] at h; cases h; exact ha
  | k :: ks, acc, ys, h, hk, ha => by
    rw [map_take] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i zs hz
        refine all_map_take hO hd hx h (fun j hj => hk j (.tail _ hj)) fun j w hm => ?_
        exact all_map_put_kv (p := fun k w => p k ∧ q w) hz ha
          ⟨hk k (.head _), all_map_get hO hd hv hx⟩ _ _ hm
      all_goals cases h
    all_goals cases h

end

/-! ## Values of type-checked closures, element by element -/

section
variable {Ws : Oracle → Prop} {A : Ask} {O : Oracle} {P : Program}

theorem tcve_iff {T : Ty} : ∀ {xs : List Value}, TCVEA A P T xs ↔ ∀ x ∈ xs, TCVA A P T x
  | [] => by constructor <;> intro _; · simp
             · exact .nil
  | x :: xs => by
    constructor
    · intro h
      cases h with
      | cons h t => exact List.forall_mem_cons.2 ⟨h, tcve_iff.1 t⟩
    · intro h
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      exact .cons h1 (tcve_iff.2 h2)

theorem tcvba_iff {T : Ty} : ∀ {xs : List BagEntry},
    TCVBA A P T xs ↔ ∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x
  | [] => by constructor <;> intro _; · simp
             · exact .nil
  | .BagEntry x k :: xs => by
    constructor
    · intro h y j hm
      cases h with
      | cons h t =>
        cases hm with
        | head => exact h
        | tail _ hm => exact tcvba_iff.1 t y j hm
    · intro h
      exact .cons (h _ _ (.head _))
        (tcvba_iff.2 fun y j hy => h y j (.tail _ hy))

theorem tcvb_iff {T : Ty} {xs : List BagEntry} :
    TCWB O P T xs ↔ ∀ x k, BagEntry.BagEntry x k ∈ xs → TCW O P T x := tcvba_iff

theorem tcvm_iff {K V : Ty} : ∀ {xs : List MapEntry},
    TCVMA A P K V xs ↔ ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w
  | [] => by constructor <;> intro _; · simp
             · exact .nil
  | .MapEntry x k :: xs => by
    constructor
    · intro h y j hm
      cases h with
      | cons h hv t =>
        cases hm with
        | head => exact ⟨h, hv⟩
        | tail _ hm => exact tcvm_iff.1 t y j hm
    · intro h
      exact .cons (h _ _ (.head _)).1 (h _ _ (.head _)).2
        (tcvm_iff.2 fun y j hy => h y j (.tail _ hy))

theorem tcvl_all {T : Ty} : ∀ {As : List Ty} {xs : List Value}, TCVLA A P (erase_all As) xs →
    As.all (fun A => ebeq A T) = true → ∀ x ∈ xs, TCVA A P (erase T) x
  | [], _, .nil, _ => fun _ h => by cases h
  | A :: As, _ :: _, .cons h t, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    have := ebeq_sound hA.1
    subst this
    exact List.forall_mem_cons.2 ⟨h, tcvl_all t hA.2⟩

theorem tcvl_nth : ∀ {Ts : List Ty} {xs : List Value} {i : Int} {T : Ty} {v : Value},
    TCVLA A P Ts xs → 1 ≤ i → Ts[(i - 1).toNat]? = some T → nth xs i = .Ok v → TCVA A P T v
  | _, _, _, _, _, .nil, _, _, hn => by simp [nth] at hn
  | _ :: Ts, _ :: xs, i, T, v, .cons h t, hi, hT, hn => by
    rw [nth] at hn
    split at hn
    · rename_i h1
      subst h1; cases hn
      simp at hT; subst hT; exact h
    · rename_i h1
      refine tcvl_nth t (i := i - 1) (by omega) ?_ hn
      have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
      rwa [this, List.getElem?_cons_succ] at hT

theorem tcv_select {sub : Ty → Ty} {sel : Id} : ∀ {fs : List Param} {Fs : List Ty}
    {xs : List Value} {v : Value},
    TCVLA A P Fs xs → Fs = (param_types fs).map sub → select_field fs xs sel = .Ok v →
    ∃ T0, pTyOf sel fs = some T0 ∧ TCVA A P (sub T0) v
  | [], _, _, _, _, _, h => by simp [select_field] at h
  | .Param f T :: fs, Fs, xs, v, hx, hF, h => by
    simp only [param_types, List.map_cons] at hF
    subst hF
    cases hx with
    | cons ha t =>
      by_cases hf : f = sel
      · simp only [select_field, hf, dite_true, Result.Ok.injEq] at h
        subst h hf
        exact ⟨T, by simp [pTyOf], ha⟩
      · simp only [select_field, hf, dite_false] at h
        obtain ⟨T0, h2, h3⟩ := tcv_select t rfl h
        exact ⟨T0, by simp [pTyOf, hf, h2], h3⟩

/-- A value related to another at a scalar type is of `TCW` there. -/
theorem tcv_of_tr_scalar {T : Ty} (hs : scalarTy T = true) {v w : Value}
    (h : TR Ws P (erase T) v w) : TCVA A P (erase T) v := by
  have hv := tr_valTy h
  refine .base ?_
  cases T <;> simp [scalarTy] at hs <;> simpa [erase, valTy] using hv

/-- `CtxVA`, of `TCW`. -/
abbrev CtxW (O : Oracle) (P : Program) : List (Id × Ty) → List Binding → Prop := CtxVA (.none O) P

theorem ctxV_nil {vs : List Binding} : CtxVA A P [] vs := fun x T a h => by simp [ibVarTy] at h

theorem ctxV_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxVA A P Γ vs) (y : Id) {T : Ty}
    {a : Value} (ha : TCVA A P (erase T) a) : CtxVA A P ((y, T) :: Γ) (.Binding y a :: vs) := by
  intro x U w hx hw
  by_cases hxy : x = y
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hx
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hw
    subst hx hw; exact ha
  · simp only [ibVarTy, hxy, ite_false] at hx
    simp only [lookup_var, hxy, dite_false] at hw
    exact h x U w hx hw

theorem ctxV_bind {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxVA A P Γ vs) :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
      TCVLA A P (erase_all Ts) xs → bind_all ids xs = .Ok bs →
      CtxVA A P (ids.zip Ts ++ Γ) (append_env bs vs)
  | [], Ts, xs, bs, hx, hb => by
    cases xs with
    | nil => rw [bind_all] at hb; cases hb; simpa [append_env] using h
    | cons => simp [bind_all] at hb
  | y :: ids, [], xs, bs, hx, hb => by cases hx; simp [bind_all] at hb
  | y :: ids, T :: Ts, xs, bs, hx, hb => by
    rw [erase_all_cons] at hx
    cases hx with
    | cons ha t =>
      rw [bind_all] at hb
      split at hb
      · rename_i cs hc
        cases hb
        exact ctxV_cons (ctxV_bind h t hc) y ha
      all_goals cases hb

theorem ctxV_trim {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxVA A P Γ vs) (e : Expr) :
    CtxVA A P Γ (sort_bindings (trim_vars e [] vs)) := fun x T a hx hw =>
  h x T a hx (lookup_trim_ok hw).2

theorem tcv_tuple {Ts : List Ty} {v : Value} (h : TCVA A P (.TupleType Ts) v) :
    ∃ xs, v = .TupleV xs ∧ TCVLA A P Ts xs := by
  cases h with
  | base h => simp [baseV] at h
  | tuple h => exact ⟨_, rfl, h⟩

theorem tcv_adt {s : Id} {tps : List Ty} {v : Value} (h : TCVA A P (.ADTType s tps) v) :
    ∃ c xs Fs, v = .ADTV c tps xs ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      TCVLA A P (erase_all Fs) xs := by
  cases h with
  | base h => simp [baseV] at h
  | adt hF h _ hta => subst hta; exact ⟨_, _, _, rfl, hF, h⟩

theorem tcva_set {T : Ty} {v : Value} (h : TCVA A P (.SetType T) v) :
    ∃ t xs, v = .SetV t xs ∧ (∀ x ∈ xs, TCVA A P T x) ∧ storedOk T t xs = true ∧
      A (.SetType T) (.SetV t xs) := by
  cases h with
  | base h => simp [baseV] at h
  | set h hok => exact ⟨_, _, rfl, tcve_iff.1 h, hok, Asked.out⟩

theorem tcv_set {T : Ty} {v : Value} (h : TCVA A P (.SetType T) v) :
    ∃ t xs, v = .SetV t xs ∧ (∀ x ∈ xs, TCVA A P T x) ∧ storedOk T t xs = true :=
  let ⟨t, xs, h1, h2, h3, _⟩ := tcva_set h
  ⟨t, xs, h1, h2, h3⟩

theorem tcva_bag {T : Ty} {v : Value} (h : TCVA A P (.BagType T) v) :
    ∃ t xs, v = .BagV t xs ∧ (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) ∧
      erase t = erase T ∧ A (.BagType T) (.BagV t xs) := by
  cases h with
  | base h => simp [baseV] at h
  | bag h ht => exact ⟨_, _, rfl, tcvba_iff.1 h, ht, Asked.out⟩

theorem tcv_bag {T : Ty} {v : Value} (h : TCVA A P (.BagType T) v) :
    ∃ t xs, v = .BagV t xs ∧ (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) ∧ erase t = erase T :=
  let ⟨t, xs, h1, h2, h3, _⟩ := tcva_bag h
  ⟨t, xs, h1, h2, h3⟩

theorem tcva_map {K V : Ty} {v : Value} (h : TCVA A P (.MapType K V) v) :
    ∃ k t xs d, v = .MapV k t xs d ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) ∧ TCVA A P V d ∧
      (storedOk K k (map_keys xs) = true ∧ erase t = erase V) ∧ A (.MapType K V) (.MapV k t xs d) := by
  cases h with
  | base h => simp [baseV] at h
  | map h hd hok => exact ⟨_, _, _, _, rfl, tcvm_iff.1 h, hd, hok, Asked.out⟩

theorem tcv_map {K V : Ty} {v : Value} (h : TCVA A P (.MapType K V) v) :
    ∃ k t xs d, v = .MapV k t xs d ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) ∧ TCVA A P V d ∧
      storedOk K k (map_keys xs) = true ∧ erase t = erase V :=
  let ⟨k, t, xs, d, h1, h2, h3, h4, _⟩ := tcva_map h
  ⟨k, t, xs, d, h1, h2, h3, h4⟩

/-- What `A` asks holds of the data values that evaluation makes, whose invariants it checks, of the
empty collections, and of the results of each operation on collections of which it holds. -/
class CollsOk (A : Ask) (O : Oracle) (P : Program) : Prop where
  adt : ∀ {s : Id} {tps : List Ty} {c : Id} {xs : List Value} {Fs : List Ty},
    (∃ n E us, construct O P true n E c us xs = .Ok (.ADTV c tps xs)) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs → TCVLA A P (erase_all Fs) xs →
    (sortEq (pSs P) s = true → EqEv P s tps Fs) → A (.ADTType s tps) (.ADTV c tps xs)
  setNil : ∀ T t, A (.SetType T) (.SetV t [])
  setInsert : ∀ {T t : Ty} {n : Int} {xs ys : List Value} {v : Value}, (∀ x ∈ xs, TCVA A P T x) →
    A (.SetType T) (.SetV t xs) → TCVA A P T v → set_insert O P n xs v = .Ok ys →
      A (.SetType T) (.SetV t ys)
  setFilter : ∀ {T t : Ty} {n : Int} {xs ws ys : List Value} {keep : Bool}, (∀ x ∈ xs, TCVA A P T x) →
    A (.SetType T) (.SetV t xs) → set_filter O P n xs ws keep = .Ok ys → A (.SetType T) (.SetV t ys)
  bagNil : ∀ {T t : Ty}, eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true →
    A (.BagType T) (.BagV t [])
  bagSet : ∀ {T t : Ty} {n k : Int} {xs ys : List BagEntry} {v : Value},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) → A (.BagType T) (.BagV t xs) →
      TCVA A P T v → bag_set O P n xs v k = .Ok ys → A (.BagType T) (.BagV t ys)
  mapNil : ∀ K V k t d, A (.MapType K V) (.MapV k t [] d)
  mapPut : ∀ {K V k t : Ty} {n : Int} {xs ys : List MapEntry} {d x w : Value},
    (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x ∧ TCVA A P V w) →
      A (.MapType K V) (.MapV k t xs d) → TCVA A P K x → TCVA A P V w →
        map_put O P n xs x w = .Ok ys → A (.MapType K V) (.MapV k t ys d)
  mapWithout : ∀ {K V k t : Ty} {n : Int} {xs ys : List MapEntry} {ks : List Value} {d : Value},
    (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x ∧ TCVA A P V w) →
      A (.MapType K V) (.MapV k t xs d) → map_without O P n xs ks = .Ok ys →
        A (.MapType K V) (.MapV k t ys d)

section
variable [CollsOk A O P] {n : Int}

theorem ask_insert_all {T t : Ty} : ∀ {vs xs ys : List Value}, set_insert_all O P n xs vs = .Ok ys →
    (∀ x ∈ xs, TCVA A P T x) → A (.SetType T) (.SetV t xs) → (∀ v ∈ vs, TCVA A P T v) →
      A (.SetType T) (.SetV t ys)
  | [], _, _, h, _, ha, _ => by rw [set_insert_all] at h; cases h; exact ha
  | v :: vs, xs, ys, h, hx, ha, hv => by
    rw [set_insert_all] at h
    split at h
    · rename_i zs hz
      exact ask_insert_all h (all_set_insert hz hx (hv v (.head _)))
        (CollsOk.setInsert hx ha (hv v (.head _)) hz) fun w hw => hv w (.tail _ hw)
    all_goals cases h

theorem ask_bag_add_all {T t : Ty} : ∀ {xs acc ys : List BagEntry}, bag_add_all O P n acc xs = .Ok ys →
    (∀ v k, BagEntry.BagEntry v k ∈ acc → TCVA A P T v) → A (.BagType T) (.BagV t acc) →
    (∀ v k, BagEntry.BagEntry v k ∈ xs → TCVA A P T v) → A (.BagType T) (.BagV t ys)
  | [], _, _, h, _, ha, _ => by rw [bag_add_all] at h; cases h; exact ha
  | .BagEntry x k :: xs, acc, ys, h, hc, ha, hx => by
    rw [bag_add_all] at h
    split at h
    · split at h
      · rename_i zs hz
        exact ask_bag_add_all h (all_bag_set_elems hz hc (hx x k (.head _)))
          (CollsOk.bagSet hc ha (hx x k (.head _)) hz) fun v j hm => hx v j (.tail _ hm)
      all_goals cases h
    all_goals cases h

theorem ask_bag_merge {T t : Ty} {op : BagOp} {ws : List BagEntry} : ∀ {xs acc ys : List BagEntry},
    bag_merge O P n op acc xs ws = .Ok ys →
    (∀ v k, BagEntry.BagEntry v k ∈ acc → TCVA A P T v) → A (.BagType T) (.BagV t acc) →
    (∀ v k, BagEntry.BagEntry v k ∈ xs → TCVA A P T v) → A (.BagType T) (.BagV t ys)
  | [], _, _, h, _, ha, _ => by rw [bag_merge] at h; cases h; exact ha
  | .BagEntry x k :: xs, acc, ys, h, hc, ha, hx => by
    rw [bag_merge] at h
    split at h
    · split at h
      · rename_i zs hz
        exact ask_bag_merge h (all_bag_set_elems hz hc (hx x k (.head _)))
          (CollsOk.bagSet hc ha (hx x k (.head _)) hz) fun v j hm => hx v j (.tail _ hm)
      all_goals cases h
    all_goals cases h

theorem ask_map_take (hO : O.SoundRest) {K V k t : Ty} {d d' : Value} (hd : TCVA A P V d)
    {xs : List MapEntry} (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P V w) :
    ∀ {ks : List Value} {acc ys : List MapEntry}, map_take O P n acc ks xs d = .Ok ys →
      (∀ k ∈ ks, TCVA A P K k) →
      (∀ k w, MapEntry.MapEntry k w ∈ acc → TCVA A P K k ∧ TCVA A P V w) →
      A (.MapType K V) (.MapV k t acc d') → A (.MapType K V) (.MapV k t ys d')
  | [], _, _, h, _, _, ha => by rw [map_take] at h; cases h; exact ha
  | j :: ks, acc, ys, h, hk, hc, ha => by
    rw [map_take] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i zs hz
        have hw := all_map_get hO hd hv hx
        exact ask_map_take hO hd hx h (fun j hj => hk j (.tail _ hj))
          (all_map_put_kv (p := fun k w => TCVA A P K k ∧ TCVA A P V w) hz hc ⟨hk j (.head _), hw⟩)
          (CollsOk.mapPut hc ha (hk j (.head _)) hw hz)
      all_goals cases h
    all_goals cases h

end

theorem eval_set_ok {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_set O P true n env e = .Ok v) : eval O P true n env e = .Ok v := by
  rw [eval_set] at h
  split at h
  · rename_i w hw
    split at h
    · cases h; exact hw
    · cases h
  all_goals cases h

theorem eval_bag_ok {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_bag O P true n env e = .Ok v) : eval O P true n env e = .Ok v := by
  rw [eval_bag] at h
  split at h
  · rename_i w hw
    split at h
    · cases h; exact hw
    · cases h
  all_goals cases h

/-! ## Evaluation -/

theorem mem_pairs {es : List ExprPair} {k c a : Expr} (hm : ExprPair.ExprPair k c ∈ es)
    (ha : a ∈ [k, c]) : a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) :=
  List.mem_flatMap.2 ⟨_, hm, ha⟩

/-! ## The type bindings -/

/-- `TysOk`, unless nothing is asked of closures. -/
def TysInv (A : Ask) (P : Program) (σ : List (Id × Ty)) (tys : List TypeBinding) : Prop :=
  (∀ Ts R f, A (.FunctionType Ts R) f) ∨ TysOk P σ tys

/-- A call at the type arguments `ts`, resolved in `tenv` from `tps0`, keeps `TysOk`. -/
theorem tysOk_bind {tparams : List Id} {ts tps0 : List Ty} {tenv : List TypeBinding}
    (hlen : tparams.length = ts.length)
    (h : erase_all (Intended.resolveA tenv tps0) = erase_all ts)
    (hd : declared_types (pSs P) ts = true) :
    TysOk P (tparams.zip ts) (bind_types tparams tps0 tenv) := by
  refine ⟨fun hz => ?_, ?_⟩
  · cases tparams with
    | nil => rfl
    | cons => cases ts with
      | nil => simp at hlen
      | cons => simp at hz
  · clear hlen
    induction tparams generalizing ts tps0 with
    | nil => intro x u uenv hm; simp [bind_types] at hm
    | cons y tparams ih =>
      cases tps0 with
      | nil => intro x u uenv hm; simp [bind_types] at hm
      | cons t tps0 =>
        cases ts with
        | nil => simp [Intended.resolveA, erase_all] at h
        | cons t' ts =>
          simp only [Intended.resolveA, erase_all, List.cons.injEq] at h
          simp only [declared_types, Bool.and_eq_true] at hd
          intro x u uenv hm
          simp only [bind_types, List.mem_cons, TypeBinding.TypeBinding.injEq] at hm
          rcases hm with ⟨-, rfl, rfl⟩ | hm
          · rw [h.1]; exact declared_erase _ _ hd.1
          · exact ih h.2 hd.2 x u uenv hm

/-- The semantics admits the closures that evaluation makes: in the bodies of the closures that it
admits, applied to values of the types of their parameters, and in those of the functions of the
program. -/
class EvalLams (A : Ask) (P : Program) : Prop where
  apply : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} {tys : List TypeBinding} {vs : List Binding} {U : Ty}, GTOk P GT →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U →
    CtxBound Γ vs (.Lambda ps b) → CtxVA A P Γ vs → TyAgree σ tys →
    CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs)) →
    LamsAt A P GT σ Γ tys vs ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b
  call : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ q ∈ GT, ∀ g,
    q.1 = .DefinedFun g → ∀ nm tparams ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
        LamsOk A P GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body

/-- `EvalLams`, and in the bodies of the interpretations of the uninterpreted functions of the
program. -/
class EvalAdmits (A : Ask) (P : Program) : Prop extends EvalLams A P where
  interp : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ q ∈ GT, ∀ f,
    q.1 = .UninterpretedFun f → ∀ f' us ps pts r body,
      lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
        LamsOk A P GT [] (ps.zip q.2.2.1) body

/-- Evaluation with the fuel `n` gives type-checked expressions, in environments of values of
type-checked closures, such values of their types. -/
def TcvHA (A : Ask) (O : Oracle) (P : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs Γ0 vs0, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys →
    ∀ v, eval O P true n (.Env tys vs) e = .Ok v → TCVA A P (erase T) v

/-- `LamsOk` at a lambda, with `TysInv`. -/
theorem LamsOk.at {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)}
    {e : Expr} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding} {vs : List Binding}
    (h : LamsOk A P GT σ Γ e) (hm : LamIn P GT σ Γ e Δ ps b)
    (hU : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Δ) b = some U)
    (hag : TyAgree σ tys) (hT : TysInv A P σ tys) (hB : CtxBound Δ vs (.Lambda ps b))
    (hV : CtxVA A P Δ vs) :
    CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
        (.ClosureV ps b (.Env tys vs)) := by
  rcases hT with hall | hT
  · exact .inl (hall _ _ _)
  · exact h.lams Δ ps b hm U hU tys vs hag hT hB hV

/-- `LamsAt` at a lambda. -/
theorem LamsAt.at {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ Δ : List (Id × Ty)}
    {e : Expr} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding} {vs0 vs : List Binding}
    (h : LamsAt A P GT σ Γ0 tys vs0 Γ e) (hm : LamIn P GT σ Γ e Δ ps b)
    (hU : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Δ) b = some U)
    (hag : TyAgree σ tys) (hB : CtxBound Δ vs (.Lambda ps b))
    (hV : CtxVA A P Δ vs) (hR : RootAt Γ0 vs0 Δ vs (.Lambda ps b)) :
    CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
        (.ClosureV ps b (.Env tys vs)) :=
  h.lams Δ ps b hm U hU hag vs hB hV hR

theorem LamsAt.kid {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs0 : List Binding} {e a : Expr}
    (h : LamsAt A P GT σ Γ0 tys vs0 Γ e) (ha : a ∈ valKids e) : LamsAt A P GT σ Γ0 tys vs0 Γ a :=
  ⟨fun Δ ps b hm => h.lams Δ ps b (.kid ha hm), fun Δ p hp => h.asms Δ p (.kid ha hp)⟩

/-- What a lambda that the evaluation of `e` comes to assumes, `e` does. -/
theorem AsmOf.of_lam {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ Θ : List (Id × Ty)} {e : Expr}
    {ps : List Param} {b p : Expr} (h : AsmOf P GT σ Δ (.Lambda ps b) Θ p) (hm : LamIn P GT σ Γ e Δ ps b) :
    AsmOf P GT σ Γ e Θ p := by
  induction hm with
  | lam => exact h
  | kid ha _ ih => exact .kid ha (ih h)
  | letV ha _ ih => exact .letV ha (ih h)
  | letA _ ih => exact .letA (ih h)

theorem LamsAt.lam {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ Δ : List (Id × Ty)}
    {tys : List TypeBinding} {vs0 : List Binding} {e : Expr} {ps : List Param} {b : Expr}
    (h : LamsAt A P GT σ Γ0 tys vs0 Γ e) (hm : LamIn P GT σ Γ e Δ ps b) :
    LamsAt A P GT σ Γ0 tys vs0 Δ (.Lambda ps b) :=
  ⟨fun Δ' ps' b' hm' => by
    cases hm' with
    | lam => exact h.lams _ _ _ hm
    | kid ha => simp [valKids] at ha, fun Δ p hp => h.asms Δ p (hp.of_lam hm)⟩

theorem LamsAt.letA {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs0 : List Binding} {y : Id} {a c : Expr}
    (h : LamsAt A P GT σ Γ0 tys vs0 Γ (.Let y a c)) : LamsAt A P GT σ Γ0 tys vs0 Γ a :=
  ⟨fun Δ ps b hm => h.lams Δ ps b (.letA hm), fun Δ p hp => h.asms Δ p (.letA hp)⟩

theorem LamsAt.letV {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs0 : List Binding} {y : Id} {a c : Expr} {U : Ty}
    (h : LamsAt A P GT σ Γ0 tys vs0 Γ (.Let y a c)) (hU : tcE (pCs P) (pSs P) GT σ Γ a = some U) :
    LamsAt A P GT σ Γ0 tys vs0 ((y, U) :: Γ) c :=
  ⟨fun Δ ps b hm => h.lams Δ ps b (.letV hU hm), fun Δ p hp => h.asms Δ p (.letV hU hp)⟩

theorem LamsOk.kid {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e a : Expr}
    (h : LamsOk A P GT σ Γ e) (ha : a ∈ valKids e) : LamsOk A P GT σ Γ a :=
  ⟨fun Δ ps b hm => h.lams Δ ps b (.kid ha hm), fun Δ p hp => h.asms Δ p (.kid ha hp)⟩

theorem partsOkE_iff {Q : Parts} {tc : List (Id × Ty) → Expr → Option Ty} {Γ : List (Id × Ty)} :
    ∀ {es : List ExprPair}, partsOkE Q tc Γ es = true ↔
      ∀ a ∈ es.flatMap (fun | .ExprPair a b => [a, b]), partsOk Q tc Γ a = true
  | [] => by simp [partsOkE]
  | .ExprPair a b :: es => by simp [partsOkE, partsOkE_iff (es := es), or_imp, forall_and, and_assoc]

theorem partsOkL_iff {Q : Parts} {tc : List (Id × Ty) → Expr → Option Ty} {Γ : List (Id × Ty)} :
    ∀ {es : List Expr}, partsOkL Q tc Γ es = true ↔ ∀ a ∈ es, partsOk Q tc Γ a = true
  | [] => by simp [partsOkL]
  | a :: es => by simp [partsOkL, partsOkL_iff (es := es)]

theorem partsOk_kid {Q : Parts} {tc : List (Id × Ty) → Expr → Option Ty} {Γ : List (Id × Ty)}
    {e a : Expr} (h : partsOk Q tc Γ e = true) (ha : a ∈ valKids e) : partsOk Q tc Γ a = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [partsOk, Bool.and_eq_true, partsOkL_iff, partsOkE_iff] at h <;>
    first
    | exact h _ ha
    | exact h.2 _ ha
    | (rcases ha with rfl | ha
       · exact h.1
       · exact h.2 _ ha)
    | (rcases ha with rfl | ha
       · exact h.2
       · exact h.1 _ ha)
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp only [h])

/-- The lambdas that the evaluation of an expression of the parts `Q` comes to are of `Q`. -/
theorem partsOk_lam {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {Q : Parts}
    {Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true → Q.lam Δ ps b = true := by
  induction h with
  | lam => intro h; simpa only [partsOk] using h
  | kid ha _ ih => exact fun h => ih (partsOk_kid h ha)
  | letV ha _ ih =>
    intro h
    simp only [partsOk, ha, Bool.and_eq_true] at h
    exact ih h.2
  | letA _ ih =>
    intro h
    simp only [partsOk, Bool.and_eq_true] at h
    exact ih h.1

/-- What the evaluation of an expression of the parts `Q` assumes is of `Q`, or in a lambda of `Q`. -/
theorem partsOk_asm {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {Q : Parts}
    {Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) :
    partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true → Q.asm Δ p = true ∨
      ∃ Θ ps b, Q.lam Θ ps b = true ∧ AsmOf P GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Θ) b Δ p := by
  induction h with
  | here => intro h; simp only [partsOk, Bool.and_eq_true] at h; exact .inl h.1
  | kid ha _ ih => exact fun h => ih (partsOk_kid h ha)
  | letV ha _ ih =>
    intro h
    simp only [partsOk, ha, Bool.and_eq_true] at h
    exact ih h.2
  | letA _ ih =>
    intro h
    simp only [partsOk, Bool.and_eq_true] at h
    exact ih h.1
  | lam hb _ => exact fun h => .inr ⟨_, _, _, by simpa only [partsOk] using h, hb⟩

set_option hygiene false in
macro "kid_ok" : tactic => `(tactic|
  exact ih _ (by omega) _ (fun Δ ps b hm => h Δ ps b (.kid (by simp [valKids]) hm))
    fun Δ p hm => hA Δ p (.kid (by simp [valKids]) hm))

/-- An expression whose evaluation comes to lambdas and assumptions of `Q` alone is of `Q`, if `Q` has all else. -/
theorem partsOk_of_lams_asms {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {Q : Parts}
    (hc : ∀ g, Q.call g = true) (hct : ∀ c, Q.ctor c = true) (hp : Q.prop = true) (hu : Q.unint = true) :
    ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ Γ,
      (∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → Q.lam Δ ps b = true) →
      (∀ Δ p, AsmOf P GT σ Γ e Δ p → Q.asm Δ p = true) → partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true
  | 0, _, h, _, _, _ => by omega
  | s + 1, e, hs, Γ, h, hA => by
    have ih : ∀ (e : Expr), sizeOf e < s → ∀ Γ,
        (∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → Q.lam Δ ps b = true) →
        (∀ Δ p, AsmOf P GT σ Γ e Δ p → Q.asm Δ p = true) →
        partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true := partsOk_of_lams_asms hc hct hp hu s
    have ihL : ∀ es : List Expr, sizeOf es < s → (∀ a ∈ es, a ∈ valKids e) →
        partsOkL Q (tcE (pCs P) (pSs P) GT σ) Γ es = true := fun es hes hk =>
      partsOkL_iff.2 fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) Γ
        (fun Δ ps b hm => h Δ ps b (.kid (hk a ha) hm)) fun Δ p hm => hA Δ p (.kid (hk a ha) hm)
    have ihE : ∀ es : List ExprPair, sizeOf es < s →
        (∀ a ∈ es.flatMap (fun | .ExprPair a b => [a, b]), a ∈ valKids e) →
        partsOkE Q (tcE (pCs P) (pSs P) GT σ) Γ es = true := fun es hes hk =>
      partsOkE_iff.2 fun a ha => ih a (by
        obtain ⟨⟨c, d⟩, hm, ha'⟩ := List.mem_flatMap.1 ha
        have := List.sizeOf_lt_of_mem hm
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl <;> omega) Γ (fun Δ ps b hm => h Δ ps b (.kid (hk a ha) hm))
          fun Δ p hm => hA Δ p (.kid (hk a ha) hm)
    cases e
    case Lambda ps b => exact h _ _ _ .lam
    case PropAssume p b =>
      simp only [Expr.PropAssume.sizeOf_spec] at hs
      simp only [partsOk, hA Γ p .here, Bool.true_and]
      kid_ok
    case Let y a c =>
      simp only [Expr.Let.sizeOf_spec] at hs
      simp only [partsOk, Bool.and_eq_true]
      refine ⟨ih a (by omega) Γ (fun Δ ps b hm => h Δ ps b (.letA hm)) fun Δ p hm => hA Δ p (.letA hm), ?_⟩
      split
      · exact ih c (by omega) _ (fun Δ ps b hm => h Δ ps b (.letV ‹_› hm)) fun Δ p hm => hA Δ p (.letV ‹_› hm)
      · rw [hu]; rfl
    all_goals
      simp at hs
      simp only [partsOk, hc, hct, hp, hu, Bool.and_eq_true, true_and]
      try (repeat' apply And.intro)
      all_goals first
        | kid_ok
        | exact ihL _ (by omega) fun a ha => by simp [valKids, ha]
        | exact ihE _ (by omega) fun a ha => by
            simp only [valKids]; first | exact ha | exact .tail _ ha

/-- An expression whose evaluation comes to lambdas of `Q` alone is of `Q`, if `Q` has all else. -/
theorem partsOk_of_lams {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {Q : Parts}
    (hc : ∀ g, Q.call g = true) (hct : ∀ c, Q.ctor c = true) (hp : Q.prop = true) (hu : Q.unint = true)
    (ha : ∀ Γ p, Q.asm Γ p = true) (s : Nat) (e : Expr) (hs : sizeOf e < s) (Γ : List (Id × Ty))
    (h : ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → Q.lam Δ ps b = true) :
    partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true :=
  partsOk_of_lams_asms hc hct hp hu s e hs Γ h fun Γ p _ => ha Γ p

section
variable [EvalLams A P] {n : Int} (hpred : 0 < n → TcvHA A O P (n - 1))
include hpred

/-- A closure of a type-checked body, applied to such values of the types of its parameters, has
such values of its result type. -/
theorem tcva_apply {Ts : List Ty} {U : Ty} {f : Value} (hf : TCVA A P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVLA A P Ts xs) {r : Value} (hr : apply O P true n f xs = .Ok r) :
    TCVA A P U r := by
  cases hf with
  | base h => simp [baseV] at h
  | clo GT hGT σ Γ hb hbd hval hag =>
    rename_i ps b tys vs _ hA
    have hA' := hA.out
    rw [apply] at hr
    split at hr
    · cases hr
    · split at hr
      · rename_i bs hbs
        exact hpred (by omega) GT hGT σ _ _ _ _ _ _ _ hb (EvalLams.apply hGT hb hbd hval hag hA')
          (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ (by simp [erase_all_len, Inox.Typing.param_ids_length',
              Inox.QEquiv.param_types_length]) hbs)
          (ctxV_bind (Ts := erase_all _) hval (by rwa [erase_all_erase_all]) hbs)
          (.bind (by simp [erase_all_len, Inox.Typing.param_ids_length',
              Inox.QEquiv.param_types_length]) hbs fun x hx hxb =>
            hbd x (by simp [occurs_free, hx, hxb])) hag r hr
      all_goals cases hr

/-- A call of an instance of `GT` on values of type-checked closures has such values. -/
theorem tcva_call {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs : List Value}
    (hx : TCVLA A P (erase_all Ts) xs)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv))
    (htd : erase_all (Intended.resolveA tenv tps0) = tps)
    {r : Value} (hr : call O P true n g tps0 tenv xs = .Ok r) : TCVA A P (erase U) r := by
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [call] at hr
  split at hr
  · cases hr
  · cases P with
    | Program fs cs ss is eq x =>
      dsimp only at hr
      split at hr
      · rename_i fd hfd
        cases fd with
        | FunDef nm tparams params _ _ body =>
          dsimp only at hr
          split at hr
          · rename_i bs hbs
            obtain ⟨_, _, _, _, _, _, hl, hlen, ⟨-, -, hd, hlt⟩, hok⟩ := hGT.fn hmem hq1
            have hL := EvalLams.call (A := A) hGT q hmem _ hq1 _ _ _ _ _ _ hl
            cases hfd.symm.trans hl
            rw [hqe] at hok hlen hL
            have hE := ctxV_bind (ctxV_nil (vs := [])) hx hbs
            have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
              fun x _ _ => by simp [ibVarTy, lookup_var]
            simp only [append_env_nil, List.append_nil] at hE hB
            have := hpred (by omega) GT hGT _ _ _ (erase U) _ _ [] _ hok (hL.root (.inr (tysOk_bind hlt (by rw [hq2]; exact htd) hd))) rooted_self hE hB
              (tyAgree_zip_erase (by rw [hq2]; exact hag tparams)) r hr
            rwa [erase_erase] at this
          all_goals cases hr
      all_goals cases hr
end

section
variable [EvalAdmits A P] {n : Int} (hpred : 0 < n → TcvHA A O P (n - 1))
include hpred

/-- A call of an instance of `GT` of an uninterpreted function on values of type-checked closures
has such values. -/
theorem tcva_interp {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {f : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInterp GT f tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs : List Value}
    (hx : TCVLA A P (erase_all Ts) xs) (htps : erase_all (O.resolve_all tenv tps0) = tps)
    {r : Value} (hr : callInterp O P true n f tps0 tenv xs = .Ok r) : TCVA A P (erase U) r := by
  unfold findInterp findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [callInterp] at hr
  split at hr
  · cases hr
  · cases P with
    | Program fs cs ss is eq x =>
      dsimp only at hr
      split at hr
      · rename_i f' us params pts0 r0 body hfd
        split at hr
        · rename_i bs hbs
          obtain ⟨-, f'', us', ps', pts', r', body', hfd', hlen, -, hok⟩ := hGT.unint hmem hq1
          have hL := EvalAdmits.interp (A := A) hGT q hmem _ hq1 _ _ _ _ _ _ hfd'
          rw [hq2, ← htps] at hfd'
          simp only [pIs] at hfd'
          rw [hfd] at hfd'
          cases hfd'
          rw [hqe] at hok hlen hL
          have hE := ctxV_bind (ctxV_nil (vs := [])) hx hbs
          have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
            fun x _ _ => by simp [ibVarTy, lookup_var]
          simp only [append_env_nil, List.append_nil] at hE hB
          have := hpred (by omega) GT hGT _ _ _ (erase U) _ _ [] _ hok (hL.root (.inr tysOk_nil)) rooted_self hE hB tyAgree_nil
            r hr
          rwa [erase_erase] at this
        all_goals cases hr
      all_goals cases hr
end

/-- Calls of the instances of uninterpreted functions on values of type-checked closures have such
values, given that evaluation with less fuel keeps them. The interpretations of the functions
need not be type-checked in the same sense: `EvalAdmits` gives it through their bodies. -/
class EvalInterps (A : Ask) (O : Oracle) (P : Program) : Prop where
  interp : ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT → ∀ {f : Id}
    {tps Ts : List Ty} {U : Ty}, findInterp GT f tps = some (Ts, U) → ∀ {n : Int},
    (0 < n → TcvHA A O P (n - 1)) → ∀ (tps0 : List Ty) (tenv : List TypeBinding) {xs : List Value},
    TCVLA A P (erase_all Ts) xs → erase_all (O.resolve_all tenv tps0) = tps →
    ∀ {r : Value}, callInterp O P true n f tps0 tenv xs = .Ok r → TCVA A P (erase U) r

instance [EvalAdmits A P] : EvalInterps A O P where
  interp hGT _ _ _ _ hg _ hpred tps0 tenv _ hx htps _ hr := tcva_interp hpred hGT hg tps0 tenv hx htps hr

theorem tcv_list {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {env : Env}
    {n : Int} : ∀ {es : List Expr} {Ts : List Ty}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T → ∀ v, eval O P true n env a = .Ok v →
      TCVA A P (erase T) v) →
    ∀ {vs : List Value}, eval_list O P true n env es = .Ok vs → TCVLA A P (erase_all Ts) vs
  | [], Ts, h, _, v, hv => by
    rw [tcL] at h; cases h
    rw [eval_list] at hv; cases hv
    exact .nil
  | a :: rest, Ts, h, IH, v, hv => by
    rw [tcL] at h
    split at h
    · rename_i T Us hT hUs
      cases h
      rw [eval_list] at hv
      split at hv
      · rename_i w hw
        split at hv
        · rename_i ws hws
          cases hv
          exact .cons (IH a (.head _) T hT w hw) (tcv_list hUs (fun b hb => IH b (.tail _ hb)) hws)
        all_goals cases hv
      all_goals cases hv
    · cases h

theorem tcv_bag_entries [CollsOk A O P] {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {env : Env} {n : Int} {T t : Ty} : ∀ {es : List ExprPair} {acc ys : List BagEntry},
    eval_bag_entries O P true n env acc es = .Ok ys →
    (∀ x k, BagEntry.BagEntry x k ∈ acc → TCVA A P (erase T) x) →
    A (.BagType (erase T)) (.BagV t acc) →
    tcP (pCs P) (pSs P) GT σ Γ T .IntegerType es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O P true n env a = .Ok v →
        TCVA A P (erase U) v) →
    (∀ x k, BagEntry.BagEntry x k ∈ ys → TCVA A P (erase T) x) ∧
      A (.BagType (erase T)) (.BagV t ys)
  | [], _, _, hv, ha, hA, _, _ => by rw [eval_bag_entries] at hv; cases hv; exact ⟨ha, hA⟩
  | .ExprPair k c :: rest, acc, ys, hv, ha, hA, hP, h => by
    obtain ⟨hk, -, hr⟩ := tcP_cons hP
    rw [eval_bag_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · split at hv
        · rename_i acc2 hacc
          have hw := h k c (.head _) k (.head _) _ hk w hw
          exact tcv_bag_entries hv (all_bag_set_elems hacc ha hw) (CollsOk.bagSet ha hA hw hacc) hr
            fun k' c' hm => h k' c' (.tail _ hm)
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

theorem tcv_map_entries [CollsOk A O P] {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {env : Env} {n : Int} {K V kt vt : Ty} {d : Value} : ∀ {es : List ExprPair} {acc ys : List MapEntry},
    eval_map_entries O P true n env acc es = .Ok ys →
    (∀ k w, MapEntry.MapEntry k w ∈ acc → TCVA A P (erase K) k ∧ TCVA A P (erase V) w) →
    A (.MapType (erase K) (erase V)) (.MapV kt vt acc d) →
    tcP (pCs P) (pSs P) GT σ Γ K V es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O P true n env a = .Ok v →
        TCVA A P (erase U) v) →
    (∀ k w, MapEntry.MapEntry k w ∈ ys → TCVA A P (erase K) k ∧ TCVA A P (erase V) w) ∧
      A (.MapType (erase K) (erase V)) (.MapV kt vt ys d)
  | [], _, _, hv, ha, hA, _, _ => by rw [eval_map_entries] at hv; cases hv; exact ⟨ha, hA⟩
  | .ExprPair k c :: rest, acc, ys, hv, ha, hA, hP, h => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_map_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i u hu
        split at hv
        · rename_i acc2 hacc
          have hw := h k c (.head _) k (.head _) _ hk w hw
          have hu := h k c (.head _) c (.tail _ (.head _)) _ hc u hu
          exact tcv_map_entries hv (all_map_put_kv
              (p := fun k w => TCVA A P (erase K) k ∧ TCVA A P (erase V) w) hacc ha ⟨hw, hu⟩)
            (CollsOk.mapPut ha hA hw hu hacc) hr fun k' c' hm => h k' c' (.tail _ hm)
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

theorem tcv_prop {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxVA A P Γ vs) {e : Expr}
    (hB : CtxBound Γ vs e) (he : ctxVars Γ e = true) (tys : List TypeBinding) :
    TCVA A P .PropType (.PropV e (capture (.Env tys vs) e)) := by
  simp only [capture]
  exact .prop Γ (fun z hz => List.all_eq_true.mp he z hz) hB.trim (ctxV_trim h e)

section
variable [EvalLams A P] [EvalInterps A O P] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P) {n : Int} (hpred : 0 < n → TcvHA A O P (n - 1))
  {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hO hM hpred hGT

theorem tcva_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ σ Γ T tys vs Γ0 vs0,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs →
    CtxVA A P Γ vs → CtxBound Γ vs e →
    TyAgree σ tys →
    ∀ v, eval O P true n (.Env tys vs) e = .Ok v → TCVA A P (erase T) v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs σ Γ T tys vs Γ0 vs0 hok hL hR hE hB hag v hv
    -- the values of scalar types are those that the typed relation gives
    by_cases hsc : scalarTy T = true
    · obtain ⟨w, hw⟩ := tr_typed (Ws := fun _ => True) trivial hO hM hGT hok
        (tenv_of_tcv (O := O) fun x T a hx ha => (hE x T a hx ha).weak) hag hv
      exact tcv_of_tr_scalar hsc hw
    have IH : ∀ a U, sizeOf a < s → tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O P true n (.Env tys vs) a = .Ok v →
        (_ : ∀ x, occurs_free x a = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → (_ : a ∈ valKids e := by simp [valKids]) →
          TCVA A P (erase U) v :=
      fun a U ha hoka v hv hf hk => ih a ha σ Γ U tys vs Γ0 vs0 hoka (hL.kid hk) hR hE (fun x hx => hB x (hf x hx)) hag v hv
    have IHL : ∀ es : List Expr, sizeOf es < s →
        (_ : ∀ x, occurs_free_exprs x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) →
        (_ : ∀ a ∈ es, a ∈ valKids e := by intro a ha; simp [valKids, ha]) → ∀ a ∈ es, ∀ U,
        tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O P true n (.Env tys vs) a = .Ok v → TCVA A P (erase U) v :=
      fun es hes hf hk a ha U hU v hv => IH a U (by have := List.sizeOf_lt_of_mem ha; omega) hU v hv
        (fun x hx => hf x (occurs_free_exprs_of_mem hx ha)) (hk a ha)
    have IHP : ∀ es : List ExprPair, sizeOf es < s →
        (_ : ∀ x, occurs_free_entries x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) →
        (_ : ∀ a ∈ es.flatMap (fun | .ExprPair a b => [a, b]), a ∈ valKids e := by
          intro a ha; simp only [valKids]; first | exact ha | exact .tail _ ha) →
        ∀ k c, ExprPair.ExprPair k c ∈ es →
        ∀ a ∈ [k, c], ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O P true n (.Env tys vs) a = .Ok v → TCVA A P (erase U) v := by
      intro es hes hf hk k c hm a ha U hU v hv
      have hk := hk a (mem_pairs hm ha)
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact IH _ U (by omega) hU v hv (fun x hx => hf x (occurs_free_entries_of_mem (.inl hx) hm)) hk
      · exact IH _ U (by omega) hU v hv (fun x hx => hf x (occurs_free_entries_of_mem (.inr hx) hm)) hk
    cases e <;> (simp at hs) <;> simp only [tcE] at hok
    case Variable x =>
      obtain ⟨T, hok', rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [erase_erase]
      rw [eval] at hv
      exact hE x T v hok' hv
    case Let y a b =>
      split at hok
      · rename_i U hU
        rw [eval] at hv
        split at hv
        · rename_i w hw
          simp only [env_bind] at hv
          have hw' := ih a (by omega) σ Γ U tys vs Γ0 vs0 hU hL.letA hR hE
              (fun x hx => hB x (by simp [occurs_free, hx])) hag w hw
          exact ih b (by omega) σ _ T tys _ Γ0 vs0 hok (hL.letV hU)
            (hR.cons y U w) (ctxV_cons hE y hw')
            (.cons (fun x hxy hx => hB x (by simp [occurs_free, hxy, hx])) U w) hag v hv
        all_goals cases hv
      · cases hok
    case IfExpr c t f =>
      split at hok
      · rw [eval] at hv
        have errv : ∀ x, isError x = true → eval O P true n (.Env tys vs) x = .Ok v → False :=
          fun x hx h => by cases x <;> simp [isError] at hx; rw [eval] at h; cases h
        split at hv
        · rename_i b hb
          split at hok
          · rename_i hte
            split at hv
            · exact (errv t hte hv).elim
            · exact IH f T (by omega) hok v hv
          · split at hok
            · rename_i hfe
              split at hv
              · exact IH t T (by omega) hok v hv
              · exact (errv f hfe hv).elim
            · split at hok
              · rename_i T1 U1 ht hf
                split at hok
                · rename_i hTU
                  cases hok
                  have hUT := ebeq_sound hTU
                  subst hUT
                  split at hv
                  · exact IH t _ (by omega) ht v hv
                  · exact IH f _ (by omega) hf v hv
                · cases hok
              · cases hok
        all_goals cases hv
      · cases hok
    case Assume a b =>
      split at hok
      · rw [eval] at hv
        split at hv
        · split at hv
          · exact IH b _ (by omega) hok v hv
          · cases hv
        all_goals cases hv
      · cases hok
    case PropAssume p b =>
      split at hok
      · rw [eval] at hv
        simp only [dite_true] at hv
        split at hv
        · exact IH b _ (by omega) hok v hv
        · split at hv <;> cases hv
      · cases hok
    case ADTSelector a sel =>
      split at hok
      · rename_i s0 tps0 hT
        rw [eval] at hv
        split at hv
        · rename_i w hw
          obtain ⟨c0, xs, Fs, rfl, hF, hx⟩ := tcv_adt (IH a _ (by omega) hT w hw)
          cases P with
          | Program fs cs ss is eqs x =>
            simp only [ctorTys, pCs, pSs] at hF
            dsimp only at hv
            split at hv
            · rename_i k hk
              cases k with
              | Constructor a' s' fl =>
                dsimp only at hv
                rw [hk] at hF
                cases hsrt : lookup_sort ss s0 with
                | Ok srt =>
                  obtain ⟨nm, tparams, inv, eqf⟩ := srt
                  simp only [hsrt] at hF
                  split at hF
                  · rename_i hss
                    simp only [Bool.and_eq_true, beq_iff_eq] at hss
                    replace hss := hss.1
                    cases hF
                    have hk' := hk
                    rw [hss] at hk'
                    simp only [pCs, pSs] at hok
                    obtain ⟨T0, hp, huv⟩ := tcv_select (fs := fl) hx (erase_all_map _ _) hv
                    obtain ⟨nm', tparams', inv', eqf', hs', hT0⟩ :=
                      selTy_ctor hok (lookup_ctor_mem' hk') hp
                    rw [hsrt] at hs'
                    cases hs'
                    rw [← erase_esubst_zip] at huv
                    rw [← hT0, erase_erase]
                    exact huv
                  · cases hF
                | Stuck => simp [hsrt] at hF
                | OutOfFuel => simp [hsrt] at hF
            all_goals cases hv
        all_goals cases hv
      · cases hok
    case Tuple es =>
      obtain ⟨Ts, hTs, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv
      split at hv
      · rename_i xs hxs
        cases hv
        exact .tuple (tcv_list hTs (IHL es (by omega)) hxs)
      all_goals cases hv
    case TupleSelect t i =>
      split at hok
      · rename_i Ts hT
        split at hok
        · rename_i hi
          rw [eval] at hv
          split at hv
          · rename_i w hw
            obtain ⟨xs, rfl, hx⟩ := tcv_tuple (IH t _ (by omega) hT w hw)
            exact tcvl_nth hx hi (by rw [erase_all_getElem?, hok]; rfl) hv
          all_goals cases hv
        · cases hok
      · cases hok
    case Lambda ps b =>
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp (ite_none_some hok)
      rw [eval] at hv; cases hv
      simp only [capture, erase, erase_all_erase_all]
      have h := hL.at .lam hU hag hB.trim (ctxV_trim hE (.Lambda ps b))
        (hR.at fun x hx => Inox.Canon.lookup_sort_trim hx vs)
      exact .clo (hA := ⟨h⟩) GT hGT σ Γ hU
        hB.trim (ctxV_trim hE (.Lambda ps b)) hag

    case Application f args =>
      split at hok
      · rename_i Ts U As hf hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [eval] at hv
          split at hv
          · rename_i fv hfv
            split at hv
            · rename_i xs hxs
              exact tcva_apply hpred (IH f _ (by omega) hf fv hfv)
                (tcv_list hAs (IHL args (by omega)) hxs) hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case FunctionInvocation g tps args =>
      split at hok
      · rename_i Ts U As hg hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [erase_erase]
          rw [eval] at hv
          split at hv
          · rename_i xs hxs
            have hx := tcv_list hAs (IHL args (by omega)) hxs
            rw [erase_all_erase_all] at hx
            simp only [env_types] at hv
            exact tcva_call hpred hGT hg tps tys hx (fun tparams => tyAgree_bind hag tparams tps)
              (tyAgree_map hag tps) hv
          all_goals cases hv
        · cases hok
      · cases hok
    case UninterpretedCall f tps args =>
      split at hok
      · rename_i Ts U As hg hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [erase_erase]
          rw [eval_uninterpreted] at hv
          split at hv
          · rename_i xs hxs
            have hx := tcv_list hAs (IHL args (by omega)) hxs
            rw [erase_all_erase_all] at hx
            simp only [env_types] at hv
            exact EvalInterps.interp hGT hg hpred tps tys hx
              (by rw [construct_tags hO hag, erase_all_erase_all]) hv
          all_goals cases hv
        · cases hok
      · cases hok
    case ADT c tps args =>
      split at hok
      · rename_i s0 hs0
        split at hok
        · rename_i Fs As hF hAs
          split at hok
          · rename_i hc
            cases hok
            simp only [Bool.and_eq_true] at hc
            have hAF := ebeqs_sound hc.1.2
            subst hAF
            rw [eval] at hv
            split at hv
            · rename_i xs hxs
              have hx := tcv_list hAs (IHL args (by omega)) hxs
              rw [erase_all_erase_all] at hx
              have hval : v = .ADTV c (erase_all (O.resolve_all tys tps)) xs := by
                cases P with
                | Program fs cs ss is eqs x =>
                  rw [construct] at hv
                  simp only [env_types] at hv
                  repeat' split at hv
                  all_goals first | (cases hv; done) | (cases hv; rfl)
              subst hval
              have hmk : ∃ n E us, construct O P true n E c us xs =
                  .Ok (.ADTV c (erase_all (O.resolve_all tys tps)) xs) := ⟨n, _, tps, hv⟩
              rw [construct_tags hO hag tps, erase_all_erase_all] at hmk
              obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
              rw [erase]
              have heq : sortEq (pSs P) s0 = true → EqEv P s0 _ Fs' := fun hs => by
                have hce := hc.2
                simp only [Bool.or_eq_true, Bool.not_eq_true'] at hce
                exact (eqEv_erase he.symm).mp ⟨hce.resolve_left (by simp [hs]), GT, hGT, hc.1.1.2⟩
              rw [construct_tags hO hag tps, erase_all_erase_all]
              rw [erase_all_erase_all] at hF'
              exact .adt (hA := ⟨CollsOk.adt hmk hF' (he ▸ hx) heq⟩) hF' (he ▸ hx) heq rfl
            all_goals cases hv
          · cases hok
        · cases hok
      · cases hok
    case FiniteSet es base =>
      split at hok
      · rename_i As hAs
        split at hok
        · rename_i hall
          cases hok
          rw [eval] at hv
          split at hv
          · rename_i xs hxs
            split at hv
            · rename_i zs hzs
              cases hv
              have hx := tcvl_all (tcv_list hAs (IHL es (by omega)) hxs) hall
              exact .set (hA := ⟨ask_insert_all hzs (fun _ h => by cases h) (CollsOk.setNil O P _ _) hx⟩)
                (tcve_iff.2 (all_set_insert_all hzs (fun _ h => by cases h) hx))
                (storedOk_iff.2 ⟨resolve_tag hO hag _, set_insert_all_pd hO rfl hzs⟩)
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case SetAdd a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, hok, hA⟩ := tcva_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i w hw
              split at hv
              · rename_i zs hzs
                cases hv
                have hw := IH b _ (by omega) hb w hw
                exact .set (hA := ⟨CollsOk.setInsert hx hA hw hzs⟩) (tcve_iff.2 (all_set_insert hzs hx hw))
                  (storedOk_of hok (set_insert_pd hO (storedOk_iff.1 hok).2 hzs))
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case SetUnion a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, hok, hA⟩ := tcva_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i w hw
              obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set (IH b _ (by omega) hb w (eval_set_ok hw))
              split at hv
              · rename_i zs hzs
                cases hv
                exact .set (hA := ⟨ask_insert_all hzs hx hA hy⟩) (tcve_iff.2 (all_set_insert_all hzs hx hy))
                  (storedOk_of hok (set_insert_all_pd hO (storedOk_iff.1 hok).2 hzs))
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case SetIntersection a b | SetDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · cases hok
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, hok, hA⟩ := tcva_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · split at hv
              · rename_i zs hzs
                cases hv
                exact .set (hA := ⟨CollsOk.setFilter hx hA hzs⟩) (tcve_iff.2 (all_set_filter hzs hx))
                  (storedOk_of hok (set_filter_pd (storedOk_iff.1 hok).2 hzs))
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case FiniteBag es base =>
      split at hok
      · rename_i hP
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i zs hzs
          cases hv
          have h := tcv_bag_entries (t := O.resolve tys base) hzs (fun _ _ h => by cases h)
            (CollsOk.bagNil O (by simpa only [erase_erase] using (Bool.and_eq_true _ _ ▸ hP).1))
            (Bool.and_eq_true _ _ ▸ hP).2 (IHP es (by omega))
          exact .bag (hA := ⟨h.2⟩) (tcvba_iff.2 h.1) (resolve_tag hO hag _)
        all_goals cases hv
      · cases hok
    case BagAdd a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound (Bool.and_eq_true _ _ ▸ hUT).1; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, ht, hA⟩ := tcva_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · rename_i w hw
              split at hv
              · split at hv
                · rename_i zs hzs
                  cases hv
                  have hw := IH b _ (by omega) hb w hw
                  exact .bag (hA := ⟨CollsOk.bagSet hx hA hw hzs⟩) (tcvba_iff.2 (all_bag_set_elems hzs hx hw)) ht
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case BagUnion a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound (Bool.and_eq_true _ _ ▸ hUT).1; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, ht, hA⟩ := tcva_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · rename_i w hw
              obtain ⟨t', ys, rfl, hy, -⟩ := tcva_bag (IH b _ (by omega) hb w (eval_bag_ok hw))
              split at hv
              · rename_i zs hzs
                cases hv
                exact .bag (hA := ⟨ask_bag_add_all hzs hx hA hy⟩) (tcvba_iff.2 (all_bag_add_all hzs hx hy)) ht
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case BagIntersection a b | BagDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          have hT := eqTy_erase (Bool.and_eq_true _ _ ▸ hUT).2
          cases hok
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, ht, hA⟩ := tcva_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · split at hv
              · rename_i zs hzs
                cases hv
                exact .bag (hA := ⟨ask_bag_merge hzs (fun _ _ h => by cases h) (CollsOk.bagNil O (by rwa [erase_erase])) hx⟩)
                  (tcvba_iff.2 (all_bag_merge hzs (fun _ _ h => by cases h) hx)) ht
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case FiniteMap es d kt vt =>
      split at hok
      · rename_i V' hd
        split at hok
        · rename_i hP
          cases hok
          simp only [Bool.and_eq_true] at hP
          have := ebeq_sound hP.1.2; subst this
          rw [eval] at hv
          split at hv
          · rename_i zs hzs
            split at hv
            · rename_i w hw
              cases hv
              have h := tcv_map_entries (kt := O.resolve tys kt) (vt := O.resolve tys vt) (d := w) hzs
                (fun _ _ h => by cases h) (CollsOk.mapNil O P _ _ _ _ _) hP.1.1
                (IHP es (by omega))
              exact .map (hA := ⟨h.2⟩) (tcvm_iff.2 h.1) (IH d _ (by omega) hd w hw)
                ⟨storedOk_iff.2 ⟨resolve_tag hO hag _, eval_map_entries_pd hO rfl hzs⟩,
                  resolve_tag hO hag _⟩
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapApply a b =>
      split at hok
      · rename_i K V K' ha hb
        split at hok
        · cases hok
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨k, t, xs, d, rfl, hx, hd, hok⟩ := tcv_map (IH a _ (by omega) ha u hu)
            split at hv
            · exact all_map_get hO hd hv fun k w hm => (hx k w hm).2
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapUpdated a b c =>
      split at hok
      · rename_i K V K' V' ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          have h1 := ebeq_sound hKV.1.1; subst h1
          have h2 := ebeq_sound hKV.1.2; subst h2
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨k, t, xs, d, rfl, hx, hd, hok, hA⟩ := tcva_map (IH a _ (by omega) ha u hu)
            split at hv
            · rename_i k' hk'
              split at hv
              · rename_i w hw
                dsimp only at hv
                split at hv
                · rename_i zs hzs
                  cases hv
                  have hk' := IH b _ (by omega) hb k' hk'
                  have hw := IH c _ (by omega) hc w hw
                  exact .map (hA := ⟨CollsOk.mapPut hx hA hk' hw hzs⟩) (tcvm_iff.2 (all_map_put_kv
                    (p := fun k w => TCVA A P _ k ∧ TCVA A P _ w) hzs hx ⟨hk', hw⟩)) hd
                    ⟨storedOk_of hok.1 (map_put_pd hO (storedOk_iff.1 hok.1).2 hzs), hok.2⟩
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapMerge a b c =>
      split at hok
      · rename_i K0 K V K2 V2 ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          obtain ⟨⟨⟨hK0, hK2⟩, hV2⟩, -⟩ := hKV
          have h1 := ebeq_sound hK0; subst h1
          have h2 := ebeq_sound hK2; subst h2
          have h3 := ebeq_sound hV2; subst h3
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, ks, rfl, hks, -⟩ := tcv_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i m1 hm1
              obtain ⟨_, _, xs, d1, rfl, hx, hd1, -⟩ := tcv_map (IH b _ (by omega) hb m1 hm1)
              split at hv
              · rename_i m2 hm2
                obtain ⟨_, _, ys, d2, rfl, hy, hd2, hok, hA⟩ := tcva_map (IH c _ (by omega) hc m2 hm2)
                dsimp only at hv
                split at hv
                · rename_i rest hrest
                  split at hv
                  · rename_i zs hzs
                    cases hv
                    have hr := all_map_without_kv (p := fun k w => TCVA A P _ k ∧ TCVA A P _ w) hrest hy
                    exact .map (hA := ⟨ask_map_take hO hd1 (fun k w hm => (hx k w hm).2) hzs hks hr
                        (CollsOk.mapWithout hy hA hrest)⟩)
                      (tcvm_iff.2 (all_map_take hO hd1 (fun k w hm => (hx k w hm).2) hzs hks hr)) hd2
                      ⟨storedOk_of hok.1 (map_take_pd hO (map_without_pd (storedOk_iff.1 hok.1).2 hrest) hzs),
                        hok.2⟩
                  all_goals cases hv
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case PropAnd | PropOr | PropImplies | PropNot | PropEquals | PropIf | Forall | ExtEquals |
        ExtElementOfSet | ExtSubsetOf =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact tcv_prop hE hB he tys
      · cases hok
    all_goals
      exfalso
      revert hsc
      first
        | (simp only [reduceCtorEq] at hok)
        | (have h := (sc2_inv hok).2.2; simp [h])
        | (have h := (sc1_inv hok).2; simp [h])
        | (repeat' split at hok
           all_goals first
             | (cases hok; simp [scalarTy])
             | cases hok
             | (have h := (sc2_inv hok).2.2; simp [h])
             | (have h := (sc1_inv hok).2; simp [h]))
        | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hok; simp [scalarTy])
end

theorem tcva_eval_k [EvalLams A P] [EvalInterps A O P] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → TcvHA A O P n
  | 0, _, _ => fun _ hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag =>
      tcva_step_s hO hM (fun h => absurd h (by omega))
        hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs Γ0 vs0 hok hL hR hE hB hag
  | k + 1, n, _ => fun _ hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag =>
      tcva_step_s hO hM (fun _ => tcva_eval_k hO hM k (n - 1) (by omega))
        hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs Γ0 vs0 hok hL hR hE hB hag

/-- Evaluation gives type-checked expressions, in environments of values of type-checked closures,
such values of their types: at every type. -/
theorem tcva_eval_at [EvalLams A P] [EvalInterps A O P] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P) (n : Int) :
    TcvHA A O P n :=
  tcva_eval_k hO hM _ n (Nat.le_refl _)

/-- `tcva_eval_at`, of the closures that evaluation makes in all environments. -/
theorem tcva_eval [EvalLams A P] [EvalInterps A O P] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P) (n : Int) :
    ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsOk A P GT σ Γ e → CtxVA A P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys → TysInv A P σ tys →
    ∀ v, eval O P true n (.Env tys vs) e = .Ok v → TCVA A P (erase T) v :=
  fun GT hGT σ Γ e T tys vs hok hL hE hB hag hT =>
    tcva_eval_at hO hM n GT hGT σ Γ e T tys vs [] vs hok (hL.root hT) rooted_self hE hB hag

/-! ## The leaf relations of values of type-checked closures -/

/-- The leaf relation `rel`, that asks of arguments that they are values of `TCVA A`, and of lambdas
that their closures of such values are as `A` asks. -/
def askLeaf (A : Ask) (P : Program) (rel : List Ty → Ty → Value → Value → Prop) : LeafRel where
  rel := rel
  syn := True
  asks := TCVA A P
  lams GT σ Γ0 tys vs0 Γ ps b := LamsAt A P GT σ Γ0 tys vs0 Γ (.Lambda ps b)
  tys _ _ := True
  asms := AsmAsk A P

section
variable {rel : List Ty → Ty → Value → Value → Prop}

theorem lamsAt_parts {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr}
    {r : Root} :
    (LamsAt A P GT σ r.ctx r.tys r.vs1 Γ e ∧ LamsAt A P GT σ r.ctx r.tys r.vs2 Γ e) ↔
      partsOk (leafParts (some (askLeaf A P rel)) GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine partsOk_of_lams_asms (fun _ => rfl) (fun _ => rfl) rfl rfl _ e (Nat.lt_succ_self _) Γ
      (fun Δ ps b hm => leafParts_lam.2 fun L hL => ?_) fun Δ p hp => leafParts_asm.2 fun L hL => ?_
    · cases hL
      exact ⟨h.1.lam hm, h.2.lam hm⟩
    · cases hL
      exact h.1.asms Δ p hp
  · have hA : ∀ Δ p, AsmOf P GT σ Γ e Δ p → AsmAsk A P r.tys Δ p := fun Δ p hp => by
      rcases partsOk_asm hp h with h | ⟨Δ, ps, b, h, hb⟩
      · exact leafParts_asm.1 h _ rfl
      · exact (leafParts_lam.1 h _ rfl).1.asms _ p (.lam hb)
    exact ⟨⟨fun Δ ps b hm => (leafParts_lam.1 (partsOk_lam hm h) _ rfl).1.lams _ _ _ .lam, hA⟩,
      ⟨fun Δ ps b hm => (leafParts_lam.1 (partsOk_lam hm h) _ rfl).2.lams _ _ _ .lam, hA⟩⟩

theorem lamsOk_parts {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr}
    (h : LamsOk A P GT σ Γ e) (r : Root) (hT : (∀ Ts R f, A (.FunctionType Ts R) f) ∨ TysOk P σ r.tys) :
    partsOk (leafParts (some (askLeaf A P rel)) GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true :=
  lamsAt_parts.1 ⟨h.root hT, h.root hT⟩

theorem tcvla_iff : ∀ {Ts : List Ty} {vs : List Value}, TCVLA A P Ts vs ↔ List.Forall₂ (TCVA A P) Ts vs
  | [], _ => ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
  | _ :: _, _ => ⟨fun h => by cases h with | cons h t => exact .cons h (tcvla_iff.1 t),
      fun h => by cases h with | cons h t => exact .cons h (tcvla_iff.2 t)⟩

theorem leafAsks_ask {T : Ty} {v : Value} :
    leafAsks (some (askLeaf A P rel)) T v ↔ TCVA A P T v :=
  ⟨fun h => h _ rfl, fun h L hL => by cases hL; exact h⟩

theorem leafEnv_ask {Γ : List (Id × Ty)} {vs : List Binding} :
    leafEnv (some (askLeaf A P rel)) Γ vs ↔ CtxVA A P Γ vs :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => leafAsks_ask

theorem leafAsksL_ask {Ts : List Ty} {vs : List Value} :
    List.Forall₂ (leafAsks (some (askLeaf A P rel))) Ts vs ↔ TCVLA A P Ts vs := by
  rw [tcvla_iff]
  exact ⟨fun h => h.imp fun _ _ => leafAsks_ask.1, fun h => h.imp fun _ _ => leafAsks_ask.2⟩

instance [EvalAdmits A P] : Takes A P (some (askLeaf A P rel)) where
  syn := fun L h => by cases h; trivial
  asks := leafAsks_ask.2
  parts := lamsOk_parts
  partsAt := fun _ h1 h2 => lamsAt_parts.1 ⟨h1, h2⟩
  body := fun hGT hb hbd1 hbd2 hval1 hval2 hag hA1 hA2 => lamsAt_parts.1
    ⟨EvalLams.apply hGT hb hbd1 hval1 hag hA1, EvalLams.apply hGT hb hbd2 hval2 hag hA2⟩
  tys := fun {σ _ _ _ _ _} hag _ => ⟨σ, substAgree_refl σ, hag, fun _ hL => by cases hL; trivial⟩
  tysOk := fun _ _ hL => by cases hL; trivial
  asms := fun h L hL => by cases hL; exact h _ rfl
  tcv := fun _ hL {_ _} h => by cases hL; exact h

/-- `A` asks nothing of data. -/
class DataFree (A : Ask) : Prop where
  data : ∀ s tps v, A (.ADTType s tps) v

instance : DataFree (.none O) := ⟨fun _ _ _ => trivial⟩

instance : DataFree (.admitted O P) := ⟨fun _ _ _ => trivial⟩

/-- Evaluation keeps the leaf relations of `TCVA A`, where `A` asks nothing of data. -/
theorem askLeaf_keeps [EvalAdmits A P] [DataFree A] {Ws : Oracle → Prop} (hO : ∀ O, Ws O →
    O.SoundRest ∧ CallMono O P ∧ CollsOk A O P) : LeafKeeps Ws P (askLeaf A P rel) where
  eval := fun {_} hW {_ _ _ _ _ _ _ _ _ r} hGT hok hQ hrt hR hG hB hag _ hv => by
    have := (hO _ hW).2.2
    have hL := lamsAt_parts.2 hQ
    subst hrt
    rcases hR with hR | hR
    · exact tcva_eval_at (hO _ hW).1 (hO _ hW).2.1 _ _ hGT _ _ _ _ _ _ _ _ hok hL.1 hR
        (leafEnv_ask.1 hG) hB hag _ hv
    · exact tcva_eval_at (hO _ hW).1 (hO _ hW).2.1 _ _ hGT _ _ _ _ _ _ _ _ hok hL.2 hR
        (leafEnv_ask.1 hG) hB hag _ hv
  body := fun hGT hb hG1 hG2 hB1 hB2 hag _ hL1 hR1 hL2 hR2 => lamsAt_parts.1
    ⟨EvalLams.apply hGT hb hB1 (leafEnv_ask.1 hG1) hag
      (hL1.at .lam hb hag hB1 (leafEnv_ask.1 hG1) hR1),
     EvalLams.apply hGT hb hB2 (leafEnv_ask.1 hG2) hag
      (hL2.at .lam hb hag hB2 (leafEnv_ask.1 hG2) hR2)⟩
  clo := fun {GT σ Γ _ _ _ _ _ _ _} hGT hb hG hB hag _ hL hR =>
    have h := hL.at .lam hb hag hB (leafEnv_ask.1 hG) hR
    have : Asked _ := ⟨h⟩
    .clo GT hGT σ Γ hb hB (leafEnv_ask.1 hG) hag
  call := fun {_} hGT q hq {_} hg {_ _ _ _ _ _} hf tps0 tenv htd rt hrt => by
    obtain ⟨_, _, _, _, _, _, hl, -, ⟨-, -, hd, hlt⟩, -⟩ := hGT.fn hq hg
    cases hf.symm.trans hl
    exact lamsOk_parts (EvalLams.call hGT q hq _ hg _ _ _ _ _ _ hf) rt
      (.inr (by rw [hrt]; exact tysOk_bind hlt htd hd))
  interp := fun {_} hGT q hq {_} hg {_ _ _ _ _ _} hf rt hrt =>
    lamsOk_parts (EvalAdmits.interp hGT q hq _ hg _ _ _ _ _ _ hf) rt (.inr (by rw [hrt]; exact tysOk_nil))
  adt := fun hF heq h => .adt (hA := ⟨DataFree.data _ _ _⟩) hF (tcvla_iff.2 h) heq rfl
  tys_call := by intros; trivial
  tys_interp := trivial

end

/-! ## With any answers -/

/-- The calls of the oracle of any answers are monotone in the fuel, where those of the oracle are:
they are its calls with these answers. -/
theorem callMono_withAnswers (hO : O.Sound) (qa : Question → Bool) :
    CallMono (O.withAnswers qa) P := fun g _ _ hnm f tps tenv vs => by
  rw [← Inox.QEquiv.call_with_eq]
  exact Inox.BridgeWith.call_mono_all hO hnm f tps tenv vs

/-- Evaluation keeps the values that the semantics admits, with the answers of the oracle and with
any others that agree with determination. -/
class KeepsAdmitted (O : Oracle) (P : Program) : Prop extends AdmitsCaptured (.admitted O P) O P where
  /-- lists of equivalent values are of distinct elements alike -/
  distinct : DistinctEv O P
  /-- the oracle admits each closure of a pure body that type checks -/
  pure : AdmitsPure O P
  admits : EvalAdmits (.admitted O P) P
  /-- equivalent values are admitted alike -/
  ev : AskEv (.admitted O P)
  colls : CollsOk (.admitted O P) O P
  collsWith : ∀ {qa : Question → Bool}, O.ConsistentC qa →
    CollsOk (.admitted O P) (O.withAnswers qa) P
  /-- what type-checked bodies assume holds alike in related environments -/
  asms : AsmsAlike O P

attribute [instance] KeepsAdmitted.admits KeepsAdmitted.colls KeepsAdmitted.asms

/-- `C` holds of the values of `f` at `xs`, with all answers that agree with determination. -/
def ResAll (O : Oracle) (P : Program) (f : Value) (xs : List Value) (C : Value → Prop) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n r, apply_with O qa P true n f xs = .Ok r → C r

/-- `ResAll`, with the oracle's answers. -/
theorem ResAll.answer {O : Oracle} (hT : O.Answered) {P : Program} {f : Value}
    {xs : List Value} {C : Value → Prop} (h : ResAll O P f xs C) :
    ∀ n r, apply O P true n f xs = .Ok r → C r :=
  fun n r ha => h _ hT.consistentC n r (by rwa [apply_with_answer'])

/-- `ResAll` of a weaker condition. -/
theorem ResAll.mono {O : Oracle} {P : Program} {f : Value} {xs : List Value}
    {C D : Value → Prop} (h : ResAll O P f xs C) (hCD : ∀ r, C r → D r) : ResAll O P f xs D :=
  fun qa hqa n r hr => hCD r (h qa hqa n r hr)

/-- `tcva_eval`, with any answers. -/
theorem eval_with_tcva [EvalLams A P] (hO : O.Sound) (qa : Question → Bool)
    [EvalInterps A (O.withAnswers qa) P] [CollsOk A (O.withAnswers qa) P]
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hL : LamsOk A P GT σ Γ e)
    {tys : List TypeBinding} {vs : List Binding} (hE : CtxVA A P Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) (hTys : TysInv A P σ tys) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) : TCVA A P (erase T) v := by
  rw [Inox.QEquiv.eval_with_eq] at hv
  exact tcva_eval (Oracle.soundRest_withAnswers hO.toSoundRest qa) (callMono_withAnswers hO qa) n
    GT hGT σ Γ e T tys vs hT hL hE hB hag hTys v hv

/-! ## Without what is asked beyond the types -/

/-- Nothing is asked of the closures that evaluation makes. -/
theorem lamsOk_none {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr} :
    LamsOk (.none O) P GT σ Γ e :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl trivial, fun _ _ _ _ => .inr (.inl trivial)⟩

instance : EvalAdmits (.none O) P where
  apply _ _ _ _ _ _ := lamsOk_none.root (.inl fun _ _ _ => trivial)
  call _ _ _ _ _ _ _ _ _ _ _ _ := lamsOk_none
  interp _ _ _ _ _ _ _ _ _ _ _ _ := lamsOk_none

instance {O' : Oracle} : CollsOk (.none O') O P where
  adt _ _ _ _ := trivial
  setNil _ _ := trivial
  setInsert _ _ _ _ := trivial
  setFilter _ _ _ := trivial
  bagNil _ := trivial
  bagSet _ _ _ _ := trivial
  mapNil _ _ _ _ _ := trivial
  mapPut _ _ _ _ _ := trivial
  mapWithout _ _ _ := trivial

/-- Evaluation with the fuel `n` gives type-checked expressions, in environments of values of
type-checked closures, such values of their types. -/
def TcvH (O : Oracle) (P : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs, tcE (pCs P) (pSs P) GT σ Γ e = some T → CtxW O P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys → ∀ v, eval O P true n (.Env tys vs) e = .Ok v →
    TCW O P (erase T) v

theorem TcvH.ask {n : Int} (h : TcvH O P n) : TcvHA (.none O) O P n :=
  fun GT hGT σ Γ e T tys vs _ _ hT _ _ hE hB hag => h GT hGT σ Γ e T tys vs hT hE hB hag

/-- `tcva_apply`, of `TCW`. -/
theorem tcv_apply {n : Int} (hpred : 0 < n → TcvH O P (n - 1)) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCW O P (.FunctionType Ts U) f) {xs : List Value} (hx : TCWL O P Ts xs) {r : Value}
    (hr : apply O P true n f xs = .Ok r) : TCW O P U r :=
  tcva_apply (fun h => (hpred h).ask) hf hx hr

/-- `tcva_eval`, of `TCW`. -/
theorem tcv_eval (hO : O.SoundRest) (hM : CallMono O P) (n : Int) : TcvH O P n :=
  fun GT hGT σ Γ e T tys vs hT hE hB hag => tcva_eval hO hM n GT hGT σ Γ e T tys vs hT lamsOk_none
    hE hB hag (.inl fun _ _ _ => trivial)

/-- `eval_with_tcva`, of `TCW`. -/
theorem eval_with_tcv (hO : O.Sound) (qa : Question → Bool)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) {tys : List TypeBinding}
    {vs : List Binding} (hE : CtxW O P Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) : TCW O P (erase T) v :=
  eval_with_tcva hO qa hGT hT lamsOk_none hE hB hag (.inl fun _ _ _ => trivial) hv

/-- A function value of the type of function values from `Ts` to `U`, applied with any answers to
values of `Ts`, has values of `U`. -/
theorem apply_with_tcv [EvalLams A P] (hO : O.Sound) (qa : Question → Bool)
    [EvalInterps A (O.withAnswers qa) P] [CollsOk A (O.withAnswers qa) P] {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCVA A P (.FunctionType Ts U) f) {xs : List Value} (hx : TCVLA A P Ts xs) {n : Int}
    {r : Value} (hr : apply_with O qa P true n f xs = .Ok r) : TCVA A P U r := by
  rw [Inox.QEquiv.apply_with_eq] at hr
  exact tcva_apply (fun _ => tcva_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    (callMono_withAnswers hO qa) _) hf hx hr

/-- `apply_with_tcv`, of the values that the semantics admits. -/
theorem apply_with_tcv' [KeepsAdmitted O P] (hO : O.Sound) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVL O P Ts xs) {n : Int} {r : Value}
    (hr : apply_with O qa P true n f xs = .Ok r) : TCV O P U r :=
  have := KeepsAdmitted.collsWith (P := P) hqa
  apply_with_tcv hO qa hf hx hr

/-- `apply_with_tcv`, with the oracle's answers. -/
theorem apply_tcv [EvalLams A P] [EvalInterps A O P] [CollsOk A O P] (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCVA A P (.FunctionType Ts U) f) {xs : List Value} (hx : TCVLA A P Ts xs) {n : Int}
    {r : Value} (hr : apply O P true n f xs = .Ok r) : TCVA A P U r :=
  tcva_apply (fun _ => tcva_eval_at hO.toSoundRest (callMono_withAnswers hO O.answer) _) hf hx hr

/-- `apply_with_tcv`, as the function values of the link state it. -/
theorem resAll_tcv [KeepsAdmitted O P] (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCV O P (.FunctionType Ts U) f) {xs : List Value} (hx : TCVL O P Ts xs) :
    ResAll O P f xs (TCV O P U) := fun qa hqa _ _ hr =>
  have := KeepsAdmitted.collsWith (P := P) hqa
  apply_with_tcv hO qa hf hx hr

end
end Inox.Joined
