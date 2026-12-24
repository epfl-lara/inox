/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Admissible
public import Inox.Joined.FreeVars
public import Inox.QEquiv
public import Inox.MonoWith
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

A value of the type `T` is, for the proofs, one of `TCV` at `T` without its refinements: its
closures, at any depth, have bodies that type check (`tcE`), and capture such values. The
admissible values of `semantics.md` are such values (`tcv_of_admissible`), so the values of the
input are.

Evaluation keeps these values at every type (`tcv_eval`): a type-checked expression, in an
environment of such values, has, where it has a value, such a value of its type. `TCV` doesn't read
the oracle, so this holds with all the answers at once (`eval_with_tcv`, `apply_with_tcv`), where
the typed relation `TR` of an oracle relates values with the answers of that oracle only.

A lambda whose body type checks, capturing such values, is then a function value of its type at
every type (`TCV.clo`): its results at arguments of the types of its parameters are values of the
type of its result (`apply_with_tcv`), and it has one code whatever the values of one class that
it captures (`clo_code`).
-/

namespace Inox.Joined
open Inox.Semantics

/-! ## Elements of the results of the operations on collections -/

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {n : Int}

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
      · cases h; exact h2
      · split at h
        · rename_i zs hz
          cases h
          exact List.forall_mem_cons.2 ⟨h1, all_bag_remove hz h2⟩
        all_goals cases h
    all_goals cases h

theorem all_bag_set {p : BagEntry → Prop} {v : Value} {k : Int} {xs ys : List BagEntry}
    (h : bag_set O P n xs v k = .Ok ys) (hx : ∀ x ∈ xs, p x) (hv : p (.BagEntry v k)) :
    ∀ y ∈ ys, p y := by
  rw [bag_set] at h
  split at h
  · rename_i zs hz
    have := all_bag_remove hz hx
    split at h <;> cases h
    · exact List.forall_mem_cons.2 ⟨hv, this⟩
    · exact this
  all_goals cases h

/-- `all_bag_set`, of the elements of the entries. -/
theorem all_bag_set_elems {p : Value → Prop} {v : Value} {k : Int} {xs ys : List BagEntry}
    (h : bag_set O P n xs v k = .Ok ys) (hx : ∀ v k, BagEntry.BagEntry v k ∈ xs → p v) (hv : p v) :
    ∀ v k, BagEntry.BagEntry v k ∈ ys → p v := fun _ _ hm =>
  all_bag_set (p := fun | .BagEntry v _ => p v) h (fun | .BagEntry v j, hm => hx v j hm) hv _ hm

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
      · cases h; exact h2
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
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program}

theorem tcve_iff {T : Ty} : ∀ {xs : List Value}, TCVE O P T xs ↔ ∀ x ∈ xs, TCV O P T x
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

theorem tcvb_iff {T : Ty} : ∀ {xs : List BagEntry},
    TCVB O P T xs ↔ ∀ x k, BagEntry.BagEntry x k ∈ xs → TCV O P T x
  | [] => by constructor <;> intro _; · simp
             · exact .nil
  | .BagEntry x k :: xs => by
    constructor
    · intro h y j hm
      cases h with
      | cons h t =>
        cases hm with
        | head => exact h
        | tail _ hm => exact tcvb_iff.1 t y j hm
    · intro h
      exact .cons (h _ _ (.head _)) (tcvb_iff.2 fun y j hy => h y j (.tail _ hy))

theorem tcvm_iff {K V : Ty} : ∀ {xs : List MapEntry},
    TCVM O P K V xs ↔ ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P K k ∧ TCV O P V w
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

theorem tcvl_all {T : Ty} : ∀ {As : List Ty} {xs : List Value}, TCVL O P (erase_all As) xs →
    As.all (fun A => ebeq A T) = true → ∀ x ∈ xs, TCV O P (erase T) x
  | [], _, .nil, _ => fun _ h => by cases h
  | A :: As, _ :: _, .cons h t, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    have := ebeq_sound hA.1
    subst this
    exact List.forall_mem_cons.2 ⟨h, tcvl_all t hA.2⟩

theorem tcvl_nth : ∀ {Ts : List Ty} {xs : List Value} {i : Int} {T : Ty} {v : Value},
    TCVL O P Ts xs → 1 ≤ i → Ts[(i - 1).toNat]? = some T → nth xs i = .Ok v → TCV O P T v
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
    TCVL O P Fs xs → Fs = (param_types fs).map sub → select_field fs xs sel = .Ok v →
    ∃ T0, pTyOf sel fs = some T0 ∧ TCV O P (sub T0) v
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

/-- A value related to another at a scalar type is of `TCV` there. -/
theorem tcv_of_tr_scalar {T : Ty} (hs : scalarTy T = true) {v w : Value}
    (h : TR Ws P (erase T) v w) : TCV O P (erase T) v := by
  have hv := tr_valTy h
  refine .base ?_
  cases T <;> simp [scalarTy] at hs <;> simpa [erase, valTy] using hv

/-- The variables of `Γ` have values of type-checked closures (`TCV`) at their erased types. -/
def CtxV (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a

theorem ctxV_nil {vs : List Binding} : CtxV O P [] vs := fun x T a h => by simp [ibVarTy] at h

theorem ctxV_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxV O P Γ vs) (y : Id) {T : Ty}
    {a : Value} (ha : TCV O P (erase T) a) : CtxV O P ((y, T) :: Γ) (.Binding y a :: vs) := by
  intro x U w hx hw
  by_cases hxy : x = y
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hx
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hw
    subst hx hw; exact ha
  · simp only [ibVarTy, hxy, ite_false] at hx
    simp only [lookup_var, hxy, dite_false] at hw
    exact h x U w hx hw

theorem ctxV_bind {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxV O P Γ vs) :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
      TCVL O P (erase_all Ts) xs → bind_all ids xs = .Ok bs →
      CtxV O P (ids.zip Ts ++ Γ) (append_env bs vs)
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

theorem ctxV_trim {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxV O P Γ vs) (e : Expr) :
    CtxV O P Γ (sort_bindings (trim_vars e [] vs)) := fun x T a hx hw =>
  h x T a hx (lookup_trim_ok hw).2

theorem tcv_tuple {Ts : List Ty} {v : Value} (h : TCV O P (.TupleType Ts) v) :
    ∃ xs, v = .TupleV xs ∧ TCVL O P Ts xs := by
  cases h with
  | base h => simp [baseV] at h
  | tuple h => exact ⟨_, rfl, h⟩

theorem tcv_adt {s : Id} {tps : List Ty} {v : Value} (h : TCV O P (.ADTType s tps) v) :
    ∃ c xs Fs, v = .ADTV c tps xs ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      TCVL O P (erase_all Fs) xs := by
  cases h with
  | base h => simp [baseV] at h
  | adt hF h hta => subst hta; exact ⟨_, _, _, rfl, hF, h⟩

theorem tcv_set {T : Ty} {v : Value} (h : TCV O P (.SetType T) v) :
    ∃ t xs, v = .SetV t xs ∧ (∀ x ∈ xs, TCV O P T x) ∧ storedOk T t xs = true := by
  cases h with
  | base h => simp [baseV] at h
  | set h hok => exact ⟨_, _, rfl, tcve_iff.1 h, hok⟩

theorem tcv_bag {T : Ty} {v : Value} (h : TCV O P (.BagType T) v) :
    ∃ t xs, v = .BagV t xs ∧ (∀ x k, BagEntry.BagEntry x k ∈ xs → TCV O P T x) ∧
      erase t = erase T := by
  cases h with
  | base h => simp [baseV] at h
  | bag h ht => exact ⟨_, _, rfl, tcvb_iff.1 h, ht⟩

theorem tcv_map {K V : Ty} {v : Value} (h : TCV O P (.MapType K V) v) :
    ∃ k t xs d, v = .MapV k t xs d ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P K k ∧ TCV O P V w) ∧ TCV O P V d ∧
      storedOk K k (map_keys xs) = true ∧ erase t = erase V := by
  cases h with
  | base h => simp [baseV] at h
  | map h hd hok => exact ⟨_, _, _, _, rfl, tcvm_iff.1 h, hd, hok⟩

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

/-- Evaluation with the fuel `n` gives type-checked expressions, in environments of values of
type-checked closures, such values of their types. -/
def TcvH (O : Oracle) (P : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs, tcE (pCs P) (pSs P) GT σ Γ e = some T → CtxV O P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys → ∀ v, eval O P true n (.Env tys vs) e = .Ok v →
    TCV O P (erase T) v

section
variable {n : Int} (hpred : 0 < n → TcvH O P (n - 1))
include hpred

/-- A closure of a type-checked body, applied to such values of the types of its parameters, has
such values of its result type. -/
theorem tcv_apply {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVL O P Ts xs) {r : Value} (hr : apply O P true n f xs = .Ok r) :
    TCV O P U r := by
  cases hf with
  | base h => simp [baseV] at h
  | clo GT hGT σ Γ hb hbd hval hag =>
    rw [apply] at hr
    split at hr
    · cases hr
    · split at hr
      · rename_i bs hbs
        exact hpred (by omega) GT hGT σ _ _ _ _ _ hb
          (ctxV_bind (Ts := erase_all _) hval (by rwa [erase_all_erase_all]) hbs)
          (.bind (by simp [erase_all_len, Inox.Typing.param_ids_length',
              Inox.QEquiv.param_types_length]) hbs fun x hx hxb =>
            hbd x (by simp [occurs_free, hx, hxb])) hag r hr
      all_goals cases hr

/-- A call of an instance of `GT` on values of type-checked closures has such values. -/
theorem tcv_call {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs : List Value}
    (hx : TCVL O P (erase_all Ts) xs)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv))
    {r : Value} (hr : call O P true n g tps0 tenv xs = .Ok r) : TCV O P (erase U) r := by
  unfold findInst at hg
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
            obtain ⟨_, _, _, _, _, _, hl, hlen, -, hok⟩ := hGT q hmem
            rw [hq1] at hl
            cases hfd.symm.trans hl
            rw [hqe] at hok hlen
            have hE := ctxV_bind (ctxV_nil (vs := [])) hx hbs
            have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
              fun x _ _ => by simp [ibVarTy, lookup_var]
            simp only [append_env_nil, List.append_nil] at hE hB
            have := hpred (by omega) GT hGT _ _ _ (erase U) _ _ hok hE hB
              (tyAgree_zip_erase (by rw [hq2]; exact hag tparams)) r hr
            rwa [erase_erase] at this
          all_goals cases hr
      all_goals cases hr

end

theorem tcv_list {GT : List (Id × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {env : Env}
    {n : Int} : ∀ {es : List Expr} {Ts : List Ty}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T → ∀ v, eval O P true n env a = .Ok v →
      TCV O P (erase T) v) →
    ∀ {vs : List Value}, eval_list O P true n env es = .Ok vs → TCVL O P (erase_all Ts) vs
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

theorem tcv_bag_entries {GT : List (Id × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {env : Env} {n : Int} {T : Ty} : ∀ {es : List ExprPair} {acc ys : List BagEntry},
    eval_bag_entries O P true n env acc es = .Ok ys →
    (∀ x k, BagEntry.BagEntry x k ∈ acc → TCV O P (erase T) x) →
    tcP (pCs P) (pSs P) GT σ Γ T .IntegerType es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O P true n env a = .Ok v →
        TCV O P (erase U) v) →
    ∀ x k, BagEntry.BagEntry x k ∈ ys → TCV O P (erase T) x
  | [], _, _, hv, ha, _, _ => by rw [eval_bag_entries] at hv; cases hv; exact ha
  | .ExprPair k c :: rest, acc, ys, hv, ha, hP, h => by
    obtain ⟨hk, -, hr⟩ := tcP_cons hP
    rw [eval_bag_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · split at hv
        · rename_i acc2 hacc
          refine tcv_bag_entries hv (fun x j hm => ?_) hr fun k' c' hm => h k' c' (.tail _ hm)
          exact all_bag_set_elems hacc ha (h k c (.head _) k (.head _) _ hk w hw) _ _ hm
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

theorem tcv_map_entries {GT : List (Id × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {env : Env} {n : Int} {K V : Ty} : ∀ {es : List ExprPair} {acc ys : List MapEntry},
    eval_map_entries O P true n env acc es = .Ok ys →
    (∀ k w, MapEntry.MapEntry k w ∈ acc → TCV O P (erase K) k ∧ TCV O P (erase V) w) →
    tcP (pCs P) (pSs P) GT σ Γ K V es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O P true n env a = .Ok v →
        TCV O P (erase U) v) →
    ∀ k w, MapEntry.MapEntry k w ∈ ys → TCV O P (erase K) k ∧ TCV O P (erase V) w
  | [], _, _, hv, ha, _, _ => by rw [eval_map_entries] at hv; cases hv; exact ha
  | .ExprPair k c :: rest, acc, ys, hv, ha, hP, h => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_map_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i u hu
        split at hv
        · rename_i acc2 hacc
          refine tcv_map_entries hv (fun x j hm => ?_) hr fun k' c' hm => h k' c' (.tail _ hm)
          exact all_map_put_kv (p := fun k w => TCV O P (erase K) k ∧ TCV O P (erase V) w) hacc ha
            ⟨h k c (.head _) k (.head _) _ hk w hw, h k c (.head _) c (.tail _ (.head _)) _ hc u hu⟩
            _ _ hm
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

theorem tcv_prop {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxV O P Γ vs) {e : Expr}
    (hB : CtxBound Γ vs e) (he : ctxVars Γ e = true) (tys : List TypeBinding) :
    TCV O P .PropType (.PropV e (capture (.Env tys vs) e)) := by
  simp only [capture]
  exact .prop Γ (fun z hz => List.all_eq_true.mp he z hz) hB.trim (ctxV_trim h e)

section
variable (hO : O.SoundRest) (hM : CallMono O P) {n : Int} (hpred : 0 < n → TcvH O P (n - 1))
  {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hO hM hpred hGT

theorem tcv_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ σ Γ T tys vs,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → CtxV O P Γ vs → CtxBound Γ vs e →
    TyAgree σ tys → ∀ v, eval O P true n (.Env tys vs) e = .Ok v → TCV O P (erase T) v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs σ Γ T tys vs hok hE hB hag v hv
    -- the values of scalar types are those that the typed relation gives
    by_cases hsc : scalarTy T = true
    · obtain ⟨N, w, hw, -⟩ := tr_congr (Ws := (· = O)) rfl hO hM n GT hGT σ Γ e T tys vs vs hok (tenv_of_tcv hE) hag v hv
      exact tcv_of_tr_scalar hsc hw
    have IH : ∀ a U, sizeOf a < s → tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O P true n (.Env tys vs) a = .Ok v →
        (_ : ∀ x, occurs_free x a = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → TCV O P (erase U) v :=
      fun a U ha hoka v hv hf => ih a ha σ Γ U tys vs hoka hE (fun x hx => hB x (hf x hx)) hag v hv
    have IHL : ∀ es : List Expr, sizeOf es < s →
        (_ : ∀ x, occurs_free_exprs x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → ∀ a ∈ es, ∀ U,
        tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O P true n (.Env tys vs) a = .Ok v → TCV O P (erase U) v :=
      fun es hes hf a ha U hU v hv => IH a U (by have := List.sizeOf_lt_of_mem ha; omega) hU v hv
        fun x hx => hf x (occurs_free_exprs_of_mem hx ha)
    have IHP : ∀ es : List ExprPair, sizeOf es < s →
        (_ : ∀ x, occurs_free_entries x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → ∀ k c, ExprPair.ExprPair k c ∈ es →
        ∀ a ∈ [k, c], ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O P true n (.Env tys vs) a = .Ok v → TCV O P (erase U) v := by
      intro es hes hf k c hm a ha U hU v hv
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact IH _ U (by omega) hU v hv fun x hx => hf x (occurs_free_entries_of_mem (.inl hx) hm)
      · exact IH _ U (by omega) hU v hv fun x hx => hf x (occurs_free_entries_of_mem (.inr hx) hm)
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
          exact ih b (by omega) σ _ T tys _ hok (ctxV_cons hE y (IH a U (by omega) hU w hw))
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
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv; cases hv
      simp only [capture, erase, erase_all_erase_all]
      exact .clo GT hGT σ Γ hU hB.trim (ctxV_trim hE (.Lambda ps b)) hag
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
              exact tcv_apply hpred (IH f _ (by omega) hf fv hfv)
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
            exact tcv_call hpred hGT hg tps tys hx (fun tparams => tyAgree_bind hag tparams tps) hv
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
              obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
              rw [erase]
              exact .adt hF' (he ▸ hx) (construct_tags hO hag tps)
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
              exact .set (tcve_iff.2 (all_set_insert_all hzs (fun _ h => by cases h)
                (tcvl_all (tcv_list hAs (IHL es (by omega)) hxs) hall)))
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
            obtain ⟨t, xs, rfl, hx, hok⟩ := tcv_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i w hw
              split at hv
              · rename_i zs hzs
                cases hv
                exact .set (tcve_iff.2 (all_set_insert hzs hx (IH b _ (by omega) hb w hw)))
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
            obtain ⟨t, xs, rfl, hx, hok⟩ := tcv_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i w hw
              obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set (IH b _ (by omega) hb w (eval_set_ok hw))
              split at hv
              · rename_i zs hzs
                cases hv
                exact .set (tcve_iff.2 (all_set_insert_all hzs hx hy))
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
            obtain ⟨t, xs, rfl, hx, hok⟩ := tcv_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · split at hv
              · rename_i zs hzs
                cases hv
                exact .set (tcve_iff.2 (all_set_filter hzs hx))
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
          exact .bag (tcvb_iff.2 (tcv_bag_entries hzs (fun _ _ h => by cases h)
            (Bool.and_eq_true _ _ ▸ hP).1
            (IHP es (by omega)))) (resolve_tag hO hag _)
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
            obtain ⟨t, xs, rfl, hx, ht⟩ := tcv_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · rename_i w hw
              split at hv
              · split at hv
                · rename_i zs hzs
                  cases hv
                  exact .bag (tcvb_iff.2 (all_bag_set_elems hzs hx (IH b _ (by omega) hb w hw))) ht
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
            obtain ⟨t, xs, rfl, hx, ht⟩ := tcv_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · rename_i w hw
              obtain ⟨t', ys, rfl, hy, -⟩ := tcv_bag (IH b _ (by omega) hb w (eval_bag_ok hw))
              split at hv
              · rename_i zs hzs
                cases hv
                exact .bag (tcvb_iff.2 (all_bag_add_all hzs hx hy)) ht
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case BagIntersection a b | BagDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · cases hok
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, ht⟩ := tcv_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · split at hv
              · rename_i zs hzs
                cases hv
                exact .bag (tcvb_iff.2 (all_bag_merge hzs (fun _ _ h => by cases h) hx)) ht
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
              exact .map (tcvm_iff.2 (tcv_map_entries hzs (fun _ _ h => by cases h) hP.1.1
                (IHP es (by omega)))) (IH d _ (by omega) hd w hw)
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
            obtain ⟨k, t, xs, d, rfl, hx, hd, hok⟩ := tcv_map (IH a _ (by omega) ha u hu)
            split at hv
            · rename_i k' hk'
              split at hv
              · rename_i w hw
                dsimp only at hv
                split at hv
                · rename_i zs hzs
                  cases hv
                  exact .map (tcvm_iff.2 (all_map_put_kv (p := fun k w => TCV O P _ k ∧ TCV O P _ w)
                    hzs hx ⟨IH b _ (by omega) hb k' hk', IH c _ (by omega) hc w hw⟩)) hd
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
                obtain ⟨_, _, ys, d2, rfl, hy, hd2, hok⟩ := tcv_map (IH c _ (by omega) hc m2 hm2)
                dsimp only at hv
                split at hv
                · rename_i rest hrest
                  split at hv
                  · rename_i zs hzs
                    cases hv
                    exact .map (tcvm_iff.2 (all_map_take hO hd1 (fun k w hm => (hx k w hm).2) hzs hks
                      (all_map_without_kv (p := fun k w => TCV O P _ k ∧ TCV O P _ w) hrest hy))) hd2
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

theorem tcv_eval_k (hO : O.SoundRest) (hM : CallMono O P) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → TcvH O P n
  | 0, _, _ => fun _ hGT σ Γ e T tys vs hok hE hB hag => tcv_step_s hO hM (fun h => absurd h (by omega))
      hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs hok hE hB hag
  | k + 1, n, _ => fun _ hGT σ Γ e T tys vs hok hE hB hag =>
      tcv_step_s hO hM (fun _ => tcv_eval_k hO hM k (n - 1) (by omega))
        hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs hok hE hB hag

/-- Evaluation gives type-checked expressions, in environments of values of type-checked closures,
such values of their types: at every type. -/
theorem tcv_eval (hO : O.SoundRest) (hM : CallMono O P) (n : Int) : TcvH O P n :=
  tcv_eval_k hO hM _ n (Nat.le_refl _)

/-! ## With any answers -/

/-- The calls of the oracle of any answers are monotone in the fuel, where those of the oracle are:
they are its calls with these answers. -/
theorem callMono_withAnswers (hO : O.Sound) (qa : Question → Bool) :
    CallMono (O.withAnswers qa) P := fun g _ _ hnm f tps tenv vs => by
  rw [← Inox.QEquiv.call_with_eq]
  exact Inox.BridgeWith.call_mono_all hO hnm f tps tenv vs

/-- `C` holds of the values of `f` at `xs`, with all answers that agree with determination. -/
def ResAll (O : Oracle) (P : Program) (f : Value) (xs : List Value) (C : Value → Prop) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n r, apply_with O qa P true n f xs = .Ok r → C r

/-- `ResAll`, with the oracle's answers. -/
theorem ResAll.answer {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program} {f : Value}
    {xs : List Value} {C : Value → Prop} (h : ResAll O P f xs C) :
    ∀ n r, apply O P true n f xs = .Ok r → C r :=
  fun n r ha => h _ hT.consistentC n r (by rwa [apply_with_answer'])

/-- `ResAll` of a weaker condition. -/
theorem ResAll.mono {O : Oracle} {P : Program} {f : Value} {xs : List Value}
    {C D : Value → Prop} (h : ResAll O P f xs C) (hCD : ∀ r, C r → D r) : ResAll O P f xs D :=
  fun qa hqa n r hr => hCD r (h qa hqa n r hr)

/-- `tcv_eval`, with any answers. -/
theorem eval_with_tcv (hO : O.Sound) (qa : Question → Bool)
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) {tys : List TypeBinding}
    {vs : List Binding} (hE : CtxV O P Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) : TCV O P (erase T) v := by
  rw [Inox.QEquiv.eval_with_eq] at hv
  exact tcv_oracle (tcv_eval (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    (callMono_withAnswers hO qa) n GT hGT σ Γ e T tys vs hT
    (fun x T a hx ha => tcv_oracle (hE x T a hx ha)) hB hag v hv)

/-- A function value of the type of function values from `Ts` to `U`, applied with any answers to
values of `Ts`, has values of `U`. -/
theorem apply_with_tcv (hO : O.Sound) (qa : Question → Bool) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCV O P (.FunctionType Ts U) f) {xs : List Value} (hx : TCVL O P Ts xs) {n : Int}
    {r : Value} (hr : apply_with O qa P true n f xs = .Ok r) : TCV O P U r := by
  rw [Inox.QEquiv.apply_with_eq] at hr
  exact tcv_oracle (tcv_apply (fun _ => tcv_eval (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    (callMono_withAnswers hO qa) _) (tcv_oracle hf) (tcvl_oracle hx) hr)

/-- `apply_with_tcv`, with the oracle's answers. -/
theorem apply_tcv (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCV O P (.FunctionType Ts U) f) {xs : List Value} (hx : TCVL O P Ts xs) {n : Int}
    {r : Value} (hr : apply O P true n f xs = .Ok r) : TCV O P U r :=
  apply_with_tcv hO O.answer hf hx (by rwa [apply_with_answer'])

/-- `apply_with_tcv`, as the function values of the link state it. -/
theorem resAll_tcv (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCV O P (.FunctionType Ts U) f) {xs : List Value} (hx : TCVL O P Ts xs) :
    ResAll O P f xs (TCV O P U) := fun qa _ _ _ hr => apply_with_tcv hO qa hf hx hr

end
end Inox.Joined
