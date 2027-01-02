/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Judge
public import Inox.Quotient.CapRep
public import Inox.Quotient.RespRep
import all Inox.Semantics

@[expose] public section


/-!
# The relation of values that can't be told apart

How `R` relates environments, when these bind parameters (`EnvR.bind`) and when a term captures
them (`EnvR.capture`), and values of comparable types: tuples, data values and maps whose parts
are of shapes are related as such exactly when the program finds them equal (`r_tuple_sh`,
`r_adt_sh`, `r_map_sh`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop}

local notation "Rl" => R D O P Rep Te
local notation "RLl" => RL D O P Rep Te
local notation "Env≈" => EnvR D O P Rep Te

/-! ## Lists of values -/

theorem RL.length {Ts : List ST} {xs ys : List Value} (h : RLl Ts xs ys) :
    xs.length = Ts.length ∧ ys.length = Ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

theorem RL.at {Ts : List ST} {xs ys : List Value} (h : RLl Ts xs ys) :
    ∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a → ys[i]? = some b → Rl T a b := by
  induction h with
  | nil => intro i T a b h; simp at h
  | cons h _ ih =>
    intro i T a b h1 h2 h3
    cases i with
    | zero => simp at h1 h2 h3; subst h1 h2 h3; exact h
    | succ i => exact ih i T a b (by simpa using h1) (by simpa using h2) (by simpa using h3)

theorem RL.of : ∀ {Ts : List ST} {xs ys : List Value}, xs.length = Ts.length →
    ys.length = Ts.length →
    (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a → ys[i]? = some b → Rl T a b) →
      RLl Ts xs ys
  | [], [], [], _, _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, h1, h2, h =>
    .cons (h 0 T x y rfl rfl rfl) (RL.of (by simpa using h1) (by simpa using h2)
      fun i T a b e1 e2 e3 => h (i + 1) T a b (by simpa using e1) (by simpa using e2)
        (by simpa using e3))

theorem RL.nth {Ts : List ST} {xs ys : List Value} (h : RLl Ts xs ys) {i : Int} {v : Value} :
    1 ≤ i → nth xs i = .Ok v → ∀ {T : ST}, Ts[(i - 1).toNat]? = some T →
      ∃ w, nth ys i = .Ok w ∧ Rl T v w := by
  induction h generalizing i with
  | nil => intro _ hn; simp [Semantics.nth] at hn
  | @cons T Ts a b as bs hab _ ih =>
    intro hi hn T' hT
    rw [Semantics.nth] at hn ⊢
    split at hn
    · next h1 =>
      subst h1; cases hn
      simp at hT; subst hT
      exact ⟨b, by simp, hab⟩
    · next h1 =>
      have e : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
      rw [e] at hT
      obtain ⟨w, hw, hr⟩ := ih (by omega) hn (by simpa using hT)
      exact ⟨w, by simp only [h1, dite_false]; exact hw, hr⟩

/-- Related fields have related selections. -/
theorem RL.field {fs : List Param} {sel : Id} : ∀ {Ts : List ST} {xs ys : List Value} {v : Value},
    RLl Ts xs ys → select_field fs xs sel = .Ok v →
      ∃ T w, fieldT fs Ts sel = some T ∧ select_field fs ys sel = .Ok w ∧ Rl T v w := by
  induction fs with
  | nil => intro Ts xs ys v _ h; simp [select_field] at h
  | cons p fs ih =>
    obtain ⟨x, t⟩ := p
    intro Ts xs ys v h hv
    cases h with
    | nil => simp [select_field] at hv
    | cons hab t =>
      rw [select_field] at hv
      split at hv
      · next h1 =>
        cases hv
        exact ⟨_, _, by simp [fieldT, h1], by rw [select_field]; simp [h1], hab⟩
      · next h1 =>
        obtain ⟨T, w, e1, e2, e3⟩ := ih t hv
        exact ⟨T, w, by simp [fieldT, h1, e1], by rw [select_field]; simp [h1, e2], e3⟩

/-! ## Environments -/

theorem BindR.keys {vs vs' : List Binding} (h : BindR vs vs') :
    vs.map Canon.key = vs'.map Canon.key := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨x, v, w, rfl, rfl⟩ := h
    simp [Canon.key, ih]

theorem BindR.lookup {vs vs' : List Binding} (h : BindR vs vs') {x : Id} {v : Value}
    (hv : lookup_var vs x = .Ok v) : ∃ w, lookup_var vs' x = .Ok w := by
  induction h with
  | nil => simp [lookup_var] at hv
  | cons h _ ih =>
    obtain ⟨y, a, b, rfl, rfl⟩ := h
    rw [lookup_var] at hv ⊢
    split at hv
    · next e => exact ⟨b, by simp [e]⟩
    · next e => simp only [e, dite_false]; exact ih hv

theorem EnvR.lookup {Γ : List (Id × ST)} {vs vs' : List Binding} (h : Env≈ Γ vs vs') {x : Id}
    {T : ST} {v : Value} (hx : look Γ x = some T) (hv : lookup_var vs x = .Ok v) :
    ∃ w, lookup_var vs' x = .Ok w ∧ Rl T v w :=
  let ⟨w, hw⟩ := h.1.lookup hv
  ⟨w, hw, h.2 x T v w hx hv hw⟩

theorem EnvR.nil : Env≈ [] [] [] := ⟨.nil, fun _ _ _ _ h => by simp [look] at h⟩

theorem EnvR.cons {Γ : List (Id × ST)} {vs vs' : List Binding} (h : Env≈ Γ vs vs') (x : Id)
    {T : ST} {v w : Value} (hv : Rl T v w) :
    Env≈ ((x, T) :: Γ) (.Binding x v :: vs) (.Binding x w :: vs') := by
  refine ⟨.cons ⟨x, v, w, rfl, rfl⟩ h.1, fun y U a b hy ha hb => ?_⟩
  rw [look] at hy
  rw [lookup_var] at ha hb
  by_cases e : y = x
  · simp only [e, ite_true, Option.some.injEq] at hy
    simp only [e, dite_true, Result.Ok.injEq] at ha hb
    subst hy ha hb; exact hv
  · simp only [e, ite_false] at hy
    simp only [e, dite_false] at ha hb
    exact h.2 y U a b hy ha hb

/-- Related arguments bound to parameters. -/
theorem EnvR.bind {Γ : List (Id × ST)} {vs vs' : List Binding} (h : Env≈ Γ vs vs') :
    ∀ {ids : List Id} {Ts : List ST} {xs ys : List Value} {bs : List Binding}, RLl Ts xs ys →
      bind_all ids xs = .Ok bs → ∃ bs', bind_all ids ys = .Ok bs' ∧
        Env≈ (ids.zip Ts ++ Γ) (append_env bs vs) (append_env bs' vs')
  | [], _, _, _, _, .nil, hb => by
    rw [bind_all] at hb; cases hb
    exact ⟨[], by rw [bind_all], by simpa [append_env] using h⟩
  | [], _, _, _, _, .cons _ _, hb => by simp [bind_all] at hb
  | _ :: _, _, _, _, _, .nil, hb => by simp [bind_all] at hb
  | x :: ids, _, _, _, bs, .cons hab t, hb => by
    rw [bind_all] at hb
    split at hb
    · next bs1 h1 =>
      cases hb
      obtain ⟨bs', e, h'⟩ := EnvR.bind h t h1
      refine ⟨_, by rw [bind_all, e], ?_⟩
      simp only [List.zip_cons_cons, List.cons_append, append_env]
      exact h'.cons x hab
    · cases hb
    · cases hb

theorem bindR_insert {b b' : Binding} {vs vs' : List Binding} (h : BindR vs vs')
    (hb : ∃ x v w, b = .Binding x v ∧ b' = .Binding x w) :
    BindR (insert_binding b vs) (insert_binding b' vs') := by
  induction h with
  | nil => exact .cons hb .nil
  | cons h1 t ih =>
    obtain ⟨x, v, w, rfl, rfl⟩ := id hb
    obtain ⟨y, a, c, rfl, rfl⟩ := id h1
    simp only [insert_binding]
    split
    · exact .cons hb (.cons h1 t)
    · exact .cons h1 ih

theorem BindR.capture {e : Expr} {vs vs' : List Binding} (h : BindR vs vs') :
    BindR (sort_bindings (trim_vars e [] vs)) (sort_bindings (trim_vars e [] vs')) := by
  have t : ∀ seen, BindR (trim_vars e seen vs) (trim_vars e seen vs') := by
    induction h with
    | nil => intro _; exact .nil
    | cons h1 _ ih =>
      intro seen
      obtain ⟨y, a, c, rfl, rfl⟩ := id h1
      simp only [trim_vars]
      split
      · exact .cons h1 (ih _)
      · exact ih _
  have t := t []
  clear h
  revert t
  generalize trim_vars e [] vs = us
  generalize trim_vars e [] vs' = us'
  intro t
  induction t with
  | nil => exact .nil
  | cons h1 _ ih => exact bindR_insert ih h1

/-- A variable that a term captures has the value that the environment gives it. -/
theorem lookup_capture {e : Expr} {l : List Binding} {x : Id} {w : Value}
    (h : lookup_var (sort_bindings (trim_vars e [] l)) x = .Ok w) : lookup_var l x = .Ok w := by
  by_cases hx : occurs_free x e = true
  · exact (Canon.lookup_sort_trim hx l).symm.trans h
  · have : lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck :=
      Canon.lookup_not_mem fun v hm =>
        hx ((Canon.mem_trim e [] l x v).1 (Canon.mem_sort.mp hm)).1
    rw [this] at h; cases h

/-- The environments that a term captures of related environments are related. -/
theorem EnvR.capture {Γ : List (Id × ST)} {vs vs' : List Binding} (h : Env≈ Γ vs vs') (e : Expr) :
    Env≈ Γ (sort_bindings (trim_vars e [] vs)) (sort_bindings (trim_vars e [] vs')) :=
  ⟨h.1.capture, fun x T v w hx hv hw => h.2 x T v w hx (lookup_capture hv) (lookup_capture hw)⟩

/-- Environments that closures may capture: those that bind the same variables to the same values,
or to related ones of a type to capture. -/
def CapR (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Te : List TypeBinding → List TypeBinding → Prop) : List Binding → List Binding → Prop :=
  List.Forall₂ fun b b' => ∃ x v w, b = .Binding x v ∧ b' = .Binding x w ∧
    (v ≠ w → ∃ T, D.Cap T ∧ R D O P Rep Te T v w)

/-- An environment and itself. -/
theorem CapR.refl {vs : List Binding} : CapR D O P Rep Te vs vs := by
  induction vs with
  | nil => exact .nil
  | cons b vs ih => obtain ⟨x, v⟩ := b; exact .cons ⟨x, v, v, rfl, rfl, fun h => absurd rfl h⟩ ih

local notation "Cap≈" => CapR D O P Rep Te

theorem CapR.binds {vs vs' : List Binding} (h : Cap≈ vs vs') : BindR vs vs' :=
  h.imp fun _ _ ⟨x, v, w, h1, h2, _⟩ => ⟨x, v, w, h1, h2⟩

/-- Values related at a type are related at those that it names. -/
theorem r_proj {T U : ST} {a b : Value} (h : T.Proj U) : R D O P Rep Te T a b → R D O P Rep Te U a b := by
  induction h with
  | refl => exact id
  | left _ ih => intro r; cases r with | both r _ => exact ih r
  | right _ ih => intro r; cases r with | both _ r => exact ih r

/-- The values that a term captures, where its free variables have types to capture. -/
theorem EnvR.caps {Γ : List (Id × ST)} {vs vs' : List Binding} (h : Env≈ Γ vs vs') {e : Expr}
    (hc : Captures D Γ e) :
    Cap≈ (sort_bindings (trim_vars e [] vs)) (sort_bindings (trim_vars e [] vs')) := by
  have key : ∀ {us us' : List Binding}, BindR us us' →
      (∀ b ∈ us, b ∈ trim_vars e [] vs) → (∀ b ∈ us', b ∈ trim_vars e [] vs') → Cap≈ us us' := by
    intro us us' hb
    induction hb with
    | nil => intro _ _; exact .nil
    | cons h1 _ ih =>
      intro m1 m2
      obtain ⟨x, v, w, rfl, rfl⟩ := h1
      obtain ⟨hf, -, hv⟩ := (Canon.mem_trim e [] vs x v).1 (m1 _ List.mem_cons_self)
      obtain ⟨-, -, hw⟩ := (Canon.mem_trim e [] vs' x w).1 (m2 _ List.mem_cons_self)
      obtain ⟨T, U, hT, hU, hC⟩ := hc x hf
      exact .cons ⟨x, v, w, rfl, rfl, fun _ => ⟨U, hC, r_proj hU (h.2 x T v w hT hv hw)⟩⟩
        (ih (fun b m => m1 b (List.mem_cons_of_mem _ m)) fun b m => m2 b (List.mem_cons_of_mem _ m))
  exact key h.1.capture (fun b m => Canon.mem_sort.1 m) fun b m => Canon.mem_sort.1 m

/-- Related environments whose values are replaced by related ones are related. -/
theorem EnvR.map {Γ : List (Id × ST)} {vs vs' : List Binding} {r r' : Value → Value} (h : Env≈ Γ vs vs')
    (hr : ∀ T v w, R D O P Rep Te T v w → R D O P Rep Te T (r v) (r' w)) :
    Env≈ Γ (vs.map (mapBind r)) (vs'.map (mapBind r')) := by
  refine ⟨?_, fun x T v w hx hv hw => ?_⟩
  · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.1.imp ?_))
    rintro _ _ ⟨x, v, w, rfl, rfl⟩
    exact ⟨x, r v, r' w, rfl, rfl⟩
  · rw [lookup_mapBind] at hv hw
    split at hv <;> cases hv
    next v hv =>
    split at hw <;> cases hw
    next w hw => exact hr _ _ _ (h.2 x T v w hx hv hw)

/-- `EnvR.caps` where the captured values are replaced by related ones. -/
theorem EnvR.capsMap {Γ : List (Id × ST)} {vs vs' : List Binding} {r r' : Value → Value} (h : Env≈ Γ vs vs')
    {e : Expr} (hc : Captures D Γ e)
    (hr : ∀ T v w, R D O P Rep Te T v w → R D O P Rep Te T (r v) (r' w)) :
    Cap≈ ((sort_bindings (trim_vars e [] vs)).map (mapBind r))
      ((sort_bindings (trim_vars e [] vs')).map (mapBind r')) := by
  have key : ∀ {us us' : List Binding}, BindR us us' →
      (∀ b ∈ us, b ∈ trim_vars e [] vs) → (∀ b ∈ us', b ∈ trim_vars e [] vs') →
        Cap≈ (us.map (mapBind r)) (us'.map (mapBind r')) := by
    intro us us' hb
    induction hb with
    | nil => intro _ _; exact .nil
    | cons h1 _ ih =>
      intro m1 m2
      obtain ⟨x, v, w, rfl, rfl⟩ := h1
      obtain ⟨hf, -, hv⟩ := (Canon.mem_trim e [] vs x v).1 (m1 _ List.mem_cons_self)
      obtain ⟨-, -, hw⟩ := (Canon.mem_trim e [] vs' x w).1 (m2 _ List.mem_cons_self)
      obtain ⟨T, U, hT, hU, hC⟩ := hc x hf
      exact .cons ⟨x, r v, r' w, rfl, rfl, fun _ => ⟨U, hC, r_proj hU (hr _ _ _ (h.2 x T v w hT hv hw))⟩⟩
        (ih (fun b m => m1 b (List.mem_cons_of_mem _ m)) fun b m => m2 b (List.mem_cons_of_mem _ m))
  exact key h.1.capture (fun b m => Canon.mem_sort.1 m) fun b m => Canon.mem_sort.1 m

/-- The types of the values of related bindings. -/
theorem CapR.types {vs vs' : List Binding} (h : Cap≈ vs vs') :
    ∃ τ : Nat → ST, ∀ (i : Nat) x y v w, vs[i]? = some (.Binding x v) →
      vs'[i]? = some (.Binding y w) → v ≠ w → D.Cap (τ i) ∧ Rl (τ i) v w := by
  induction h with
  | nil => exact ⟨fun _ => .prop, fun i x y v w h => by simp at h⟩
  | cons h1 _ ih =>
    obtain ⟨τ, hτ⟩ := ih
    obtain ⟨z, a, c, rfl, rfl, hs⟩ := h1
    by_cases e : a = c
    · refine ⟨fun i => match i with | 0 => .prop | i + 1 => τ i, fun i x y v w e1 e2 hn => ?_⟩
      cases i with
      | zero => simp at e1 e2; exact absurd (e1.2.symm.trans (e.trans e2.2)) hn
      | succ i => exact hτ i x y v w (by simpa using e1) (by simpa using e2) hn
    · obtain ⟨U, hU, hs⟩ := hs e
      refine ⟨fun i => match i with | 0 => U | i + 1 => τ i, fun i x y v w e1 e2 hn => ?_⟩
      cases i with
      | zero => simp at e1 e2; obtain ⟨-, rfl⟩ := e1; obtain ⟨-, rfl⟩ := e2; exact ⟨hU, hs⟩
      | succ i => exact hτ i x y v w (by simpa using e1) (by simpa using e2) hn

theorem bindR_of : ∀ {vs vs' : List Binding}, vs.map Canon.key = vs'.map Canon.key → BindR vs vs'
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | .Binding x v :: vs, .Binding y w :: vs', hk => by
    simp only [List.map_cons, List.cons.injEq, Canon.key] at hk
    obtain ⟨rfl, hk⟩ := hk
    exact .cons ⟨x, v, w, rfl, rfl⟩ (bindR_of hk)

/-- Closures of the same checked code in related environments are related. -/
theorem r_clo {ps : List Param} {b : Expr} {tys tys' : List TypeBinding} {vs vs' : List Binding}
    {Ts : List ST} {U : ST} {Γ : List (Id × ST)} (hl : Ts.length = ps.length)
    (hj : J D O P tys ((param_ids ps).zip Ts ++ Γ) b U) (ht : Te tys tys') (hc : Cap≈ vs vs')
    (he : Env≈ Γ vs vs') :
    Rl (.fn Ts U) (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys' vs')) :=
  let ⟨τ, h⟩ := hc.types
  .clo Γ τ hl hj ht he.1.keys (fun i x y v w a b c => (h i x y v w a b c).1)
    (fun i x y v w a b c => (h i x y v w a b c).2) he.2

theorem r_prop {e : Expr} {tys tys' : List TypeBinding} {vs vs' : List Binding}
    {Γ : List (Id × ST)} (hj : J D O P tys Γ e .prop) (ht : Te tys tys') (hc : Cap≈ vs vs')
    (he : Env≈ Γ vs vs') : Rl .prop (.PropV e (.Env tys vs)) (.PropV e (.Env tys' vs')) :=
  let ⟨τ, h⟩ := hc.types
  .prop Γ τ hj ht he.1.keys (fun i x y v w a b c => (h i x y v w a b c).1)
    (fun i x y v w a b c => (h i x y v w a b c).2) he.2

theorem r_clo_inv {Ts : List ST} {U : ST} {f g : Value} (hn : ¬ D.Opaque)
    (h : Rl (.fn Ts U) f g) : (D.Fn Ts U f ∧ g = f) ∨
    ∃ ps b tys tys' vs vs' Γ, f = .ClosureV ps b (.Env tys vs) ∧
      g = .ClosureV ps b (.Env tys' vs') ∧ Ts.length = ps.length ∧
      J D O P tys ((param_ids ps).zip Ts ++ Γ) b U ∧ Te tys tys' ∧ Env≈ Γ vs vs' := by
  cases h with
  | clo Γ τ hl hj ht hk _ _ hv =>
    exact .inr ⟨_, _, _, _, _, _, Γ, rfl, rfl, hl, hj, ht, bindR_of hk, hv⟩
  | opq h => exact .inl ⟨h.resolve_left hn, rfl⟩

theorem r_prop_inv {f g : Value} (h : Rl .prop f g) : ∃ e tys tys' vs vs' Γ,
    f = .PropV e (.Env tys vs) ∧ g = .PropV e (.Env tys' vs') ∧ J D O P tys Γ e .prop ∧
      Te tys tys' ∧ Env≈ Γ vs vs' := by
  cases h with
  | prop Γ τ hj ht hk _ _ hv =>
    exact ⟨_, _, _, _, _, Γ, rfl, rfl, hj, ht, bindR_of hk, hv⟩

/-! ## Maps -/

theorem r_map {K : Shape} {V : ST} {t u t' u' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (ht : CountIs P t (progKeyN P (keyTy K))) (ht' : CountIs P t' (progKeyN P (keyTy K))) :
    Rl (.map K V) (.MapV t u xs d) (.MapV t' u' ys d') ↔
      MapR O P D.F Rep (keyTy K) K (Rl V) xs d ys d' := by
  constructor
  · intro h
    cases h with
    | map l r h1 h2 h3 h4 h5 h5l h5r h6 =>
      exact ⟨fun k v m => ⟨h1 k v m, _, h3 k v m⟩, fun k v m => ⟨h2 k v m, _, h4 k v m⟩,
        (Classical.em _).elim .inr fun h => .inl (h5 h), ⟨_, h5l⟩, ⟨_, h5r⟩, h6⟩
  · intro h
    refine .map (fun v => Classical.epsilon fun w => Rl V v w)
      (fun w => Classical.epsilon fun v => Rl V v w) (fun k v m => (h.left k v m).1)
      (fun k v m => (h.right k v m).1) (fun k v m => ?_) (fun k v m => ?_) h.dflt.resolve_right
      (Classical.epsilon_spec h.dl) (Classical.epsilon_spec h.dr) h.get ht ht'
    · exact Classical.epsilon_spec (h.left k v m).2
    · exact Classical.epsilon_spec (h.right k v m).2

theorem r_map_left {K : Shape} {V : ST} {t u t' u' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (h : Rl (.map K V) (.MapV t u xs d) (.MapV t' u' ys d')) :
    MapR O P D.F Rep (keyTy K) K (Rl V) xs d ys d' := by
  cases h with
  | map l r h1 h2 h3 h4 h5 h5l h5r h6 =>
    exact ⟨fun k v m => ⟨h1 k v m, _, h3 k v m⟩, fun k v m => ⟨h2 k v m, _, h4 k v m⟩,
      (Classical.em _).elim .inr fun h => .inl (h5 h), ⟨_, h5l⟩, ⟨_, h5r⟩, h6⟩

theorem r_map_inv {K : Shape} {V : ST} {a b : Value} (h : Rl (.map K V) a b) :
    ∃ t u xs d t' u' ys d', a = .MapV t u xs d ∧ b = .MapV t' u' ys d' ∧
      MapR O P D.F Rep (keyTy K) K (Rl V) xs d ys d' ∧ CountIs P t (progKeyN P (keyTy K)) ∧
        CountIs P t' (progKeyN P (keyTy K)) := by
  cases h with
  | map l r h1 h2 h3 h4 h5 h5l h5r h6 h7 h8 =>
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, (r_map (u := .UnitType) (u' := .UnitType) h7 h8).1
      (.map l r h1 h2 h3 h4 h5 h5l h5r h6 h7 h8),
      h7, h8⟩

theorem r_sh {S : Shape} {a b : Value} : Rl (.sh S) a b ↔ Alike O P D.F Rep S a b :=
  ⟨fun h => by cases h with | sh h => exact h, .sh⟩

theorem r_rep {f : Id} {θ : List Ty} {a b : Value} : Rl (.rep f θ) a b ↔ RepR O P Rep f θ a b :=
  ⟨fun h => by cases h with | rep h => exact h, .rep⟩

theorem r_tup_inv {Ts : List ST} {a b : Value} (h : Rl (.tup Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RLl Ts xs ys := by
  cases h with | tup h1 h2 h3 => exact ⟨_, _, rfl, rfl, .of h1 h2 h3⟩

theorem r_tup {Ts : List ST} {xs ys : List Value} (h : RLl Ts xs ys) :
    Rl (.tup Ts) (.TupleV xs) (.TupleV ys) := .tup h.length.1 h.length.2 h.at

theorem r_raw_inv {s : Id} {θ : List Ty} {a b : Value} (h : Rl (.raw s θ) a b) :
    ∃ c Ts xs ys, a = .ADTV c θ xs ∧ b = .ADTV c θ ys ∧ ctorSort P c = some s ∧
      sort_equality P c = none ∧ D.FT c θ = some Ts ∧ RLl Ts xs ys := by
  cases h with
  | raw h0 h1 h2 h3 h4 h5 => exact ⟨_, _, _, _, rfl, rfl, h0, h1, h2, .of h3 h4 h5⟩

theorem r_raw {s c : Id} {θ : List Ty} {Ts : List ST} {xs ys : List Value}
    (h0 : ctorSort P c = some s) (h1 : sort_equality P c = none) (h2 : D.FT c θ = some Ts)
    (h : RLl Ts xs ys) : Rl (.raw s θ) (.ADTV c θ xs) (.ADTV c θ ys) :=
  .raw h0 h1 h2 h.length.1 h.length.2 h.at

theorem r_adt_inv {s : Id} {θ : List Ty} {a b : Value} (h : Rl (.adt s θ) a b) :
    ∃ c Ts xs ys, a = .ADTV c θ xs ∧ b = .ADTV c θ ys ∧ ctorSort P c = some s ∧
      sort_equality P c = none ∧ D.FT c θ = some Ts ∧ RLl Ts xs ys ∧ Valid O P c θ xs ∧
        Valid O P c θ ys := by
  cases h with
  | adt h0 h1 h2 h3 h4 h5 h6 h7 =>
    exact ⟨_, _, _, _, rfl, rfl, h0, h1, h2, .of h3 h4 h5, h6, h7⟩

theorem r_adt {s c : Id} {θ : List Ty} {Ts : List ST} {xs ys : List Value}
    (h0 : ctorSort P c = some s) (h1 : sort_equality P c = none) (h2 : D.FT c θ = some Ts)
    (h : RLl Ts xs ys) (h3 : Valid O P c θ xs) (h4 : Valid O P c θ ys) :
    Rl (.adt s θ) (.ADTV c θ xs) (.ADTV c θ ys) :=
  .adt h0 h1 h2 h.length.1 h.length.2 h.at h3 h4

theorem r_adt_raw {s : Id} {θ : List Ty} {a b : Value} (h : Rl (.adt s θ) a b) :
    Rl (.raw s θ) a b :=
  let ⟨_, _, _, _, e1, e2, h0, h1, h2, h3, _⟩ := r_adt_inv h
  e1 ▸ e2 ▸ r_raw h0 h1 h2 h3

/-- A value that is related to another is related to itself. -/
theorem r_left (hO : O.Sound) (hL : Laws O P Rep)
    (hs : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality P c = some f) (hr : ∀ tys, Te tys tys)
    {T : ST} {a b : Value} (h : R D O P Rep Te T a b) : R D O P Rep Te T a a := by
  induction h with
  | sh h => exact .sh (alike_refl hO hL h.1)
  | tup h1 h2 _ ih =>
    refine .tup h1 h1 fun i T a b e1 e2 e3 => ?_
    rw [e2] at e3; cases e3
    have hi := (List.getElem?_eq_some_iff.1 e2).1
    exact ih i T a _ e1 e2 (List.getElem?_eq_getElem (by omega))
  | adt h0 h1 h2 h3 h4 _ v1 _ ih =>
    refine .adt h0 h1 h2 h3 h3 (fun i T a b e1 e2 e3 => ?_) v1 v1
    rw [e2] at e3; cases e3
    have hi := (List.getElem?_eq_some_iff.1 e2).1
    exact ih i T a _ e1 e2 (List.getElem?_eq_getElem (by omega))
  | raw h0 h1 h2 h3 h4 _ ih =>
    refine .raw h0 h1 h2 h3 h3 fun i T a b e1 e2 e3 => ?_
    rw [e2] at e3; cases e3
    have hi := (List.getElem?_eq_some_iff.1 e2).1
    exact ih i T a _ e1 e2 (List.getElem?_eq_getElem (by omega))
  | map l r h1 _ _ _ _ _ _ _ i7 _ ih3 _ _ ih5l _ ih6 =>
    exact .map id id h1 h1 (fun k v m => ih3 k v m) (fun k v m => ih3 k v m) (fun _ => ih5l)
      ih5l ih5l (fun k hk => ih6 k hk) i7 i7
  | @clo ps b tys tys' vs vs' Ts U Γ τ hl hj _ hk _ _ _ _ ih =>
    refine r_clo hl hj (hr tys) .refl ⟨CapR.refl (D := D) (O := O) (P := P) (Rep := Rep)
      (Te := Te) |>.binds, fun x T v w hx hv hw => ?_⟩
    rw [hv] at hw; cases hw
    obtain ⟨w, hw⟩ := (bindR_of hk).lookup hv
    exact ih x T v w hx hv hw
  | opq h => exact .opq h
  | @prop e tys tys' vs vs' Γ τ hj _ hk _ _ _ _ ih =>
    refine r_prop hj (hr tys) .refl ⟨CapR.refl (D := D) (O := O) (P := P) (Rep := Rep)
      (Te := Te) |>.binds, fun x T v w hx hv hw => ?_⟩
    rw [hv] at hw; cases hw
    obtain ⟨w, hw⟩ := (bindR_of hk).lookup hv
    exact ih x T v w hx hv hw
  | rep h =>
    obtain ⟨c, hc⟩ := hs h.1
    exact .rep ⟨h.1, h.1, hL.refl c _ _ _ hc h.1⟩
  | both _ _ iha ihb => exact .both iha ihb

section
variable (hO : O.Sound) (hL : Laws O P Rep)
include hO

/-- Lists of values of shapes that are alike position by position are those that compare
equal. -/
theorem rl_sh (hL : Laws O P Rep) {Ss : List Shape} {xs ys : List Value} :
    RLl (Ss.map .sh) xs ys ↔ xs.length = Ss.length ∧ ys.length = Ss.length ∧
      (∀ p ∈ xs.zip Ss, HasS O P D.F Rep p.2 p.1) ∧ (∀ p ∈ ys.zip Ss, HasS O P D.F Rep p.2 p.1) ∧
      (∀ p ∈ xs.zip Ss, Pos O P D.F p.2 p.1) ∧ (∀ p ∈ ys.zip Ss, Pos O P D.F p.2 p.1) ∧ Ev (fun n => O.values_eq P n xs ys) true := by
  have key : ∀ {xs ys : List Value}, xs.length = Ss.length → ys.length = Ss.length →
      (∀ p ∈ xs.zip Ss, HasS O P D.F Rep p.2 p.1) → (∀ p ∈ ys.zip Ss, HasS O P D.F Rep p.2 p.1) →
      Ev (fun n => O.values_eq P n xs ys) ((xs.zip ys).all fun p => eqB O P p.1 p.2) := by
    intro xs ys h1 h2 h3 h4
    refine ev_values_eq hO.toSoundRest (eqB O P) (h1.trans h2.symm) fun p hp => ?_
    obtain ⟨S, s1, s2⟩ := zip_common h1 h2 h3 h4 p hp
    exact veq_eqB (veq_total hO hL s1 s2)
  constructor
  · intro h
    have h1 : xs.length = Ss.length := by simpa using h.length.1
    have h2 : ys.length = Ss.length := by simpa using h.length.2
    have al : ∀ (i : Nat) S a b, Ss[i]? = some S → xs[i]? = some a → ys[i]? = some b →
        Alike O P D.F Rep S a b := fun i S a b e1 e2 e3 =>
      r_sh.1 (h.at i (.sh S) a b (by simp [e1]) e2 e3)
    have gx : ∀ (i : Nat) a, xs[i]? = some a → ∃ S b, Ss[i]? = some S ∧ ys[i]? = some b := by
      intro i a e
      have hi : i < xs.length := (List.getElem?_eq_some_iff.1 e).1
      exact ⟨Ss[i]'(h1 ▸ hi), ys[i]'(h2 ▸ h1 ▸ hi), List.getElem?_eq_getElem _,
        List.getElem?_eq_getElem _⟩
    have gy : ∀ (i : Nat) b, ys[i]? = some b → ∃ S a, Ss[i]? = some S ∧ xs[i]? = some a := by
      intro i a e
      have hi : i < ys.length := (List.getElem?_eq_some_iff.1 e).1
      exact ⟨Ss[i]'(h2 ▸ hi), xs[i]'(h1 ▸ h2 ▸ hi), List.getElem?_eq_getElem _,
        List.getElem?_eq_getElem _⟩
    have sx : ∀ p ∈ xs.zip Ss, HasS O P D.F Rep p.2 p.1 := by
      rintro ⟨a, S⟩ hp
      obtain ⟨i, e1, e2⟩ := mem_zip_iff.1 hp
      obtain ⟨S', b, e3, e4⟩ := gx i a e1
      exact (al i S a b e2 e1 e4).1.1
    have sy : ∀ p ∈ ys.zip Ss, HasS O P D.F Rep p.2 p.1 := by
      rintro ⟨b, S⟩ hp
      obtain ⟨i, e1, e2⟩ := mem_zip_iff.1 hp
      obtain ⟨S', a, e3, e4⟩ := gy i b e1
      exact (al i S a b e2 e4 e1).2.1.1
    refine ⟨h1, h2, sx, sy, ?_, ?_, ?_⟩
    · rintro ⟨a, S⟩ hp
      obtain ⟨i, e1, e2⟩ := mem_zip_iff.1 hp
      obtain ⟨S', b, e3, e4⟩ := gx i a e1
      exact (al i S a b e2 e1 e4).1.2
    · rintro ⟨b, S⟩ hp
      obtain ⟨i, e1, e2⟩ := mem_zip_iff.1 hp
      obtain ⟨S', a, e3, e4⟩ := gy i b e1
      exact (al i S a b e2 e4 e1).2.1.2
    · have := key h1 h2 sx sy
      rwa [show ((xs.zip ys).all fun p => eqB O P p.1 p.2) = true from ?_] at this
      rw [List.all_eq_true]
      rintro ⟨a, b⟩ hp
      obtain ⟨i, e1, e2⟩ := mem_zip_iff.1 hp
      obtain ⟨S, b', e3, e4⟩ := gx i a e1
      exact eqB_of_veq (al i S a b e3 e1 e2).2.2
  · rintro ⟨h1, h2, sx, sy, px, py, hv⟩
    have e := Ev.unique (key h1 h2 sx sy) hv
    rw [List.all_eq_true] at e
    refine .of (by simpa using h1) (by simpa using h2) fun i T a b e1 e2 e3 => ?_
    simp only [List.getElem?_map, Option.map_eq_some_iff] at e1
    obtain ⟨S, e1, rfl⟩ := e1
    have g1 : Good O P D.F Rep S a :=
      ⟨sx (a, S) (mem_zip_iff.2 ⟨i, e2, e1⟩), px (a, S) (mem_zip_iff.2 ⟨i, e2, e1⟩)⟩
    have g2 : Good O P D.F Rep S b :=
      ⟨sy (b, S) (mem_zip_iff.2 ⟨i, e3, e1⟩), py (b, S) (mem_zip_iff.2 ⟨i, e3, e1⟩)⟩
    exact .sh ((alike_eqB hO hL g1 g2).2 (e (a, b) (mem_zip_iff.2 ⟨i, e2, e3⟩)))

include hL

theorem r_tuple_sh {Ss : List Shape} {a b : Value} :
    Rl (.tup (Ss.map .sh)) a b ↔ Rl (.sh (.tuple Ss)) a b := by
  constructor
  · intro h
    obtain ⟨xs, ys, rfl, rfl, h'⟩ := r_tup_inv h
    obtain ⟨h1, h2, sx, sy, px, py, hv⟩ := (rl_sh hO hL).1 h'
    refine .sh ⟨⟨.tuple h1 sx, .tuple px⟩, ⟨.tuple h2 sy, .tuple py⟩, hv.of_eq ⟨0, fun m _ e => ?_⟩⟩
    rw [ve_tuple hO.toSoundRest]; exact e
  · intro h
    obtain ⟨⟨ha, pa⟩, ⟨hb, pb⟩, hv⟩ := r_sh.1 h
    cases ha with | tuple h1 sx =>
    cases hb with | tuple h2 sy =>
    cases pa with
    | base hk => cases hk
    | tuple px =>
    cases pb with
    | base hk => cases hk
    | tuple py =>
    refine r_tup ((rl_sh hO hL).2 ⟨h1, h2, sx, sy, px, py, hv.of_eq ⟨0, fun m _ e => ?_⟩⟩)
    rw [ve_tuple hO.toSoundRest] at e; exact e

theorem r_adt_sh {s : Id} {θ : List Ty} (hc : CmpSort D P s θ) {a b : Value} :
    Rl (.adt s θ) a b ↔ Rl (.sh (.adt s θ)) a b := by
  constructor
  · intro h
    obtain ⟨c, Ts, xs, ys, rfl, rfl, h1, h2, h3, h', v1, v2⟩ := r_adt_inv h
    obtain ⟨-, Ss, e1, e2⟩ := hc c h1
    rw [e2] at h3; cases h3
    obtain ⟨l1, l2, sx, sy, px, py, hv⟩ := (rl_sh hO hL).1 h'
    refine .sh ⟨⟨.adt h1 h2 e1 l1 sx, .adt v1 fun ss e => by rw [e1] at e; cases e; exact px⟩,
      ⟨.adt h1 h2 e1 l2 sy, .adt v2 fun ss e => by rw [e1] at e; cases e; exact py⟩,
      hv.of_eq ⟨0, fun m _ e => ?_⟩⟩
    rw [ve_adt_none hO.toSoundRest h2, ite_eq_left rfl]; exact e
  · intro h
    obtain ⟨⟨ha, pa⟩, ⟨hb, pb⟩, hv⟩ := r_sh.1 h
    cases ha with
    | quot h1 h2 _ => rw [(hc _ h1).1] at h2; cases h2
    | @adt _ c _ Ss xs h1 h2 h3 l1 sx =>
    cases hb with
    | quot h1 h2 _ => rw [(hc _ h1).1] at h2; cases h2
    | @adt _ c' _ Ss' ys h1' h2' h3' l2 sy =>
    obtain ⟨n, hn⟩ := hv.at
    rw [ve_adt_none hO.toSoundRest h2] at hn
    split at hn
    · next e =>
      subst e
      rw [h3] at h3'; cases h3'
      cases pa with
      | base hk => cases hk
      | quot hk => rw [h2] at hk; cases hk
      | adt v1 px =>
      cases pb with
      | base hk => cases hk
      | quot hk => rw [h2] at hk; cases hk
      | adt v2 py =>
      obtain ⟨-, Ss1, e1, e2⟩ := hc c h1
      rw [h3] at e1; cases e1
      refine r_adt h1 h2 e2 ((rl_sh hO hL).2 ⟨l1, l2, sx, sy, px _ h3, py _ h3, hv.of_eq ⟨0, fun m _ e => ?_⟩⟩)
        v1 v2
      rw [ve_adt_none hO.toSoundRest h2, ite_eq_left rfl] at e; exact e
    · cases hn

theorem r_map_sh {K W : Shape} {a b : Value} :
    Rl (.map K (.sh W)) a b ↔ Rl (.sh (.map (keyTy K) K W)) a b := by
  have hC := keysCount_of_keysOk (P := P) hO (keysOk_keyTy K)
  have e : (Rl (.sh W)) = Alike O P D.F Rep W := by
    funext x y; exact propext r_sh
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, h', i1, i2⟩ := r_map_inv h
    rw [e] at h'
    exact .sh ((alike_map hO hL hC i1 i2).2 h')
  · intro h
    have h := r_sh.1 h
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, _, i1, i2⟩ := alike_map_inv h
    rw [r_map i1 i2, e]
    exact (alike_map hO hL hC i1 i2).1 h

omit hL in
/-- Two representations that the equivalence holds of are of equal values of the quotient. -/
theorem r_abs {s c g : Id} {θ : List Ty} {x y : Value} (h1 : ctorSort P c = some s)
    (h2 : sort_equality P c = some g) (h : RepR O P Rep g θ x y) :
    Rl (.sh (.adt s θ)) (.ADTV c θ [x]) (.ADTV c θ [y]) := by
  obtain ⟨hx, hy, h⟩ := h
  exact .sh ⟨⟨.quot h1 h2 hx, .quot h2⟩, ⟨.quot h1 h2 hy, .quot h2⟩, (veq_quot_true hO h2).2 h⟩

omit hL in
/-- Equal values of a quotient have representations that the equivalence holds of. -/
theorem r_rep_of {s g sel : Id} {θ : List Ty} {a b : Value} (hs : RepSel P s sel g)
    (h : Rl (.sh (.adt s θ)) a b) : ∃ c d x y, a = .ADTV c θ [x] ∧ b = .ADTV d θ [y] ∧
      ctorSort P c = some s ∧ ctorSort P d = some s ∧ RepR O P Rep g θ x y := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, hv⟩ := r_sh.1 h
  cases ha with
  | adt h1 h2 => rw [(hs _ h1).1] at h2; cases h2
  | @quot _ c f _ x h1 h2 hx =>
  cases hb with
  | adt h1 h2 => rw [(hs _ h1).1] at h2; cases h2
  | @quot _ d f' _ y h1' h2' hy =>
  have e1 := (hs _ h1).1
  have e2 := (hs _ h1').1
  rw [e1] at h2; cases h2
  rw [e2] at h2'; cases h2'
  exact ⟨c, d, x, y, rfl, rfl, h1, h1', hx, hy, (veq_quot_true hO e1).1 hv⟩

end

end

end Inox.Quotient
