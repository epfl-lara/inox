/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamsPair
public import Inox.Joined.PairDrop
public import Inox.Joined.ApplyAdmitted
import all Inox.Semantics

@[expose] public section

/-!
# The lambdas of the body of an admitted closure

The lambdas that evaluating the body of a closure comes to, a closure equivalent to it comes to as
well (`lam_transport`): their closures, in environments that agree with that of the first closure
outside the binders that evaluation adds, are equivalent to closures of the lambdas of the second,
in environments of the values of its own environment and of the binders. For the oracle
`Oracle.listing`, where the closures that it admits are equivalent to closures of lambdas of the
program, the closures of the lambdas that evaluating the body of an admitted closure comes to are
then admitted as well.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Equivalent (EV NL NR eqv_refl captures_iff lookup_eq lk)
open Inox.QEquiv (CRel)
open Inox.PairDrop (Bnd dr_expr)

/-! ## Environments of the binders that a match pairs -/

/-- The second variables of `rho`, bound to the values that `ws` gives the first. -/
def rhoEnv (ws : List Binding) : List IdPair → List Binding
  | [] => []
  | .IdPair a b :: rho =>
    .Binding b (match lookup_var ws a with | .Ok v => v | _ => .UnitV) :: rhoEnv ws rho

theorem pair_var_mem : ∀ {rho : List IdPair} {x y : Id}, pair_var rho x y = some [] →
    IdPair.IdPair x y ∈ rho
  | [], _, _, h => by simp [pair_var] at h
  | .IdPair a b :: rho, x, y, h => by
    simp only [pair_var] at h
    split at h
    · rename_i hx
      have := (Inox.QEquiv.pairs_if_iff.1 h).1
      simp only [decide_eq_true_eq] at this
      subst hx; subst this; exact List.mem_cons_self
    · split at h
      · cases h
      · exact List.mem_cons_of_mem _ (pair_var_mem h)

theorem pair_var_free : ∀ {rho : List IdPair} {x y : Id}, NL rho x → NR rho y →
    pair_var rho x y = some [.IdPair x y]
  | [], _, _, _, _ => by simp [pair_var]
  | .IdPair a b :: rho, x, y, h1, h2 => by
    have ha := h1 a b List.mem_cons_self
    have hb := h2 a b List.mem_cons_self
    simp only [pair_var, ha, hb, dite_false]
    exact pair_var_free (fun a' b' h => h1 a' b' (List.mem_cons_of_mem _ h))
      (fun a' b' h => h2 a' b' (List.mem_cons_of_mem _ h))

theorem lookup_rhoEnv {ws : List Binding} {a : Value} (l : List Binding) :
    ∀ {rho : List IdPair} {x y : Id}, pair_var rho x y = some [] → lookup_var ws x = .Ok a →
      lookup_var (rhoEnv ws rho ++ l) y = .Ok a
  | [], _, _, h, _ => by simp [pair_var] at h
  | .IdPair a' b :: rho, x, y, h, hx => by
    simp only [pair_var] at h
    simp only [rhoEnv, List.cons_append, lookup_var]
    split at h
    · rename_i e
      have := (Inox.QEquiv.pairs_if_iff.1 h).1
      simp only [decide_eq_true_eq] at this
      subst e; subst this
      simp [hx]
    · split at h
      · cases h
      · rename_i hy
        simp only [hy, dite_false]
        exact lookup_rhoEnv l h hx

theorem lookup_rhoEnv_nr {ws : List Binding} (l : List Binding) :
    ∀ {rho : List IdPair} {y : Id}, NR rho y → lookup_var (rhoEnv ws rho ++ l) y = lookup_var l y
  | [], _, _ => rfl
  | .IdPair a b :: rho, y, h => by
    simp only [rhoEnv, List.cons_append, lookup_var, h a b List.mem_cons_self, dite_false]
    exact lookup_rhoEnv_nr l fun a' b' h' => h a' b' (List.mem_cons_of_mem _ h')

theorem lookup_sort_trim_not {e : Expr} {x : Id} (hx : occurs_free x e = false) (l : List Binding) :
    lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck :=
  Inox.Canon.lookup_not_mem fun v hm => by
    have := ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
    rw [hx] at this; cases this

theorem nl_append {R rho : List IdPair} {x : Id} (h : NL (R ++ rho) x) : NL R x ∧ NL rho x :=
  ⟨fun a b hm => h a b (List.mem_append_left _ hm), fun a b hm => h a b (List.mem_append_right _ hm)⟩

theorem nr_append {R rho : List IdPair} {y : Id} (h : NR (R ++ rho) y) : NR R y ∧ NR rho y :=
  ⟨fun a b hm => h a b (List.mem_append_left _ hm), fun a b hm => h a b (List.mem_append_right _ hm)⟩

theorem not_mem_fst {D : List (Id × Ty)} {R : List IdPair} (hD : D.map Prod.fst = R.map IdPair.fst)
    {x : Id} (h : NL R x) : x ∉ D.map Prod.fst := by
  rw [hD]
  intro hm
  obtain ⟨⟨a, b⟩, hq, rfl⟩ := List.mem_map.1 hm
  exact h a b hq rfl

theorem not_mem_snd {D : List (Id × Ty)} {R : List IdPair} (hD : D.map Prod.fst = R.map IdPair.snd)
    {y : Id} (h : NR R y) : y ∉ D.map Prod.fst := by
  rw [hD]
  intro hm
  obtain ⟨⟨a, b⟩, hq, rfl⟩ := List.mem_map.1 hm
  exact h a b hq rfl

theorem ibVarTy_append_not {x : Id} : ∀ {D : List (Id × Ty)} (Γ : List (Id × Ty)),
    x ∉ D.map Prod.fst → ibVarTy (D ++ Γ) x = ibVarTy Γ x
  | [], _, _ => rfl
  | (y, T) :: D, Γ, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, ibVarTy, h.1, ↓reduceIte]
    exact ibVarTy_append_not Γ h.2

theorem ibVarTy_append_some {x : Id} : ∀ {D : List (Id × Ty)} (Γ : List (Id × Ty)),
    x ∈ D.map Prod.fst → (ibVarTy (D ++ Γ) x).isSome = true
  | [], _, h => by simp at h
  | (y, T) :: D, Γ, h => by
    simp only [List.cons_append, ibVarTy]
    split
    · rfl
    · rename_i hx
      simp only [List.map_cons, List.mem_cons] at h
      exact ibVarTy_append_some Γ (h.resolve_left hx)

theorem pairs_nil_iff {x y : Id} {qs : List IdPair} :
    pair_var [] x y = some qs ↔ qs = [.IdPair x y] := by
  simp only [pair_var, Option.some.injEq]; exact eq_comm

theorem ctx_type_eCtx_map {Γ1 Γ2 : List (Id × Ty)} {x y : Id}
    (h : ctx_type (eCtx Γ1) x = ctx_type (eCtx Γ2) y) :
    (ibVarTy Γ1 x).map erase = (ibVarTy Γ2 y).map erase := by
  rwa [ctx_type_eCtx, ctx_type_eCtx] at h

/-! ## The lambdas of matching expressions -/

section
variable {O : Oracle} {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)}
  {σ σ' : List (Id × Ty)} {ta tb : List TypeBinding}

/-- The lambdas that evaluating `e1` comes to, evaluating a matching `e2` that type checks comes
to as well: lambdas that match them, in contexts that give the variables that the match pairs the
same erased types. A closure of the first, in an environment `ws` that agrees with `vs` outside the
binders that evaluation adds and those of `rho`, is equivalent to a closure of the second, in an
environment whose values are those of `ws` for the paired binders and of `vw` otherwise, where `vs`
and `vw` are equivalent for the pairs `Q`. -/
theorem lam_transport (hO : O.SoundRest) {gt : List Inst} (hA : InstAgree GT (instL gt))
    (hA' : InstAgree GT' (instL gt)) (hag : TyAgree σ ta) (hag' : TyAgree σ' tb)
    {Q rho ps : List IdPair} {Γ1 Γ2 Δ1 : List (Id × Ty)} {e1 e2 : Expr} {ps1 : List Param}
    {b1 : Expr} {T2 : Ty} (hin : LamIn P GT σ Γ1 e1 Δ1 ps1 b1)
    (hp : pair_expr ta tb rho e1 e2 = some ps) (hQ : ∀ q ∈ ps, q ∈ Q)
    (hc : CRel rho Q (eCtx Γ1) (eCtx Γ2)) (ht : tcE (pCs P) (pSs P) GT' σ' Γ2 e2 = some T2)
    (hrho : ∀ a b, IdPair.IdPair a b ∈ rho → (ibVarTy Γ1 a).isSome = true) :
    ∃ Δ2 ps2 b2 D pairs2, LamIn P GT' σ' Γ2 e2 Δ2 ps2 b2 ∧
      (∃ T, tcE (pCs P) (pSs P) GT' σ' Δ2 (.Lambda ps2 b2) = some T) ∧ Δ1 = D ++ Γ1 ∧
      pair_expr ta tb [] (.Lambda ps1 b1) (.Lambda ps2 b2) = some pairs2 ∧
      CRel [] pairs2 (eCtx Δ1) (eCtx Δ2) ∧
      ∀ {vs vw ws : List Binding}, equiv_captures Q vs vw = true →
        (∀ x, occurs_free x (.Lambda ps1 b1) = true → x ∉ D.map Prod.fst → NL rho x →
          lookup_var ws x = lookup_var vs x) →
        CtxBound Δ1 ws (.Lambda ps1 b1) →
        ∃ ws2, equiv_captures pairs2 ws ws2 = true ∧ CtxBound Δ2 ws2 (.Lambda ps2 b2) ∧
          ∀ y a, lookup_var ws2 y = .Ok a → occurs_free y (.Lambda ps2 b2) = true ∧
            ((∃ x, IdPair.IdPair x y ∈ pairs2 ∧ lookup_var ws x = .Ok a) ∨
              (NR rho y ∧ ibVarTy Δ2 y = ibVarTy Γ2 y ∧ lookup_var vw y = .Ok a)) := by
  obtain ⟨Δ2, ps2, b2, rho', ps', hin2, hpp, hps', hcr, hty, D, D2, R, rfl, rfl, rfl, hD, hD2⟩ :=
    lamIn_pair hO hA hA' hag hag' hin hp hQ hc ht
  obtain ⟨pairs2, hp2, hdr⟩ := dr_expr hpp
  have hfr := (Inox.Equivalent.fr_all (tys1 := ta) (tys2 := tb) _).1 _ (Nat.lt_succ_self _)
    (R ++ rho) _ ps' hpp
  -- the pairs of the closures are paired by `R ++ rho`, or by it to the pairs of `Q`
  have hcl : CRel [] pairs2 (eCtx (D ++ Γ1)) (eCtx (D2 ++ Γ2)) := by
    intro x y qs hq hm
    rw [pairs_nil_iff] at hq; subst hq
    rcases hdr _ (hm _ List.mem_cons_self) with h | h
    · obtain ⟨hnl, hnr, -, -⟩ := hfr x y h
      exact hcr x y _ (pair_var_free hnl hnr) fun q hq => by
        rw [List.mem_singleton] at hq; subst hq; exact hQ _ (hps' _ h)
    · exact hcr x y [] h (by simp)
  refine ⟨D2 ++ Γ2, ps2, b2, D, pairs2, hin2, hty, rfl, hp2, hcl, ?_⟩
  intro vs vw ws hcap hroot hbd
  let ws2 := sort_bindings (trim_vars (.Lambda ps2 b2) [] (rhoEnv ws (R ++ rho) ++ vw))
  -- the two kinds of pairs
  have hkind : ∀ x y, IdPair.IdPair x y ∈ pairs2 →
      occurs_free x (.Lambda ps1 b1) = true ∧ occurs_free y (.Lambda ps2 b2) = true ∧
      ((∃ a, lookup_var ws x = .Ok a ∧ lookup_var ws2 y = .Ok a) ∨
        (IdPair.IdPair x y ∈ Q ∧ NR (R ++ rho) y ∧ lookup_var ws x = lookup_var vs x ∧
          lookup_var ws2 y = lookup_var vw y)) := by
    intro x y hm
    obtain ⟨hx, hy⟩ := Inox.Equivalent.fr_expr hp2 hm
    refine ⟨hx, hy, ?_⟩
    rcases hdr _ hm with h | h
    · obtain ⟨hnl, hnr, -, -⟩ := hfr x y h
      refine .inr ⟨hQ _ (hps' _ h), hnr, hroot x hx (not_mem_fst hD (nl_append hnl).1)
        (nl_append hnl).2, ?_⟩
      rw [Inox.Canon.lookup_sort_trim hy, lookup_rhoEnv_nr _ hnr]
    · have hs : (ibVarTy (D ++ Γ1) x).isSome = true := by
        rcases List.mem_append.1 (pair_var_mem h) with hR | hr
        · exact ibVarTy_append_some Γ1 (by rw [hD]; exact List.mem_map.2 ⟨_, hR, rfl⟩)
        · rw [ibVarTy_append]
          have := hrho x y hr
          cases h1 : ibVarTy D x <;> simp_all
      obtain ⟨a, ha⟩ := (hbd x hx).1 hs
      exact .inl ⟨a, ha, by rw [Inox.Canon.lookup_sort_trim hy]; exact lookup_rhoEnv _ h ha⟩
  refine ⟨ws2, ?_, ?_, ?_⟩
  · rw [captures_iff]
    intro x y hm
    rw [lookup_eq]
    obtain ⟨-, -, h | ⟨hq, -, h1, h2⟩⟩ := hkind x y hm
    · obtain ⟨a, h1, h2⟩ := h
      rw [h1, h2]; simp [lk, eqv_refl]
    · rw [h1, h2, ← lookup_eq]
      exact (captures_iff _ _ _).1 hcap x y hq
  · intro y hy
    obtain ⟨x, qs, hq, hm, hx⟩ := (Inox.QEquiv.cv_expr hp2).2 y hy
    rw [pairs_nil_iff] at hq; subst hq
    have hm := hm _ List.mem_cons_self
    have he := ctx_type_eCtx_map (hcl x y _ (pairs_nil_iff.2 rfl) fun q h => by
      rw [List.mem_singleton] at h; subst h; exact hm)
    have hs : (ibVarTy (D2 ++ Γ2) y).isSome = (ibVarTy (D ++ Γ1) x).isSome := by
      rw [← Option.isSome_map (f := erase), ← he, Option.isSome_map]
    rw [hs, hbd x hx]
    obtain ⟨-, -, h | ⟨hq, -, h1, h2⟩⟩ := hkind x y hm
    · obtain ⟨a, h1, h2⟩ := h
      exact ⟨fun _ => ⟨a, h2⟩, fun _ => ⟨a, h1⟩⟩
    · rw [h1, h2]
      rcases Inox.Joined.captures_lookup hcap hq with ⟨a, b, ha, hb, -⟩ | ⟨ha, hb⟩
      · exact ⟨fun _ => ⟨b, hb⟩, fun _ => ⟨a, ha⟩⟩
      · exact ⟨fun ⟨a, h⟩ => absurd h (ha a), fun ⟨b, h⟩ => absurd h (hb b)⟩
  · intro y a ha
    have hy : occurs_free y (.Lambda ps2 b2) = true := by
      cases h : occurs_free y (.Lambda ps2 b2)
      · rw [lookup_sort_trim_not h] at ha; cases ha
      · rfl
    refine ⟨hy, ?_⟩
    obtain ⟨x, qs, hq, hm, hx⟩ := (Inox.QEquiv.cv_expr hp2).2 y hy
    rw [pairs_nil_iff] at hq; subst hq
    have hm := hm _ List.mem_cons_self
    obtain ⟨-, -, h | ⟨-, hnr, -, h2⟩⟩ := hkind x y hm
    · obtain ⟨a', h1, h2⟩ := h
      rw [show lookup_var ws2 y = .Ok a from ha] at h2; cases h2
      exact .inl ⟨x, hm, h1⟩
    · refine .inr ⟨(nr_append hnr).2, ibVarTy_append_not Γ2 (not_mem_snd hD2 (nr_append hnr).1), ?_⟩
      rw [← h2]; exact ha

end

/-! ## The binders of the parameters of matching closures -/

theorem bind_fst_mem {a b : Id} : ∀ {ps qs : List Param}, IdPair.IdPair a b ∈ bind_pairs ps qs [] →
    a ∈ param_ids ps
  | [], _, h => by simp [bind_pairs] at h
  | .Param _ _ :: _, [], h => by simp [bind_pairs] at h
  | .Param x _ :: ps, .Param y _ :: qs, h => by
    simp only [bind_pairs, List.mem_cons, IdPair.IdPair.injEq] at h
    simp only [param_ids, List.mem_cons]
    rcases h with ⟨rfl, -⟩ | h
    · exact .inl rfl
    · exact .inr (bind_fst_mem h)

theorem bind_of_fst {a : Id} : ∀ {ps qs : List Param}, ps.length = qs.length → a ∈ param_ids ps →
    ∃ b, IdPair.IdPair a b ∈ bind_pairs ps qs []
  | [], _, _, h => by simp [param_ids] at h
  | .Param _ _ :: _, [], hl, _ => by simp at hl
  | .Param x _ :: ps, .Param y _ :: qs, hl, h => by
    simp only [param_ids, List.mem_cons] at h
    simp only [bind_pairs, List.mem_cons, IdPair.IdPair.injEq]
    rcases h with rfl | h
    · exact ⟨y, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨b, hb⟩ := bind_of_fst (by simpa using hl) h
      exact ⟨b, .inr hb⟩

theorem bind_of_snd {b : Id} : ∀ {ps qs : List Param}, ps.length = qs.length → b ∈ param_ids qs →
    ∃ a, IdPair.IdPair a b ∈ bind_pairs ps qs []
  | _, [], _, h => by simp [param_ids] at h
  | [], .Param _ _ :: _, hl, _ => by simp at hl
  | .Param x _ :: ps, .Param y _ :: qs, hl, h => by
    simp only [param_ids, List.mem_cons] at h
    simp only [bind_pairs, List.mem_cons, IdPair.IdPair.injEq]
    rcases h with rfl | h
    · exact ⟨x, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨a, ha⟩ := bind_of_snd (by simpa using hl) h
      exact ⟨a, .inr ha⟩

theorem zip_fst_sub {x : Id} {ids : List Id} {Ts : List Ty} (h : x ∈ (ids.zip Ts).map Prod.fst) :
    x ∈ ids := by
  obtain ⟨⟨a, T⟩, hm, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip hm).1

theorem zip_fst_eq {ids : List Id} {Ts : List Ty} (h : ids.length = Ts.length) :
    (ids.zip Ts).map Prod.fst = ids :=
  List.map_fst_zip (by omega)

theorem crel_congr {rho Q : List IdPair} {c1 c2 c1' c2' : List Param} (h : CRel rho Q c1 c2)
    (h1 : ctxL c1 = ctxL c1') (h2 : ctxL c2 = ctxL c2') : CRel rho Q c1' c2' :=
  fun x y qs hq hm => by
    rw [ctx_type_eq, ctx_type_eq, ← h1, ← h2, ← ctx_type_eq, ← ctx_type_eq]
    exact h x y qs hq hm

theorem lambda_pair_inv {ta tb : List TypeBinding} {ps qs : List Param} {b c : Expr}
    {pairs : List IdPair} (h : pair_expr ta tb [] (.Lambda ps b) (.Lambda qs c) = some pairs) :
    join_pairs (pair_params ta tb [] ps qs) (pair_expr ta tb (bind_pairs ps qs []) b c) =
      some pairs := by
  unfold pair_expr at h; exact h

theorem tcE_lambda_inv {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} {T : Ty} (h : tcE cs ss GT σ Γ (.Lambda ps b) = some T) :
    ∃ U, tcE cs ss GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U := by
  simp only [tcE] at h
  obtain ⟨U, hU, -⟩ := Option.map_eq_some_iff.mp h
  exact ⟨U, hU⟩

/-! ## The lambdas of the bodies of equivalent closures -/

section
variable {A : Ask} {O : Oracle} {P : Program}

/-- The lambdas that evaluating the body of a closure comes to, in environments that agree with that
of the closure outside the binders that evaluation adds, give closures equivalent to closures of
the lambdas that evaluating the body of an equivalent closure `w` comes to, whose body type checks
in the context `cx`, and whose environment binds its free variables to values checked at their
types in `cx`. These are of matching types, and bind their free variables to values of their
types, of what `A` asks where it asks of the values that the semantics checks; their free
variables are of the types of free variables of the first. -/
theorem clo_transport (hO : O.SoundRest) (hAd : AskChecked A O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding} {vs : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hbd : CtxBound Γ vs (.Lambda ps b)) (hval : CtxVA A P Γ vs) (hag : TyAgree σ tys)
    {qs : List Param} {c : Expr} {tw : List TypeBinding} {vw : List Binding} {pairs : List IdPair}
    (hj : join_pairs (pair_params tys tw [] ps qs) (pair_expr tys tw (bind_pairs ps qs []) b c) =
      some pairs) (hcap : equiv_captures pairs vs vw = true)
    {gt : List Inst} (hgt : instances_ok P gt gt = true) {cx : List Param}
    (hbw : CtxBound (ctxL cx) vw (.Lambda qs c))
    (hkw : captured_typed O P gt (O.lambdas P) cx [] vw = true) {u : Ty}
    (hu : type_of P gt (env_subst O tw) (append_params (zip_params (param_ids qs)
      (erase_all (subst_types (env_subst O tw) (param_types qs)))) cx) c = some u)
    {Δ : List (Id × Ty)} {ps2 : List Param} {b2 : Expr}
    (hin : LamIn P GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b Δ ps2 b2)
    {U2 : Ty} (hb2 : tcE (pCs P) (pSs P) GT σ ((param_ids ps2).zip
      (erase_all ((param_types ps2).map (esubst fun x => σ.lookup x))) ++ Δ) b2 = some U2)
    {ws : List Binding} (hbd2 : CtxBound Δ ws (.Lambda ps2 b2)) (hval2 : CtxVA A P Δ ws)
    (hroot : RootAt Γ vs Δ ws (.Lambda ps2 b2)) :
    ∃ Δ2 qs2 c2 ws2, LamIn P (instL gt) (ctxL (env_subst O tw))
        (ctxL (append_params (zip_params (param_ids qs)
          (erase_all (subst_types (env_subst O tw) (param_types qs)))) cx)) c Δ2 qs2 c2 ∧
      tcE (pCs P) (pSs P) (instL gt) (ctxL (env_subst O tw)) ((param_ids qs2).zip
        (erase_all ((param_types qs2).map (esubst fun x => (ctxL (env_subst O tw)).lookup x))) ++
          Δ2) c2 = some U2 ∧
      EV (.ClosureV ps2 b2 (.Env tys ws)) (.ClosureV qs2 c2 (.Env tw ws2)) ∧
      erase_all ((param_types ps2).map (esubst fun x => σ.lookup x)) =
        erase_all ((param_types qs2).map (esubst fun x => (ctxL (env_subst O tw)).lookup x)) ∧
      CtxBound Δ2 ws2 (.Lambda qs2 c2) ∧ CtxVA A P Δ2 ws2 ∧
      ∀ x T, ibVarTy Δ x = some T → occurs_free x (.Lambda ps2 b2) = true →
        ∃ y T', ibVarTy Δ2 y = some T' ∧ erase T = erase T' ∧
          occurs_free y (.Lambda qs2 c2) = true := by
  have hag' := tyAgree_env_subst hO tw
  -- instances for both type checks
  obtain ⟨gt0, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj GT⟩
  obtain ⟨gt3, -, hA, hA'⟩ := (instances_ok_of_gtOk hGT).merge hgt
  -- the parameters, and the match of the bodies
  obtain ⟨xs, ys, h1, h2, rfl⟩ := Inox.QEquiv.join_iff.mp hj
  have hlen := Inox.Equivalent.pair_params_length h1
  set pts := erase_all (subst_types (env_subst O tw) (param_types qs)) with hpts
  have hcr0 : CRel [] (xs ++ ys) (eCtx Γ) (eCtx (ctxL cx)) :=
    crel_of (pair_lambda hj) hcap hbd hbw fun x T a y T' b' hT ha hT' hb' hab => by
      have h1 := (hval x T a hT ha).weak (O := O)
      have h2 : TCW O P (erase T') b' := tcva_of_checks hO askChecked_none hgt _ b'
        (Nat.lt_succ_self _) _ (erase_erase T') (captured_vals hkw y T' b' rfl hT' hb')
      simpa only [erase_erase] using tcv_type_ev hO h1 h2 hab
  obtain ⟨e1, -⟩ := clo_type_of (gt := gt3) hO hA hb hag
  obtain ⟨e2, -⟩ := clo_pair_type (P := P) (gt := gt3) hO hj hcr0
  have hZ : erase_all ((param_types ps).map (esubst fun x => σ.lookup x)) = pts := by
    rw [← e1, e2]
  have hlZ : (param_ids ps).length = pts.length := by
    simp only [hpts, erase_all_len, Inox.QEquiv.subst_types_length, Inox.QEquiv.param_types_length,
      ids_len_param_types, hlen]
  have hc : CRel (bind_pairs ps qs []) (xs ++ ys)
      (eCtx ((param_ids ps).zip (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ))
      (eCtx (ctxL (append_params (zip_params (param_ids qs) pts) cx))) := by
    refine crel_congr (Inox.QEquiv.CRel.binds ps qs pts hlen (by
      simp only [← hlZ, ids_len_param_types, Inox.QEquiv.param_types_length]) hcr0) ?_ ?_
    · rw [ctxL_append, ctxL_zip, hZ, eCtx_eq, eCtx_eq, List.map_append, hpts, zip_map_erase,
        erase_all_erase_all]
    · rw [ctxL_append, ctxL_zip, eCtx_eq, eCtx_eq, ctxL_append, ctxL_zip, List.map_append, hpts,
        zip_map_erase, erase_all_erase_all]
  have ht : tcE (pCs P) (pSs P) (instL gt) (ctxL (env_subst O tw))
      (ctxL (append_params (zip_params (param_ids qs) pts) cx)) c = some u := by
    obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
    rw [type_of_eq fs cs ss is eqs fx gt _ c (Nat.lt_succ_self _)] at hu
    exact hu
  have hrho : ∀ a b, IdPair.IdPair a b ∈ bind_pairs ps qs [] →
      (ibVarTy ((param_ids ps).zip (erase_all ((param_types ps).map
        (esubst fun x => σ.lookup x))) ++ Γ) a).isSome = true := fun a b hm =>
    ibVarTy_append_some Γ (by rw [hZ, zip_fst_eq hlZ]; exact bind_fst_mem hm)
  obtain ⟨Δ2, qs2, c2, D, pairs2, hin2, ⟨T2, hT2⟩, rfl, hp2, hcl, hrest⟩ :=
    lam_transport hO hA hA' hag hag' hin h2 (fun q h => List.mem_append_right _ h) hc ht hrho
  obtain ⟨Δ', hΔ', hR⟩ := hroot
  have hΔ'' : Δ' = D ++ (param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) := by
    rw [← List.append_assoc] at hΔ'
    exact (List.append_cancel_right hΔ').symm
  subst hΔ''
  obtain ⟨ws2, hcw, hbw2, hvw⟩ := hrest hcap (fun x hx hD hnl => hR x hx (by
      simp only [List.map_append, List.mem_append, not_or]
      refine ⟨hD, fun hz => ?_⟩
      rw [hZ, zip_fst_eq hlZ] at hz
      obtain ⟨b', hb'⟩ := bind_of_fst hlen hz
      exact hnl _ _ hb' rfl)) hbd2
  -- the types of the bodies
  obtain ⟨U', hU'⟩ := tcE_lambda_inv hT2
  have hj2 := lambda_pair_inv hp2
  obtain ⟨f1, t1⟩ := clo_type_of (gt := gt3) hO hA hb2 hag
  obtain ⟨f2, t2⟩ := clo_type_of (gt := gt3) hO hA' hU' hag'
  obtain ⟨f3, t3⟩ := clo_pair_type (P := P) (gt := gt3) hO hj2 hcl
  rw [t3, t2] at t1
  cases t1
  refine ⟨Δ2, qs2, c2, ws2, hin2, hU', (Inox.Equivalent.eqv_iff _ _).2
    ⟨qs2, c2, tw, ws2, pairs2, rfl, hj2, hcw⟩, by rw [← f1, f3, f2], hbw2, ?_, ?_⟩
  · intro y T a hT ha
    obtain ⟨-, h | ⟨hnr, hy, ha'⟩⟩ := hvw y a ha
    · obtain ⟨x, hm, hx⟩ := h
      have he := ctx_type_eCtx_map (hcl x y _ (pairs_nil_iff.2 rfl) fun q h => by
        rw [List.mem_singleton] at h; subst h; exact hm)
      rw [hT, Option.map_some] at he
      obtain ⟨T1, hT1, he1⟩ := Option.map_eq_some_iff.mp he
      rw [← he1]
      exact hval2 x T1 a hT1 hx
    · rw [hy, ctxL_append, ctxL_zip,
        ibVarTy_append_not _ (fun hz => by
          obtain ⟨a', ha'⟩ := bind_of_snd hlen (zip_fst_sub hz)
          exact hnr _ _ ha' rfl)] at hT
      rw [← ctx_type_eq] at hT
      exact tcva_of_checks hO hAd hgt _ a (Nat.lt_succ_self _) _ (erase_erase T)
        (captured_vals hkw y T a rfl (by rw [← ctx_type_eq]; exact hT) ha')
  · intro x T hT hx
    obtain ⟨y, qs', hq, hm, hy⟩ := (Inox.QEquiv.cv_expr hp2).1 x hx
    rw [pairs_nil_iff] at hq; subst hq
    have he := ctx_type_eCtx_map (hcl x y _ (pairs_nil_iff.2 rfl) hm)
    rw [hT, Option.map_some] at he
    obtain ⟨T', hT', he'⟩ := Option.map_eq_some_iff.mp he.symm
    exact ⟨y, T', hT', he'.symm, hy⟩

end

/-! ## The listed context of the body of a closure -/

theorem CtxSubst.append {σ A0 A B0 B : List (Id × Ty)} (h1 : CtxSubst σ A0 A) (h2 : CtxSubst σ B0 B) :
    CtxSubst σ (A0 ++ B0) (A ++ B) := fun x => by
  rw [ibVarTy_append, ibVarTy_append]
  have e1 := h1 x
  have e2 := h2 x
  cases ha : ibVarTy A x <;> cases ha0 : ibVarTy A0 x <;> simp_all

/-- The context in which the semantics checks the body of a closure of a listed lambda, against
the listed one. -/
theorem ctxSubst_body (sub qs ctx : List Param) :
    CtxSubst (ctxL sub) (lamCtx qs (ctxL ctx)) (ctxL (append_params (zip_params (param_ids qs)
      (erase_all (subst_types sub (param_types qs))))
      (zip_params (param_ids ctx) (erase_all (subst_params sub ctx))))) := by
  rw [ctxL_append, ctxL_zip, ctxL_zip, lamCtx]
  refine CtxSubst.append (ctxSubst_zip _ ?_) fun x => ?_
  · rw [erase_all_erase_all, subst_types_map]
  · rw [← ctxL_zip, ← ctx_type_eq, ← ctx_type_eq, ctx_type_subst_ctx, Option.map_map]
    congr 1
    funext T0
    simp only [Function.comp, subst_type_esubst, erase_erase]

theorem declFree_zip_params {ss : List ADTSort} {c : Expr} {x : Id} {T : Ty} :
    ∀ {qs : List Param}, reads_declared ss qs c = true →
      ibVarTy ((param_ids qs).zip (erase_all (subst_types [] (param_types qs)))) x = some T →
      occurs_free x c = true → declared_type ss (erase T) = true
  | [], _, h, _ => by simp [param_ids, ibVarTy] at h
  | .Param y t :: qs, hr, h, hx => by
    simp only [reads_declared, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hr
    simp only [param_ids, param_types, subst_types, erase_all, List.zip_cons_cons, ibVarTy] at h
    split at h
    · rename_i hy
      subst hy
      cases h
      rcases hr.1 with h0 | h0
      · rw [hx] at h0; cases h0
      · rw [erase_erase, subst_type_esubst]
        show declared_type ss (erase (esubst (fun x => List.lookup x []) t)) = true
        rw [esubst_nil, erase_erase]
        exact declared_erase _ _ h0
    · exact declFree_zip_params hr.2 h hx

/-! ## The apply field for `Oracle.listing` -/

section Listing
variable {P : Program}

open Classical in
/-- The closures of the lambdas that evaluating the body of a closure that `Oracle.listing`
admits comes to, in environments of admitted values that agree with that of the closure outside
the binders that evaluation adds, are admitted, with free variables of declared types. -/
theorem apply_listing (hG : GenericBodies P)
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} {tys : List TypeBinding} {vs : List Binding} {U : Ty} (hGT : GTOk P GT)
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hbd : CtxBound Γ vs (.Lambda ps b)) (hval : CtxVA (.admissible Oracle.listing P) P Γ vs)
    (hag : TyAgree σ tys)
    (hadm : Ask.admissible Oracle.listing P (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs))) :
    LamsAt (.admissible Oracle.listing P) P GT σ Γ tys vs ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b := by
  have hO := Oracle.listing_sound.toSoundRest
  have hD : DistinctEv Oracle.listing P := distinctEv_of_respects Oracle.listing_respects
  have hAC := askChecked_admissible hD
  intro Δ ps2 b2 hin U2 hb2 _ ws hbd2 hval2 hroot
  have h0 : admissible _ _ _ _ _ = true := hadm
  unfold admissible at h0
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h0
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hev, hgt, hk⟩ := hg
  obtain ⟨qs, c, tw, vw, pairs, rfl, hj, hcap⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
  have hGT' := gtOk_of_instances_ok hgt
  have key := fun (cx : List Param) (hbw : CtxBound (ctxL cx) vw (.Lambda qs c))
      (hkw : captured_typed Oracle.listing P gt (Oracle.listing.lambdas P) cx [] vw = true) (u : Ty)
      (hu : type_of P gt (env_subst Oracle.listing tw) (append_params (zip_params (param_ids qs)
        (erase_all (subst_types (env_subst Oracle.listing tw) (param_types qs)))) cx) c = some u) =>
    clo_transport hO hAC hGT hb hbd hval hag hj hcap hgt hbw hkw hu hin hb2 hbd2 hval2 hroot
  have hfin : ∀ {qs2 c2 ws2}, EV (.ClosureV ps2 b2 (.Env tys ws)) (.ClosureV qs2 c2 (.Env tw ws2)) →
      erase_all ((param_types ps2).map (esubst fun x => σ.lookup x)) =
        erase_all ((param_types qs2).map
          (esubst fun x => (ctxL (env_subst Oracle.listing tw)).lookup x)) →
      admissible Oracle.listing P (Oracle.listing.lambdas P) (.FunctionType
        (erase_all ((param_types qs2).map
          (esubst fun x => (ctxL (env_subst Oracle.listing tw)).lookup x))) (erase U2))
        (.ClosureV qs2 c2 (.Env tw ws2)) = true →
      Ask.admissible Oracle.listing P (.FunctionType
        (erase_all ((param_types ps2).map (esubst fun x => σ.lookup x))) (erase U2))
        (.ClosureV ps2 b2 (.Env tys ws)) := fun hev2 hpe hw => by
    show admissible _ _ _ _ _ = true
    rw [Inox.QEquiv.admissible_ev P _ _ hev2, hpe]
    exact hw
  simp only [erase] at hk
  rw [value_checks] at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
  obtain ⟨-, h | h⟩ := hk
  · -- a closure of a pure lambda, without type bindings
    obtain ⟨⟨⟨hpu, hrd⟩, hntb⟩, hc⟩ := h
    obtain ⟨cx, hc⟩ := of_decide_eq_true hc
    obtain ⟨⟨⟨⟨hb0, hcv⟩, hd⟩, hkw⟩, hu⟩ := hc
    cases tw with
    | cons _ _ => simp [no_type_bindings] at hntb
    | nil =>
    simp only [is_type] at hu
    split at hu
    · rename_i u hu'
      obtain ⟨Δ2, qs2, c2, ws2, hin2, htc, hev2, hpe, hbw2, hvw2, hdc⟩ :=
        key cx (ctxBound_of hb0 hcv) hkw u hu'
      obtain ⟨hpc, hpd⟩ := pure_lamIn hin2 hpu
      have hΓ : DeclFree (pSs P) (ctxL (append_params (zip_params (param_ids qs)
          (erase_all (subst_types (env_subst Oracle.listing []) (param_types qs)))) cx)) c := by
        intro x T hT hx
        rw [ctxL_append, ctxL_zip, ibVarTy_append] at hT
        cases hz : ibVarTy ((param_ids qs).zip
            (erase_all (subst_types (env_subst Oracle.listing []) (param_types qs)))) x with
        | some T' =>
          rw [hz] at hT; cases hT
          exact declFree_zip_params hrd hz hx
        | none =>
          rw [hz, Option.none_or, ← ctx_type_eq] at hT
          exact declared_erase _ _ (declared_ctx_type hd hT)
      have hDF := declFree_lamIn (tysDeclared (genSig_spec hG)).1 (instResults_of (genSig_spec hG) hGT')
        (fun _ _ h => by simp [env_subst, ctxL, ibVarTy] at h) hin2 hpu hΓ
      have hw := admissible_of_clo hD hO hGT' htc (tyAgree_env_subst hO []) hpc
        (reads_declared_of_declared hpd) hbw2 hDF hvw2
      exact .inl (hfin hev2 hpe hw)
    · cases hu
  · -- a closure of a listed lambda
    obtain ⟨cx0, hc⟩ := of_decide_eq_true h
    obtain ⟨⟨⟨⟨hmem, hd⟩, hs⟩, ⟨hb0, hcv⟩, hkw⟩, hu⟩ := hc
    simp only [is_type] at hu
    split at hu
    · rename_i u hu'
      obtain ⟨Δ2, qs2, c2, ws2, hin2, htc, hev2, hpe, hbw2, hvw2, hdc⟩ :=
        key _ (ctxBound_of hb0 hcv) hkw u hu'
      rw [listing_lambdas, mem_lamEntries] at hmem
      obtain ⟨Δ0, rfl, hl⟩ := hmem
      obtain ⟨Δ1, hl1, hC1⟩ := lamIn_listed hO (genSig_spec hG) hGT' hl
        (ctxSubst_body _ qs _) hin2
      have hag' := tyAgree_env_subst hO tw
      have hw := admissible_of_listed hO hD hGT' htc hag' hbw2 hvw2
        (by rw [listing_lambdas]; exact mem_lamEntries.2 ⟨Δ1, rfl, hl1⟩) (progLams_declared (genSig_spec hG) hl1)
        hs (ctx_subst_free hO hag' hC1 qs2 c2)
      exact .inl (hfin hev2 hpe hw)
    · cases hu

/-- Evaluation keeps the closures that `Oracle.listing` admits, for a program whose bodies type
check generically, whose type check is closed, and whose interpretations have pure bodies. -/
theorem evalAdmits_listing (hG : GenericBodies P) (hcl : closedTC P = true) (hIP : InterpsPure P) :
    EvalAdmits (.admissible Oracle.listing P) P where
  apply hGT hb hbd hval hag hA := apply_listing hG hGT hb hbd hval hag (CloAsk.admissible hA)
  call hGT _ hq _ hg _ _ _ _ _ _ hf := fun _ _ _ hm _ hU _ _ hag hT hbd hval =>
    let ⟨_, ha⟩ := lams_admitted hG hGT (call_lams_admitted (genSig_spec hG) hcl hGT hq hg hf) hm hU hag hT.2
      hbd hval
    .inl (admissible_of_admitted ha)
  interp hGT _ hq _ hf _ _ _ _ _ _ hl :=
    interp_lamsOk_pure Oracle.listing_sound.toSoundRest
      (distinctEv_of_respects Oracle.listing_respects) (genSig_spec hG)
      hIP hGT hq hf hl

end Listing

end Inox.Joined
