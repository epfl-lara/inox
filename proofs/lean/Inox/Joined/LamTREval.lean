import Inox.Joined.LamTROracle

/-!
# Evaluation keeps the typed relation

A body that type checks (`tcE`), in two environments of `TEnv`, eventually has in the second a
value related (`TR`) to the one it has in the first (`tr_congr`). The proof is by induction on the
fuel, then on the body: values of the scalar types are the same on both sides, a
lambda's closures are related by `TR.clo`, applications go through `tr_apply` and calls of the
instances of the program functions through `tr_call`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- `erase_tsubst_zip` for the erasing substitution. -/
theorem erase_esubst_zip (tps : List Id) (Us : List Ty) (T : Ty) :
    erase (esubst (fun x => (tps.zip Us).lookup x) T) =
      erase (esubst (fun x => (tps.zip (erase_all Us)).lookup x) T) :=
  erase_tsubst_zip tps Us (erase T)

section
variable {O : Oracle} {P : Program}

/-- At the scalar types, related values are the same value of the type. -/
theorem tr_scalar {T : Ty} {a b : Value} (h : TR O P T a b)
    (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType) : b = a ∧ baseV T a = true := by
  cases h with
  | base h => exact ⟨rfl, h⟩
  | tuple => rcases hT with h | h | h <;> cases h
  | adt => rcases hT with h | h | h <;> cases h
  | fo => rcases hT with h | h | h <;> cases h
  | set _ | bag _ | map _ _ | mapS _ _ | clo | prop | refine _ => rcases hT with h | h | h <;> cases h
  | perm _ ha hb hc =>
    refine ⟨?_, ?_⟩ <;> rcases hT with rfl | rfl | rfl <;>
      (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha) <;>
      (cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb) <;>
      simp_all [canonP, baseV]

theorem er_eq_of_tr {T : Ty} (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType)
    {r : Result Value} {g : Int → Result Value} (h : ER (TR O P T) r g) : ER Eq r g := by
  intro a ha
  obtain ⟨N, b, hab, hN⟩ := h a ha
  obtain ⟨hba, -⟩ := tr_scalar hab hT
  subst hba
  exact ⟨N, b, rfl, hN⟩

theorem scalarTy_eqTy {ss : List ADTSort} {E V : List Id} {T : Ty} (h : scalarTy T = true) :
    eqTy ss E V T = true := by
  cases T <;> simp_all [scalarTy, eqTy]

/-- The scalar type of a scalar value. -/
def tyOfV : Value → Ty
  | .IntV _ => .IntegerType
  | .BoolV _ => .BooleanType
  | .UnitV => .UnitType
  | .CharV _ => .CharType
  | .RealV _ _ => .RealType
  | .StringV _ => .StringType
  | .BVV s w _ => .BVType s w
  | .FPV e m _ => .FPType e m
  | .RoundingModeV _ => .RoundingModeType
  | _ => .UnitType

theorem baseV_ty {T : Ty} {v : Value} (h : baseV T v = true) (hs : scalarTy T = true) :
    T = tyOfV v := by
  cases T <;> cases v <;> simp_all [baseV, tyOfV, scalarTy]

/-- A scalar value that the first evaluation finds is eventually the value of the second. -/
theorem erase_sc {T : Ty} (h : scalarTy T = true) : erase T = T := by
  cases T <;> simp_all [scalarTy, erase]

theorem ev_sc {T : Ty} {r : Result Value} {g : Int → Result Value} (h : ER (TR O P (erase T)) r g)
    (hT : scalarTy T = true) {x : Value} (hx : r = .Ok x) :
    ∃ N, (∀ m, N ≤ m → g m = .Ok x) ∧ baseV T x = true := by
  rw [erase_sc hT] at h
  obtain ⟨N, b, hab, hN⟩ := h x hx
  have hv := tr_valTy hab
  have := tr_eq hab (scalarTy_eqTy hT)
  subst b
  refine ⟨N, hN, ?_⟩
  cases T <;> cases x <;> simp_all [scalarTy, valTy, baseV]

/-- A value of a scalar subresult, through `eval_int`, `eval_string`, `eval_rm`, `eval_bool`. -/
theorem ev_eq {α : Type} {r : Result α} {g : Int → Result α} (h : ER Eq r g) {x : α}
    (hx : r = .Ok x) : ∃ N, ∀ m, N ≤ m → g m = .Ok x := by
  obtain ⟨N, b, rfl, hN⟩ := h x hx
  exact ⟨N, hN⟩

theorem er_eq_sc {T : Ty} (hT : scalarTy T = true) {r : Result Value} {g : Int → Result Value}
    (h : ER (TR O P (erase T)) r g) : ER Eq r g := fun a ha =>
  let ⟨N, hN, _⟩ := ev_sc h hT ha
  ⟨N, a, rfl, hN⟩

theorem sc1_inv {r : Option Ty} {T : Ty} (h : sc1 r = some T) : r = some T ∧ scalarTy T = true := by
  unfold sc1 at h; split at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem sc2_inv {r1 r2 : Option Ty} {T : Ty} (h : sc2 r1 r2 = some T) :
    r1 = some T ∧ r2 = some T ∧ scalarTy T = true := by
  unfold sc2 at h; split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have := ebeq_sound hc.2
      subst this
      exact ⟨rfl, rfl, hc.1⟩
    · cases h
  · cases h

theorem isTy_inv {U : Ty} {r : Option Ty} (h : isTy U r = true) : r = some U := by
  unfold isTy at h; split at h
  · rw [ebeq_sound h]
  · cases h

theorem er_string {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER Eq (eval_string O P true n e1 a) (fun m => eval_string O P true m e2 a) := by
  intro v hv
  rw [eval_string] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_string, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_rm {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER Eq (eval_rm O P true n e1 a) (fun m => eval_rm O P true m e2 a) := by
  intro v hv
  rw [eval_rm] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_rm, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_int {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER Eq (eval_int O P true n e1 a) (fun m => eval_int O P true m e2 a) := by
  intro v hv
  rw [eval_int] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_int, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_bool {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER Eq (eval_bool O P true n e1 a) (fun m => eval_bool O P true m e2 a) := by
  intro v hv
  rw [eval_bool] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_bool, hN m hm]⟩
    · cases hv
  all_goals cases hv

/-- A conjunction of Booleans that evaluate alike. -/
theorem er_and {n : Int} {e1 e2 : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ER Eq (eval_bool O P true n e1 a) (fun m => eval_bool O P true m e2 a)) →
    ER (TR O P .BooleanType) (eval_and O P true n e1 es) (fun m => eval_and O P true m e2 es)
  | [], _ => fun v hv => by
    rw [eval_and] at hv; cases hv
    exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval_and]⟩
  | a :: es, h => by
    intro v hv
    rw [eval_and] at hv
    split at hv
    · rename_i b hb
      obtain ⟨N1, b', hbb, h1⟩ := h a (.head _) b hb
      subst hbb
      by_cases hbt : b = true
      · simp only [hbt, dite_true] at hv
        obtain ⟨N2, w, hw, h2⟩ := er_and (fun x hx => h x (.tail _ hx)) v hv
        exact ⟨max N1 N2, w, hw, fun m hm => by
          dsimp only at *; rw [eval_and, h1 m (by omega)]; simp only [hbt, dite_true]
          exact h2 m (by omega)⟩
      · simp only [hbt] at hv; cases hv
        exact ⟨N1, _, .base rfl, fun m hm => by
          dsimp only at *; rw [eval_and, h1 m (by omega)]; simp [hbt]⟩
    all_goals cases hv

/-- A disjunction of Booleans that evaluate alike. -/
theorem er_or {n : Int} {e1 e2 : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ER Eq (eval_bool O P true n e1 a) (fun m => eval_bool O P true m e2 a)) →
    ER (TR O P .BooleanType) (eval_or O P true n e1 es) (fun m => eval_or O P true m e2 es)
  | [], _ => fun v hv => by
    rw [eval_or] at hv; cases hv
    exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval_or]⟩
  | a :: es, h => by
    intro v hv
    rw [eval_or] at hv
    split at hv
    · rename_i b hb
      obtain ⟨N1, b', hbb, h1⟩ := h a (.head _) b hb
      subst hbb
      by_cases hbt : b = true
      · simp only [hbt, dite_true] at hv; cases hv
        exact ⟨N1, _, .base rfl, fun m hm => by
          dsimp only at *; rw [eval_or, h1 m (by omega)]; simp only [hbt, dite_true]⟩
      · simp only [hbt] at hv
        obtain ⟨N2, w, hw, h2⟩ := er_or (fun x hx => h x (.tail _ hx)) v hv
        exact ⟨max N1 N2, w, hw, fun m hm => by
          dsimp only at *; rw [eval_or, h1 m (by omega)]; simp only [hbt]
          exact h2 m (by omega)⟩
    all_goals cases hv

theorem tcL_mem {cs : List Constructor} {ss : List ADTSort} {GT : List (Id × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} : ∀ {es : List Expr} {As : List Ty},
    tcL cs ss GT σ Γ es = some As → ∀ a ∈ es, ∃ A ∈ As, tcE cs ss GT σ Γ a = some A
  | [], _, _, a, ha => by cases ha
  | e :: es, As, h, a, ha => by
    simp only [tcL] at h
    split at h
    · rename_i T Ts hT hTs
      cases h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨T, .head _, hT⟩
      · obtain ⟨A, hA, hA'⟩ := tcL_mem hTs a ha
        exact ⟨A, .tail _ hA, hA'⟩
    · cases h

/-- Selecting a field of related lists of fields. -/
theorem erase_all_map (f : Ty → Ty) : ∀ Ts : List Ty,
    erase_all (Ts.map f) = Ts.map fun T => erase (f T)
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, erase_all_cons, erase_all_map f Ts]

theorem erase_all_getElem? : ∀ (Ts : List Ty) (k : Nat), (erase_all Ts)[k]? = Ts[k]?.map erase
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: Ts, k + 1 => by simp only [erase_all_cons, List.getElem?_cons_succ]; exact erase_all_getElem? Ts k

/-- The fields of a constructor at erased type arguments, erased, are those at the type
arguments, erased. -/
theorem ctorTys_erase {cs : List Constructor} {ss : List ADTSort} {s c : Id} {tps Fs : List Ty}
    (h : ctorTys cs ss s tps c = some Fs) :
    ∃ Fs', ctorTys cs ss s (erase_all tps) c = some Fs' ∧ erase_all Fs' = erase_all Fs := by
  unfold ctorTys at h ⊢
  split at h
  · split at h
    · cases h
      refine ⟨_, by simp only [*, ite_true]; rfl, ?_⟩
      rw [erase_all_map, erase_all_map]
      exact List.map_congr_left fun T _ => (erase_esubst_zip _ _ T).symm
    · cases h
  · cases h

/-- Fields related at their erased types relate the values of a data type at its erased type
arguments. -/
theorem tr_adt_erase {s c : Id} {tps Fs t : List Ty} {xs ys : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TRL O P (erase_all Fs) xs ys)
    (heq : sortEq (pSs P) s = true → ys = xs) (hta : t = erase_all tps) :
    TR O P (.ADTType s (erase_all tps)) (.ADTV c t xs) (.ADTV c t ys) := by
  obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
  exact .adt hF' (he ▸ h) heq hta

/-- A construction records the type arguments of its type. -/
theorem construct_tags (hO : O.SoundRest) {tys : List TypeBinding} {σ : List (Id × Ty)}
    (hag : TyAgree σ tys) (tps : List Ty) :
    erase_all (O.resolve_all tys tps) = erase_all (erase_all (tps.map (esubst fun x => σ.lookup x))) := by
  rw [Intended.soundRest_resolve_all_eq hO, tyAgree_map hag, erase_all_erase_all]

theorem select_tr {sub : Ty → Ty} {sel : Id} : ∀ {fs : List Param} {Fs : List Ty}
    {xs ys : List Value} {v : Value},
    TRL O P Fs xs ys → Fs = (param_types fs).map sub → select_field fs xs sel = .Ok v →
    ∃ w T0, select_field fs ys sel = .Ok w ∧ pTyOf sel fs = some T0 ∧ TR O P (sub T0) v w
  | [], _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param f T :: fs, Fs, xs, ys, v, hxy, hF, h => by
    simp only [param_types, List.map_cons] at hF
    subst hF
    cases hxy with
    | cons hab t =>
      by_cases hf : f = sel
      · simp only [select_field, hf, dite_true, Result.Ok.injEq] at h ⊢
        subst h
        exact ⟨_, T, rfl, by simp [pTyOf], hab⟩
      · simp only [select_field, hf, dite_false] at h ⊢
        obtain ⟨w, T0, h1, h2, h3⟩ := select_tr t rfl h
        exact ⟨w, T0, h1, by simp [pTyOf, hf, h2], h3⟩

/-- The field type of `selTy` is the type of the field in each constructor of the sort. -/
theorem selTy_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {sel : Id}
    {T : Ty} (h : selTy cs ss s tps sel = some T) {c : Id} {fs : List Param} {T0 : Ty}
    (hk : Constructor.Constructor c s fs ∈ cs) (hp : pTyOf sel fs = some T0) :
    ∃ nm tparams inv eqf, lookup_sort ss s = .Ok (.Sort nm tparams inv eqf) ∧
      erase (esubst (fun x => (tparams.zip tps).lookup x) T0) = T := by
  unfold selTy at h
  split at h
  · rename_i nm tparams inv eqf hs
    refine ⟨nm, tparams, inv, eqf, hs, ?_⟩
    have hmem : erase (esubst (fun x => (tparams.zip tps).lookup x) T0) ∈
        cs.filterMap (fun k => match k with
          | .Constructor _ s' fs => if s' == s then
            (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip tps).lookup x) T0))
            else none) :=
      List.mem_filterMap.mpr ⟨_, hk, by simp [hp]⟩
    dsimp only at h
    revert hmem h
    generalize cs.filterMap _ = Ts
    intro h hmem
    split at h
    · rename_i U rest
      split at h
      · rename_i hall
        cases h
        rcases List.mem_cons.mp hmem with h1 | h1
        · exact h1
        · exact ebeq_sound (List.all_eq_true.mp hall _ h1)
      · cases h
    · cases h
  · cases h

/-- A variable that the first environment doesn't bind, the second doesn't, so neither do the
environments that a term captures from them. -/
theorem lookup_trim_stuck {e : Expr} {l1 l2 : List Binding} {x : Id}
    (h : lookup_var l1 x = .Stuck → lookup_var l2 x = .Stuck)
    (h1 : lookup_var (sort_bindings (trim_vars e [] l1)) x = .Stuck) :
    lookup_var (sort_bindings (trim_vars e [] l2)) x = .Stuck := by
  by_cases hx : occurs_free x e = true
  · rw [Inox.Canon.lookup_sort_trim hx] at h1 ⊢; exact h h1
  · exact Inox.Canon.lookup_not_mem fun v hm =>
      hx ((Inox.Canon.mem_trim e [] l2 x v).1 (Inox.Canon.mem_sort.mp hm)).1

/-- Related environments give the variables of a term of `eqVars` the same values, so the
term captures the same environment from them. -/
theorem capture_eqVars {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2)
    {e : Expr} (he : eqVars (pCs P) (pSs P) Γ e = true) (tys : List TypeBinding) :
    capture (.Env tys vs1) e = capture (.Env tys vs2) e := by
  simp only [capture]
  congr 1
  refine Inox.Canon.sort_trim_eq fun z hz => ?_
  have hz' := List.all_eq_true.mp he z (fvE_sound e hz)
  cases hT : ibVarTy Γ z with
  | none => simp [hT] at hz'
  | some T =>
    simp only [hT] at hz'
    rcases Inox.Canon.lookup_cases vs1 z with ⟨a, h1⟩ | h1
    · have hne := h.1 z T a hT h1
      rcases Inox.Canon.lookup_cases vs2 z with ⟨a', h2⟩ | h2
      · rw [h1, h2, tr_eq (h.2.1 z T a a' hT h1 h2) (eqTy_erase hz')]
      · exact absurd h2 hne
    · rw [h1, h.2.2 z T hT h1]

/-- The environments that a term captures keep `TEnv`. -/
theorem tenv_trim {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2)
    (e : Expr) :
    TEnv O P Γ (sort_bindings (trim_vars e [] vs1)) (sort_bindings (trim_vars e [] vs2)) := by
  refine ⟨fun x T a hx hw => ?_, fun x T a b hx hw hw' => ?_,
    fun x T hx hw => lookup_trim_stuck (h.2.2 x T hx) hw⟩
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    rw [Inox.Canon.lookup_sort_trim hfr]
    exact h.1 x T a hx hw
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    rw [Inox.Canon.lookup_sort_trim hfr] at hw'
    exact h.2.1 x T a b hx hw hw'

/-- The environments that a term over variables of `Γ` captures from related environments are
related, so its proposition values are. -/
theorem tr_prop_capture {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2)
    {e : Expr} (he : ctxVars Γ e = true) (tys : List TypeBinding) :
    TR O P .PropType (.PropV e (capture (.Env tys vs1) e)) (.PropV e (capture (.Env tys vs2) e)) := by
  simp only [capture]
  have t := tenv_trim h e
  exact .prop Γ (fun z hz => List.all_eq_true.mp he z hz) t.1 t.2.1 t.2.2

/-- Type-checked lists of expressions have related values, given that their elements do. -/
theorem er_tlist {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {n : Int} :
    ∀ {es : List Expr} {Ts : List Ty}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T →
      ER (TR O P (erase T)) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    ER (TRL O P (erase_all Ts)) (eval_list O P true n e1 es) (fun m => eval_list O P true m e2 es)
  | [], Ts, h, _, v, hv => by
    rw [tcL] at h; cases h
    rw [eval_list] at hv; cases hv
    exact ⟨0, _, .nil, fun m _ => by dsimp only; rw [eval_list]⟩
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
          obtain ⟨N1, w', hww, h1⟩ := IH a (.head _) T hT w hw
          obtain ⟨N2, ws', hwws, h2⟩ := er_tlist hUs (fun b hb => IH b (.tail _ hb)) ws hws
          refine ⟨max N1 N2, _, .cons hww hwws, fun m hm => ?_⟩
          dsimp only at h1 h2 ⊢
          rw [eval_list, h1 m (by omega), h2 m (by omega)]
        all_goals cases hv
      all_goals cases hv
    · cases h

/-- Lists related at types that are all `T` are related at `T`. -/
theorem trl_all {T : Ty} : ∀ {As : List Ty} {xs ys : List Value}, TRL O P (erase_all As) xs ys →
    As.all (fun A => ebeq A T) = true → RL (TR O P (erase T)) xs ys
  | [], _, _, h, _ => by cases h; exact .nil
  | A :: As, _, _, h, hA => by
    simp only [erase_all_cons] at h
    cases h with
    | cons h t =>
    simp only [List.all_cons, Bool.and_eq_true] at hA
    have := ebeq_sound hA.1
    subst this
    exact .cons h (trl_all t hA.2)

theorem tcP_cons {cs : List Constructor} {ss : List ADTSort} {GT : List (Id × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} {K V : Ty} {k c : Expr} {rest : List ExprPair}
    (h : tcP cs ss GT σ Γ K V (.ExprPair k c :: rest) = true) :
    tcE cs ss GT σ Γ k = some K ∧ tcE cs ss GT σ Γ c = some V ∧ tcP cs ss GT σ Γ K V rest = true := by
  rw [tcP] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, h3⟩
  · split at h1
    · rename_i K' hK; rw [hK, ebeq_sound h1]
    · cases h1
  · split at h2
    · rename_i V' hV; rw [hV, ebeq_sound h2]
    · cases h2

variable (hO : O.SoundRest) (hM : CallMono O P) {n : Int}
include hO hM

/-- The entries of a type-checked bag literal are related. -/
theorem er_tbag_entries {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {T : Ty} :
    ∀ {es : List ExprPair} {acc acc' : List BagEntry}, RB (TR O P (erase T)) acc acc' →
    tcP (pCs P) (pSs P) GT σ Γ T .IntegerType es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TR O P (erase U)) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    ER (RB (TR O P (erase T))) (eval_bag_entries O P true n e1 acc es)
      (fun m => eval_bag_entries O P true m e2 acc' es)
  | [], _, _, ha, _, _, v, hv => by
    rw [eval_bag_entries] at hv; cases hv
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [eval_bag_entries]⟩
  | .ExprPair k c :: rest, acc, acc', ha, hP, h, v, hv => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_bag_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i i hi
        split at hv
        · rename_i acc2 hacc
          refine absorbV (h k c (.head _) k (.head _) _ hk w hw) ?_
          intro w' hww
          refine absorbV (er_int (er_eq_of_tr (by simp)
            (h k c (.head _) c (.tail _ (.head _)) _ hc)) i hi) ?_
          intro i' hii; subst hii
          refine absorbV (rr_bag_set (tr_hv hO hM (erase T)) i ha hww acc2 hacc) ?_
          intro acc2' ha2
          refine absorbV (er_tbag_entries ha2 hr (fun k' c' hm => h k' c' (.tail _ hm)) v hv) ?_
          intro w2 hw2
          exact closeV 0 w2 (fun m _ h4 h3 h2 h1 => by
            dsimp only at *; rw [eval_bag_entries, h1, h2]; dsimp only; rw [h3]; exact h4) hw2
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- The entries of a type-checked map literal are related. -/
theorem er_tmap_entries {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {K V : Ty} :
    ∀ {es : List ExprPair} {acc acc' : List MapEntry}, RM (TR O P (erase K)) (TR O P (erase V)) acc acc' →
    tcP (pCs P) (pSs P) GT σ Γ K V es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TR O P (erase U)) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    ER (RM (TR O P (erase K)) (TR O P (erase V))) (eval_map_entries O P true n e1 acc es)
      (fun m => eval_map_entries O P true m e2 acc' es)
  | [], _, _, ha, _, _, v, hv => by
    rw [eval_map_entries] at hv; cases hv
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [eval_map_entries]⟩
  | .ExprPair k c :: rest, acc, acc', ha, hP, h, v, hv => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_map_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i x hx
        split at hv
        · rename_i acc2 hacc
          refine absorbV (h k c (.head _) k (.head _) _ hk w hw) ?_
          intro w' hww
          refine absorbV (h k c (.head _) c (.tail _ (.head _)) _ hc x hx) ?_
          intro x' hxx
          refine absorbV (rr_map_put (tr_hv hO hM (erase K)) ha hww hxx acc2 hacc) ?_
          intro acc2' ha2
          refine absorbV (er_tmap_entries ha2 hr (fun k' c' hm => h k' c' (.tail _ hm)) v hv) ?_
          intro w2 hw2
          exact closeV 0 w2 (fun m _ h4 h3 h2 h1 => by
            dsimp only at *; rw [eval_map_entries, h1, h2]; dsimp only; rw [h3]; exact h4) hw2
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

end



set_option hygiene false in
/-- The result of a scalar operator is a value of its type, given its operands' (`hbx`, `hby`,
`hbz`) and its evaluation (`hv`): cases on the operands and the operator's definition. -/
macro "sc_fin" : tactic => `(tactic| (
  have hTx := baseV_ty hbx (by first | assumption | rfl)
  (try have hTy := baseV_ty hby (by first | assumption | rfl))
  (try have hTz := baseV_ty hbz (by first | assumption | rfl))
  clear hbx; (try clear hby); (try clear hbz)
  cases x <;> (try cases y) <;> (try cases z) <;>
    (try simp only [tyOfV, Ty.BVType.injEq, Ty.FPType.injEq] at hTx) <;>
    (try simp only [tyOfV, Ty.BVType.injEq, Ty.FPType.injEq] at hTy) <;>
    (try simp only [tyOfV, Ty.BVType.injEq, Ty.FPType.injEq] at hTz) <;>
    (try simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
      arith_neg, bv_binary, bit_op, fp_binary, fp_rel, fp_class, bv_cast, fp_cast, real] at hv) <;>
    (repeat' split at hv) <;> (try (cases hv; done)) <;>
    (try simp only [Result.Ok.injEq] at hv) <;>
    (try rcases hTx with ⟨rfl, rfl⟩) <;> (try rcases hTy with ⟨rfl, rfl⟩) <;>
    (try rcases hTz with ⟨rfl, rfl⟩) <;> subst_vars <;>
    (try cases ‹Value.BVV _ _ _ = Value.BVV _ _ _›) <;>
    (try cases ‹Value.FPV _ _ _ = Value.FPV _ _ _›) <;> simp [baseV, bv, erase]))

set_option hygiene false in
/-- The result of a form whose operands go through `eval_int`, `eval_string`, `eval_bool`. -/
macro "sc_ok" : tactic => `(tactic| (
  (repeat' split at hv) <;> (try cases hv) <;> simp [baseV, bv, erase]))

set_option hygiene false in
/-- The result of a comparison is a Boolean. -/
macro "sc_bool" : tactic => `(tactic| (
  cases x <;> (try cases y) <;>
  (try simp only [arith_lt, arith_le, fp_rel, fp_class] at hv) <;> (repeat' split at hv) <;>
    (try (cases hv; done)) <;> (try simp only [Result.Ok.injEq] at hv) <;> subst_vars <;>
    simp [baseV, erase]))

set_option hygiene false in
/-- A scalar operand `a` of type `T` (`hT`, scalar by `hsc`) that the first evaluation finds
(`hx`) is eventually found by the second (`h2` from `N`), a value of its type (`hb`). -/
macro "sc_op " hx:ident hT:term:max hsc:term:max N:ident h2:ident hb:ident : tactic => `(tactic|
  obtain ⟨$N, $h2, $hb⟩ := ev_sc (IH _ _ (by omega) $hT) $hsc $hx)

set_option hygiene false in
/-- The same through one of `eval_int`, `eval_string`, `eval_rm`, `eval_bool` (`er`). -/
macro "sc_opw " er:ident hx:ident hT:term:max N:ident h2:ident : tactic => `(tactic|
  obtain ⟨$N, $h2⟩ := ev_eq ($er (er_eq_sc (by rfl) (IH _ _ (by omega) $hT))) $hx)


section
variable {O : Oracle} {P : Program} (hO : O.SoundRest) (hM : CallMono O P) {n : Int}
  (hpred : 0 < n → TvH O P (n - 1)) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hO hM hpred hGT

set_option maxHeartbeats 40000000 in
/-- Evaluation with the fuel `n` keeps the typed relation, given that it does with `n - 1`. -/
theorem tr_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ σ Γ T tys vs1 vs2,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnv O P Γ vs1 vs2 → TyAgree σ tys →
    ER (TR O P (erase T)) (eval O P true n (.Env tys vs1) e) (fun m => eval O P true m (.Env tys vs2) e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs σ Γ T tys vs1 vs2 hok hE hag v hv
    have IH : ∀ a U, sizeOf a < s → tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ER (TR O P (erase U)) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
      fun a U ha hoka => ih a ha σ Γ U tys vs1 vs2 hoka hE hag
    have IHL : ∀ es : List Expr, sizeOf es < s → ∀ a ∈ es, ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ER (TR O P (erase U)) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
      fun es hes a ha U hU => IH a U (by have := List.sizeOf_lt_of_mem ha; omega) hU
    cases e <;> (simp at hs) <;> simp only [tcE] at hok
    case IntegerLiteral i =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval]⟩
    case BooleanLiteral b =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval]⟩
    case UnitLiteral =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval]⟩
    case Variable x =>
      obtain ⟨T, hok', rfl⟩ := Option.map_eq_some_iff.mp hok
      clear hok; have hok := hok'
      rw [erase_erase]
      rw [eval] at hv
      simp only [env_vars] at hv
      have hne := hE.1 x T v hok hv
      cases hw : lookup_var vs2 x with
      | Ok w => exact ⟨0, w, hE.2.1 x T v w hok hv hw, fun m _ => by dsimp only; rw [eval]; exact hw⟩
      | Stuck => exact absurd hw hne
      | OutOfFuel => exact absurd hw (Inox.Equivalent.lookup_not_oof _ _)
    case Let y a b =>
      split at hok
      · rename_i U hU
        rw [eval] at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a U (by omega) hU w hw) ?_
          intro w' hww
          simp only [env_bind] at hv
          obtain ⟨N2, v', hvv, h2⟩ := ih b (by omega) σ _ T tys _ _ hok (tenv_cons hE y hww) hag v hv
          exact ⟨N2, v', hvv, fun m hm h1 => by
            dsimp only at h1 ⊢; rw [eval, h1]; simp only [env_bind]; exact h2 m hm⟩
        all_goals cases hv
      · cases hok
    case IfExpr c t f =>
      split at hok
      · rename_i hcb
        have hc := isTy_inv hcb
        rw [eval] at hv
        split at hv
        · rename_i b hb
          refine absorbV (er_bool (er_eq_of_tr (by simp) (IH c _ (by omega) hc)) b hb) ?_
          intro b' hbb; subst hbb
          -- the branch taken, given that it type checks at `T`
          have br : ∀ (x : Expr) (hx : sizeOf x < s), tcE (pCs P) (pSs P) GT σ Γ x = some T →
              eval O P true n (.Env tys vs1) x = .Ok v →
              (∀ m w, eval O P true m (.Env tys vs2) x = .Ok w →
                eval_bool O P true m (.Env tys vs2) c = .Ok b →
                eval O P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w) →
              ∃ N w, TR O P (erase T) v w ∧ ∀ m, N ≤ m →
                eval_bool O P true m (.Env tys vs2) c = .Ok b →
                eval O P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w := by
            intro x hx hxT hxv hk
            refine absorbV (IH x _ hx hxT v hxv) ?_
            intro w hw
            exact closeV 0 w (fun m _ h2 h1 => hk m w h2 h1) hw
          have hT : b = true → eval O P true n (.Env tys vs1) t = .Ok v := fun hbt => by
            simpa [hbt] using hv
          have hF : b ≠ true → eval O P true n (.Env tys vs1) f = .Ok v := fun hbt => by
            simpa [hbt] using hv
          have kt : b = true → ∀ m w, eval O P true m (.Env tys vs2) t = .Ok w →
              eval_bool O P true m (.Env tys vs2) c = .Ok b →
              eval O P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w := fun hbt m w h2 h1 => by
            rw [eval, h1]; simp only [hbt, dite_true]; exact h2
          have kf : b ≠ true → ∀ m w, eval O P true m (.Env tys vs2) f = .Ok w →
              eval_bool O P true m (.Env tys vs2) c = .Ok b →
              eval O P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w := fun hbt m w h2 h1 => by
            rw [eval, h1]; simp only [hbt]; exact h2
          have errv : ∀ x, isError x = true → eval O P true n (.Env tys vs1) x = .Ok v → False :=
            fun x hx h => by cases x <;> simp [isError] at hx; rw [eval] at h; cases h
          split at hok
          · rename_i hte
            by_cases hbt : b = true
            · exact absurd (hT hbt) fun h => errv t hte h
            · exact br f (by omega) hok (hF hbt) (kf hbt)
          · split at hok
            · rename_i _ hfe
              by_cases hbt : b = true
              · exact br t (by omega) hok (hT hbt) (kt hbt)
              · exact absurd (hF hbt) fun h => errv f hfe h
            · split at hok
              · rename_i T1 U1 ht hf
                split at hok
                · rename_i hTU
                  cases hok
                  have hUT := ebeq_sound hTU
                  subst hUT
                  by_cases hbt : b = true
                  · exact br t (by omega) ht (hT hbt) (kt hbt)
                  · exact br f (by omega) hf (hF hbt) (kf hbt)
                · cases hok
              · cases hok
        all_goals cases hv
      · cases hok
    case Assume a b =>
      split at hok
      · rename_i hab
        have hTa := isTy_inv hab
        rw [eval] at hv
        split at hv
        · rename_i x hx
          refine absorbV (er_bool (er_eq_of_tr (by simp) (IH a _ (by omega) hTa)) x hx) ?_
          intro x' hxx; subst hxx
          by_cases hxt : x = true
          · simp only [hxt, dite_true] at hv
            refine absorbV (IH b _ (by omega) hok v hv) ?_
            intro w hw
            exact closeV 0 w (fun m _ h2 h1 => by
              dsimp only at *; rw [eval, h1]; simp only [hxt, dite_true]; exact h2) hw
          · simp only [hxt] at hv; cases hv
        all_goals cases hv
      · cases hok
    case And es =>
      split at hok
      · rename_i As hAs
        split at hok
        · rename_i hall
          cases hok
          rw [eval] at hv
          refine absorbV (er_and (e2 := .Env tys vs2) (fun a ha => ?_) v hv) ?_
          · obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
            have := ebeq_sound (List.all_eq_true.mp hall A hA)
            subst this
            exact er_bool (er_eq_of_tr (by simp)
              (IH a _ (by have := List.sizeOf_lt_of_mem ha; omega) hA'))
          · intro w hw
            exact closeV 0 w (fun m _ h1 => by dsimp only at *; rw [eval]; exact h1) hw
        · cases hok
      · cases hok
    case Or es =>
      split at hok
      · rename_i As hAs
        split at hok
        · rename_i hall
          cases hok
          rw [eval] at hv
          refine absorbV (er_or (e2 := .Env tys vs2) (fun a ha => ?_) v hv) ?_
          · obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
            have := ebeq_sound (List.all_eq_true.mp hall A hA)
            subst this
            exact er_bool (er_eq_of_tr (by simp)
              (IH a _ (by have := List.sizeOf_lt_of_mem ha; omega) hA'))
          · intro w hw
            exact closeV 0 w (fun m _ h1 => by dsimp only at *; rw [eval]; exact h1) hw
        · cases hok
      · cases hok
    case ADTSelector a sel =>
      split at hok
      · rename_i s0 tps0 hT
        rw [eval] at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a _ (by omega) hT w hw) ?_
          intro w' hww
          obtain ⟨c0, t0, xs, ys, Fs, rfl, rfl, hF, hxy, -⟩ := tr_adt_cases hww
          · cases P with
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
                      simp only [beq_iff_eq] at hss
                      cases hF
                      have hk' := hk
                      rw [hss] at hk'
                      simp only [pCs, pSs] at hok
                      obtain ⟨u, T0, hu, hp, huv⟩ := select_tr (fs := fl) hxy (erase_all_map _ _) hv
                      obtain ⟨nm', tparams', inv', eqf', hs', hT0⟩ :=
                        selTy_ctor hok (lookup_ctor_mem' hk') hp
                      rw [hsrt] at hs'
                      cases hs'
                      rw [← erase_esubst_zip] at huv
                      rw [← hT0, erase_erase]
                      exact closeV 0 u (fun m _ h1 => by
                        dsimp only at *; rw [eval, h1]; dsimp only; rw [hk]; exact hu) huv
                    · cases hF
                  | Stuck => simp [hsrt] at hF
                  | OutOfFuel => simp [hsrt] at hF
              all_goals cases hv
        all_goals cases hv
      cases hok
    case Plus a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case Minus a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case Times a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case Division a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case Remainder a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case Modulo a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case BVAnd a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case BVOr a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case BVXor a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case BVShiftLeft a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case BVAShiftRight a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case BVLShiftRight a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case FPMax a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case FPMin a b =>
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      all_goals cases hv
    case LessThan a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case LessEquals a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case GreaterThan a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case GreaterEquals a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case FPEquals a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case FPLessThan a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case FPGreaterThan a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case FPLessEquals a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case FPGreaterEquals a b =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        split at hv
        · rename_i y hy
          sc_op hy hTb hsc N2 hy2 hby
          refine ⟨max N1 N2, v, .base ?_, fun m hm =>
            by dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
          sc_bool
        all_goals cases hv
      all_goals cases hv
    case UMinus a =>
      obtain ⟨hTa, hsc⟩ := sc1_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_fin
      all_goals cases hv
    case BVNot a =>
      obtain ⟨hTa, hsc⟩ := sc1_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_fin
      all_goals cases hv
    case FPUMinus a =>
      obtain ⟨hTa, hsc⟩ := sc1_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_fin
      all_goals cases hv
    case FPAbs a =>
      obtain ⟨hTa, hsc⟩ := sc1_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_fin
      all_goals cases hv
    case FPIsZero a =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_bool
      all_goals cases hv
    case FPIsInfinite a =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_bool
      all_goals cases hv
    case FPIsNaN a =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_bool
      all_goals cases hv
    case FPIsNegative a =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_bool
      all_goals cases hv
    case FPIsPositive a =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_bool
      all_goals cases hv
    case FPIsNormal a =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_bool
      all_goals cases hv
    case FPIsSubnormal a =>
      obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
        sc_bool
      all_goals cases hv
    case BVNarrowingCast a w =>
      split at hok
      · rename_i sg w0 hTa
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_op hx hTa rfl N1 hx2 hbx
          refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      cases hok
    case BVWideningCast a w =>
      split at hok
      · rename_i sg w0 hTa
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_op hx hTa rfl N1 hx2 hbx
          refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      cases hok
    case BVUnsignedToSigned a =>
      split at hok
      · rename_i sg w0 hTa
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_op hx hTa rfl N1 hx2 hbx
          refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      cases hok
    case BVSignedToUnsigned a =>
      split at hok
      · rename_i sg w0 hTa
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_op hx hTa rfl N1 hx2 hbx
          refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      cases hok
    case BVToInt a =>
      split at hok
      · rename_i sg w0 hTa
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_op hx hTa rfl N1 hx2 hbx
          refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      cases hok
    case FPFromBinary e m a =>
      split at hok
      · rename_i hsome
        cases hok
        obtain ⟨T0, h0⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨hTa, hsc⟩ := sc1_inv h0
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_op hx hTa hsc N1 hx2 hbx
          refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      · cases hok
    case FPToReal a =>
      split at hok
      · rename_i hsome
        cases hok
        obtain ⟨T0, h0⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨hTa, hsc⟩ := sc1_inv h0
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_op hx hTa hsc N1 hx2 hbx
          refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_fin
        all_goals cases hv
      · cases hok
    case CharLiteral c =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case BVLiteral sg w i =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case FPLiteral e m i =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case StringLiteral cs =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case RoundNearestTiesToEven  =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case RoundNearestTiesToAway  =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case RoundTowardPositive  =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case RoundTowardNegative  =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case RoundTowardZero  =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
    case FractionLiteral i j =>
      cases hok; rw [eval] at hv
      refine ⟨0, v, .base ?_, fun m _ => by dsimp only; rw [eval]; exact hv⟩
      simp only [real] at hv; split at hv
      · cases hv
      · cases hv; rfl
    case Implies a b =>
      split at hok
      · rename_i hab
        cases hok
        simp only [Bool.and_eq_true] at hab
        have hTa := isTy_inv hab.1
        have hTb := isTy_inv hab.2
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_opw er_bool hx hTa N1 hx2
          by_cases hxt : x = true
          · simp only [hxt, dite_true] at hv
            split at hv
            · rename_i y hy
              sc_opw er_bool hy hTb N2 hy2
              cases hv
              exact ⟨max N1 N2, _, .base rfl, fun m hm => by
                dsimp only; rw [eval]; simp only [hx2 m (by omega), hxt, dite_true, hy2 m (by omega)]⟩
            all_goals cases hv
          · simp only [hxt] at hv
            cases hv
            exact ⟨N1, _, .base rfl, fun m hm => by
              dsimp only; rw [eval]; simp [hx2 m (by omega), hxt]⟩
        all_goals cases hv
      · cases hok
    case StringConcat a b =>
      split at hok
      · rename_i hab
        cases hok
        simp only [Bool.and_eq_true] at hab
        have hTa := isTy_inv hab.1
        have hTb := isTy_inv hab.2
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_opw er_string hx hTa N1 hx2
          split at hv
          · rename_i y hy
            sc_opw er_string hy hTb N2 hy2
            refine ⟨max N1 N2, v, .base ?_, fun m hm => by
              dsimp only; rw [eval]; simp only [hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
            sc_ok
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case SubString a b c =>
      split at hok
      · rename_i hab
        cases hok
        simp only [Bool.and_eq_true] at hab
        have hTa := isTy_inv hab.1.1
        have hTb := isTy_inv hab.1.2
        have hTc := isTy_inv hab.2
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_opw er_string hx hTa N1 hx2
          split at hv
          · rename_i y hy
            sc_opw er_int hy hTb N2 hy2
            split at hv
            · rename_i z hz
              sc_opw er_int hz hTc N3 hz2
              refine ⟨max N1 (max N2 N3), v, .base ?_, fun m hm => by
                dsimp only; rw [eval]
                simp only [hx2 m (by omega), hy2 m (by omega), hz2 m (by omega)]; exact hv⟩
              sc_ok
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case StringLength a =>
      split at hok
      · rename_i ha
        cases hok
        have hTa := isTy_inv ha
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_opw er_string hx hTa N1 hx2
          refine ⟨N1, v, .base ?_, fun m hm => by
            dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_ok
        all_goals cases hv
      · cases hok
    case IntToBV w sg a =>
      split at hok
      · rename_i ha
        cases hok
        have hTa := isTy_inv ha
        rw [eval] at hv
        split at hv
        · rename_i x hx
          sc_opw er_int hx hTa N1 hx2
          refine ⟨N1, v, .base ?_, fun m hm => by
            dsimp only; rw [eval]; simp only [hx2 m (by omega)]; exact hv⟩
          sc_ok
        all_goals cases hv
      · cases hok
    case FPAdd r a b =>
      split at hok
      · rename_i hr0
        have hTr := isTy_inv hr0
        obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
        rw [erase_sc hsc]
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            split at hv
            · rename_i y hy
              sc_op hy hTb hsc N2 hy2 hby
              refine ⟨max N0 (max N1 N2), v, .base ?_, fun m hm => by
                dsimp only; rw [eval]
                simp only [hk2 m (by omega), hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
              sc_fin
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case FPSub r a b =>
      split at hok
      · rename_i hr0
        have hTr := isTy_inv hr0
        obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
        rw [erase_sc hsc]
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            split at hv
            · rename_i y hy
              sc_op hy hTb hsc N2 hy2 hby
              refine ⟨max N0 (max N1 N2), v, .base ?_, fun m hm => by
                dsimp only; rw [eval]
                simp only [hk2 m (by omega), hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
              sc_fin
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case FPMul r a b =>
      split at hok
      · rename_i hr0
        have hTr := isTy_inv hr0
        obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
        rw [erase_sc hsc]
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            split at hv
            · rename_i y hy
              sc_op hy hTb hsc N2 hy2 hby
              refine ⟨max N0 (max N1 N2), v, .base ?_, fun m hm => by
                dsimp only; rw [eval]
                simp only [hk2 m (by omega), hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
              sc_fin
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case FPDiv r a b =>
      split at hok
      · rename_i hr0
        have hTr := isTy_inv hr0
        obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
        rw [erase_sc hsc]
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            split at hv
            · rename_i y hy
              sc_op hy hTb hsc N2 hy2 hby
              refine ⟨max N0 (max N1 N2), v, .base ?_, fun m hm => by
                dsimp only; rw [eval]
                simp only [hk2 m (by omega), hx2 m (by omega), hy2 m (by omega)]; exact hv⟩
              sc_fin
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case FPFMA r a b c =>
      split at hok
      · rename_i hr0
        simp only [Bool.and_eq_true] at hr0
        have hTr := isTy_inv hr0.1
        obtain ⟨T', h'⟩ := Option.isSome_iff_exists.mp hr0.2
        obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
        rw [erase_sc hsc]
        obtain ⟨hTa', hTc, -⟩ := sc2_inv h'
        rw [hTa] at hTa'; cases hTa'
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            split at hv
            · rename_i y hy
              sc_op hy hTb hsc N2 hy2 hby
              split at hv
              · rename_i z hz
                sc_op hz hTc hsc N3 hz2 hbz
                refine ⟨max N0 (max N1 (max N2 N3)), v, .base ?_, fun m hm => by
                  dsimp only; rw [eval]
                  simp only [hk2 m (by omega), hx2 m (by omega), hy2 m (by omega),
                    hz2 m (by omega)]; exact hv⟩
                sc_fin
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case FPRound r a =>
      split at hok
      · rename_i hr0
        have hTr := isTy_inv hr0
        obtain ⟨hTa, hsc⟩ := sc1_inv hok
        rw [erase_sc hsc]
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            refine ⟨max N0 N1, v, .base ?_, fun m hm => by
              dsimp only; rw [eval]; simp only [hk2 m (by omega), hx2 m (by omega)]; exact hv⟩
            sc_fin
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case Sqrt r a =>
      split at hok
      · rename_i hr0
        have hTr := isTy_inv hr0
        obtain ⟨hTa, hsc⟩ := sc1_inv hok
        rw [erase_sc hsc]
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            refine ⟨max N0 N1, v, .base ?_, fun m hm => by
              dsimp only; rw [eval]; simp only [hk2 m (by omega), hx2 m (by omega)]; exact hv⟩
            sc_fin
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case FPCast e m r a =>
      split at hok
      · rename_i hr0
        simp only [Bool.and_eq_true] at hr0
        cases hok
        have hTr := isTy_inv hr0.1
        obtain ⟨T', h'⟩ := Option.isSome_iff_exists.mp hr0.2
        obtain ⟨hTa, hsc⟩ := sc1_inv h'
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            refine ⟨max N0 N1, v, .base ?_, fun m hm => by
              dsimp only; rw [eval]; simp only [hk2 m (by omega), hx2 m (by omega)]; exact hv⟩
            sc_fin
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case FPToBV w sg r a =>
      split at hok
      · rename_i hr0
        simp only [Bool.and_eq_true] at hr0
        cases hok
        have hTr := isTy_inv hr0.1
        obtain ⟨T', h'⟩ := Option.isSome_iff_exists.mp hr0.2
        obtain ⟨hTa, hsc⟩ := sc1_inv h'
        rw [eval] at hv
        split at hv
        · rename_i k hk
          sc_opw er_rm hk hTr N0 hk2
          split at hv
          · rename_i x hx
            sc_op hx hTa hsc N1 hx2 hbx
            refine ⟨max N0 N1, v, .base ?_, fun m hm => by
              dsimp only; rw [eval]; simp only [hk2 m (by omega), hx2 m (by omega)]; exact hv⟩
            sc_fin
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case Not a =>
      split at hok
      · cases hok
        rw [eval] at hv
        split at hv
        · rename_i b hb
          refine absorbV (er_bool (er_eq_of_tr (T := .BooleanType) (by simp)
            (IH a _ (by omega) (by assumption))) b hb) ?_
          intro b' hbb; subst hbb
          cases hv
          exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval, h1]) (.base rfl)
        all_goals cases hv
      cases hok
    case Tuple es =>
      obtain ⟨Ts, hTs, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv
      split at hv
      · rename_i xs hxs
        cases hv
        refine absorbV (er_tlist hTs (IHL es (by omega)) xs hxs) ?_
        intro ys hys
        exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval, h1]) (.tuple hys)
      all_goals cases hv
    case TupleSelect t i =>
      split at hok
      · rename_i Ts hT
        split at hok
        · rename_i hi
          rw [eval] at hv
          split at hv
          · rename_i w hw
            refine absorbV (IH t _ (by omega) hT w hw) ?_
            intro w' hww
            obtain ⟨xs, ys, rfl, rfl, hxy⟩ := tr_tuple_cases hww
            · obtain ⟨u, hu, huv⟩ := trl_nth hxy hi (by rw [erase_all_getElem?, hok]; rfl) hv
              exact closeV 0 u (fun m _ h1 => by dsimp only at *; rw [eval, h1]; exact hu) huv
          all_goals cases hv
        · cases hok
      cases hok
    case IsConstructor a c =>
      split at hok
      · rename_i s0 tps0 hT
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a _ (by omega) hT w hw) ?_
          intro w' hww
          obtain ⟨c0, t0, xs, ys, Fs, rfl, rfl, hF, hxy, -⟩ := tr_adt_cases hww
          · simp only at hv
            cases hv
            exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval, h1]) (.base rfl)
        all_goals cases hv
      cases hok
    case Lambda ps b =>
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv; cases hv
      simp only [capture]
      have hE' := tenv_trim hE (.Lambda ps b)
      simp only [erase, erase_all_erase_all]
      exact ⟨0, _, .clo GT hGT σ Γ hU hE'.1 hE'.2.1 hE'.2.2 hag, fun m _ => by
        rw [eval]; simp only [capture]⟩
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
            refine absorbV (IH f _ (by omega) hf fv hfv) ?_
            intro fv' hff
            split at hv
            · rename_i xs hxs
              refine absorbV (er_tlist hAs (IHL args (by omega)) xs hxs) ?_
              intro ys hys
              refine absorbV (tr_apply hpred hff hys v hv) ?_
              intro w hw
              exact closeV 0 w (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; exact h3) hw
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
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
            refine absorbV (er_tlist hAs (IHL args (by omega)) xs hxs) ?_
            intro ys hys
            rw [erase_all_erase_all] at hys
            simp only [env_types] at hv
            refine absorbV (tr_call hpred hGT hg tps tys hys (fun tparams => tyAgree_bind hag tparams tps) v hv) ?_
            intro w hw
            exact closeV 0 w (fun m _ h2 h1 => by
              dsimp only at *; rw [eval, h1]; dsimp only; simp only [env_types]; exact h2) hw
          all_goals cases hv
        · cases hok
      cases hok
    case ADT c tps args =>
      split at hok
      · rename_i s0 hs
        split at hok
        · rename_i Fs As hF hAs
          split at hok
          · rename_i hc
            cases hok
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
            obtain ⟨⟨hni, hsame⟩, hce⟩ := hc
            have hAF := ebeqs_sound hsame
            subst hAF
            rw [eval] at hv
            split at hv
            · rename_i xs hxs
              refine absorbV (er_tlist hAs (IHL args (by omega)) xs hxs) ?_
              intro ys hys
              rw [erase_all_erase_all] at hys
              have hyx : sortEq (pSs P) s0 = true → ys = xs := fun hne => by
                rcases hce with h | h
                · simp [hne] at h
                · exact trl_eq hys (eqTys_erase h)
              cases P with
              | Program fs cs ss is eqs x =>
                simp only [ctorSortP, pCs] at hs
                simp only [invOk, pSs] at hni
                rw [construct] at hv
                dsimp only at hv
                split at hv
                · rename_i k hk
                  cases k with
                  | Constructor a s' fl =>
                    rw [hk] at hs
                    simp only [Option.some.injEq] at hs
                    subst hs
                    dsimp only at hv
                    split at hv
                    · rename_i srt hsrt
                      rw [hsrt] at hni
                      cases srt
                      rename_i nm tparams inv eqf
                      cases inv with
                      | none =>
                        cases hv
                        exact closeV 0 _ (fun m _ h1 => by
                          dsimp only at *; rw [eval, h1]; dsimp only; rw [construct]
                          simp only [hk, hsrt, env_types]) (tr_adt_erase hF hys hyx (construct_tags hO hag tps))
                      | some inv =>
                        dsimp only at hni hv
                        split at hni
                        · rename_i Ts B hfi
                          simp only [Bool.and_eq_true] at hni
                          have hB := ebeq_sound hni.1
                          have hTs := ebeqs_sound hni.2
                          split at hv
                          · rename_i holds hh
                            have hta := tr_adt_erase (t := erase_all (O.resolve_all tys tps)) hF hys hyx
                              (construct_tags hO hag tps)
                            rw [erase_all_erase_all] at hta
                            refine absorbV (tr_call hpred hGT hfi _ _
                              (by rw [hTs]; exact .cons hta .nil)
                              (fun tparams => tyAgree_bind hag tparams tps) holds hh) ?_
                            intro holds' hhh
                            rw [hB] at hhh
                            have hb := tr_eq hhh rfl
                            subst hb
                            split at hv
                            · cases hv
                              exact closeV 0 _ (fun m _ h2 h1 => by
                                dsimp only at *; rw [eval, h1]; dsimp only; rw [construct]
                                simp only [hk, hsrt, env_types] at h2 ⊢; rw [h2]) (tr_adt_erase hF hys hyx (construct_tags hO hag tps))
                            · cases hv
                              exact closeV 0 _ (fun m _ h2 h1 => by
                                dsimp only at *; rw [eval, h1]; dsimp only; rw [construct]
                                simp only [hk, hsrt, env_types] at h2 ⊢; rw [h2]) (tr_adt_erase hF hys hyx (construct_tags hO hag tps))
                            · cases hv
                          all_goals cases hv
                        · cases hni
                    all_goals cases hv
                all_goals cases hv
            all_goals cases hv
          · cases hok
        cases hok
      · cases hok
    case Equals a b =>
      split at hok
      · rename_i Ta Tb ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i x hx
            refine absorbV (IH a _ (by omega) ha x hx) ?_
            intro x' hxx
            split at hv
            · rename_i y hy
              refine absorbV (IH b _ (by omega) hb y hy) ?_
              intro y' hyy
              split at hv
              · rename_i same heq
                cases hv
                refine absorbV (rr_value_eq' (tr_hv hO hM _) hxx hyy same heq) ?_
                intro c hc; subst hc
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (.base rfl)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case FiniteSet es base =>
      split at hok
      · rename_i As hAs
        split at hok
        · rename_i hall
          cases hok
          rw [eval] at hv
          split at hv
          · rename_i xs hxs
            refine absorbV (er_tlist hAs (IHL es (by omega)) xs hxs) ?_
            intro ys hys
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (rr_set_insert_all hO (tr_hv hO hM _) (tr_hc _) .nil
                (trl_all hys hall) zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; simp only [env_types])
                (.set (rl_tre hzz))
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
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
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (IH b _ (by omega) hb w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (er_set_insert hO hM huu hww
                  zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  hzz
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case ElementOfSet a b =>
      split at hok
      · rename_i U T0 ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i w hw
            refine absorbV (IH a _ (by omega) ha w hw) ?_
            intro w' hww
            split at hv
            · rename_i u hu
              refine absorbV (er_tset (IH b _ (by omega) hb) u hu) ?_
              intro u' huu
              split at hv
              · rename_i inn hin
                cases hv
                refine absorbV (er_set_contains hO hM huu hww inn hin) ?_
                intro c hc; subst hc
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (.base rfl)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case SubsetOf a b =>
      split at hok
      · rename_i Ta Tb ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i sub hsub
                cases hv
                refine absorbV (er_subset hO hM huu hww sub hsub) ?_
                intro c hc; subst hc
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (.base rfl)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case SetIntersection a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (er_set_filter hO hM true huu hww zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  hzz
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case SetDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (er_set_filter hO hM false huu hww zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  hzz
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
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
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (er_set_insert_all hO hM huu hww zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  hzz
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case BagIntersection a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tbag (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_bag_merge hO (tr_hv hO hM _) _ (tr_bag_entries hww) .nil (tr_bag_entries huu) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_bag_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case BagDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tbag (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_bag_merge hO (tr_hv hO hM _) _ (tr_bag_entries hww) .nil (tr_bag_entries huu) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_bag_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case BagUnion a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tbag (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_bag_add_all hO (tr_hv hO hM _) (tr_bag_entries huu) (tr_bag_entries hww) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_bag_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case FiniteBag es base =>
      split at hok
      · rename_i hP
        cases hok
        have IHP : ∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
            tcE (pCs P) (pSs P) GT σ Γ a = some U →
            ER (TR O P (erase U)) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) := by
          intro k c hm a ha U hU
          have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact IH _ U (by omega) hU
          · exact IH _ U (by omega) hU
        rw [eval] at hv
        split at hv
        · rename_i zs hzs
          cases hv
          refine absorbV (er_tbag_entries hO hM .nil hP IHP zs hzs) ?_
          intro zs' hzz
          exact closeV 0 _ (fun m _ h1 => by
            dsimp only at *; rw [eval, h1]; simp only [env_types]) (.bag (rb_trb hzz))
        all_goals cases hv
      · cases hok
    case BagAdd a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (IH b _ (by omega) hb w hw) ?_
              intro w' hww
              split at hv
              · rename_i k hk
                refine absorbV (rr_bag_get' hO (tr_hv hO hM _) (tr_bag_entries huu) hww k hk) ?_
                intro c hc; subst hc
                split at hv
                · rename_i zs hzs
                  cases hv
                  refine absorbV (rr_bag_set (tr_hv hO hM _) _ (tr_bag_entries huu) hww zs hzs) ?_
                  intro zs' hzz
                  exact closeV 0 _ (fun m _ h4 h3 h2 h1 => by
                    dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                    dsimp only; rw [h4]) (tr_bag_with huu hzz)
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case MultiplicityInBag a b =>
      split at hok
      · rename_i U T0 ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i w hw
            refine absorbV (IH a _ (by omega) ha w hw) ?_
            intro w' hww
            split at hv
            · rename_i u hu
              refine absorbV (er_tbag (IH b _ (by omega) hb) u hu) ?_
              intro u' huu
              split at hv
              · rename_i k hk
                cases hv
                refine absorbV (rr_bag_get' hO (tr_hv hO hM _)
                  (tr_bag_entries huu) hww k hk) ?_
                intro c hc; subst hc
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (.base rfl)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case FiniteMap es d kt vt =>
      split at hok
      · rename_i V' hd
        split at hok
        · rename_i hc
          cases hok
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hP, hVV⟩ := hc
          have := ebeq_sound hVV; subst this
          have IHP : ∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
              tcE (pCs P) (pSs P) GT σ Γ a = some U →
              ER (TR O P (erase U)) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) := by
            intro k c hm a ha U hU
            have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact IH _ U (by omega) hU
            · exact IH _ U (by omega) hU
          rw [eval] at hv
          split at hv
          · rename_i zs hzs
            refine absorbV (er_tmap_entries hO hM .nil hP IHP zs hzs) ?_
            intro zs' hzz
            split at hv
            · rename_i w hw
              cases hv
              refine absorbV (IH d _ (by omega) hd w hw) ?_
              intro w' hww
              exact closeV 0 _ (fun m _ h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; simp only [env_types])
                (.map (rm_trm hzz) hww)
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapApply a b =>
      split at hok
      · rename_i K V K' ha hb
        split at hok
        · rename_i hKK
          cases hok
          have := ebeq_sound hKK; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (IH a _ (by omega) ha u hu) ?_
            intro u' huu
            split at hv
            · rename_i k hk
              refine absorbV (IH b _ (by omega) hb k hk) ?_
              intro k' hkk
              split at hv
              · rename_i kt vt xs d
                obtain ⟨_, _, ys, d', rfl, hget⟩ := er_map_get hO hM (n := n) huu hkk
                refine absorbV (hget v hv) ?_
                intro w hw
                exact closeV 0 w (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; exact h3) hw
              cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case MapUpdated a b c =>
      split at hok
      · rename_i K V K' V' ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          have h1 := ebeq_sound hKV.1; subst h1
          have h2 := ebeq_sound hKV.2; subst h2
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (IH a _ (by omega) ha u hu) ?_
            intro u' huu
            split at hv
            · rename_i k hk
              refine absorbV (IH b _ (by omega) hb k hk) ?_
              intro k' hkk
              split at hv
              · rename_i w hw
                refine absorbV (IH c _ (by omega) hc w hw) ?_
                intro w' hww
                split at hv
                · rename_i kt vt xs d
                  obtain ⟨_, _, ys, d', rfl, hput⟩ := er_map_put hO hM (n := n) huu hkk hww
                  split at hv
                  · rename_i zs hzs
                    cases hv
                    refine absorbV (hput zs hzs) ?_
                    intro zs' hzz
                    exact closeV 0 _ (fun m _ h4 h3 h2 h1 => by
                      dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                      dsimp only; rw [h4]) hzz
                  all_goals cases hv
                cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case MapMerge a b c =>
      split at hok
      · rename_i K0 K V K2 V2 ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          obtain ⟨⟨hK0, hK2⟩, hV2⟩ := hKV
          have h1 := ebeq_sound hK0; subst h1
          have h2 := ebeq_sound hK2; subst h2
          have h3 := ebeq_sound hV2; subst h3
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i m1 hm1
              refine absorbV (IH b _ (by omega) hb m1 hm1) ?_
              intro m1' hmm1
              split at hv
              · rename_i m2 hm2
                refine absorbV (IH c _ (by omega) hc m2 hm2) ?_
                intro m2' hmm2
                split at hv
                · rename_i kt1 vt1 xs d1
                  by_cases hfo : foI P (.MapType (erase K2) (erase V2))
                  · split at hv
                    · rename_i kt2 vt2 ys d2
                      obtain ⟨_, _, _, _, xs', d1', ys', d2', R, R', zs, zs', rfl, rfl, hw, ht, hw', ht', hrel⟩ :=
                        merge_fo hO (n := n) hfo huu hmm1 hmm2
                      rw [hw] at hv; dsimp only at hv; rw [ht] at hv; cases hv
                      exact closeV 0 _ (fun m _ h3 h2 h1 => by
                        dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                        dsimp only; rw [hw' m]; dsimp only; rw [ht' m]) hrel
                    cases hv
                  by_cases hfs : foI P (.SetType (erase K2))
                  · have hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase K2) = true := by
                      simpa only [foI, foTy] using hfs
                    split at hv
                    · rename_i kt2 vt2 ys d2
                      obtain ⟨_, _, _, _, xs', d1', ys', d2', R, R', zs, zs', rfl, rfl, hw, ht, hw', ht', hrel⟩ :=
                        merge_cls hO (n := n) hK hfo huu hmm1 hmm2
                      rw [hw] at hv; dsimp only at hv; rw [ht] at hv; cases hv
                      exact closeV 0 _ (fun m _ h3 h2 h1 => by
                        dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                        dsimp only; rw [hw' m]; dsimp only; rw [ht' m]) hrel
                    cases hv
                  have hfm : ¬ foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase K2) = true := fun h =>
                    hfs (by simpa only [foI, foTy] using h)
                  obtain ⟨_, _, _, xs', _, d1', h0, rfl, hxs, hd1⟩ := tr_map_inv hfm hmm1
                  cases h0
                  split at hv
                  · rename_i kt2 vt2 ys d2
                    obtain ⟨_, _, _, ys', _, d2', h0, rfl, hys, hd2⟩ := tr_map_inv hfm hmm2
                    cases h0
                    split at hv
                    · rename_i rest hrest
                      refine absorbV (rr_map_without hO (tr_hv hO hM _) (tr_set_elems hfs huu) hys rest hrest) ?_
                      intro rest' hrr
                      split at hv
                      · rename_i zs hzs
                        cases hv
                        refine absorbV (rr_map_take hO (tr_hv hO hM _) hxs hd1 hrr (tr_set_elems hfs huu)
                          zs hzs) ?_
                        intro zs' hzz
                        exact closeV 0 _ (fun m _ h5 h4 h3 h2 h1 => by
                          dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                          dsimp only; rw [h4]; dsimp only; rw [h5]) (.map (rm_trm hzz) hd2)
                      all_goals cases hv
                    all_goals cases hv
                  cases hv
                cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    case PropAnd es =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case PropOr es =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case PropImplies a b =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case PropNot a =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case PropEquals a b =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case PropIf a b c =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case Forall ps b =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case ExtEquals a b =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case ExtElementOfSet a b =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case ExtSubsetOf a b =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE he tys)
      · cases hok
    case PropAssume p b =>
      split at hok
      · rename_i he
        have hc := capture_eqVars hE he tys
        rw [eval] at hv
        simp only [dite_true] at hv
        split at hv
        · rename_i hh
          refine absorbV (IH b _ (by omega) hok v hv) ?_
          intro w hw
          exact closeV 0 w (fun m _ h1 => by
            dsimp only at *; rw [eval]; simp only [dite_true]; rw [← hc]; simp only [hh, dite_true]
            exact h1) hw
        · split at hv <;> cases hv
      · cases hok
    all_goals (first | (simp at hok))
end

theorem tr_step {O : Oracle} {P : Program} (hO : O.SoundRest) (hM : CallMono O P) {n : Int}
    (hpred : 0 < n → TvH O P (n - 1)) : TvH O P n :=
  fun _GT hGT σ Γ e T tys vs1 vs2 hok hE hag =>
    tr_step_s hO hM hpred hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs1 vs2 hok hE hag

theorem tr_congr_k {O : Oracle} {P : Program} (hO : O.SoundRest) (hM : CallMono O P) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → TvH O P n
  | 0, _, _ => tr_step hO hM fun h => absurd h (by omega)
  | k + 1, n, _ => tr_step hO hM fun _ => tr_congr_k hO hM k (n - 1) (by omega)

/-- Type-checked bodies, in environments of `TEnv`, eventually have values related to those they
have in the first. -/
theorem tr_congr {O : Oracle} {P : Program} (hO : O.SoundRest) (hM : CallMono O P) (n : Int) :
    TvH O P n :=
  tr_congr_k hO hM _ n (Nat.le_refl _)

end Inox.Joined
