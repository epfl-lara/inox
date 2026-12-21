/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Truth
import Inox.Joined.WitDefs
import Inox.Joined.PropCodes

/-!
# The values of the variables of the definitions of whether two function values differ

Where the input applies two function values `f` and `g` of Booleans to integers or Booleans at
every list of Booleans (`appsT`) and says that they differ (`neqT`), they differ at the values of
some arguments where both applications have values (`witArgs_spec`): `¬(f(ws) = g(ws))` holds
there. The query gives the arguments of a definition `d = ¬(a(ws) = b(ws))` (`witDefOk`) these
values, and `d` the value `true`.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.FMono (ftruthA_leaf leafT propForm)

section Input

variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem ftruth_all_mem {n : Int} {env : Env} : ∀ {es : List Expr},
    ftruth_allA A G O P n env es = .Ok true → ∀ e ∈ es, ftruthA A G O P n env e = .Ok true
  | [], _, e, he => by cases he
  | e :: es, h, e', he' => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hb
        · exact ftruth_all_mem h e' he'
      · cases h
    · cases h
    · cases h

theorem feval_list_bools {n : Int} {env : Env} :
    ∀ cs : List Bool, feval_listA A G O P n env (cs.map .BooleanLiteral) = .Ok (cs.map .BoolV)
  | [] => by simp only [List.map_nil]; rw [feval_listA.eq_def]
  | c :: cs => by
    rw [List.map_cons, feval_listA.eq_def]
    simp only [fevalA, feval_list_bools cs, List.map_cons]

/-- The applications that `appsE` collects have values where the expression has one. -/
theorem appsE_ok {n : Int} {env : Env} (e : Expr) : ∀ (v : Value),
    fevalA A G O P n env e = .Ok v → ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapplyA A G O P n f (p.2.map .BoolV) = .Ok r := by
  induction e using appsE.induct with
  | case1 a b iha ihb =>
    intro v h p hp
    rw [fevalA] at h
    split at h
    · next x hx =>
      split at h
      · next y hy =>
        simp only [appsE, List.mem_append] at hp
        rcases hp with hp | hp
        · exact iha x hx p hp
        · exact ihb y hy p hp
      · cases h
      · cases h
    · cases h
    · cases h
  | case2 f es cs hcs =>
    intro v h p hp
    simp only [appsE, hcs, List.mem_singleton] at hp
    subst hp
    rw [boolLits_eq hcs] at h
    rw [fevalA] at h
    simp only [fevalA] at h
    split at h
    · next fv hfv =>
      rw [feval_list_bools] at h
      exact ⟨fv, v, hfv, h⟩
    · cases h
    · cases h
  | case3 f es hcs =>
    intro v h p hp
    simp [appsE, hcs] at hp
  | case4 e h1 h2 =>
    intro v h p hp
    rw [appsE] at hp
    · cases hp
    all_goals first | exact h1 | exact h2

theorem feval_and_inv {n : Int} {env : Env} : ∀ {es : List Expr},
    feval_andA A G O P n env es = .Ok (.BoolV true) → ∀ e ∈ es, fevalA A G O P n env e = .Ok (.BoolV true)
  | [], _, e, he => by cases he
  | e0 :: es, h, e, he => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he with rfl | he
        · simp only [feval_boolA] at hb
          split at hb
          · next v hv =>
            split at hb
            · cases hb; exact hv
            · cases hb
          · cases hb
          · cases hb
        · exact feval_and_inv h e he
      · cases h
    · cases h
    · cases h

theorem mapM_lits_eq : ∀ es : List Expr, es.mapM Inox.Bridge.litB = boolLits es
  | [] => rfl
  | e :: es => by
    rw [List.mapM_cons, mapM_lits_eq es]
    cases e <;> simp only [Inox.Bridge.litB, boolLits] <;> try rfl
    cases boolLits es <;> rfl

theorem boolApps_eq (e : Expr) : Inox.Bridge.boolApps e = appsE e := by
  induction e using appsE.induct with
  | case1 a b iha ihb => simp only [Inox.Bridge.boolApps, appsE, iha, ihb]
  | case2 f es => simp only [Inox.Bridge.boolApps, appsE, mapM_lits_eq]; cases boolLits es <;> rfl
  | _ =>
    unfold Inox.Bridge.boolApps appsE
    first
    | (simp only [mapM_lits_eq]; done)
    | (simp only [mapM_lits_eq]; split <;> split <;> simp_all)

/-- The applications at Boolean literals of a constraint of the query that holds, in the reading
`QH` or in that of the evaluator, have values. -/
theorem qh_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env} {e : Expr}
    (h : QH G O P D S n Γ env e) : ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r := by
  intro p hp
  cases h with
  | fnEq _ ha hb _ =>
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact appsE_ok _ _ ha p hp
    · exact appsE_ok _ _ hb p hp
  | bool h => exact appsE_ok _ _ h p hp
  | _ => simp [appsE] at hp

theorem query_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env}
    {q : Expr} (h : feval G O P n env q = .Ok (.BoolV true) ∨ QH G O P D S n Γ env q) :
    ∀ p ∈ Inox.Bridge.boolAppsT q, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r := by
  intro p hp
  have hb : feval G O P n env q = .Ok (.BoolV true) →
      ∃ f r, lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r := by
    intro hq
    cases q with
    | And es =>
      simp only [Inox.Bridge.boolAppsT, List.mem_flatMap] at hp
      obtain ⟨e, he, hp⟩ := hp
      rw [fevalA] at hq
      exact qh_apps (D := D) (S := S) (Γ := Γ) (.bool (feval_and_inv hq e he)) p (by rwa [boolApps_eq] at hp)
    | _ =>
      simp only [Inox.Bridge.boolAppsT] at hp
      exact qh_apps (D := D) (S := S) (Γ := Γ) (.bool hq) p (by rwa [boolApps_eq] at hp)
  rcases h with h | h
  · exact hb h
  · cases q with
    | And es =>
      cases h with
      | and h =>
        simp only [Inox.Bridge.boolAppsT, List.mem_flatMap] at hp
        obtain ⟨e, he, hp⟩ := hp
        exact qh_apps (h e he) p (by rwa [boolApps_eq] at hp)
      | bool h => exact hb h
    | _ =>
      simp only [Inox.Bridge.boolAppsT] at hp
      exact qh_apps h p (by rwa [boolApps_eq] at hp)

/-- The applications that `appsT` collects have values where the expression holds. -/
theorem appsT_ok {n : Int} {env : Env} (e : Expr) :
    ftruthA A G O P n env e = .Ok true → ∀ p ∈ appsT e, ∃ f m r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapplyA A G O P m f (p.2.map .BoolV) = .Ok r := by
  induction e using appsT.induct with
  | case1 es ih =>
    intro h p hp
    rw [ftruthA] at h
    simp only [appsT, List.mem_flatMap] at hp
    obtain ⟨⟨e, he⟩, -, hp⟩ := hp
    exact ih e he (ftruth_all_mem h e he) p hp
  | case2 e hne =>
    intro h p hp
    rw [appsT] at hp
    · have hpf : propForm e = false ∨ appsE e = [] := by
        cases e <;> simp_all [propForm, appsE]
      rcases hpf with hpf | hpf
      · rw [ftruthA_leaf _ _ _ _ _ _ hpf] at h
        unfold leafT at h
        split at h
        · next x hx =>
          obtain ⟨f, r, h1, h2⟩ := appsE_ok e _ hx p hp
          exact ⟨f, n, r, h1, h2⟩
        · next t penv hx =>
          obtain ⟨f, r, h1, h2⟩ := appsE_ok e _ hx p hp
          exact ⟨f, n, r, h1, h2⟩
        all_goals cases h
      · rw [hpf] at hp; cases hp
    · exact hne

/-- The pairs that `neqT` collects are of function values that aren't extensionally equal, where
the expression holds. -/
theorem neqT_ok {n : Int} {env : Env} (e : Expr) :
    ftruthA A G O P n env e = .Ok true → ∀ p ∈ neqT e, ∃ f g,
      lookup_var (env_vars env) p.1 = .Ok f ∧ lookup_var (env_vars env) p.2 = .Ok g ∧
      O.ext_equal P f g = false := by
  induction e using neqT.induct with
  | case1 es ih =>
    intro h p hp
    rw [ftruthA] at h
    simp only [neqT, List.mem_flatMap] at hp
    obtain ⟨⟨e, he⟩, -, hp⟩ := hp
    exact ih e he (ftruth_all_mem h e he) p hp
  | case2 f g =>
    intro h p hp
    simp only [neqT, List.mem_singleton] at hp
    subst hp
    rw [ftruthA] at h
    split at h
    · next b hb =>
      simp only [Result.Ok.injEq, Bool.not_eq_true'] at h
      subst h
      rw [ftruthA] at hb
      simp only [fevalA] at hb
      split at hb
      · next x hx =>
        split at hb
        · next y hy =>
          split at hb
          · simp only [Result.Ok.injEq] at hb
            exact ⟨x, y, hx, hy, hb⟩
          · cases hb
        · cases hb
        · cases hb
      · cases hb
      · cases hb
    · cases h
    · cases h
  | case3 e h1 h2 =>
    intro _ p hp
    rw [neqT] at hp
    · cases hp
    all_goals first | exact h1 | exact h2

/-- The evaluation of `¬(a(ws) = b(ws))`. -/
theorem feval_witNe {m : Int} {env : Env} {a b : Id} {ws : List Id} {fa fb ra rb : Value}
    {vs : List Value} {c : Bool}
    (ha : lookup_var (env_vars env) a = .Ok fa) (hb : lookup_var (env_vars env) b = .Ok fb)
    (hws : feval_listA A G O P m env (ws.map .Variable) = .Ok vs)
    (hra : fapplyA A G O P m fa vs = .Ok ra) (hrb : fapplyA A G O P m fb vs = .Ok rb)
    (hv : O.value_eq P m ra rb = .Ok c) :
    fevalA A G O P m env (witNe a b ws) = .Ok (.BoolV (!c)) := by
  simp only [witNe, fevalA, feval_boolA, ha, hb, hws, hra, hrb, hv]

/-- Where `¬(a(ws) = b(ws))` has a value, the applications have values. -/
theorem feval_witNe_inv {m : Int} {env : Env} {a b : Id} {ws : List Id} {v : Value}
    (h : fevalA A G O P m env (witNe a b ws) = .Ok v) :
    ∃ fa fb vs ra rb, lookup_var (env_vars env) a = .Ok fa ∧
      lookup_var (env_vars env) b = .Ok fb ∧
      feval_listA A G O P m env (ws.map .Variable) = .Ok vs ∧
      fapplyA A G O P m fa vs = .Ok ra ∧ fapplyA A G O P m fb vs = .Ok rb := by
  simp only [witNe, fevalA, feval_boolA] at h
  split at h
  · next c hc =>
    split at hc
    · next x hx =>
      split at hx
      · next ea hea =>
        split at hx
        · next eb heb =>
          split at hea
          · next fa hfa =>
            split at hea
            · next vs hvs =>
              split at heb
              · next fb hfb =>
                split at heb
                · next vs' hvs' =>
                  rw [hvs] at hvs'
                  cases hvs'
                  exact ⟨fa, fb, vs, ea, eb, hfa, hfb, hvs, hea, heb⟩
                all_goals cases heb
              all_goals cases heb
            all_goals cases hea
          all_goals cases hea
        all_goals cases hx
      all_goals cases hx
    all_goals cases hc
  all_goals cases h

/-- Values that Inox gives types of the Booleans are Booleans. -/
theorem bools_of_have_types (hO : O.Sound) (hTW : O.TypingWF P) {env : Env} {Ts : List Ty}
    (hTs : ∀ T ∈ Ts, T = .BooleanType) {vs : List Value}
    (h : O.have_types P env vs (erase_all Ts) = true) :
    ∃ cs : List Bool, vs = cs.map .BoolV ∧ cs.length = Ts.length := by
  have hof := ofTys_of_have_types (cs := []) (ss := []) hO hTW
    (fun T hT => by rw [hTs T hT]; rfl) h
  clear h
  induction hof with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons x T xs Ts hx _ ih =>
    obtain ⟨cs, rfl, hl⟩ := ih fun U hU => hTs U (List.mem_cons_of_mem _ hU)
    rw [hTs T List.mem_cons_self] at hx
    cases hx with
    | bool c => exact ⟨c :: cs, rfl, by simp [hl]⟩

/-- Function values of `ABase` of Boolean parameters that the input applies at every list of
Booleans, and that aren't extensionally equal, have distinct values at some list of Booleans. -/
theorem differ_at (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) (hTW : O.TypingWF P) {Ts : List Ty}
    (hTs : ∀ T ∈ Ts, T = .BooleanType) {vf vg : Value}
    (hvf : ABase O P Ts vf) (hvg : ABase O P Ts vg) (hne : O.ext_equal P vf vg = false)
    {U : Ty} (hrf : ∀ vs, O.have_types P noEnv vs Ts = true → ∀ a, Has O P vf vs a → RT U a)
    (hrg : ∀ vs, O.have_types P noEnv vs Ts = true → ∀ a, Has O P vg vs a → RT U a)
    (htf : ∀ cs : List Bool, cs.length = Ts.length → ∃ m r,
      fapply noGraph O P m vf (cs.map .BoolV) = .Ok r)
    (htg : ∀ cs : List Bool, cs.length = Ts.length → ∃ m r,
      fapply noGraph O P m vg (cs.map .BoolV) = .Ok r) :
    ∃ cs : List Bool, cs.length = Ts.length ∧ ∃ m ra rb,
      fapply noGraph O P m vf (cs.map .BoolV) = .Ok ra ∧
      fapply noGraph O P m vg (cs.map .BoolV) = .Ok rb ∧ O.value_eq P m ra rb = .Ok false := by
  obtain ⟨hib, hpf, hbf⟩ := hvf
  have hpg := hvg.2.1
  cases vf <;> simp only [ptypes, reduceCtorEq] at hpf
  cases vg <;> simp only [ptypes, reduceCtorEq] at hpg
  rename_i ps b env ps' b' env'
  have hw := wf_ext_abase (P := P) hEC (.ClosureV ps b env) (.ClosureV ps' b' env')
  have hn : ¬ ∀ vs, O.have_types P noEnv vs
      (erase_all (O.resolve_all (env_types env) (param_types ps))) = true →
      ((∀ a, ¬Has O P (.ClosureV ps b env) vs a) ∧
        (∀ a, ¬Has O P (.ClosureV ps' b' env') vs a)) ∨
      ∃ a c, Has O P (.ClosureV ps b env) vs a ∧ Has O P (.ClosureV ps' b' env') vs c ∧
        O.ext_equal P a c = true := fun h => by
    rw [(ext_equal_closure hO hE hw).2 h] at hne; cases hne
  simp only [not_forall] at hn
  obtain ⟨vs, hvs, hn⟩ := hn
  have hBT : ∀ T ∈ Ts, BaseTy T := fun T hT => by rw [hTs T hT]; trivial
  rw [Option.some.inj hpf] at hvs
  have hvs0 : O.have_types P noEnv vs Ts = true := hvs
  obtain ⟨cs, rfl, hl⟩ := bools_of_have_types hO hTW hTs (by rwa [erase_all_base hBT])
  obtain ⟨m1, ra, hra⟩ := htf cs hl
  obtain ⟨m2, rb, hrb⟩ := htg cs hl
  have hra' := (Inox.FMono.fapply_mono_all hO (le_max_left m1 m2) _ _).ok hra
  have hrb' := (Inox.FMono.fapply_mono_all hO (le_max_right m1 m2) _ _).ok hrb
  have hHa : Has O P (.ClosureV ps b env) (cs.map .BoolV) ra :=
    ⟨_, Inox.Truth.fapply_sound_guarded hO hTW hra⟩
  have hHb : Has O P (.ClosureV ps' b' env') (cs.map .BoolV) rb :=
    ⟨_, Inox.Truth.fapply_sound_guarded hO hTW hrb⟩
  have hBa : BaseV ra := hbf _ hvs0 ra hHa
  have hc := value_eq_rt (P := P) (fuel := max m1 m2) hO (hrf _ hvs0 ra hHa) (hrg _ hvs0 rb hHb)
  refine ⟨cs, hl, max m1 m2, ra, rb, hra', hrb', ?_⟩
  by_cases he : ra = rb
  · exfalso
    subst he
    exact hn (.inr ⟨ra, ra, hHa, hHb, (ext_equal_base hO hBa ra).2
      ⟨0, (value_eq_base hO hBa ra).2 rfl⟩⟩)
  · rw [hc]; simp [he]

/-- The values of the variables `ws` in an environment are the Booleans `cs`: their list
evaluates to them. -/
theorem feval_list_vars {m : Int} {env : Env} : ∀ {ws : List Id} {cs : List Bool},
    List.Forall₂ (fun w c => lookup_var (env_vars env) w = .Ok (.BoolV c)) ws cs →
    feval_listA A G O P m env (ws.map .Variable) = .Ok (cs.map .BoolV)
  | [], [], .nil => by simp only [List.map_nil]; rw [feval_listA.eq_def]
  | w :: ws, c :: cs, .cons h hs => by
    rw [List.map_cons, feval_listA.eq_def]
    simp only [fevalA, h, feval_list_vars hs, List.map_cons]

theorem feval_equals_inv {m : Int} {env : Env} {a b : Expr} {v : Value}
    (h : fevalA A G O P m env (.Equals a b) = .Ok v) :
    ∃ x y, fevalA A G O P m env a = .Ok x ∧ fevalA A G O P m env b = .Ok y ∧
      O.value_eq P m x y = .Ok (match v with | .BoolV c => c | _ => false) ∧ ∃ c, v = .BoolV c := by
  rw [fevalA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy =>
      split at h
      · next c hc =>
        cases h
        exact ⟨x, y, hx, hy, hc, c, rfl⟩
      all_goals cases h
    all_goals cases h
  all_goals cases h

theorem feval_list_vars_inv {m : Int} {env : Env} : ∀ {ws : List Id} {vs : List Value},
    feval_listA A G O P m env (ws.map .Variable) = .Ok vs →
    List.Forall₂ (fun w v => lookup_var (env_vars env) w = .Ok v) ws vs
  | [], vs, h => by
    simp only [List.map_nil] at h; rw [feval_listA.eq_def] at h; cases h; exact .nil
  | w :: ws, vs, h => by
    rw [List.map_cons, feval_listA.eq_def] at h
    simp only [fevalA] at h
    split at h
    · next v hv =>
      split at h
      · next vs' hvs' =>
        cases h
        exact .cons hv (feval_list_vars_inv hvs')
      all_goals cases h
    all_goals cases h

end Input

/-! ## The arguments where two function values differ -/

/-- The bindings of the variables `ws` to the Booleans `cs`. -/
def witBinds (ws : List Id) (cs : List Bool) : List Binding :=
  (ws.zip cs).map fun p => .Binding p.1 (.BoolV p.2)

theorem lookup_witBinds_none : ∀ {ws : List Id} {cs : List Bool} {vars : List Binding} {x : Id},
    x ∉ ws → lookup_var (witBinds ws cs ++ vars) x = lookup_var vars x
  | [], _, _, _, _ => by simp [witBinds]
  | _ :: _, [], _, _, _ => by simp [witBinds]
  | w :: ws, c :: cs, vars, x, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [witBinds, List.zip_cons_cons, List.map_cons, List.cons_append, lookup_var,
      hx.1, dite_false]
    exact lookup_witBinds_none hx.2

theorem lookup_witBinds_mem : ∀ {ws : List Id} {cs : List Bool} {vars : List Binding},
    ws.Nodup → ∀ x c, (x, c) ∈ ws.zip cs → lookup_var (witBinds ws cs ++ vars) x = .Ok (.BoolV c)
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | w :: ws, c :: cs, vars, hnd, x, c', h => by
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [witBinds, lookup_var]
    · have hx : x ≠ w := fun e => hnd.1 (e ▸ (List.of_mem_zip h).1)
      simp only [witBinds, List.zip_cons_cons, List.map_cons, List.cons_append, lookup_var, hx,
        dite_false]
      exact lookup_witBinds_mem hnd.2 x c' h

theorem lookup_witBinds {ws : List Id} {cs : List Bool} {vars : List Binding}
    (hnd : ws.Nodup) (hl : cs.length = ws.length) :
    List.Forall₂ (fun w c => lookup_var (witBinds ws cs ++ vars) w = .Ok (.BoolV c)) ws cs :=
  List.forall₂_iff_zip.mpr ⟨hl.symm, fun {x c} h => lookup_witBinds_mem hnd x c h⟩

open Classical in
/-- The arguments where `¬(f(ws) = g(ws))` holds in the input, where there are some: Booleans
bound to `ws`. -/
noncomputable def witArgs (O : Oracle) (P : Program) (bs : List Binding) (f g : Id)
    (ws : List Id) : List Bool :=
  if h : ∃ cs : List Bool, cs.length = ws.length ∧ ∃ m, fevalA (asmC noGraph O P) noGraph O P m
      (.Env [] (witBinds ws cs ++ bs)) (witNe f g ws) = .Ok (.BoolV true) then h.choose
  else ws.map fun _ => false

theorem witArgs_length (O : Oracle) (P : Program) (bs : List Binding) (f g : Id)
    (ws : List Id) : (witArgs O P bs f g ws).length = ws.length := by
  unfold witArgs
  split
  · next h => exact h.choose_spec.1
  · simp

theorem witArgs_spec {O : Oracle} {P : Program} {bs : List Binding} {f g : Id} {ws : List Id}
    (h : ∃ cs : List Bool, cs.length = ws.length ∧ ∃ m, fevalA (asmC noGraph O P) noGraph O P m
      (.Env [] (witBinds ws cs ++ bs)) (witNe f g ws) = .Ok (.BoolV true)) :
    ∃ m, fevalA (asmC noGraph O P) noGraph O P m
      (.Env [] (witBinds ws (witArgs O P bs f g ws) ++ bs)) (witNe f g ws) = .Ok (.BoolV true) := by
  unfold witArgs
  rw [dite_eq_left h]
  exact h.choose_spec.2

/-- The value that the query gives a variable `y` of a definition of whether two function values
differ that the check takes: `true` for the variable of the definition, the arguments where the
input says they differ for those of the arguments. -/
noncomputable def witVal (R : InputRead) (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr)
    (O : Oracle) (bs : List Binding) (y : Id) : Option Bool :=
  (Qt.filter (witDefOk R L W Γt Qt)).findSome? fun q => match witDefParts q with
    | some (d, a, b, ws) => if y = d then some true else
      match L.pre a, L.pre b with
      | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup y
      | _, _ => none
    | none => none

theorem witDefVars_parts {q : Expr} {d a b : Id} {ws : List Id}
    (h : witDefParts q = some (d, a, b, ws)) : witDefVars q = d :: ws := by
  simp [witDefVars, h]

theorem witDefVars_none {q : Expr} (h : witDefParts q = none) : witDefVars q = [] := by
  simp [witDefVars, h]

theorem witDefParts_var (z : Id) : witDefParts (.Variable z) = none := rfl
theorem witDefParts_not (z : Id) : witDefParts (.Not (.Variable z)) = none := rfl

/-- What `witDefOk` says. -/
theorem witDefOk_spec {R : InputRead} {L : Link} {W Γt : List (Id × Ty)} {Qt : List Expr}
    {q' : Expr} (h : witDefOk R L W Γt Qt q' = true) :
    ∃ d a b ws f g, witDefParts q' = some (d, a, b, ws) ∧ L.pre a = some f ∧ L.pre b = some g ∧
      boolFnVar R f ws.length = true ∧ boolFnVar R g ws.length = true ∧ neqIn R f g = true ∧
      (∀ z ∈ d :: ws, L.pre z = none ∧ W.lookup z = none ∧
        Γt.lookup z = some .BooleanType ∧ z ≠ f ∧ z ≠ g) ∧ (d :: ws).Nodup ∧
      (∀ q ∈ Qt, (∀ z, (q = .Variable z ∨ q = .Not (.Variable z)) → z ∉ d :: ws) ∧
        (witDefParts q = some (d, a, b, ws) ∨ ∀ z ∈ witDefVars q, z ∉ d :: ws)) ∧
      totalIn R f ws.length = true ∧ totalIn R g ws.length = true ∧
      lowersCheck (L.sig R) 1000 (witCtx (L.ctx R) ws) (witNe f g ws) (witNe a b ws) .prim =
        true ∧ fnResB R f = fnResB R g := by
  unfold witDefOk at h
  split at h
  · next d a b ws hp =>
    split at h
    · next f g hf hg =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
      refine ⟨d, a, b, ws, f, g, hp, hf, hg, h1, h2, h3, fun z hz => ?_, h5, fun q hq => ?_,
        h7, h8, h9, h10⟩
      · have := h4 z hz
        simp only [beq_iff_eq, Option.isNone_iff_eq_none, bne_iff_ne,
          ne_eq] at this
        obtain ⟨⟨⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩, hz5⟩ := this
        refine ⟨hz1, hz2, ?_, hz4, hz5⟩
        revert hz3
        cases Γt.lookup z with
        | none => simp
        | some T => cases T <;> simp
      · have := h6 q hq
        split at this
        · next z =>
          simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false,
            beq_iff_eq] at this
          refine ⟨fun z' hz' => ?_, .inr (by simp [witDefVars_none (witDefParts_var z)])⟩
          rcases hz' with hz' | hz' <;> cases hz'
          intro hm
          exact this _ hm rfl
        · next z =>
          simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false,
            beq_iff_eq] at this
          refine ⟨fun z' hz' => ?_, .inr (by simp [witDefVars_none (witDefParts_not z)])⟩
          rcases hz' with hz' | hz' <;> cases hz'
          intro hm
          exact this _ hm rfl
        · next hv hn =>
          refine ⟨fun z' hz' => ?_, ?_⟩
          · rcases hz' with rfl | rfl
            · exact absurd rfl (hv z')
            · exact absurd rfl (hn z')
          · simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
              List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at this
            rcases this with h | h
            · exact .inl h
            · exact .inr fun z hz hm => h z hz z hm rfl
    · cases h
  · cases h

theorem findSome_of {α β : Type} {F : α → Option β} {v : β} : ∀ {l : List α} {x : α},
    x ∈ l → F x = some v → (∀ x' ∈ l, F x' = none ∨ F x' = some v) → l.findSome? F = some v
  | [], _, hx, _, _ => by cases hx
  | y :: l, x, hx, hv, h => by
    rw [List.findSome?_cons]
    rcases h y List.mem_cons_self with hy | hy
    · rw [hy]
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hv] at hy; cases hy
      · exact findSome_of hx hv fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    · rw [hy]

theorem findSome_none {α β : Type} {F : α → Option β} : ∀ {l : List α},
    (∀ x ∈ l, F x = none) → l.findSome? F = none
  | [], _ => rfl
  | y :: l, h => by
    rw [List.findSome?_cons, h y List.mem_cons_self]
    exact findSome_none fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The function of `witVal` gives a value only to the variables of a definition. -/
theorem witVal_mem {R : InputRead} {L : Link} {O : Oracle} {bs : List Binding} {q : Expr}
    {y : Id} {v : Bool}
    (h : (match witDefParts q with
      | some (d, a, b, ws) => if y = d then some true else
        match L.pre a, L.pre b with
        | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup y
        | _, _ => none
      | none => none) = some v) : y ∈ witDefVars q := by
  unfold witDefVars
  split at h
  · next d a b ws hp =>
    rw [hp]
    split at h
    · next hy => exact hy ▸ List.mem_cons_self
    · split at h
      · next f g _ _ =>
        obtain ⟨c, hc⟩ : ∃ c, (ws.zip (witArgs O R.program bs f g ws)).lookup y = some c :=
          ⟨v, h⟩
        exact List.mem_cons_of_mem _ (List.of_mem_zip (Inox.Lowered.mem_of_lookup hc)).1
      · cases h
  · cases h

/-- The variables that the query asserts, or asserts the negation of, have no value of
`witVal`. -/
theorem witVal_lit {R : InputRead} {L : Link} {W Γt : List (Id × Ty)} {Qt : List Expr}
    {O : Oracle} {bs : List Binding} {y : Id} (hy : .Variable y ∈ Qt ∨ .Not (.Variable y) ∈ Qt) :
    witVal R L W Γt Qt O bs y = none := by
  unfold witVal
  refine findSome_none fun q hq => ?_
  simp only [List.mem_filter] at hq
  obtain ⟨d, a, b, ws, f, g, hp, -, -, -, -, -, -, -, hall, -⟩ := witDefOk_spec hq.2
  cases hF : (match witDefParts q with
      | some (d, a, b, ws) => if y = d then some true else
        match L.pre a, L.pre b with
        | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup y
        | _, _ => none
      | none => none) with
  | none => rfl
  | some v =>
    exfalso
    have hm := witVal_mem hF
    rw [witDefVars_parts hp] at hm
    rcases hy with hy | hy
    · exact (hall _ hy).1 y (.inl rfl) hm
    · exact (hall _ hy).1 y (.inr rfl) hm

/-- The values of `witVal` of the variables of a definition that the check takes: `true` for the
variable of the definition, and the arguments of `witArgs` for those of the arguments. -/
theorem witVal_def {R : InputRead} {L : Link} {W Γt : List (Id × Ty)} {Qt : List Expr}
    {O : Oracle} {bs : List Binding} {q' : Expr} (hq' : q' ∈ Qt)
    (hok : witDefOk R L W Γt Qt q' = true) {d a b : Id} {ws : List Id} {f g : Id}
    (hp : witDefParts q' = some (d, a, b, ws)) (hf : L.pre a = some f) (hg : L.pre b = some g) :
    witVal R L W Γt Qt O bs d = some true ∧
      ∀ w c, (w, c) ∈ ws.zip (witArgs O R.program bs f g ws) →
        witVal R L W Γt Qt O bs w = some c := by
  obtain ⟨d', a', b', ws', f', g', hp', -, -, -, -, -, -, hnd, hall', -⟩ := witDefOk_spec hok
  rw [hp] at hp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hp'
  have hmem : q' ∈ Qt.filter (witDefOk R L W Γt Qt) := List.mem_filter.mpr ⟨hq', hok⟩
  -- every definition gives a variable of `q'` its value of `q'`, or none
  have key : ∀ y, y ∈ d :: ws → ∀ q ∈ Qt.filter (witDefOk R L W Γt Qt),
      (match witDefParts q with
        | some (d, a, b, ws) => if y = d then some true else
          match L.pre a, L.pre b with
          | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup y
          | _, _ => none
        | none => none) = none ∨
      (match witDefParts q with
        | some (d, a, b, ws) => if y = d then some true else
          match L.pre a, L.pre b with
          | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup y
          | _, _ => none
        | none => none) =
      (match witDefParts q' with
        | some (d, a, b, ws) => if y = d then some true else
          match L.pre a, L.pre b with
          | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup y
          | _, _ => none
        | none => none) := by
    intro y hy q hq
    rcases (hall' q (List.mem_filter.mp hq).1).2 with h | h
    · exact .inr (by rw [h, hp])
    · left
      cases hF : (match witDefParts q with
          | some (d, a, b, ws) => if y = d then some true else
            match L.pre a, L.pre b with
            | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup y
            | _, _ => none
          | none => none) with
      | none => rfl
      | some v => exact absurd hy (h y (witVal_mem hF))
  refine ⟨?_, fun w c hwc => ?_⟩
  · unfold witVal
    refine findSome_of hmem (by simp [hp]) fun x hx => ?_
    rcases key d List.mem_cons_self x hx with h | h
    · exact .inl h
    · exact .inr (by rw [h]; simp [hp])
  · have hw : w ∈ ws := (List.of_mem_zip hwc).1
    have hwd : w ≠ d := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hw)
    have hl : (ws.zip (witArgs O R.program bs f g ws)).lookup w = some c := by
      have hnd' : (ws.zip (witArgs O R.program bs f g ws)).map Prod.fst |>.Nodup := by
        rw [List.map_fst_zip (by rw [witArgs_length])]
        exact (List.nodup_cons.mp hnd).2
      exact Inox.Joined.lookup_nodup hnd' hwc
    have hv : (match witDefParts q' with
        | some (d, a, b, ws) => if w = d then some true else
          match L.pre a, L.pre b with
          | some f, some g => (ws.zip (witArgs O R.program bs f g ws)).lookup w
          | _, _ => none
        | none => none) = some c := by
      simp only [hp, hwd, ite_false, hf, hg, hl]
    unfold witVal
    refine findSome_of hmem hv fun x hx => ?_
    rcases key w (List.mem_cons_of_mem _ hw) x hx with h | h
    · exact .inl h
    · exact .inr (h.trans hv)

/-- The variables `ws` of the input bound to Booleans are lowered to the variables of the query
of the same names, of the same values. -/
theorem envOk_witCtx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys : List TypeBinding} {vars : List Binding} {env' : Env}
    {ws : List Id} {cs : List Bool}
    {CT : DCodes} (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT) (hnd : ws.Nodup)
    (hl : cs.length = ws.length)
    (hq : ∀ w c, (w, c) ∈ ws.zip cs → lookup_var (env_vars env') w = .Ok (.BoolV c)) :
    EnvOk G O P K C T Cd B (witCtx Γ ws) (.Env tys (witBinds ws cs ++ vars)) env' CT := by
  intro z y k hz
  unfold witCtx at hz
  by_cases hzw : z ∈ ws
  · simp only [hzw, ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzw
    have hm : (ws[i], cs[i]'(hl ▸ hi)) ∈ ws.zip cs := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hl, hi], by simp⟩
    refine ⟨_, lookup_witBinds_mem hnd _ _ hm, .bool _, _, .prim rfl, fun _ _ => ?_⟩
    simp only [fevalA]
    exact hq _ _ hm
  · simp only [hzw, ite_false] at hz
    obtain ⟨v, h1, h2⟩ := h z y k hz
    exact ⟨v, by simpa [env_vars, lookup_witBinds_none hzw] using h1, h2⟩

theorem ofTys_bools {cs0 : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty} {cs : List Bool},
    (∀ T ∈ Ts, T = .BooleanType) → cs.length = Ts.length →
    List.Forall₂ (fun x T => Inox.Simplified.OfTy cs0 ss T x) (cs.map .BoolV) Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | T :: Ts, c :: cs, hT, hl => by
    rw [List.map_cons, hT T List.mem_cons_self]
    exact .cons (.bool c) (ofTys_bools (fun U hU => hT U (List.mem_cons_of_mem _ hU))
      (by simpa using hl))

theorem base_of_abase {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    {Ts : List Ty} (hTs : ∀ T ∈ Ts, T = .BooleanType) {v : Value} (hv : ABase O P Ts v)
    {cs : List Bool} (hl : cs.length = Ts.length) {m : Int} {r : Value}
    (h : fapply noGraph O P m v (cs.map .BoolV) = .Ok r) : BaseV r :=
  hv.2.2 _ (have_types_intOrBool (cs := []) (ss := []) hO hTW (ofTys_bools hTs hl) hv.1) r
    ⟨m, Inox.Truth.fapply_sound_guarded hO hTW h⟩

/-- The values of a function value of `ABase` of Boolean parameters at lists of Booleans are of
the type `U` where its values at arguments of its types are. -/
theorem rt_of_abase {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    {Ts : List Ty} (hTs : ∀ T ∈ Ts, T = .BooleanType) {v : Value} (hv : ABase O P Ts v) {U : Ty}
    (hr : ∀ vs, O.have_types P noEnv vs Ts = true → ∀ a, Has O P v vs a → RT U a)
    {cs : List Bool} (hl : cs.length = Ts.length) {m : Int} {r : Value}
    (h : fapply noGraph O P m v (cs.map .BoolV) = .Ok r) : RT U r :=
  hr _ (have_types_intOrBool (cs := []) (ss := []) hO hTW (ofTys_bools hTs hl) hv.1) r
    ⟨m, Inox.Truth.fapply_sound_guarded hO hTW h⟩

/-- The applications that the input says have values do, for every list of Booleans of the
length that `totalIn` checks. -/
theorem total_of {O : Oracle} {R : InputRead} {bs : List Binding}
    (hsol : ∀ q ∈ R.query, ∃ n, ftruth noGraph O R.program n (.Env [] bs) q = .Ok true)
    {f : Id} {vf : Value} (hlf : lookup_var bs f = .Ok vf) {k : Nat} (ht : totalIn R f k = true) :
    ∀ cs : List Bool, cs.length = k → ∃ m r,
      fapply noGraph O R.program m vf (cs.map .BoolV) = .Ok r := by
  intro cs hl
  simp only [totalIn, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at ht
  obtain ⟨q, hq, hm⟩ := ht cs (hl ▸ mem_boolVecs cs)
  obtain ⟨n, hn⟩ := hsol q hq
  obtain ⟨fv, m, r, h1, h2⟩ := appsT_ok q hn _ hm
  simp only [env_vars] at h1
  rw [hlf] at h1
  cases h1
  exact ⟨m, r, h2⟩

/-- Where the input applies `f` and `g` at every list of Booleans and says that they differ, they
differ at the arguments `witArgs`: `¬(f(ws) = g(ws))` holds where `ws` are bound to them. -/
theorem witArgs_true {O : Oracle} {R : InputRead} (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt R.program)
    (hTW : O.TypingWF R.program) {bs : List Binding}
    (hsol : ∀ q ∈ R.query, ∃ n, ftruth noGraph O R.program n (.Env [] bs) q = .Ok true)
    {f g : Id} {ws : List Id} (hnd : ws.Nodup) (hfw : f ∉ ws) (hgw : g ∉ ws)
    {vf vg : Value} {Ts : List Ty} (hlf : lookup_var bs f = .Ok vf)
    (hlg : lookup_var bs g = .Ok vg) (hTs : ∀ T ∈ Ts, T = .BooleanType)
    (hlen : Ts.length = ws.length) (hvf : ABase O R.program Ts vf)
    (hvg : ABase O R.program Ts vg) {U : Ty}
    (hrf : ∀ vs, O.have_types R.program noEnv vs Ts = true → ∀ a, Has O R.program vf vs a → RT U a)
    (hrg : ∀ vs, O.have_types R.program noEnv vs Ts = true → ∀ a, Has O R.program vg vs a → RT U a)
    (hne : neqIn R f g = true)
    (htf : totalIn R f ws.length = true) (htg : totalIn R g ws.length = true) :
    ∃ m, fevalA (asmC noGraph O R.program) noGraph O R.program m
      (.Env [] (witBinds ws (witArgs O R.program bs f g ws) ++ bs)) (witNe f g ws) =
        .Ok (.BoolV true) := by
  refine witArgs_spec ?_
  have tf := total_of hsol hlf htf
  have tg := total_of hsol hlg htg
  -- the two functions are not extensionally equal
  simp only [neqIn, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hne
  obtain ⟨q, hq, p, hp, hpe⟩ := hne
  obtain ⟨n, hn⟩ := hsol q hq
  obtain ⟨x, y, hx, hy, hxy⟩ := neqT_ok q hn p hp
  simp only [env_vars] at hx hy
  -- arguments where their values differ, in either order
  obtain ⟨cs, hl, m, ra, rb, hra, hrb, hd⟩ : ∃ cs : List Bool, cs.length = Ts.length ∧
      ∃ m ra rb, fapply noGraph O R.program m vf (cs.map .BoolV) = .Ok ra ∧
        fapply noGraph O R.program m vg (cs.map .BoolV) = .Ok rb ∧ ra ≠ rb := by
    rcases hpe with rfl | rfl
    · rw [hlf] at hx; rw [hlg] at hy
      cases hx; cases hy
      obtain ⟨cs, hl, m, ra, rb, hra, hrb, hv⟩ := differ_at hO hEC hE hTW hTs hvf hvg hxy hrf hrg
        (fun cs h => tf cs (h.trans hlen)) (fun cs h => tg cs (h.trans hlen))
      refine ⟨cs, hl, m, ra, rb, hra, hrb, fun he => ?_⟩
      subst he
      rw [(value_eq_base hO (base_of_abase hO hTW hTs hvf hl hra) ra).2 rfl] at hv
      cases hv
    · rw [hlg] at hx; rw [hlf] at hy
      cases hx; cases hy
      obtain ⟨cs, hl, m, rb, ra, hrb, hra, hv⟩ := differ_at hO hEC hE hTW hTs hvg hvf hxy hrg hrf
        (fun cs h => tg cs (h.trans hlen)) (fun cs h => tf cs (h.trans hlen))
      refine ⟨cs, hl, m, ra, rb, hra, hrb, fun he => ?_⟩
      subst he
      rw [(value_eq_base hO (base_of_abase hO hTW hTs hvg hl hrb) ra).2 rfl] at hv
      cases hv
  have hc : O.value_eq R.program m ra rb = .Ok false := by
    rw [value_eq_rt hO (rt_of_abase hO hTW hTs hvf hrf hl hra) (rt_of_abase hO hTW hTs hvg hrg hl hrb)]
    simp [hd]
  refine ⟨cs, hl.trans hlen, m, ?_⟩
  exact feval_witNe (by simpa [env_vars, lookup_witBinds_none hfw] using hlf)
    (by simpa [env_vars, lookup_witBinds_none hgw] using hlg)
    (feval_list_vars (lookup_witBinds hnd (hl.trans hlen))) hra hrb hc

theorem fnResB_eq {R : InputRead} {f g : Id} {Ts Ts' : List Ty} {U U' : Ty}
    (hf : R.vars.lookup f = some (.FunctionType Ts U))
    (hg : R.vars.lookup g = some (.FunctionType Ts' U')) (hU : intOrBool U = true)
    (hU' : intOrBool U' = true) (h : fnResB R f = fnResB R g) : U' = U := by
  unfold fnResB at h
  rw [hf, hg] at h
  cases U <;> cases U' <;> simp_all [intOrBool]

theorem boolFnVar_spec {R : InputRead} {f : Id} {n : Nat} (h : boolFnVar R f n = true) :
    ∃ U, R.vars.lookup f = some (.FunctionType (List.replicate n .BooleanType) U) ∧
      intOrBool U = true := by
  unfold boolFnVar at h
  split at h
  · next Ts U hx =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hl, hT⟩, hU⟩ := h
    refine ⟨U, ?_, hU⟩
    rw [hx, List.eq_replicate_iff.mpr ⟨hl, fun T hT' => ?_⟩]
    have := hT T hT'
    cases T <;> simp_all
  · cases h

end Inox.Joined
