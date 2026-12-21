/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ForallRef
import Inox.Joined.TypingGraphTy
import Inox.Joined.ClosedEnv
import Inox.Joined.QueryGuards

/-!
# Quantifiers over refinements guarded by typing symbols

Inox states a quantifier of the input over a closed chain of refinements of the integers as one
of the query over the integers whose body is guarded by the call of the typing symbol of the type
of its parameter, `(forall ((w Int)) (=> (typing w) b'))` (`lowerForallT`), where `lowerForallR`
guards it by the predicates of the refinements. Where the typing symbol holds of an integer, the
integer is of the type, so the quantifier of the input holds of it, and its body does.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim FunIn)

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}

/-- `RefTruthSound` of a lowering by `rf`, or else by `rf'`. -/
theorem refTruthSound_or {rf rf' : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}
    {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (h : RefTruthSound rf Γ O Ps env G P env') (h' : RefTruthSound rf' Γ O Ps env G P env') :
    RefTruthSound (orRf rf rf') Γ O Ps env G P env' := by
  intro qs b xs q hq
  simp only [orRf] at hq
  cases h1 : rf Γ qs b xs with
  | some q0 =>
    rw [h1, Option.some_or] at hq
    cases hq
    exact h _ _ _ _ h1
  | none =>
    rw [h1, Option.none_or] at hq
    exact h' _ _ _ _ hq

/-- The implication from the call of a symbol of the graph at a variable, which is `false`,
is `true`. -/
theorem implies_guard_false {A : Asm} {m : Int} {env : Env}
    {sym w : Id} {gs : List Value → Result Value} {v : Value} {b : Expr}
    (hG : G sym = some gs) (hgs : gs [v] = .Ok (.BoolV false)) (hm : 0 < m)
    (hw : lookup_var (env_vars env) w = .Ok v) :
    fevalA A G O P m env (.Implies (.FunctionInvocation sym [] [.Variable w]) b) =
      .Ok (.BoolV true) := by
  have hc : fevalA A G O P m env (.FunctionInvocation sym [] [.Variable w]) = .Ok (.BoolV false) := by
    rw [fevalA]
    simp only [feval_listA, fevalA, hw]
    rw [fcallA]
    simp only [show ¬ m ≤ 0 by omega, dite_false, hG, hgs]
  rw [fevalA]
  simp only [feval_boolA, hc]
  rfl

/-- `RefTruthSound` of `lowerForallT`: where the quantifier of the input over a closed chain of
refinements of the integers holds, the quantifier of the query over the integers, guarded by the
typing symbol of its type, holds. -/
theorem refTruthSoundT_of (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    {lc : List Param → Expr → Option Id} {n : Nat}
    {D : List Inox.Bridge.Data} {K : Id → Option Id} {Cg : Codes} {tys : List (Id × LK × Ty)}
    (hTys : ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS D O Ps K Cg (.Env [] []) k T))
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} (hE : env_types env = [])
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) :
    RefTruthSound (lowerForallT tys S lc n) Γ O Ps env G P env' := by
  intro qs b xs q hq fuel ht
  match qs, xs, hq with
  | [.Param x T], [x'], hq =>
  simp only [lowerForallT] at hq
  split at hq
  · next hc =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists] at hc
    obtain ⟨⟨⟨hNR, hS0⟩, rs, hrs⟩, hcl⟩ := hc
    split at hq
    · next g hg =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hq
      obtain ⟨b', hb', rfl⟩ := hq
      have hgT := List.find?_some hg
      simp only [tyGuard] at hgT
      cases hf : tys.find? (·.1 == g) with
      | none => rw [hf] at hgT; cases hgT
      | some e =>
        obtain ⟨g0, k, T'⟩ := e
        cases k <;> rw [hf] at hgT <;> (try cases hgT)
        cases tyEq_eq _ _ _ hgT
        have hGg := hTys g g0 .int T hf
        cases env with
        | Env tys0 vars0 =>
        cases env' with
        | Env tys' vars' =>
        simp only [env_types] at hE
        subst hE
        have hT : PrimPs [] [.Param x' .IntegerType] [.Param x' .IntegerType] [.int] :=
          ⟨.inl rfl, .inl ⟨rfl, rfl⟩, trivial⟩
        refine ⟨0, fun f _ => ?_⟩
        rw [Inox.FMono.ftruth_forall]
        have hq' := pht_prims (Q := P) hO hT
          (capture (.Env tys' vars') (.Forall [.Param x' .IntegerType] (.BooleanLiteral true)))
          (tyOk_nil _ _)
        refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs => ?_
        have hpv := ((hq' vs).2).mp (hvs (hTW.wfc (hq' vs).1))
        obtain ⟨w, rfl, hw⟩ : ∃ w, vs = [w] ∧ primOf .IntegerType w = true := by
          match vs, hpv with
          | [w], h => exact ⟨w, rfl, h.1⟩
          | [], h => exact h.elim
          | _ :: _ :: _, h => exact h.2.elim
        obtain ⟨i, rfl⟩ : ∃ i, w = .IntV i := by cases w <;> simp [primOf] at hw; exact ⟨_, rfl⟩
        have hlk : lookup_var (env_vars (Env.Env tys' (append_env [.Binding x' (.IntV i)] vars')))
            x' = .Ok (.IntV i) := by
          simp [env_vars, append_env, lookup_var]
        by_cases hty : ∃ v', trV D v' = trV D (.IntV i) ∧
            TypingOf O Ps K Cg (.Env [] []) .int T v'
        · obtain ⟨v', htr, v, hvT, hvk⟩ := hty
          obtain ⟨hint, -⟩ := refChain_types hO hTW T rs hrs hvT
          obtain ⟨i', rfl⟩ : ∃ i', v = .IntV i' := by
            have := (has_type_prim hO hTW (Or.inl rfl)).mp hint
            cases v <;> simp [prim_has_type] at this
            exact ⟨_, rfl⟩
          have hv' : v' = .IntV i' := by
            simp only [VK] at hvk
            cases hvk with
            | prim _ => rfl
          subst hv'
          simp only [trV] at htr
          cases htr
          have hrt : O.has_type Ps (Env.Env [] vars0) (.IntV i) T = true := by
            have := hTW.respecting _ _ (sq_has_type_closed (P := Ps) (v := .IntV i) (tys := [])
              (E := []) (E' := vars0) hcl)
            simp only [Oracle.answer] at this
            rw [← this]; exact hvT
          have hrtC : O.DetC QEquiv.SQ (.has_type Ps (Env.Env [] vars0) (.IntV i) T) true :=
            hTW.det hO (q := .has_type _ _ _ _) hrt
          have hpr : O.params_have_types Ps (Env.Env [] vars0) [.IntV i] [.Param x T] = true :=
            hTW.answer_of_step (q := .params_have_types _ _ _ _) fun qa hqa => by
              simp only [Oracle.rhsWith, hqa.2 _ _ hrtC,
                hqa.2 _ _ (hTW.detC_of_det Oracle.Det.params_nil), Bool.and_self]
          obtain ⟨m, hm2⟩ := forall_true hO ht _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
          simp only [ftinstanceA, param_ids, bind_all, append_env] at hm2
          obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hm2
          have hEx : EnvOk G O P S.ctors C S.kinds Cd B (forallCtx Γ x x' .int)
              (.Env [] (.Binding x (.IntV i) :: vars0)) (.Env tys' (.Binding x' (.IntV i) :: vars')) CT :=
            envOk_forall hΓ (.int i) rfl rfl
          obtain ⟨hh, v', rv, hm⟩ :=
            lowers_eval0U hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hNR m.toNat
              (atK_lowers (fun _ _ h => lower_lowers n h) hb') B _ _ hEx (.inl rfl) m
              (Int.self_le_toNat m) _ hev
          obtain rfl := vt_prim_bool hh hvt
          rw [vr_bool rv] at hm
          refine ⟨max (max m 0 + 2) B, ?_⟩
          simp only [ftinstanceA, param_ids, bind_all]
          refine Inox.FMono.ftruth_of_bool ?_
          exact implies_guard_true hGg (fun _ => ⟨_, rfl⟩) (by omega) hlk
            (hm _ (le_refl _))
        · refine ⟨1, ?_⟩
          simp only [ftinstanceA, param_ids, bind_all]
          refine Inox.FMono.ftruth_of_bool ?_
          exact implies_guard_false hGg (by simp [typingGS, hty]) (by omega) hlk
    · cases hq
  · cases hq
  | [], _, hq => simp [lowerForallT] at hq
  | [_], [], hq => simp [lowerForallT] at hq
  | [_], _ :: _ :: _, hq => simp [lowerForallT] at hq
  | _ :: _ :: _, _, hq => simp [lowerForallT] at hq

end Inox.Joined
