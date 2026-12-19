/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Truth
import Inox.Joined.Down
import Inox.Lowered.Check
import Inox.Reached.Total

/-!
# The invariants of the sorts of the input, lowered

The fields of the values of a sort with an invariant are refined, in the program of Logos, by
the function that the invariant is lowered to (`Link.refinements`). That the lowerings of the
values of the input are of their refined types (`lower_typed`) asks that this function holds of
the lowerings of the values of the sort (`InvLow`). It does (`invLow_sound`): the invariant holds
of a value of its sort in the semantics, the call of the function the invariant is lowered to
(`invLowFn` checks the lowering) gives the same Boolean in the evaluator of the proofs, and the
function is total (`totalFns`), so that its calls give the same values without the functions of
the graph, as the semantics does.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [Inox.Bridge.FunCodes]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Ty → Value → Int}

/-- A value of a type that resolves to a datatype without type arguments is of that datatype. -/
theorem has_type_adt_resolved {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {s : Id} : ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → O.resolve (env_types E) T = .ADTType s [] →
        ∃ E2, O.has_type P E2 v (.ADTType s []) = true
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hr => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_type_adt_resolved hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr
      · cases hr
    | ADTType s' Ts =>
      simp only [Ty.ADTType.injEq] at hr
      obtain ⟨rfl, hTs⟩ := hr
      cases Ts with
      | nil => exact ⟨E, h⟩
      | cons a as => rw [hO.resolve_all] at hTs; simp at hTs
    | _ => simp at hr

/-- The functions of `invLowFn` hold of the lowerings of the values of their sorts. -/
theorem invLow_sound {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {Rf : List Refinement} {I : Id → Option Id} {extra : List FunDef} {C : Codes}
    {Cd : Id → Value → Prop} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsHeld O R.program)
    (hF : Funs R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hC : Ctors R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hG : ∀ f g ks k, (L.sig R).funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, (L.sig R).apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
        VKs (L.sig R).ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O R.program fuel w vs = .Ok r → Has (L.sig R).kinds Cd k r ∧
          ∃ r', VK (L.sig R).ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs r,
      unintEval O R.program fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O R.program fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, (L.sig R).utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, (L.sig R).unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O R.program fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O R.program fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has (L.sig R).kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O R.program fuel f tps tenv vs = .Ok v →
      Has (L.sig R).kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, (L.sig R).lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env → (∀ p ∈ caps, ∃ w fuel,
        fcall G O (programWithR (dataOf r) Rf r.equations extra fe) fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i)
        ((L.sig R).lamArgs c) vs →
      Has (L.sig R).kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, (L.sig R).lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV (L.sig R) C Cd c p.1 w v) ((L.sig R).lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w →
          LamCT CT (L.sig R) c p.1 w v) ((L.sig R).lamArgs c) vs →
      Has (L.sig R).kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b R.program ∧
      ∀ ts, (L.sig R).inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, (L.sig R).urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O R.program fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, (L.sig R).rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hBase : (L.sig R).urefs ≠ [] →
      BaseSound G O R.program (programWithR (dataOf r) Rf r.equations extra fe) C Cd (L.sig R) CT)
    (hNT : NoTP (L.sig R) R.program)
    (hDk : CT.plain = false → ∀ c, CT.fk c = ((L.sig R).kinds c).map (fun x => x.2.2)) (hS0 : (L.sig R).tenv = [])
    (hS : SigOk (dataOf r) (sigsR r))
    (hEq : ∀ e ∈ funEqs r, EqBody G (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) e)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) Rf I L.μ)
    (hCd : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hLD : ∀ s E v w', (L.sig R).dsorts s = true → (L.sig R).dtargs s = [] →
      O.has_type R.program E v (.ADTType s []) = true → LowOf cd (L.sig R).ctors v w' →
      CT.plain = true ∨ DF CT (.data s) v w')
    (hDK : ∀ s E v, (L.sig R).dsorts s = true → (L.sig R).dtargs s = [] →
      O.has_type R.program E v (.ADTType s []) = true → Has (L.sig R).kinds Cd (.data s) v) :
    InvLow cd O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R).ctors
      (invLowFn R r L) := by
  intro s g hg T E w hw hres w' hw' E1 y
  unfold invLowFn at hg
  split at hg
  · next s0 i eq hs =>
    split at hg
    · next k1 k0 hfi hfn =>
      split at hg
      · next hc =>
        cases hg
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        obtain ⟨⟨⟨hk1, hk0⟩, hgT⟩, hsig⟩ := hc
        -- the call of the invariant is lowered to the call of `g`
        have hlow : Lowers (L.sig R) (invGamma (invKind R L s)) (.FunctionInvocation i [] [.Variable invVar])
            (.FunctionInvocation g [] [.Variable invVar]) .prim :=
          .weaken (.call hfi (fun θ h => by rw [hfn] at h; cases h)
            (.tupleCons (.weaken (.var (by simp [invGamma])) hk1) .tupleNil)) hk0
        cases hsg : (sigsR r).find? (·.name == g) with
        | none => simp [hsg] at hsig
        | some sg =>
        simp only [hsg, Option.any_some] at hsig
        split at hsig
        · next B hps =>
          -- the invariant holds of the value in the semantics
          obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
          have hwe : ∀ fuel, feval noGraph O R.program fuel (.Env [] [.Binding invVar w])
              (.Variable invVar) = .Ok w := fun fuel => by
            simp [fevalA, lookup_var, env_vars]
          obtain ⟨N, hN⟩ := inv_true (fns := R.funs) (cs := R.ctors) (ss := R.sorts)
            (is := R.interps) hO hTW hBI hIH hwe hw2 hs
          -- the value is related to its lowering
          obtain ⟨hvr, hvB⟩ := lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hM hRC
            hCd (sizeOf w + 1) w (Nat.lt_succ_self _) (sizeOf (env_types E) + sizeOf T + 1) T B E
            (Nat.lt_succ_self _) hw (by rw [hres]; exact hsig) w' hw'
          have hEnv : EnvOk G O (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R).ctors C
              (L.sig R).kinds Cd 0 (invGamma (invKind R L s)) (.Env [] [.Binding invVar w])
              (.Env [] [.Binding invVar (w')]) CT := by
            intro z y' k hz
            simp only [invGamma] at hz
            split at hz
            · next hzx =>
              cases hz
              subst hzx
              refine ⟨w, by simp [lookup_var, env_vars], ?_, w', ?vk, ?_⟩
              case vk =>
                unfold invKind
                split
                · next hd =>
                  simp only [Bool.and_eq_true, List.isEmpty_iff] at hd
                  exact vk_of_vr_df rfl hvr (hLD s E2 w w' hd.1 hd.2 hw2 hw')
                · exact hvr
              · unfold invKind
                split
                · next hd =>
                  simp only [Bool.and_eq_true, List.isEmpty_iff] at hd
                  exact hDK s E2 w hd.1 hd.2 hw2
                · exact .any _
              · exact fun fuel _ => by simp [fevalA, lookup_var, env_vars]
            · cases hz
          -- the call of the function the invariant is lowered to gives `true`
          obtain ⟨-, v', rv, B', -, hm⟩ := lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
            hMerge hBase hNT hDk hS0 N.toNat hlow 0 _ _ hEnv
            (.inl rfl) N (Int.self_le_toNat N) _ (hN N (le_refl _))
          rw [vr_bool rv] at hm
          have hf := hm (max N B') (le_refl _)
          have hfc : fcall G O (programWithR (dataOf r) Rf r.equations extra fe) (max N B') g [] []
              [w'] = .Ok (.BoolV true) := by
            rw [fevalA] at hf
            simpa [feval_listA, fevalA, lookup_var, env_vars, env_types] using hf
          -- which it gives without the graph too, since the function is total
          have hsgS : sg ∈ sigsR r := List.mem_of_find?_eq_some hsg
          have hsgn : sg.name = g := by simpa using List.find?_some hsg
          obtain ⟨n, r0, hr, -⟩ := total_call hO hS (progData_programWithR (dataOf r) Rf
            r.equations extra fe) hEq (fun f hf => totalFns_spec hf)
            (sizeOf (w') + 1) (w')
            (Nat.lt_succ_self _) sg hsgS (hsgn ▸ hgT) B hps hvB (env_types (env_bind E1 y
              (w')))
          have hfree : ∀ f ∈ totalFns (dataOf r) (funEqs r), G f = none := fun f hf => by
            obtain ⟨e', he', hname', -⟩ := totalFns_spec hf
            exact hname' ▸ (hEq e' he').2.1.1
          have hrG := hr G hfree
          have hrN := hr noGraph fun _ _ => rfl
          have hr0 : r0 = .BoolV true := by
            rw [Inox.Lowered.fcall_nil_tenv, hsgn] at hrG
            have h1 := (Inox.FMono.fcall_mono_all hO (le_max_left n (max N B')) g [] []
              [w']).ok hrG
            have h2 := (Inox.FMono.fcall_mono_all hO (le_max_right n (max N B')) g [] []
              [w']).ok hfc
            rw [h1] at h2
            cases h2; rfl
          subst hr0
          have hfe : feval noGraph O (programWithR (dataOf r) Rf r.equations extra fe) n
              (env_bind E1 y (w'))
              (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true) := by
            rw [fevalA]
            cases E1
            simp only [feval_listA, fevalA, env_bind, env_vars, lookup_var, ← hsgn]
            exact hrN
          exact ⟨n, fun qa hqa => Inox.Truth.feval_sound_guarded_with hO hTW hqa hfe⟩
        · simp at hsig
      · cases hg
    · cases hg
  · cases hg

end Inox.Joined
