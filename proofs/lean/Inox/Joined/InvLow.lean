/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Truth
public import Inox.Joined.Down
public import Inox.Lowered.Check
public import Inox.Reached.Total
import all Inox.FEval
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

/-- Whether a value is of a datatype without type arguments depends on no environment. -/
theorem has_type_adt_env {O : Oracle} {P : Program} (hTW : O.TypingWF P) {s : Id} {E : Env}
    {v : Value} (h : O.has_type P E v (.ADTType s []) = true) (E' : Env) :
    O.has_type P E' v (.ADTType s []) = true := by
  obtain ⟨tys, vars⟩ := E
  obtain ⟨tys', vars'⟩ := E'
  have := hTW.respecting (.has_type P (.Env tys vars) v (.ADTType s []))
    (.has_type P (.Env tys' vars') v (.ADTType s []))
    (.inr (.step (.has_type (Equivalent.eqv_refl v)
      ⟨tys, tys', vars, vars', [], rfl, rfl, [], by simp [pair_type, bound, pair_shape, pair_types],
        fun x y qs hp hm => by simp [pair_var] at hp hm; subst hp; simp at hm⟩)))
  simp only [Oracle.answer] at this ⊢
  rw [← this]; exact h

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

/-- The function of `invLowFnW` has a parameter of a type that `ok` accepts. -/
theorem invLowFnW_ok {kd : Id → LK} {ok : Id → Ty → Bool} {R : InputRead} {r : TermSteps} {L : Link} {s g : Id}
    (h : invLowFnW kd ok R r L s = some g) : ∃ B, (∃ sg ∈ sigsR r, sg.params.map Prod.snd = [B]) ∧
      ok s B = true := by
  unfold invLowFnW at h
  split at h
  · split at h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨sg, hsg, hc⟩ := (Option.any_eq_true _ _).mp hc.2
        split at hc
        · next B hB => exact ⟨B, ⟨sg, List.mem_of_find?_eq_some hsg, hB⟩, hc⟩
        · cases hc
      · cases h
    · cases h
  · cases h

/-- The functions of `invLowFnW` hold of what the values of their sorts are lowered to, values of the
kind that `kd` gives them and of the types that `ok` accepts. -/
theorem invLowW_sound {kd : Id → LK} {ok : Id → Ty → Bool} {G Gs : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {R : InputRead}
    {r : TermSteps} {L : Link} [(L.sig R).Applies Gs] [(L.sig R).Selects Gs] {Rf : List Refinement} {extra : List FunDef} {C : Codes}
    {Cd : Vals} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsOn Gs O R.program)
    (hF : Funs Gs O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hC : Ctors R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hG : ∀ f o g ks k, (L.sig R).funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O R.program (L.sig R).kinds Cd (L.sig R).cmap C CT f o g ks k)
    (hSrc : Source Gs G O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R) C Cd CT)
    (hApp : ∀ g ks k, (L.sig R).apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
        VKs (L.sig R).cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O R.program fuel w vs = .Ok r → Has (L.sig R).kinds Cd k r ∧
          ∃ r', VK (L.sig R).cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs r,
      unintEval Gs O R.program fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O R.program fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, (L.sig R).utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, (L.sig R).restyp f [] t = true → ∀ ks k, (L.sig R).apps g = some (ks, k) →
          Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK (L.sig R).cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, (L.sig R).unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O R.program fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O R.program fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has (L.sig R).kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O R.program fuel f tps tenv vs = .Ok v →
      Has (L.sig R).kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT (L.sig R) C Cd Gs G O R.program)
    (hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b R.program ∧
      ∀ ts, (L.sig R).inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O R.program C Cd (L.sig R) CT)
    (hMerge : Inox.Lowered.MapsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hBase : (L.sig R).urefs ≠ [] →
      BaseSound Gs G O R.program (programWithR (dataOf r) Rf r.equations extra fe) C Cd (L.sig R) CT)
    (hPS : PartialOk Gs G O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R) C Cd CT)
    (hS0 : TyOk0 O (L.sig R))
    (hS : SigOk (dataOf r) (sigsR r))
    (hEq : ∀ e ∈ funEqs r, EqBody G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) e) :
    ∀ s g, invLowFnW kd ok R r L s = some g → ∀ E2 w w', O.has_type R.program E2 w (.ADTType s []) = true →
      Has (L.sig R).kinds Cd (kd s) w → VK (L.sig R).cmap C (kd s) w w' CT →
      (∀ B, ok s B = true → HasV (dataOf r) w' B) → ∀ E1 y, ∃ fuel, ∀ qa, O.ConsistentC qa →
        eval_with O qa (programWithR (dataOf r) Rf r.equations extra fe) true fuel (env_bind E1 y w')
          (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true) := by
  intro s g hg E2 w w' hw2 hHas hvk hok E1 y
  unfold invLowFnW at hg
  split at hg
  · next s0 i eq hs =>
    split at hg
    · next g0 k1 k0 hfi =>
      split at hg
      · next hc =>
        cases hg
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        obtain ⟨⟨⟨hk1, hk0⟩, hgT⟩, hsig⟩ := hc
        -- the call of the invariant is lowered to the call of `g`
        have hlow : Lowers (L.sig R) (invGamma (kd s)) (.FunctionInvocation i [] [.Variable invVar])
            (.FunctionInvocation g [] [.Variable invVar]) .prim :=
          .weaken (.call (o := none) hfi (fun θ h => by cases h)
            (.tupleCons (.weaken (.var (by simp [invGamma])) hk1) .tupleNil)) hk0
        cases hsg : (sigsR r).find? (·.name == g) with
        | none => simp [hsg] at hsig
        | some sg =>
        simp only [hsg, Option.any_some] at hsig
        split at hsig
        · next B hps =>
          -- the invariant holds of the value in the semantics
          have hwe : ∀ fuel, feval Gs O R.program fuel (.Env [] [.Binding invVar w])
              (.Variable invVar) = .Ok w := fun fuel => by
            simp [fevalA, lookup_var, env_vars]
          obtain ⟨N, hN⟩ := inv_true (fns := R.funs) (cs := R.ctors) (ss := R.sorts)
            (is := R.interps) hO hTW hBI hIH hwe hw2 hs
          have hvB := hok B hsig
          have hEnv : EnvOk G O (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R).cmap C
              (L.sig R).kinds Cd 0 (invGamma (kd s)) (.Env [] [.Binding invVar w])
              (.Env [] [.Binding invVar (w')]) CT := by
            intro z y' k hz
            simp only [invGamma] at hz
            split at hz
            · next hzx =>
              cases hz
              subst hzx
              exact ⟨w, by simp [lookup_var, env_vars], hHas, w', hvk,
                fun fuel _ => by simp [fevalA, lookup_var, env_vars]⟩
            · cases hz
          -- the call of the function the invariant is lowered to gives `true`
          obtain ⟨-, v', rv, B', -, hm⟩ := lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
            hMerge hBase hPS hS0 N.toNat hlow 0 _ _ hEnv rfl
            N (Int.self_le_toNat N) _ (hN N (le_refl _))
          rw [vk_primLike_eq rfl rv] at hm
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
          have hfree : ∀ f ∈ Inox.Bridge.totalFns (dataOf r) (funEqs r), G f = none := fun f hf => by
            obtain ⟨e', he', hname', ht'⟩ := totalFns_spec hf
            exact hname' ▸ ((hEq e' he').hasBodyW (answered_of_unfolds (unfolds_of_totEq ht'))).1
          have hrG := hr G hfree Graph.Reads.sel
          have hrN := hr noGraph (fun _ _ => rfl) (fun _ => rfl)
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

/-- The functions of `invLowFn` hold of the lowerings of the values of their sorts. -/
theorem invLow_sound {G Gs : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} [(L.sig R).Applies Gs] [(L.sig R).Selects Gs]
    {Rf : List Refinement} {extra : List FunDef} {C : Codes}
    {Cd : Vals} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsOn Gs O R.program)
    (hF : Funs Gs O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hC : Ctors R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hG : ∀ f o g ks k, (L.sig R).funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O R.program (L.sig R).kinds Cd (L.sig R).cmap C CT f o g ks k)
    (hSrc : Source Gs G O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R) C Cd CT)
    (hApp : ∀ g ks k, (L.sig R).apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
        VKs (L.sig R).cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O R.program fuel w vs = .Ok r → Has (L.sig R).kinds Cd k r ∧
          ∃ r', VK (L.sig R).cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs r,
      unintEval Gs O R.program fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O R.program fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, (L.sig R).utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, (L.sig R).restyp f [] t = true → ∀ ks k, (L.sig R).apps g = some (ks, k) →
          Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK (L.sig R).cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, (L.sig R).unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O R.program fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O R.program fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has (L.sig R).kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O R.program fuel f tps tenv vs = .Ok v →
      Has (L.sig R).kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT (L.sig R) C Cd Gs G O R.program)
    (hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b R.program ∧
      ∀ ts, (L.sig R).inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O R.program C Cd (L.sig R) CT)
    (hMerge : Inox.Lowered.MapsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R))
    (hBase : (L.sig R).urefs ≠ [] →
      BaseSound Gs G O R.program (programWithR (dataOf r) Rf r.equations extra fe) C Cd (L.sig R) CT)
    (hPS : PartialOk Gs G O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R) C Cd CT)
    (hS0 : TyOk0 O (L.sig R))
    (hS : SigOk (dataOf r) (sigsR r))
    (hEq : ∀ e ∈ funEqs r, EqBody G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) e)
    (hVR : ∀ {T B : Ty} {E : Env} {v u w' : Value}, O.has_type R.program E v T = true →
      fieldTyOk L.μ (O.resolve (env_types E) T) B = true → RepV C.rep v u →
      LowOf cd (L.sig R).ctors u w' → VR (L.sig R).cmap C v w' ∧ HasV (dataOf r) w' B)
    (hLD : ∀ s E v w', (L.sig R).dsorts s [] = true →
      O.has_type R.program E v (.ADTType s []) = true → VR (L.sig R).cmap C v w' →
      VK (L.sig R).cmap C (.data ((L.sig R).instOf s [])) v w' CT)
    (hDK : ∀ s E v, (L.sig R).dsorts s [] = true →
      O.has_type R.program E v (.ADTType s []) = true →
      Has (L.sig R).kinds Cd (.data ((L.sig R).instOf s [])) v) :
    InvLowR C.rep cd O R.program (programWithR (dataOf r) Rf r.equations extra fe) (L.sig R).ctors
      (invLowFn R r L) := by
  intro s g hg T E w hw hres u hu w' hw' E1 y
  obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
  have hlow := fun B (hB : fieldTyOk L.μ (.ADTType s []) B = true) =>
    hVR (B := B) hw (by rw [hres]; exact hB) hu hw'
  obtain ⟨B0, hB0⟩ : ∃ B, fieldTyOk L.μ (.ADTType s []) B = true := by
    obtain ⟨B, -, h⟩ := invLowFnW_ok hg
    exact ⟨B, h⟩
  have hvr := (hlow B0 hB0).1
  refine invLowW_sound hO hTW hBI hIH hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
    hPS hS0 hS hEq s g hg E2 w w' hw2 ?_ ?_ (fun B hB => (hlow B hB).2) E1 y
  · unfold invKind
    split
    · next hd => exact hDK s E2 w hd hw2
    · exact .any _
  · unfold invKind
    split
    · next hd => exact hLD s E2 w w' hd hw2 hvr
    · exact vk_any_of_vr hvr

end Inox.Joined
