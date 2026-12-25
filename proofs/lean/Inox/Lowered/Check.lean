/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.LowersEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

/-! ## The check -/

set_option hygiene false in
/-- The environment binds no type parameters: that of `hty` (or of `hty0`), with more variables,
or one without types. -/
macro "envty" : tactic => `(tactic| first
  | rfl
  | exact hty
  | exact hty0
  | (simp only [env_types] at hty ⊢; exact hty)
  | (simp only [env_types, append_env, env_bind] at hty ⊢; exact hty)
  | (subst_vars; simp_all [env_types, append_env, env_bind])
  | simp_all [env_types, capture])

theorem LSig.at_self (S : LSig) (h : S.tenv = []) : S.at [] = S := by
  cases S; simp only [LSig.at] at h ⊢; rw [h]

theorem LSig.at_tenv (S : LSig) : S.at S.tenv = S := by
  cases S; rfl

/-- `lowers_eval` at the types of the type parameters of `S`. -/
theorem lowers_eval0T {G : Graph} [G.Reads] [G.Unfolds] {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O S.tenv env) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval Gs O Ps fuel env e = .Ok v)
    :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧ ∃ B' : Int,
      (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
      ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' :=
  lowers_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS n (Θ := S.tenv)
    (by rw [LSig.at_tenv S]; exact h) B env env' hE hTy fuel hf v hv

/-- `lowers_eval` where the type parameters in scope are those of the input, which the environment
of types doesn't bind. -/
theorem lowers_eval0 {G : Graph} [G.Reads] [G.Unfolds] {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S) (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hty : env_types env = []) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval Gs O Ps fuel env e = .Ok v)
    :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧ ∃ B' : Int,
      (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
      ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' :=
  lowers_eval0T hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS n h B env env' hE
    (hS0 _ hty) fuel hf v hv

/-- Where the lowering can read quantifiers and the input has partial functions, it is one under partial
functions. -/
theorem Ctors.part_of_quants {Ps P : Program} {S : LSig} (h : Ctors Ps P S) (hq : S.quants = true)
    (hp : partialFns Ps = true) : S.isPartial = true := by
  cases ht : S.total
  · simpa only [LSig.quants, ht, Bool.false_or] using hq
  · rw [h.totalP ht] at hp; cases hp

/-- `lowers_stuckC` where the type parameters in scope are those of the input. -/
theorem lowers_stuck0 {G : Graph} [G.Reads] [G.Unfolds] {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT) (hpS : partialFns Ps = true) (hSP : S.isPartial = true)
    (hSL : S.loose = false)
    (hS0 : TyOk0 O S) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hty : env_types env = []) {fuel : Int}
    (hs : feval Gs O Ps fuel env e = .Stuck) :
    ∃ m : Int, feval G O P m env' e' = .Stuck :=
  lowers_stuckC hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hpS hSP hSL (Θ := S.tenv)
    (by rw [LSig.at_tenv S]; exact h) hE (hS0 _ hty) hs

/-- `lowers_eval0` with some bound of the fuel, refinements of results assumed or not. -/
theorem lowers_eval0N {G : Graph} [G.Reads] [G.Unfolds] {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S) (n : Nat) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hty : env_types env = []) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval Gs O Ps fuel env e = .Ok v)
    :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
      ∃ N : Int, ∀ fuel' : Int, N ≤ fuel' → feval G O P fuel' env' e' = .Ok v' := by
  obtain ⟨hk, v', rv, B', -, e⟩ :=
    lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 n h B env env' hE
      hty fuel hf v hv
  exact ⟨hk, v', rv, max fuel B', e⟩

/-- The lowering of `S.base` is sound where the functions of `S.rfuns` are lowered with it. -/
theorem base_sound {G : Graph} [G.Reads] [G.Unfolds] {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S.base) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.rfuns f o = some (g, ks, k) → Gs f = none → G g = none)
    (hSrc : Source Gs G O Ps P S.base C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hUnG : TypsOkT Gs G O Ps C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT) :
    BaseSound Gs G O Ps P C Cd S CT := by
  have hCb : Ctors Ps P S.base :=
    { ctor := hC.ctor, ctorInj := hC.ctorInj, ctor1 := hC.ctor1, fieldInj := hC.fieldInj,
      field1 := hC.field1, targs := hC.targs, kinds := hC.kinds, inv := hC.inv, invFn := hC.invFn,
      noEq := hC.noEq, wrapInf := hC.wrapInf,
      elFields := hC.elFields, eqCl := hC.eqCl, clFields := hC.clFields,
      quotF := hC.quotF, partialP := hC.partialP, totalP := hC.totalP, noInv := hC.noInv,
      tctor := hC.tctor, shapes := hC.shapes }
  have hRb : RefsOk Gs G O Ps C Cd S.base CT :=
    ⟨fun f θ xs r pred h => by simp [LSig.uref, LSig.base] at h, hUnG⟩
  have hMb : MapsOk G O P S.base :=
    ⟨fun g kk h => by simp [LSig.base] at h, fun g h => by simp [LSig.base] at h,
      fun g o h => by simp [LSig.base] at h⟩
  refine ⟨fun n Γ e e' k h B env env' hE fuel v hv => ?_,
    fun n Γ e e' hp h B env env' hE fuel r hr => ?_⟩
  swap
  · have hl := (lowers_sound S.base n).1 _ _ _ _ h
    rw [show LK.any = propK e by simp [propK, hp]] at hl
    exact lowers_truth (S := S.base) (Θ := []) hO hTW hF hCb (fun f o g ks k h hn => .inl (hG f o g ks k h hn)) hSrc hApp hUn hUnT hGF
      ⟨hLamC.lam, hLamC.typ, hLamC.bool, hLamC.pred⟩ hInl hRb hMb (fun h => absurd rfl h) hPS
      (by rw [LSig.at_self S.base rfl]; exact hl) hE (tyOk_nil _ _) hr
  obtain ⟨hk, v', rv, B', -, e2⟩ := lowers_eval0T (S := S.base) hO hTW hF hCb (fun f o g ks k h hn => .inl (hG f o g ks k h hn)) hSrc
    hApp hUn hUnT hGF ⟨hLamC.lam, hLamC.typ, hLamC.bool, hLamC.pred⟩ hInl hRb hMb (fun h => absurd rfl h) hPS fuel.toNat
    ((lowers_sound _ n).1 _ _ _ _ h) B env env' hE (tyOk_nil _ _) fuel (Int.self_le_toNat fuel) v hv
  exact ⟨hk, v', rv, max fuel B', fun f hf => e2 f hf⟩


/-! ## The signature of the bodies of lemmas -/

/-- The signature that the bodies of lemmas are lowered with: without lemmas, functions and
refinements of results of uninterpreted functions, so that what it lowers is sound whatever the
lemmas state, and with no types of type parameters in scope. -/
def LSig.lemSig (S : LSig) : LSig :=
  { S with lemmas := fun _ => none, funs := fun _ _ => none, urefs := [], tenv := [] }

/-- What `S` keeps of `Ctors` at `S.lemSig`. -/
theorem Ctors.lemSig {Ps P : Program} {S : LSig} (hC : Ctors Ps P S) : Ctors Ps P S.lemSig :=
  { hC with }

/-- `lowers_eval0` at `S.lemSig`, from what `lowers_eval0` needs at `S` but `Source`, which it
needs at `S.lemSig`, and what the functions, lemmas and refinements of results that `S.lemSig`
drops need. -/
theorem lowers_eval0_lemSig {G : Graph} [G.Reads] [G.Unfolds] {S : LSig} [hAp : S.Applies Gs] [hSe : S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hC : Ctors Ps P S)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hUnG : TypsOkT Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hSrc : Source Gs G O Ps P S.lemSig C Cd CT)
    (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S.lemSig Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval Gs O Ps fuel env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧ ∃ B' : Int,
      ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' := by
  have : S.lemSig.Applies Gs := ⟨hAp.clo, hAp.beta⟩
  have : S.lemSig.Selects Gs := ⟨hSe.none, hSe.fuel⟩
  obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0T (S := S.lemSig) hO hTW (fun _ _ _ _ _ h => by cases h) ({ hC with } : Ctors Ps P S.lemSig) (fun _ _ _ _ _ h => by cases h) hSrc hApp hUn hUnT hGF
    { hLamC with } hInl ⟨fun _ _ _ _ _ h => by simp [LSig.uref, LSig.lemSig] at h, hUnG⟩ hMerge (fun h => absurd rfl h) hPS n h B env env' hE (tyOk_nil _ _) fuel hf v hv
  exact ⟨h1, v', h2, B', h3⟩

/-- `lowers_truth` at `S.lemSig`, from what `lowers_truth` needs at `S` but `Source`, which it
needs at `S.lemSig`, and what the functions, lemmas and refinements of results that `S.lemSig`
drops need. -/
theorem lowers_truth_lemSig {G : Graph} [G.Reads] [G.Unfolds] {S : LSig} [hAp : S.Applies Gs] [hSe : S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hC : Ctors Ps P S)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hUnG : TypsOkT Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hSrc : Source Gs G O Ps P S.lemSig C Cd CT)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (h : Lowers (S.lemSig.at Θ) Γ e e' (propK e)) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    {fuel : Int} {r : Bool} (hr : ftruth Gs O Ps fuel env e = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' e' = .Ok r := by
  have : S.lemSig.Applies Gs := ⟨hAp.clo, hAp.beta⟩
  have : S.lemSig.Selects Gs := ⟨hSe.none, hSe.fuel⟩
  exact lowers_truth (S := S.lemSig) hO hTW (fun _ _ _ _ _ h => by cases h) ({ hC with } : Ctors Ps P S.lemSig) (fun _ _ _ _ _ h => by cases h) hSrc hApp hUn hUnT hGF
    { hLamC with } hInl ⟨fun _ _ _ _ _ h => by simp [LSig.uref, LSig.lemSig] at h, hUnG⟩ hMerge (fun h => absurd rfl h) hPS h hΓ hTy hr

end Inox.Lowered
