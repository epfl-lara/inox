/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Down
import Inox.Lowered.ConjunctsSound

/-!
# Quantifiers that fail, lowered at their witnesses

The body of a quantifier of the input that fails, lowered where its parameters are the variables
of the query that witness them (`wctx`), is false in the query where these variables have the
values of the witnesses (`fails_lowered`); the same for a call of a function without type
parameters whose body is a quantifier (`fails_call_lowered`). These give `FalseSound`, which
`lowerC` takes of the negated quantifiers among the constraints.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn IsPrim)

/-- The body of a quantifier that fails, lowered at the witnesses of its parameters, is false
where the variables of the query that witness them have the values of the witnesses. -/
theorem fails_lowered {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : S.tenv = []) {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    {Γ : Id → Option (Expr × LK)} {env : Env} {qs : List Param} {b b' : Expr} {fuel : Int}
    (hty : env_types env = []) (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hlow : Lowers S (wctx Γ cg ω qs) b b' .prim)
    (he : ftruth noGraph O Ps fuel env (.Forall qs b) = .Ok false)
    (hw : ∀ p ∈ wits O Ps cg ω env (.Forall qs b), WitL S.ctors C env' p cg ω CT)
    (hK : FnKeys CT cg ω qs) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false) := by
  obtain ⟨hp, Nw, -, hi⟩ := witness_spec hO (forall_false hO he)
  obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
  simp only [wits, List.mem_append] at hw
  have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs
    (fun p hp' => hw p (.inl hp')) hK
  rw [hx] at hb
  obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hb
  obtain ⟨hh, v', rv, B', -, hm⟩ := lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 Nw.toNat hlow
    B _ env' hE' (.inl (by simpa [env_types] using hty)) Nw (Int.self_le_toNat Nw) _ hev
  obtain rfl := vt_prim_bool hh hvt
  rw [vr_bool rv] at hm
  exact ⟨max Nw B', fun f hf => hm f hf⟩

/-- The variable of the query that witnesses a parameter of the integers or the Booleans doesn't
depend on the functions of function types. -/
theorem witVar_prim {T : Ty} (hT : T = .IntegerType ∨ T = .BooleanType) (cg cg' : List (Ty × Id))
    (ω : List (Id × Id)) (x : Id) : witVar cg ω x T = witVar cg' ω x T := by
  rcases hT with rfl | rfl <;> simp only [witVar, baseTy, witKindT, ewitKind, witKind] <;>
    rcases List.lookup x ω with _ | y <;> rfl

theorem wctx_prim {cg cg' : List (Ty × Id)} {ω : List (Id × Id)} {Γ : Id → Option (Expr × LK)} :
    ∀ {ps : List Param} {ks : List LK}, PrimPs [] ps ps ks → wctx Γ cg ω ps = wctx Γ cg' ω ps
  | [], [], _ => rfl
  | .Param x T :: ps, _ :: _, ⟨_, hT, h⟩ => by
    simp only [wctx]
    rw [wctx_prim h, witVar_prim (by rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) cg cg']

theorem named_prim {cg cg' : List (Ty × Id)} {ω : List (Id × Id)} :
    ∀ {ps : List Param} {ks : List LK}, PrimPs [] ps ps ks → ∀ vs,
      named cg ω ps vs = named cg' ω ps vs
  | [], [], _, vs => by cases vs <;> rfl
  | .Param x T :: ps, _ :: _, ⟨_, hT, h⟩, vs => by
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [named]
      rw [named_prim h vs, witVar_prim (by rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) cg cg']

theorem fnKeys_prim {CT : DCodes} {cg : List (Ty × Id)} {ω : List (Id × Id)} {ps : List Param}
    {ks : List LK} (h : PrimPs [] ps ps ks) : FnKeys CT cg ω ps := by
  refine .inr fun x U y g hx hw => absurd hw ?_
  suffices hU : U = .IntegerType ∨ U = .BooleanType by
    rw [witVar_prim hU cg []]; exact witVar_nil_code
  clear hw
  induction ps generalizing ks with
  | nil => cases hx
  | cons q ps ih =>
    obtain ⟨z, V⟩ := q
    cases ks with
    | nil => exact h.elim
    | cons k ks =>
      obtain ⟨_, hT, h⟩ := h
      rcases List.mem_cons.mp hx with hx | hx
      · cases hx; rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      · exact ih h hx

theorem ftinstance_inst {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    (Θ : List (Id × Ty)) (ps : List Param) (vs : List Value) (b : Expr) :
    ftinstanceA A G O P n env (instParams Θ ps) vs b = ftinstanceA A G O P n env ps vs b := by
  unfold ftinstanceA; rw [param_ids_instParams]

/-- A quantifier over parameters of the integers or the Booleans, at an instance of the type
parameters, fails where the quantifier fails. -/
theorem forall_inst_false {G : Graph} {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q)
    {P : Program} {Θ : List (Id × Ty)} {env : Env} (hTy : TyOk O Θ env) {qs : List Param}
    {ks : List LK} (hT : PrimPs Θ qs (instParams Θ qs) ks) {b : Expr} {n : Int}
    (h : ftruth G O P n env (.Forall qs b) = .Ok false) :
    ftruth G O P n env (.Forall (instParams Θ qs) b) = .Ok false := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  obtain ⟨vs, -, hp, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 h
  have hTc : ∀ e, TyOk O Θ (capture env e) := fun e =>
    tyOk_types hTy (by cases env; simp [capture, env_types])
  have hv := ((pht_prims (Q := P) hO hT _ (hTc _) vs).2).mp hp
  have hp2 := pht_prims (Q := P) hO (hT.right (Θ' := []))
    (capture env (.Forall (instParams Θ qs) (.BooleanLiteral true))) (tyOk_nil _ _) vs
  refine (Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hTW.wfc hp2.1, hp2.2.mpr hv, m, ?_⟩
  rw [ftinstance_inst]; exact hm

/-- `fails_lowered` at an instance `Θ` of the type parameters, for parameters of the integers or
the Booleans. -/
theorem fails_lowered_at {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (_hS0 : S.tenv = []) {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {env : Env} {qs : List Param}
    {ks : List LK} {b b' : Expr} {fuel : Int} (hT : PrimPs [] qs qs ks)
    (hTy : TyOk O Θ env ∧ LamTy S env) (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hlow : Lowers (S.at Θ) (wctx Γ cg ω qs) b b' .prim)
    (he : ftruth noGraph O Ps fuel env (.Forall qs b) = .Ok false)
    (hw : ∀ p ∈ named cg ω qs (witness O Ps env qs b), WitL S.ctors C env' p cg ω CT) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false) := by
  obtain ⟨hp, Nw, -, hi⟩ := witness_spec hO (forall_false hO he)
  obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
  have hp0 : O.params_have_types Ps (.Env [] []) (witness O Ps (.Env tys vars) qs b) qs = true :=
    ((pht_prims (Q := Ps) hO hT _ (tyOk_nil _ _) _).2).mpr
      (((pht_prims (Q := Ps) hO hT _ (tyOk_nil _ _) _).2).mp hp)
  have hE' := envOk_wctx (ω := ω) hO hTW hCg (E := .Env [] []) rfl hE hp0 hbs hw (fnKeys_prim hT)
  rw [hx] at hb
  obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hb
  obtain ⟨hh, v', rv, B', -, hm⟩ := lowers_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk Nw.toNat hlow
    B _ env' hE' ⟨tyOk_types hTy.1 rfl, lamTy_types hTy.2 rfl⟩ Nw (Int.self_le_toNat Nw) _ hev
  obtain rfl := vt_prim_bool hh hvt
  rw [vr_bool rv] at hm
  exact ⟨max Nw B', fun f hf => hm f hf⟩

/-- The body of the function of a call whose body is a quantifier over parameters of the integers
or the Booleans at the instance of the type arguments, which fails, lowered at the arguments of the
call, at that instance, and at the witnesses of the parameters of the quantifier, is false where
the variables of the query that witness them have the values of the witnesses. -/
theorem fails_call_lowered {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : S.tenv = []) {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    {Γ : Id → Option (Expr × LK)} {env : Env} {f : Id} {tps : List Ty} {es : List Expr}
    {ps tparams : List Id} {qs : List Param} {ks : List LK} {b b' : Expr} {fuel : Int}
    (hf : S.inl f = some (ps, .Forall qs b)) (ht : S.inlT f = some tparams)
    (hθ : TysAt [] tps tps) (hT : PrimPs (tparams.zip tps) qs (instParams (tparams.zip tps) qs) ks)
    (_hty : env_types env = []) (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hlow : Lowers (S.at (tparams.zip tps))
      (wctx (inlineCtx Γ ps es) cg ω (instParams (tparams.zip tps) qs)) b b' .prim)
    (he : ftruth noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok false)
    (hW : ∀ p ∈ witsC O Ps cg ω env (.FunctionInvocation f tps es), WitL S.ctors C env' p cg ω CT) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false) := by
  obtain ⟨tparams', hFS, htp⟩ := hInl f ps _ hf
  have htp' : tparams = tparams' := htp tparams ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at he
  simp only [fevalA] at he
  split at he
  · next vs hvs =>
    cases hc : fcallA (asmC noGraph O Ps) noGraph O Ps fuel f tps (env_types env) vs with
    | Ok v =>
      rw [hc] at he
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hc
      rw [Inox.FMono.feval_propForm (by simp [Inox.FMono.propForm])] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false] at he
      simp only [Inox.FMono.propForm, ite_true] at he
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at he
      have hTy : TyOk O (tparams.zip tps) (Env.Env (bind_types tparams tps (env_types env)) bs) :=
        tyOk_bind hO (tysAt_resolve hO (env := env) (tyOk_nil _ _) hθ)
      have he' := forall_inst_false hO hTW hTy hT he
      have hE' := envOk_inline (tys := bind_types tparams tps (env_types env)) hE hvs hbs
      have hav : argVals O Ps env es = vs :=
        argVals_eq hO (fuel := fuel) (by omega) (by simp only [fevalA, hvs])
      have hT0 : PrimPs [] (instParams (tparams.zip tps) qs) (instParams (tparams.zip tps) qs) ks :=
        hT.right
      refine fails_lowered_at hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hCg hT0
        ⟨hTy, lamTy_bind hNT hFS _ _ _⟩ hE' hlow he' fun p hp => hW p ?_
      revert hFS hav
      cases Ps with
      | Program fns cs ss is eqs ft =>
        intro hFS hav
        obtain ⟨_, _, hl'⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams ps pts r (.Forall qs b)) := hFS
        simp only [witsC, hl', hav, hbs, instQ, wits, List.mem_append]
        refine .inl ?_
        split
        · exact hp
        · rwa [named_prim (cg' := cg) hT0]
    | Stuck => rw [hc] at he; simp [Inox.FMono.leafT] at he
    | OutOfFuel => rw [hc] at he; simp [Inox.FMono.leafT] at he
  · simp [Inox.FMono.leafT] at he
  · simp [Inox.FMono.leafT] at he

/-- `fails_lowered` and `fails_call_lowered` give `FalseSound` for the quantifiers and calls `X`
whose witnesses are the values of the variables of the query that witness them. -/
theorem falseSound_of {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : S.tenv = []) {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    {Γ : Id → Option (Expr × LK)} {env : Env} {X : List Expr}
    (hty : env_types env = []) (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hW : ∀ e ∈ X, ∀ p ∈ witsC O Ps cg ω env e, WitL S.ctors C env' p cg ω CT)
    (hKW : ∀ e ∈ X, KeysIn CT (witKeysP Ps cg ω e)) :
    FalseSound S Γ (fun qs Γ => wctx Γ cg ω qs) O Ps env G P env' X :=
  ⟨fun _ _ _ hx hlow _ he => fails_lowered hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hCg hty hE hlow he
      (fun p hp => hW _ hx p (by simpa [witsC] using hp))
      (fnKeys_of ((witKeysP_forall ▸ hKW _ hx).mono fun k hk => by
        simp only [witKeys, List.mem_append]; exact .inl hk)),
    fun _ _ _ _ _ _ _ _ _ hx hf ht hθ hT hlow _ he => fails_call_lowered hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hCg hf ht
      (hS0 ▸ hθ) hT hty hE hlow he (hW _ hx)⟩

end Inox.Joined
