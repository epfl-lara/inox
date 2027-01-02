/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CallArgs
public import Inox.Joined.LamRuns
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
# The calls of the query come from those of the input, under partial functions

Where a call of the query of a function of the input that the link accepts has a value, at the
lowerings of values of the input, the call of the function of the input has a value there, whose
lowering is the value of the query (`def_call_back`, the converse of `def_call`), under partial
functions. This is the converse of the lowering (`Inox.Lowered.lowers_back`) for the graph of the
link: its applications of function values and its calls of uninterpreted functions answer only
where those of the input halt (`link_backExtra`, from `AppsTruth` and `CodesTruth`).

The quantifiers of the assumptions of the input need a truth there (`Inox.Lowered.QD`): an
assumption of a quantifier whose body diverges at one instance makes the input diverge, while the
query skips the instance (see `QD`). Assumptions without quantifiers have one (`QD`'s constructors
other than `forall_`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms Inox.FMono

/-- The signature of the link that the check accepts reads the applications, the uninterpreted
functions, the kinds and the constructors as that of the link does. -/
theorem accepted_sig_parts [ByResults] [FunTyping] (L : Link) (R : InputRead) (r : TermSteps) :
    ((L.accepted R r).sig R).apps = (L.sig R).apps ∧
      ((L.accepted R r).sig R).unints = (L.sig R).unints ∧
      ((L.accepted R r).sig R).unintsT = (L.sig R).unintsT ∧
      ((L.accepted R r).sig R).kinds = (L.sig R).kinds ∧
      ((L.accepted R r).sig R).cmap = (L.sig R).cmap ∧
      ((L.accepted R r).sig R).gfuns = (L.sig R).gfuns := by
  rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The quantifiers of the assumptions of the input have a truth (`QD`), at the lowering of the
link. -/
def AssumesQD [ByResults] (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) : Prop :=
  ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK},
    Lowers (((L.accepted R r).sig R).at Θ) Γ (.PropAssume p a) (.PropAssume p' a') k →
    ∀ (B : Int) (env env' : Env), EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).cmap
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) B Γ
      env env' (linkCT O (linkCd O R.program) R L) →
      TyOk O Θ env → QD O R.program env p

omit [FunTyping] in
/-- A tuple of the kind of `ks` has as many components. -/
theorem has_tuple_length {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → vs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .tupleCons _ h => by simp [has_tuple_length h]

/-- The graph of the link answers the applications of the code of the interpretation of an
uninterpreted function of the link only where its calls halt. -/
theorem codes_halt [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {f c g : Id} (hc : L.υ.lookup f = some c)
    (hg : L.ψ.lookup f = some g) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) :
    ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
      ∀ vs vs', Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs vs'
          (linkCT O (linkCd O R.program) R L) →
        ∃ gg, G g = some gg ∧ ∀ q, gg (.IntV j :: vs') = .Ok q →
          ∃ n, unintEvalAt noGraph O R.program n (L.fn f) ((L.θs.lookup f).getD []) vs ≠ .OutOfFuel := by
  obtain ⟨⟨f', tps, T⟩, hfd⟩ := (hL.codes f c g (Inox.Lowered.mem_of_lookup hc) hg).1
  obtain ⟨gc, j, hgc, hj, hcase⟩ :=
    (hL.codes f c g (Inox.Lowered.mem_of_lookup hc) hg).2 f' tps T hfd
  refine ⟨gc, j, hgc, hj, fun vs vs' hHas hvks => ?_⟩
  rcases hcase with ⟨w, B, hcd, hjB, hB, -, -, hU⟩ | ⟨-, hst⟩
  · obtain ⟨gg, hgg, -, hq⟩ := hL.apps g ks k hk w hcd j B hjB hB vs vs' hHas hvks
    refine ⟨gg, hgg, fun q hq' => ?_⟩
    obtain ⟨n, v, hv, -⟩ := hq q hq'
    exact ⟨n, by rw [hU n vs v (fapply_of_apply hO (decides hO hRsp hTW _) hv)]; simp⟩
  · obtain ⟨gg, hgg, hs⟩ := hst vs'
    exact ⟨gg, hgg, fun q hq => by rw [hs] at hq; cases hq⟩

/-- The quantifiers of the assumptions of the input have a truth (`QD`), at the lowering of the
bodies of the lemmas of the link (`LSig.lemSig`). -/
def AssumesQDL [ByResults] (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) :
    Prop :=
  ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK},
    Lowers (((L.accepted R r).sig R).lemSig.at Θ) Γ (.PropAssume p a) (.PropAssume p' a') k →
    ∀ (B : Int) (env env' : Env), EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).cmap
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) B Γ
      env env' (linkCT O (linkCd O R.program) R L) →
      TyOk O Θ env → QD O R.program env p

/-- The graph of the link answers the applications of function values and the calls of
uninterpreted functions only where those of the input halt, at the signature that the bodies of
lemmas are lowered with, which has no lemmas. -/
theorem link_backExtraL [ByResults] (hO : O.Sound) (hRsp : O.Respects)
    (hTW : O.TypingWF R.program) (hL : LinkTruth O R r L G) (hAsQL : AssumesQDL G O R r L)
    (hll : L.looseLets = false) :
    BackExtra G O R.program (linkProgram R r L) ((L.accepted R r).sig R).lemSig
      (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) where
  noSep := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> simp [Link.sig, Link.withRefs, LSig.lemSig, hL.noQuots]
  noLoose := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hll
  own := eqHalts_of hO (link_elKinds (L.accepted R r) R) (link_clKinds (L.accepted R r) R)
    (ownHalts_of_noOwn (link_noOwnEq (L.accepted R r) R
      (by rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hL.noQuots))) codeTy_clo
  app g ks k hg w hw j B hj hB vs vs' hHas hvks := by
    simp only [LSig.lemSig] at hg hHas
    obtain ⟨ha, -, -, hk, hc, -⟩ := accepted_sig_parts L R r
    rw [ha] at hg
    rw [hk] at hHas
    rw [show ((L.accepted R r).sig R).lemSig.cmap = ((L.accepted R r).sig R).cmap from rfl, hc] at hvks
    obtain ⟨gg, hgg, -, hq⟩ := hL.apps g ks k hg w hw j B hj hB vs vs' hHas hvks
    refine ⟨gg, hgg, fun q hq' => ?_⟩
    obtain ⟨n, v, hv, -⟩ := hq q hq'
    exact ⟨n, by rw [fapply_of_apply hO (decides hO hRsp hTW _) hv]; simp⟩
  unint f c g hu ks k hg := by
    simp only [LSig.lemSig] at hu hg
    obtain ⟨ha, hun, -, hk, hc, -⟩ := accepted_sig_parts L R r
    rw [hun] at hu
    rw [ha] at hg
    simp only [Link.sig] at hu
    split at hu
    · next c0 g0 hc0 hg0 hp =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨hfn, hθ⟩ := plainFn_spec hp
      obtain ⟨gc, j, hgc, hj, hH⟩ := codes_halt hO hRsp hTW hL hc0 hg0 hg
      refine ⟨gc, j, hgc, hj, fun vs vs' hHas hvks => ?_⟩
      simp only [LSig.lemSig] at hHas
      rw [hk] at hHas
      rw [show ((L.accepted R r).sig R).lemSig.cmap = ((L.accepted R r).sig R).cmap from rfl, hc] at hvks
      obtain ⟨gg, hgg, hq⟩ := hH vs vs' hHas hvks
      refine ⟨gg, hgg, fun q hq' => ?_⟩
      obtain ⟨n, hn⟩ := hq q hq'
      rw [hfn, hθ, Option.getD_none, unintEval_at] at hn
      exact ⟨n, hn⟩
    · cases hu
  unintT f θ c g hu ks k hg := by
    simp only [LSig.lemSig] at hu hg
    obtain ⟨ha, -, hunT, hk, hc, -⟩ := accepted_sig_parts L R r
    rw [hunT] at hu
    rw [ha] at hg
    simp only [Link.sig] at hu
    split at hu
    · next h0 hn =>
      obtain ⟨rfl, hθ⟩ := ukey_spec hn
      split at hu
      · next c0 g0 hc0 hg0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨gc, j, hgc, hj, hH⟩ := codes_halt hO hRsp hTW hL hc0 hg0 hg
        refine ⟨gc, j, hgc, hj, fun vs vs' hHas hvks => ?_⟩
        simp only [LSig.lemSig] at hHas
        rw [hk] at hHas
        rw [show ((L.accepted R r).sig R).lemSig.cmap = ((L.accepted R r).sig R).cmap from rfl, hc] at hvks
        obtain ⟨gg, hgg, hq⟩ := hH vs vs' hHas hvks
        refine ⟨gg, hgg, fun q hq' => ?_⟩
        obtain ⟨n, hn⟩ := hq q hq'
        rw [show (L.θs.lookup h0).getD [] = θ from hθ] at hn
        exact ⟨n, hn⟩
      · cases hu
    · cases hu
  gf f g ks k hg tps tenv vs vs' hHas hvks := by
    simp only [LSig.lemSig] at *
    obtain ⟨-, -, -, hk, hc, hgf⟩ := accepted_sig_parts L R r
    rw [hgf] at hg
    rw [hk] at hHas
    change VKs ((L.accepted R r).sig R).cmap _ _ _ _ _ at hvks
    rw [hc] at hvks
    obtain ⟨gg, hgg, hq⟩ := hL.gfs f g ks k hg
    refine ⟨gg, hgg, fun q hq' => ?_⟩
    obtain ⟨n, v, hn⟩ := hq tps tenv vs vs' q hHas hvks hq'
    exact ⟨n, by rw [fcall_of_call hO (decides hO hRsp hTW _) hn]; simp⟩
  lem _ _ _ h := by simp [LSig.lemSig] at h
  holds p h env := by
    simp only [LSig.lemSig] at *
    rcases accepted_cases L R r with h' | h' <;> rw [h'] at h <;> exact closedTrue_holds (Bool.and_eq_true_iff.mp h).2 env
  assumeQ := hAsQL


/-- The graph of the link answers the applications of function values and the calls of
uninterpreted functions only where those of the input halt. Where no proposition of the input is
assumed, the link has no lemmas. -/
theorem link_backExtra [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) (hp : R.propAsm = false) (hAsQ : AssumesQD G O R r L)
    (hAsQL : AssumesQDL G O R r L) (hll : L.looseLets = false) :
    BackExtra G O R.program (linkProgram R r L) ((L.accepted R r).sig R)
      (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) :=
  { link_backExtraL hO hRsp hTW hL hAsQL hll with
    lem := fun f _ _ h => by
      rcases accepted_cases L R r with h' | h' <;> rw [h'] at h <;> simp [Link.sig, hp] at h
    assumeQ := hAsQ }

/-- Where the lowering of the link lowers no assumption of a proposition, their quantifiers have a
truth. -/
theorem assumesQD_of [ByResults] (htot : R.total = false) (hks : R.keepStuck = true) (hp : R.propAsm = false) : AssumesQD G O R r L := by
  intro Θ Γ p p' a a' k h
  have h1 := lowers_propAsm h (by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> simp [Link.sig, LSig.at, htot, hks]) ⟨p, a, rfl⟩
  have h2 : ((L.accepted R r).sig R).propAsm = R.propAsm := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  rw [show (((L.accepted R r).sig R).at Θ).propAsm = ((L.accepted R r).sig R).propAsm from rfl, h2,
    hp] at h1
  cases h1

/-- `assumesQD_of` at the signature of the bodies of lemmas. -/
theorem assumesQDL_of [ByResults] (htot : R.total = false) (hks : R.keepStuck = true) (hp : R.propAsm = false) :
    AssumesQDL G O R r L := by
  intro Θ Γ p p' a a' k h
  have h1 := lowers_propAsm h (by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> simp [Link.sig, LSig.at, LSig.lemSig, htot, hks]) ⟨p, a, rfl⟩
  have h2 : ((L.accepted R r).sig R).propAsm = R.propAsm := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  rw [show (((L.accepted R r).sig R).lemSig.at Θ).propAsm = ((L.accepted R r).sig R).propAsm from rfl, h2,
    hp] at h1
  cases h1

omit [FunTyping] in
/-- A call of a function of the input on variables is lowered to the call of the function of the query on them. -/
theorem lowers_call_ids {S : LSig} {f g : Id} {ks : List LK} {k : LK} {o : Option (List Ty)}
    (hf : S.funs f o = some (g, ks, k)) {θ : List Ty} (hθ : ∀ θ', o = some θ' → TysAt [] θ θ')
    {ids : List Id} (hnd : ids.Nodup) (hidl : ids.length = ks.length) :
    Lowers (S.at []) (fun x => ((ids.zip ks).lookup x).map fun k => (.Variable x, k))
      (.FunctionInvocation f θ (ids.map .Variable)) (.FunctionInvocation g [] (ids.map .Variable)) k :=
  .call hf hθ (lowers_vars (forall2_imp_mem (lookup_zip_kinds hnd hidl) fun x k' _ h => by
    simp only [h, Option.map_some]))

/-- Where the call of the query of the function `g` that a function `f` of the input is lowered to
has a value, at the lowerings of values bound to the names `ids`, the call of `f` has a value in
the input, under partial functions, which it lowers to: the converse of `def_call`. -/
theorem def_call_back [ByResults] [G.Unfolds] [G.Reads] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) (htot : R.total = false) (hks : R.keepStuck = true)
    (hp : R.propAsm = false) (hll : L.looseLets = false) (hAsQ : AssumesQD G O R r L)
    (hAsQL : AssumesQDL G O R r L)
    {f g : Id} {ks : List LK} {k : LK} {o : Option (List Ty)}
    (hf : (L.sig R).funs f o = some (g, ks, k)) {θ : List Ty}
    (hθ : ∀ θ', o = some θ' → TysAt [] θ θ') {ids : List Id} (hnd : ids.Nodup)
    (hidl : ids.length = ks.length) {vs ws : List Value} {bs : List Binding}
    (hbs : bind_all ids vs = .Ok bs) (hlen : ids.length = ws.length)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) {m : Int} {q : Value}
    (hq : fcall G O (linkProgram R r L) m g [] [] ws = .Ok q) :
    ∃ n a, eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ (ids.map .Variable)) =
        .Ok a ∧ Has (L.sig R).kinds (CodeTy O R L) k a ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a q
        (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := ids) (vs := ws) hlen
  let Γ : Id → Option (Expr × LK) := fun x => ((ids.zip ks).lookup x).map fun k => (.Variable x, k)
  have hc : ((L.accepted R r).sig R).cmap = (L.sig R).cmap ∧
      ((L.accepted R r).sig R).kinds = (L.sig R).kinds := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hf' : ((L.accepted R r).sig R).funs f o = some (g, ks, k) := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hf
  have hlow : Lowers (((L.accepted R r).sig R).at []) Γ
      (.FunctionInvocation f θ (ids.map .Variable))
      (.FunctionInvocation g [] (ids.map .Variable)) k :=
    lowers_call_ids hf' hθ hnd hidl
  have hEnv : EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).cmap
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) 0 Γ
      (.Env [] bs) (.Env [] bs') (linkCT O (linkCd O R.program) R L) := by
    rw [hc.1, hc.2]
    intro x y k' hx
    obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hx
    cases he
    obtain ⟨v1, w1, h1, h2, h3, h4⟩ := lookup_kinds hbs hbs' hvs hvks x k' hk1
    exact ⟨v1, by simpa [env_vars] using h1, h3, w1, h4,
      fun _ _ => by rw [fevalA]; simpa [env_vars] using h2⟩
  have hpS : partialFns R.program = true := by simp [InputRead.program, partialFns, htot]
  have hSP : ((L.accepted R r).sig R).isPartial = true := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> simp [Link.sig, htot, hks]
  have H := hL.truth.back rfl hpS hSP (link_backExtra hO hRsp hTW hL hp hAsQ hAsQL hll)
  have hl := Inox.Lowered.feval_list_vars (G := G) (O := O) (P := linkProgram R r L) (n := m)
    (env := .Env [] bs') (forall2_imp_mem (bind_lookups hnd hbs') fun x _ _ h => by
      simpa [env_vars] using h)
  have hv : feval G O (linkProgram R r L) m (.Env [] bs')
      (.FunctionInvocation g [] (ids.map .Variable)) = .Ok q := by
    rw [fevalA]
    simp only [hl]
    exact hq
  obtain ⟨n, a, ha, hHas, hVK⟩ := lowers_back H hlow hEnv (tyOk_nil _ _) hv
  rw [hc.2] at hHas
  rw [hc.1] at hVK
  exact ⟨n, a, Inox.Truth.feval_sound_guarded hO hTW ha, hHas, hVK⟩

end Sound

end Inox.Joined
