/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTREnds
public import Inox.Joined.TypedEval
import all Inox.Semantics

@[expose] public section


/-!
# Related evaluations end alike

Where a type-checked body has a value in the second of two related environments, its evaluation in the first, with fewer
answers to the questions about assumptions, is not stuck (`tr_ends`). The proof is by induction on the fuel of the first
evaluation. The leaf relation must relate closures both ways (`LeafSym`).
-/

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.AnswerMono

/-- The leaf relation that relates all functions. Operations don't apply functions, so it does for them. -/
abbrev anyLeaf (O : Oracle) (P : Program) : LeafRel := askLeaf (.none O) P fun _ _ _ _ => True

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {A : Ask}

theorem tcv_any {Ts : List Ty} {U : Ty} {a c : Value} (h : TCW O P (.FunctionType Ts U) c)
    (ha : ∃ ps b env, a = .ClosureV ps b env) (hc : ∃ ps b env, c = .ClosureV ps b env) :
    TRq Ws P (some (anyLeaf O P)) (.FunctionType Ts U) c a :=
  .comp (hs := trivial) (tcv_tr (A := .none O) h) trivial hc ha

section
variable {L : LeafRel} (ht : Takes A P (some L)) (hs : LeafSym P L)
include ht hs

mutual
/-- Values related by a leaf relation of closures of type-checked bodies are related the other way around by `anyLeaf`. -/
theorem trq_swap : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → l = some L →
    TRq Ws P (some (anyLeaf O P)) T b a
  | _, _, _, _, .base h, _ => .base h
  | _, _, _, _, .tuple h, hl => .tuple (trlq_swap h hl)
  | _, _, _, _, .adt hF h heq hta, hl => .adt hF (trlq_swap h hl) heq hta
  | _, _, _, _, .fo .., hl => by cases hl
  | _, _, _, _, .comp h hL ha hc, hl => by cases hl; exact tcv_any (hs.tcv (hs.symm hL)) ha hc
  | _, _, _, _, .sem h ha hc, hl => by cases hl; exact tcv_any (hs.tcv (hs.symm h)) ha hc
  | _, _, _, _, @TRi.prop _ _ _ _ _ _ _ Γ hfv hdom hval hstk hc, hl => by
    have hv := fun x T a a' h1 h2 h3 => trq_swap (hval x T a a' h1 h2 h3) hl
    have h := env_symm (R := fun T a b => TRq Ws P (some (anyLeaf O P)) (erase T) b a) hdom hv hstk
    exact .prop (hsd := ⟨fun L' h' => by cases h'; exact ⟨trivial, (hc.out _ hl).2.symm⟩⟩) Γ hfv h.1 h.2.1 h.2.2
  | _, _, _, _, .any (hs := hy), hl => by cases hl; exact absurd (ht.syn _ rfl) hy.1
  | _, _, _, _, .set h hok, hl => .set (treq_swap h hl) hok.symm
  | _, _, _, _, .bag (hsd := hc) h, hl => .bag (hsd := ⟨fun _ _ => hc.out _ hl⟩) (trbq_swap h hl)
  | _, _, _, _, .map h hd hok, hl => .map (trmq_swap h hl) (trq_swap hd hl) hok.symm
  | _, _, _, _, .refine h, hl => .refine (trq_swap h hl)
  | _, _, _, _, .perm hT hKc ha hb h, _ => .perm hT hKc hb ha h.symm
  | _, _, _, _, .permK hT hKc ha hb h, _ => .permK hT hKc hb ha h.symm
  | _, _, _, _, .mapS hK hKc hcov h hd hok, hl =>
    .mapS hK hKc (hcov.imp id fun hm κ => (hm κ).symm) (fun κ => trcq_swap (h κ) hl)
      (trq_swap hd hl) hok.symm
  | _, _, _, _, .setS hT hx hy h hm hok, hl => .setS hT hy hx (treq_swap h hl) hm.symm hok.symm
  | _, _, _, _, .clo (hsd := hc) .., hl => by
    subst hl
    exact tcv_any (ht.tcv _ rfl ((hc.out _ rfl).2.2.2.1.2 _ rfl)).weak ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩

theorem trlq_swap : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys → l = some L →
    TRLq Ws P (some (anyLeaf O P)) Ts ys xs
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hl => .cons (trq_swap h hl) (trlq_swap t hl)

theorem treq_swap : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys → l = some L →
    TREq Ws P (some (anyLeaf O P)) T ys xs
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hl => .cons (trq_swap h hl) (treq_swap t hl)

theorem trbq_swap : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys → l = some L →
    TRBq Ws P (some (anyLeaf O P)) T ys xs
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hl => .cons (trq_swap h hl) (trbq_swap t hl)

theorem trmq_swap : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys → l = some L →
    TRMq Ws P (some (anyLeaf O P)) K V ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h hv t, hl => .cons (trq_swap h hl) (trq_swap hv hl) (trmq_swap t hl)

theorem trcq_swap : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → l = some L → TRCq Ws P (some (anyLeaf O P)) K V d' d ys xs
  | _, _, _, _, _, _, _, .same h, hl => .same (trmq_swap h hl)
  | _, _, _, _, _, _, _, .left hV hk h, hl => .right hV hk (trq_swap h hl)
  | _, _, _, _, _, _, _, .right hV hk h, hl => .left hV hk (trq_swap h hl)
end
end
end

/-! ## The induction on the fuel -/

/-- With the fuel `n` and the answers `qs`, the evaluation of a type-checked body in the first of related environments
isn't stuck where it has a value in the second with the answers `qt`. -/
def TvEnds (Ws : Oracle → Prop) (O : Oracle) (qs qt : Question → Bool) (P : Program) (l : Leaf) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq Ws P l Γ vs1 vs2 →
    TyAgree σ tys → leafTys l σ tys →
    Side l ((CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) ∧ (leafEnv l Γ vs1 ∧ leafEnv l Γ vs2) ∧
      ∃ r : Root, (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ vs1 ∧ Rooted r.ctx r.vs2 Γ vs2) ∧
        partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true) →
    ∀ m w, eval (O.withAnswers qt) P true m (.Env tys vs2) e = .Ok w →
      eval (O.withAnswers qs) P true n (.Env tys vs1) e ≠ .Stuck

/-- What `GT` assumes that fails with the answers `qs` doesn't hold with `qt`, in related environments. -/
def AsmFailsAt (Ws : Oracle → Prop) (O : Oracle) (qs qt : Question → Bool) (P : Program) (l : Leaf) : Prop :=
  ∀ GT, GTOk P GT → ∀ {σ Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding}
    {vs1 vs2 : List Binding}, assumedAt GT σ Γ p = true → TEnvq Ws P l Γ vs1 vs2 →
    leafEnv l Γ vs1 → leafEnv l Γ vs2 → TyAgree σ tys → leafTys l σ tys → leafAsms l tys Γ p →
    eqVarsE (pCs P) (pSs P) Γ p = false → Side l (CtxBound Γ vs1 p ∧ CtxBound Γ vs2 p) →
    (O.withAnswers qs).assumption_fails P (capture (.Env tys vs1) p) p = true →
    (O.withAnswers qt).assumption_holds P (capture (.Env tys vs2) p) p = false

section
variable {Ws : Oracle → Prop} {O : Oracle} {qs qt : Question → Bool} {P : Program} {l : Leaf} {n : Int}

theorem ends_apply_aux (hO : O.Sound) (hq : AnsTo P qs qt) (hW : Ws (O.withAnswers qt)) (hl : LeafOk Ws P l)
    (hs : ∀ L, l = some L → LeafSym P L) (hpred : 0 < n → TvEnds Ws O qs qt P l (n - 1)) : ∀ {l' : Leaf} {T : Ty} {f g : Value},
    TRq Ws P l' T f g → l' = l → ∀ {Ts : List Ty} {U : Ty}, T = .FunctionType Ts U →
    ∀ {xs ys : List Value}, TRLq Ws P l Ts xs ys →
      List.Forall₂ (leafAsks l) Ts xs → List.Forall₂ (leafAsks l) Ts ys →
      ∀ {m : Int} {w : Value}, apply (O.withAnswers qt) P true m g ys = .Ok w →
      apply (O.withAnswers qs) P true n f xs ≠ .Stuck
  | _, _, _, _, .comp h hL _ _, hl', _, _, hT, _, _, hxy, hgx, hgy, m, w, hw => by
    have IH := fun {m : Int} {w : Value} => ends_apply_aux hO hq hW hl hs hpred h hl' hT hxy hgx hgy (m := m) (w := w)
    subst hl'
    cases hT
    obtain ⟨N, r', hN, -⟩ := (hl _ rfl).2.2 _ _ _ _ ((hs _ rfl).symm hL) _ _ hxy hgy _ hW m w hw
    exact IH (hN N (Int.le_refl _))
  | _, _, _, _, @TRi.sem _ _ _ _ _ _ _ hsy _ _ _, hl', _, _, _, _, _, _, _, _, _, _, _ => by subst hl'; exact absurd (hl _ rfl).1 hsy
  | _, _, _, _, .fo _ _ _ _ _ res' bnd' _ hev' _ _, hl', _, _, hT, xs, ys, hxy, _, _, m, w, hw => fun hst => by
    subst hl'
    cases hT
    exact hq.not_stuck_apply hO hst (hev' Ws _ m xs ys w (fun _ h => h) hW (trl_relL hxy) hw _ (Int.le_refl _))
  | _, _, _, _, @TRi.clo _ _ _ _ _ _ _ _ GT hGT σ Γ _ hb hdom hval hstk hag hsd, hl', _, _, hT, xs, ys, hxy, hgx, hgy, m, w, hw =>
    fun hst => by
    subst hl'
    cases hT
    rw [apply] at hst hw
    split at hw
    · cases hw
    split at hst
    · cases hst
    rename_i hn
    split at hw
    · rename_i bs' hbs'
      obtain ⟨bs, hbs⟩ := Inox.Closures.bind_all_of_len' (ids := param_ids _) (vs := xs)
        (by rw [Inox.Closures.bind_all_len' hbs', (TRLq.length hxy).1, (TRLq.length hxy).2])
      rw [hbs] at hst
      obtain ⟨bs2, hbs2, hE⟩ := tenv_bind (Ts := erase_all _) ⟨hdom, hval, hstk⟩
        (by rwa [erase_all_erase_all]) hbs
      cases hbs'.symm.trans hbs2
      exact hpred (by omega) GT hGT σ _ _ _ _ _ _ hb hE hag
        (fun L h => (hsd.out L h).2.2.2.2.2 L h)
        ⟨fun L h => by
          obtain ⟨hs, hg, -, hp, -⟩ := (hsd.out L h).2
          have hlen : ∀ ps : List Param, (param_ids ps).length = (erase_all ((param_types ps).map
              (esubst fun x => σ.lookup x))).length := fun ps => by
            simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
          refine ⟨⟨?_, ?_⟩, ⟨leafEnv_bind hg.1 (by rwa [erase_all_erase_all]) hbs,
            leafEnv_bind hg.2 (by rwa [erase_all_erase_all]) hbs'⟩, _,
            ⟨rfl, Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ (hlen _) hbs,
              Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ (hlen _) hbs'⟩, hp⟩
          exacts [.bind (hlen _) hbs fun x hx hxb => hs.1 x (by simp [occurs_free, hx, hxb]),
            .bind (hlen _) hbs' fun x hx hxb => hs.2 x (by simp [occurs_free, hx, hxb])]⟩ _ _ hw hst
    all_goals cases hw
  | _, _, _, _, .base h, _, _, _, hT, _, _, _, _, _, _, _, _ => by subst hT; simp [baseV] at h
  | _, _, _, _, .perm hF _ _ _ _, _, _, _, hT, _, _, _, _, _, _, _, _ => by subst hT; simp [foTy] at hF
  | _, _, _, _, .permK hF _ _ _ _, _, _, _, hT, _, _, _, _, _, _, _, _ => by subst hT; simp [foTy] at hF
  | _, _, _, _, .tuple _, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .adt _ _ _ _, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .prop (hsd := _) .., _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .any, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .set _ _, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .setS _ _ _ _ _ _, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .bag (hsd := _) _, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .map _ _ _, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .refine _, _, _, _, hT, _, _, _, _, _, _, _, _
  | _, _, _, _, .mapS _ _ _ _ _ _, _, _, _, hT, _, _, _, _, _, _, _, _ => by cases hT

theorem ends_call (hl : LeafOk Ws P l) (hpred : 0 < n → TvEnds Ws O qs qt P l (n - 1))
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv))
    (htd : Side l (erase_all (Intended.resolveA tenv tps0) = tps)) {m : Int} {w : Value}
    (hw : call (O.withAnswers qt) P true m g tps0 tenv ys = .Ok w) :
    call (O.withAnswers qs) P true n g tps0 tenv xs ≠ .Stuck := fun hst => by
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [call] at hst hw
  split at hw
  · cases hw
  split at hst
  · cases hst
  rename_i hn
  cases P with
  | Program fs cs ss is eq x =>
    dsimp only at hst hw
    split at hw
    · rename_i fd hfd
      rw [hfd] at hst
      cases fd with
      | FunDef nm tparams params _ _ body =>
        dsimp only at hst hw
        split at hw
        · rename_i bs' hbs'
          obtain ⟨_, _, _, _, _, _, hl', hlen, -, hok⟩ := hGT.fns.fn hmem hq1
          cases hfd.symm.trans hl'
          obtain ⟨bs, hbs⟩ := Inox.Closures.bind_all_of_len' (ids := params) (vs := xs)
            (by rw [Inox.Closures.bind_all_len' hbs', (TRLq.length hxy).1, (TRLq.length hxy).2])
          rw [hbs] at hst
          dsimp only at hst
          have hlen' := hlen
          rw [hqe] at hlen'
          obtain ⟨bs2, hbs2, hE⟩ := tenv_bind (tenv_nil (Ws := Ws) (P := .Program fs cs ss is eq x)
            [] []) hxy hbs
          cases hbs'.symm.trans hbs2
          simp only [append_env_nil, List.append_nil] at hE
          refine hpred (by omega) GT hGT _ _ _ _ _ _ _ hok (by rw [hqe]; exact hE)
            (tyAgree_zip_erase (by rw [hq2]; exact hag tparams))
            (fun L hL => (hl L hL).2.1.tys_call hGT q hmem hq1 hl' tps0 tenv (by rw [hq2]; exact htd.out L hL))
            ⟨fun L h => ⟨?_, ?_, ⟨[], _, bs, bs'⟩, ⟨rfl, rooted_self, rooted_self⟩, by
              subst h; exact (hl L rfl).2.1.call hGT q hmem hq1 hl' tps0 tenv
                (by rw [hq2]; exact htd.out L rfl) _ rfl⟩⟩ _ _ hw hst
          · rw [hqe]
            have h1 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen' hbs
              fun x _ _ => by simp [ibVarTy, lookup_var]
            have h2 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen' hbs'
              fun x _ _ => by simp [ibVarTy, lookup_var]
            simp only [append_env_nil, List.append_nil] at h1 h2
            exact ⟨h1, h2⟩
          · rw [hqe]
            have h1 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hx hbs
            have h2 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hy hbs'
            simp only [append_env_nil, List.append_nil] at h1 h2
            exact ⟨h1, h2⟩
        all_goals cases hw
    all_goals cases hw

theorem ends_interp (hl : LeafOk Ws P l) (hpred : 0 < n → TvEnds Ws O qs qt P l (n - 1))
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {f : Id} {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInterp GT f tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (htps : erase_all (O.resolve_all tenv tps0) = tps) {m : Int} {w : Value}
    (hw : callInterp (O.withAnswers qt) P true m f tps0 tenv ys = .Ok w) :
    callInterp (O.withAnswers qs) P true n f tps0 tenv xs ≠ .Stuck := fun hst => by
  unfold findInterp findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [callInterp] at hst hw
  split at hw
  · cases hw
  split at hst
  · cases hst
  rename_i hn
  cases P with
  | Program fs cs ss is eq x =>
    dsimp only at hst hw
    simp only [resolve_all_with] at hst hw
    split at hw
    · rename_i f' us params pts0 r0 body hfd
      rw [hfd] at hst
      dsimp only at hst
      split at hw
      · rename_i bs' hbs'
        obtain ⟨-, f'', us', ps', pts', r', body', hfd', hlen, -, hok⟩ := hGT.unint hmem hq1
        have hfd0 := hfd'
        rw [hq2, ← htps] at hfd'
        simp only [pIs] at hfd'
        rw [hfd] at hfd'
        cases hfd'
        obtain ⟨bs, hbs⟩ := Inox.Closures.bind_all_of_len' (ids := params) (vs := xs)
          (by rw [Inox.Closures.bind_all_len' hbs', (TRLq.length hxy).1, (TRLq.length hxy).2])
        rw [hbs] at hst
        dsimp only at hst
        have hlen' := hlen
        rw [hqe] at hlen'
        obtain ⟨bs2, hbs2, hE⟩ := tenv_bind (tenv_nil (Ws := Ws) (P := .Program fs cs ss is eq x)
          [] []) hxy hbs
        cases hbs'.symm.trans hbs2
        simp only [append_env_nil, List.append_nil] at hE
        refine hpred (by omega) GT hGT _ _ _ _ _ _ _ hok (by rw [hqe]; exact hE) tyAgree_nil
          (fun L h => (hl L h).2.1.tys_interp)
          ⟨fun L h => ⟨?_, ?_, ⟨[], _, bs, bs'⟩, ⟨rfl, rooted_self, rooted_self⟩, by
            subst h; exact (hl L rfl).2.1.interp hGT q hmem hq1 hfd0 _ rfl⟩⟩ _ _ hw hst
        · rw [hqe]
          have h1 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen' hbs
            fun x _ _ => by simp [ibVarTy, lookup_var]
          have h2 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen' hbs'
            fun x _ _ => by simp [ibVarTy, lookup_var]
          simp only [append_env_nil, List.append_nil] at h1 h2
          exact ⟨h1, h2⟩
        · rw [hqe]
          have h1 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hx hbs
          have h2 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hy hbs'
          simp only [append_env_nil, List.append_nil] at h1 h2
          exact ⟨h1, h2⟩
      all_goals cases hw
    all_goals cases hw
end

/-- **Where a type-checked body has a value in the second of two related environments, its evaluation in the first isn't
stuck**, if what fails to hold in the first with the answers `qs` doesn't hold in the second with `qt`. -/
theorem tr_ends {Ws : Oracle → Prop} {O : Oracle} {P : Program} {A : Ask} {L : LeafRel} {qs qt : Question → Bool}
    (ht : Takes A P (some L)) (hs : LeafSym P L)
    (hWt : Ws (O.withAnswers qt)) (hq : AnsTo P qs qt) (hO : O.Sound)
    (hl : LeafOk Ws P (some L)) (hA : AsmAt Ws (O.withAnswers qs) (O.withAnswers qt) P (some L))
    (hF : AsmFailsAt Ws O qs qt P (some L)) : ∀ (k : Nat) (n : Int), n.toNat ≤ k → TvEnds Ws O qs qt P (some L) n := by
  have hM := callMono_of_sound (P := P) hO
  have hR := hO.toSoundRest
  have hC : ∀ n, EqResp O P n := fun n => eqResp_of hR fun _ => tr_congr_unguarded hR hM _ _ (Nat.le_refl _)
  have step : ∀ n, (0 < n → TvEnds Ws O qs qt P (some L) (n - 1)) → TvEnds Ws O qs qt P (some L) n :=
    fun n hpred GT hGT σ Γ e T tys vs1 vs2 hok hE hag htys hB => by
      obtain ⟨hG, r, hr, hQ⟩ := leaf_root hB
      exact end_step_s hO hM
        (stepOk_leaf hWt hq.holds hl hA (fun _ => tr_congr_k hWt hq.holds hR hM hl hA _ (n - 1) (Nat.le_refl _)) hGT σ r)
        (l' := some (anyLeaf O P))
        { app := fun {_ _ _ _ _ _} h hxy hx hy {_ _} hw => ends_apply_aux hO hq hWt hl (fun _ h => by cases h; exact hs) hpred h rfl rfl hxy hx hy hw
          call := fun {_ _ _ _} _ hg tps0 tenv {_ _} hxy hx hy hag htd {_ _} hw => ends_call hl hpred hGT hg tps0 tenv hxy hx hy hag htd hw
          interp := fun {_ _ _ _} _ hg tps0 tenv {_ _} hxy hx hy htps {_ _} hw => ends_interp hl hpred hGT hg tps0 tenv hxy hx hy htps hw
          fails := by
            intro Γ p tys vs1 vs2 hQ' hp hE hG1 hG2 hag htys hB' hI h
            cases he : eqVarsE (pCs P) (pSs P) Γ p with
            | true => rw [← capture_eqVars hE.erased he tys]; exact hq.fails _ _ h
            | false =>
              exact hF GT hGT hp hE hG1 hG2 hag htys
                (fun L hL => (hI.out L hL).1 ▸ leafParts_asm.1 hQ' L hL) he hB' h
          ans := hq
          flip := fun ⟨h, h1, h2⟩ => ⟨trq_swap ht hs h rfl, fun _ e => by cases e; exact (ht.tcv _ rfl (h2 _ rfl)).weak,
            fun _ e => by cases e; exact (ht.tcv _ rfl (h1 _ rfl)).weak⟩
          tys' := fun _ e => by cases e; trivial }
        hC ⟨GT, hGT, instAgree_refl GT⟩ _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE hG.1 hG.2 hag htys
        ⟨fun L h => (hB.out L h).1⟩ hQ hr
  intro k
  induction k with
  | zero => exact fun n hk => step n fun h => absurd hk (by omega)
  | succ k ih => exact fun n hk => step n fun _ => ih _ (by omega)

end Inox.Joined
