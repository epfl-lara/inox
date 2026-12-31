/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ValTab
public import Inox.Joined.TotalCalls
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The calls of the functions of the query that no equation defines

The query declares functions that no equation of the certificate defines, as it never unfolds them: the
invariant of a datatype of which it only has variables, for one. The link gives them the bodies that
the functions of the input are lowered to (`freeBodies`), so that a call of such a function has a
value where the calls of its body do, which is that of the body (`freeCalls`, `freeClauses`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms
open Inox.Rules (guardOf guardOf_sound valC valC_ok at_params RespOk CallTab callTab valCT valCT_eq)

/-- The functions of the query that no equation defines and whose calls have the values of their
bodies: those that the graph of the link model doesn't answer, with bodies of their result types. -/
def freeFns (R : InputRead) (r : TermSteps) (L : Link) : List (Sig × Expr) :=
  ((freeSigs r).zip (freeBodies R r L)).filter fun (s, b) =>
    !s.app && !s.fail && !L.answers s.name &&
      match infer (dataOf r) (sigsR r) s.params b with
      | some k => tyBeq k.ty s.ret
      | none => false

/-- The function among `fs` that `c` calls at all its arguments, where `D` are the datatypes of the
query. -/
def freeOf (fs : List (Sig × Expr)) (D : List Data) (c : SmtTerm) : Option (Sig × Expr) :=
  fs.find? fun (s, _) => decide (c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c)) &&
    paramsB (ptys D s.params) (smtArgs c)

/-- The guard under which the call `c` of a function of `fs` has a value, given that the calls of `J`
have some where their guards hold and what `V` tells of the arguments, with its body at these. -/
def freeCall (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (c : SmtTerm) : Option (SmtTerm × SmtTerm) :=
  (freeOf fs D c).bind fun (s, b) =>
    (valArgs V.vals (s.params.map Prod.snd) (smtArgs c)).bind fun A =>
      let w := substSmt (bindParams (ptys D s.params) (smtArgs c))
      let G := A ++ valC D S J Rs s.params w b
      if G.contains (.Boolean true) then none else some (guardOf G, w (tr D S s.params b))

/-- The calls among `C` of the functions of `fs` that have values, with their guards. -/
def freeCalls (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  C.filterMap fun c => (freeCall fs D S V J Rs c).map fun q => (q.1, c)

/-- The equations of the calls of `freeCalls` with the bodies of their functions, under their guards. -/
def freeClauses (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (C : List SmtTerm) : List SmtTerm :=
  C.filterMap fun c => (freeCall fs D S V J Rs c).bind fun q =>
    if __smtx_typeof q.1 = .Bool then some (.imp q.1 (.eq c q.2)) else none

/-- `freeCall`, from the table of the calls. -/
def freeCallT (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (V : ValSig)
    (T : CallTab) (Rs : List Id) (c : SmtTerm) : Option (SmtTerm × SmtTerm) :=
  (freeOf fs D c).bind fun (s, b) =>
    (valArgs V.vals (s.params.map Prod.snd) (smtArgs c)).bind fun A =>
      let w := substSmt (bindParams (ptys D s.params) (smtArgs c))
      let G := A ++ valCT D S T Rs s.params w b
      if G.contains (.Boolean true) then none else some (guardOf G, w (tr D S s.params b))

theorem freeCallT_eq (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) : freeCallT fs D S V (callTab J) = freeCall fs D S V J := by
  funext Rs c
  simp only [freeCallT, freeCall, valCT_eq]

/-- `freeCalls`, which reads the calls of `J` once for all calls. -/
def freeCallsOnce (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  if fs.isEmpty || C.isEmpty then [] else
    let T := callTab J
    C.filterMap fun c => (freeCallT fs D S V T Rs c).map fun q => (q.1, c)

theorem freeCall_nil (D : List Data) (S : List Sig) (V : ValSig) (J : List (SmtTerm × SmtTerm))
    (Rs : List Id) (c : SmtTerm) : freeCall [] D S V J Rs c = none := rfl

@[csimp] theorem freeCalls_eq_once : @freeCalls = @freeCallsOnce := by
  funext fs D S V J Rs C
  unfold freeCalls freeCallsOnce
  split
  · next h =>
    rcases Bool.or_eq_true_iff.mp h with h | h <;> rw [List.isEmpty_iff.mp h]
    · simp [freeCall_nil]
    · rfl
  · simp only [freeCallT_eq]

/-- `freeClauses`, which reads the calls of `J` once for all calls. -/
def freeClausesOnce (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (C : List SmtTerm) : List SmtTerm :=
  if fs.isEmpty || C.isEmpty then [] else
    let T := callTab J
    C.filterMap fun c => (freeCallT fs D S V T Rs c).bind fun q =>
      if __smtx_typeof q.1 = .Bool then some (.imp q.1 (.eq c q.2)) else none

@[csimp] theorem freeClauses_eq_once : @freeClauses = @freeClausesOnce := by
  funext fs D S V J Rs C
  unfold freeClauses freeClausesOnce
  split
  · next h =>
    rcases Bool.or_eq_true_iff.mp h with h | h <;> rw [List.isEmpty_iff.mp h]
    · simp [freeCall_nil]
    · rfl
  · simp only [freeCallT_eq]

/-- The calls of the bodies of the functions of `fs` that the terms `C` call. -/
def freeSrc (fs : List (Sig × Expr)) (D : List Data) (S : List Sig) (c : SmtTerm) : List SmtTerm :=
  match freeOf fs D c with
  | some (s, b) =>
    (appTerms (tr D S s.params b)).map (substSmt (bindParams (ptys D s.params) (smtArgs c)))
  | none => []

/-- The functions of `fs` have in `P` the bodies that it says. -/
def FreeOk (G : Graph) (P : Program) (fs : List (Sig × Expr)) : Prop :=
  ∀ p ∈ fs, HasBody G P p.1 p.2

/-- The functions of `freeFns` have their bodies in the program of the link. -/
theorem freeOk_freeFns {G : Graph} {R : InputRead} {r : TermSteps} {L : Link}
    (hsrc : sourceCheck r = true) (hAns : ∀ g, L.answers g = false → G g = none) :
    FreeOk G (linkProgram R r L) (freeFns R r L) := by
  rintro ⟨s, b⟩ hp
  obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hA, hFl⟩, hans⟩, -⟩ := hc
  refine ⟨hAns _ hans, ?_⟩
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, -⟩, -⟩, -⟩ := hsrc
  have hnd := (sigOk_of_check (dataOk_of_check hD') (foData_of_check hD') hS').nodup
  unfold sigsR at hnd
  rw [List.map_append] at hnd
  obtain ⟨-, hnd2, hdis⟩ := List.nodup_append.mp hnd
  show lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) s.name = _
  rw [lookup_fun_append_right _ (fun fd hfd heq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd
    exact hdis _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
      (List.mem_map_of_mem (List.of_mem_zip hp).1) heq)]
  exact lookup_freeDefs hnd2 (s, b) hp (by simp [hA, hFl])

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {P : Program}

/-- A call that `freeCall` gives a guard has the value of its body where the guard holds. -/
theorem freeCall_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hB : FreeOk G P (freeFns R r L)) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    {Rs : List Id} (hR : RespOk G O P (dataOf r) (sigsR r) Rs) {c : SmtTerm} {q : SmtTerm × SmtTerm}
    (h : freeCall (freeFns R r L) (dataOf r) (sigsR r) V J Rs c = some q)
    (hg : __smtx_model_eval M q.1 = .Boolean true) :
    Called G O P (dataOf r) (sigsR r) M c ∧ __smtx_model_eval M c = __smtx_model_eval M q.2 := by
  obtain ⟨⟨s, b⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · cases h
  cases h
  have hm := List.mem_of_find?_eq_some hf
  have hc := List.find?_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hsp, hpar⟩ := hc
  have hbody : HasBodyW G P s [] b := hB _ hm
  obtain ⟨hz, hc⟩ := List.mem_filter.mp hm
  rw [Bool.and_eq_true] at hc
  obtain ⟨-, hc⟩ := hc
  split at hc
  swap
  · cases hc
  next k hk =>
  have hret := tyBeq_eq _ _ hc
  have hs0 := (List.of_mem_zip hz).1
  have hs : s ∈ sigsR r := List.mem_append_right _ hs0
  have hprop := freeSigs_prop r s hs0
  have hbty : Inox.Bridge.HasTy (dataOf r) (sigsR r) s.params b s.ret := hret ▸ infer_sound hS.data hF _ _ _ _ hk
  rcases valArgs_ok hvals hA with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (guardOf_sound hg x (List.mem_append_left _ hx))
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := s.params.map Prod.fst) (vs := vs)
    (by simpa using hvs.length_eq.symm)
  obtain ⟨N, hAt⟩ := at_params (G := G) (O := O) (P := P) hty hS hw hC (hS.fresh _ hs) hpar hvs hus
    hbs
  rcases valC_ok hO hty hS hP hw hJ hR hbty hAt with ⟨x, hx, h⟩ | ⟨n, v, hv⟩
  · exact absurd h (guardOf_sound hg x (List.mem_append_right _ hx))
  have hcall : fcall G O P (max n 0 + 1) s.name [] [] vs = .Ok v := by
    rw [fcall_bodyW hbody (by omega), hbs]
    exact ev_mono hO (by omega) hv
  refine ⟨⟨s, hs, _, vs, hsp, hus, hvs, max n 0 + 1, v, .inl ⟨hprop, hcall⟩⟩, ?_⟩
  rw [(hAt.val hO hty hS hP hbty hv).2, hsp, eval_spine _ _ _ rfl, hus]
  exact (hC _).1 s hs hprop _ _ _ hvs hcall

/-- The calls of `freeCalls` have values where their guards hold. -/
theorem inv_freeCalls [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hB : FreeOk G P (freeFns R r L)) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    {Rs : List Id} (hR : RespOk G O P (dataOf r) (sigsR r) Rs) (C : List SmtTerm) :
    Inv G O P (dataOf r) (sigsR r) M (freeCalls (freeFns R r L) (dataOf r) (sigsR r) V J Rs C) := by
  intro q hq hg
  obtain ⟨c, -, hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨q', h, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact (freeCall_ok hO hty hF hS hP hB hw hC hvals hJ hR h hg).1

/-- The equations of `freeClauses` hold. -/
theorem freeClauses_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hB : FreeOk G P (freeFns R r L)) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    {Rs : List Id} (hR : RespOk G O P (dataOf r) (sigsR r) Rs) (C : List SmtTerm) :
    ∀ c ∈ freeClauses (freeFns R r L) (dataOf r) (sigsR r) V J Rs C,
      __smtx_model_eval M c = .Boolean true := by
  intro c' hc
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨q, h, hc⟩ := Option.bind_eq_some_iff.mp hc
  split at hc
  swap
  · cases hc
  next ht =>
  cases hc
  obtain ⟨g, hg⟩ := eval_bool hty hw ht
  cases g with
  | false =>
    simp only [__smtx_model_eval, hg]
    obtain ⟨b, hb⟩ : ∃ b, __smtx_model_eval_eq (__smtx_model_eval M c) (__smtx_model_eval M q.2) =
        .Boolean b := by
      unfold __smtx_model_eval_eq
      split <;> exact ⟨_, rfl⟩
    rw [hb]
    cases b <;> rfl
  | true =>
    simp only [__smtx_model_eval, hg, (freeCall_ok hO hty hF hS hP hB hw hC hvals hJ hR h hg).2]
    rw [Inox.Fresh.eval_eq_self]
    rfl

end Sound

end Inox.Joined
