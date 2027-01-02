/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotFacts
public import Inox.Joined.QuotTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# What a call of a function on quotients is given

What the call of a function has that is lowered with values of kinds whose equality is kept: its
arguments have the types of the parameters in any types of the type parameters (`typedArgs_of_has`) and
hold no function values (`no_holds`), the representations whose classes are lowered alike are
equivalent (`rep_alike`), and equal results are lowered to the same SMT value (`lowered_same`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv
open Inox.Semantics.Intended (resolveT resolveA)
open Inox.Quotient (HasE Holds TypedArgs RepR Veq Laws BoolOn Shape simpleA simpleT inList sq_closed hasE_closed)

section
variable {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {E : Id → Bool} {D : Id → List Ty}

/-- The values of a kind whose equality is kept hold no function values. -/
theorem no_holds (hB : BaseOk T E D) {k : LK} {v : Value} (h : Has T Cd k v) :
    repKind E k = true → ∀ f, ¬ Inox.Quotient.Holds v f := by
  induction h with
  | int | bool | real _ | str _ | bv _ | char _ | sbv _ | wrap _ => exact fun _ _ h => by cases h
  | tupleNil => exact fun _ f h => by cases h with | tuple h => cases h
  | tupleCons _ _ ih ihs =>
    intro hk f hf
    simp only [repKind, repKinds, Bool.and_eq_true] at hk
    cases hf with
    | tuple hw hf =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih hk.1 f hf
    · exact ihs hk.2 f (.tuple hw hf)
  | data hc _ _ ih =>
    intro h f hf
    cases hf with
    | adt hw hf => exact ih (repKind_tuple.trans (hB _ _ _ _ hc h).1) _ (.tuple hw hf)
  | mset => intro _ f hf; cases hf
  | mmap _ _ _ _ _ _ _ _ ihw ihd =>
    intro h f hf
    simp only [repKind, Bool.and_eq_true] at h
    cases hf with
    | entry hm hf => exact ihw _ _ hm h.1.2 f hf
    | default hf => exact ihd h.1.2 f hf
  | _ => exact fun h => by simp [repKind] at h

end

theorem closedTys_all : ∀ {ts : List Ty}, closedTys ts = true ↔ ∀ t ∈ ts, closedTy t = true
  | [] => by simp [closedTys]
  | t :: ts => by simp [closedTys, closedTys_all (ts := ts)]

theorem has_append {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} : ∀ {ks js : List LK}
    {vs ws : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → Has T Cd (.tuple js) (.TupleV ws) →
      Has T Cd (.tuple (ks ++ js)) (.TupleV (vs ++ ws))
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => by
    cases h with | tupleCons h hs => exact .tupleCons h (has_append hs h')
  | [], _, _ :: _, _, h, _ => by cases h
  | _ :: _, _, [], _, h, _ => by cases h

theorem vks_append {K : CMap} {C : Codes} {CT : DCodes} : ∀ {ks js : List LK} {vs ws vs' ws' : List Value},
    VKs K C ks vs vs' CT → VKs K C js ws ws' CT → VKs K C (ks ++ js) (vs ++ ws) (vs' ++ ws') CT
  | [], _, [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, _ :: _, _, h, h' => by
    simp only [List.cons_append, VKs] at h ⊢
    exact ⟨h.1, vks_append h.2 h'⟩
  | [], _, _ :: _, _, _, _, h, _ | [], _, [], _, _ :: _, _, h, _ | _ :: _, _, [], _, _, _, h, _
  | _ :: _, _, _ :: _, _, [], _, h, _ => by simp [VKs] at h

/-- The value of each position of the lists of `VKs`. -/
theorem vks_get {K : CMap} {C : Codes} {CT : DCodes} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs vs' : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT →
      ∀ (i : Nat) k, ks[i]? = some k → ∃ v v', vs[i]? = some v ∧ vs'[i]? = some v' ∧ Has T Cd k v ∧
        VK K C k v v' CT
  | _ :: _, _ :: _, _ :: _, h, h', i, k, hi => by
    simp only [VKs] at h'
    cases h with
    | tupleCons h hs =>
    cases i with
    | zero => cases hi; exact ⟨_, _, rfl, rfl, h, h'.1⟩
    | succ i => exact vks_get hs h'.2 i k hi
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _ => by simp [VKs] at h

section
variable {O : Oracle} {P : Program} {W : List (Id × List Ty)}

/-- Values of the types `Ts`, flat ones of the instances `W`, are arguments of the types of the
parameters where these resolve to `Ts`. -/
theorem typedArgs_of_has (hW : flatAll P W = true) (hO : O.Sound) (hT : O.TypingWF P)
    {f g : Id} {tparams params : List Id} {pts : List Ty} {ret : Ty} {body : Expr}
    (hl : lookup_fun (Inox.Quotient.funs P) f = .Ok (.FunDef g tparams params pts ret body))
    {tps : List Ty} {tenv : List TypeBinding} {Ts : List Ty}
    (hTs : pts.map (O.resolve (bind_types tparams tps tenv)) = Ts)
    (hf : ∀ U ∈ Ts, InstTy P W U) (hs : simpleA Ts = true) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) (hn : vs.length = Ts.length)
    (hv : ∀ p ∈ vs.zip Ts, HasE O P p.2 p.1) (hst : ∀ p ∈ vs.zip Ts, Inox.Quotient.Stored O P p.2 p.1) :
    TypedArgs O P f tps tenv vs := by
  subst hTs
  cases P with
  | Program fs cs ss is eqm ft =>
  refine ⟨g, tparams, params, pts, ret, body, bs, hl, hbs, hT.detC _ _ (Inox.Quotient.det_types hT
    (by simpa using hn) fun p hp => ?_)⟩
  have hr : O.resolve = resolveT := Intended.soundRest_resolve_eq hO.toSoundRest
  have hz : (p.1, O.resolve (bind_types tparams tps tenv) p.2) ∈
      vs.zip (pts.map (O.resolve (bind_types tparams tps tenv))) := by
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have h1 := hv _ hz
  have h2 := hf _ (List.of_mem_zip hz).2
  have h3 := Inox.Quotient.simpleA_mem hs _ (List.of_mem_zip hz).2
  have h := flat_closed hW hT hO h1 (hst _ hz) h2
  rw [hr] at h h3
  exact h.inv hT.rhs_sq (sq_equivalence.symm (sq_closed h3))

end

section
variable [FunTyping] {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {E E' E'' : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {D : List Data} {S : List Id}

variable (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S)
include H

/-- A representation whose class is the SMT value that a value of the quotient is lowered to is equivalent to that of
the value. -/
theorem rep_alike {st : Bool} {c s f : Id} {tps : List Ty} {k : LK} {c' : Id} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some c') {x m m' w' w2 : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (hv : VK K C (.data s) (.ADTV c tps [x]) w' CT)
    (hm : Has K.kinds Cd k m) (hd : Cd.data (.ADTV c tps [m])) (hvm : VK K C k m m' CT)
    (ha : absBy st K Cd C CT (LowTyped D nm) c tps s k [.ADTV c' [] [m']] = .Ok w2)
    (hp : qArg S (kindLowTy nm (.data s)) = true) (hT : HasV D w' (kindLowTy nm (.data s)))
    (hT2 : HasV D w2 (kindLowTy nm (.data s))) (he : trV D w' = trV D w2)
    (hb : ∀ y z, Rep f tps y → Rep f tps z → BoolOn O Ps f tps y z) : RepR O Ps Rep f tps x m := by
  have hm1 : Has K.kinds Cd (.data s) (.ADTV c tps [m]) := .data hc (.tupleCons hm .tupleNil) hd
  obtain ⟨w1, a1, a2⟩ := H.abs hf hc hm hd hvm
  rw [a1 _ [] hc'] at ha
  cases ha
  have r1 := H.reps.rep H.kinds hf hc hx
  have r2 := H.reps.rep H.kinds hf hc hm1
  obtain ⟨n, hn⟩ := H.laws.total c f tps x m hf r1 r2
  obtain ⟨b, hb'⟩ : ∃ b, call O Ps false n f tps [] [x, m] = .Ok (.BoolV b) := by
    rcases hn with h | ⟨t, env, ht⟩
    · exact h
    · obtain ⟨b, e⟩ := hb x m r1 r2 n _ ht; cases e
  have hE := (H.quot_iff hf hc hx hm1 hv a2 hp
    (by simp only [kindLowTy, finFreeD, finFree, H.finFree]) hT hT2).2 he
  refine ⟨r1, r2, n, ?_⟩
  rw [hb', (eqvH_of_call H.sound hb').1 hE]

/-- Equal values of a kind whose equality is kept are lowered to the same SMT value of a type that SMT
compares. -/
theorem lowered_same {k : LK} (hm : keysIn E' k = true)
    (hk : repKind (comparedSorts E E'') k = true) {v w v' w' : Value}
    (hv : Has K.kinds Cd k v) (hw : Has K.kinds Cd k w) (hv' : VK K C k v v' CT) (hw' : VK K C k w w' CT)
    (h : Veq O Ps v w true) {U : Ty} (hU : EqTy D U) (h1 : HasV D v' U)
    (h2 : HasV D w' U) : trV D v' = trV D w' := by
  obtain ⟨M, hM⟩ := h
  have e := (H.keeps.el (repKind_clK H.boolKinds.cmp hm hk)).eq ⟨hv, hv'⟩ ⟨hw, hw'⟩ (hM M (Int.le_refl _))
  exact trV_eq_of_canonD_eq H.dataOk hU h1 h2 (by simpa using e)

/-- A value of a kind whose equality is kept is lowered to one SMT value of a type that SMT compares. -/
theorem lowered_unique {k : LK} (hm : keysIn E' k = true)
    (hk : repKind (comparedSorts E E'') k = true) {v v' w' : Value} (hv : Has K.kinds Cd k v)
    (hv' : VK K C k v v' CT) (hw' : VK K C k v w' CT) {U : Ty} (hU : EqTy D U)
    (h1 : HasV D v' U) (h2 : HasV D w' U) : trV D v' = trV D w' :=
  lowered_same H hm hk hv hv hv' hw' (Inox.Quotient.veq_refl H.sound H.laws.bool (H.bools hk hv)) hU h1 h2

end

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- **The body of a function has the value that the graph answers**: where the graph of the query answers
a call of a function of `Q.ans` whose results are of a kind of `oneVal`, in a type that SMT compares, the body of the function has the same SMT value there. -/
theorem QuotBase.body_eq [KeepsAdmitted O R.program] {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) (hO : O.Sound) (hTW : O.TypingWF R.program) {g : Id}
    (hg : Q.ans.contains g = true) {n : Int} {vs' : List Value} {w : Value}
    (hc : fcall (linkGraph E O R r L Q es F) O (linkProgram R r L) n g [] [] vs' = .Ok w)
    (hk : ∀ f o ks k, (L.sig R).funs f o = some (g, ks, k) →
      oneVal R L es k = true)
    {U : Ty}
    (hU : EqTy (dataOf r) U) (hw : HasV (dataOf r) w U)
    (hb : ∀ params body bs m v', Inox.Encoded.FunIn g [] params body (linkProgram R r L) →
      bind_all params vs' = .Ok bs →
      feval (linkGraph E O R r L Q es F) O (linkProgram R r L) m (.Env [] bs) body = .Ok v' →
      HasV (dataOf r) v' U) :
    ∃ params body bs m w', Inox.Encoded.FunIn g [] params body (linkProgram R r L) ∧
      bind_all params vs' = .Ok bs ∧ trV (dataOf r) w' = trV (dataOf r) w ∧ ∀ m', m ≤ m' →
        feval (linkGraph E O R r L Q es F) O (linkProgram R r L) m' (.Env [] bs) body = .Ok w' := by
  obtain ⟨f, o, ks, k, v, params, body, bs, h1, h2, h3, h4, h5, v', m, h6, h7⟩ := H.body hO hTW hg hc
  have hwv : trV (dataOf r) v' = trV (dataOf r) w := by
    have hk := hk _ _ _ _ h1
    simp only [oneVal, Bool.or_eq_true] at hk
    rcases hk with (hk | hk) | hk
    · simp only [Bool.and_eq_true] at hk
      exact (lowered_unique H.hyps hk.2 hk.1 h4 h5 h6 hU hw (hb _ _ _ _ _ h2 h3 (h7 m (Int.le_refl _)))).symm
    · cases LK.eqB_eq _ _ hk
      rw [h6.2, h5.2]
    · -- a function value of a dispatcher of one code for each
      split at hk
      · next h =>
        have hfl : (linkCodes E O R.program (linkCd O R.program)).code = (codesT O R.program (linkCd O R.program)).code := by
          unfold linkCodes; split <;> rfl
        cases h5 with
        | mk hB hv =>
        cases h6 with
        | mk hB' hv' =>
        have e := (oneCode_link (R := R) (L := L) (classCd_link hO.toSoundRest)).one h hk _ _ _ _ _
          (by simpa only [codesAt, hfl] using hB') hv' (by simpa only [codesAt, hfl] using hB) hv
        rw [e]
      · cases hk
  exact ⟨params, body, bs, m, v', h2, h3, hwv, h7⟩

/-- **The equations of the functions hold with the answers of the graph** (`AnswerOk`): the equation of a
function that the graph answers, which the check of the link accepts (`ansEqOk`), gives a call the SMT value
that the body has. -/
theorem QuotBase.answerOk [KeepsAdmitted O R.program] {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) (hO : O.Sound) (hL : Inox.Extend.LogosTyping)
    (hTW : O.TypingWF R.program) (hsrc : sourceCheck r = true) (hq : quotLinkCheck R r L Q es = true)
    (hU : FreeOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r))
    (hE : ∀ e ∈ r.equations, AnswerTy (linkGraph E O R r L Q es F) (dataOf r) e ∧
      (Q.ans.contains (sigOf e).name = false → linkGraph E O R r L Q es F (sigOf e).name = none)) :
    ∀ e ∈ r.equations, AnswerOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) e := by
  intro e he
  refine (hE e he).1.ok fun hne => ?_
  have hg : Q.ans.contains (sigOf e).name = true := by
    cases h : Q.ans.contains (sigOf e).name with
    | true => rfl
    | false => exact absurd ((hE e he).2 h) hne
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hDf := foData_of_check hsrc.1.1.1.1
  have hDk := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hDk hDf hsrc.1.1.1.2
  have hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L) :=
    progTy_of_checkR (O := O) (L.refinements R) hDk hDf hsrc.1.1.1.2 hsrc.1.1.2 (fun e he => (hE e he).1) hU
      (freeSigs_prop r)
  simp only [quotLinkCheck, Bool.and_eq_true] at hq
  have h0 := List.all_eq_true.mp hq.1.1.1.1.1.1.1.1.1.1.1.1.1 _ (List.contains_iff_mem.mp hg)
  simp only [Bool.and_eq_true] at h0
  have h0 : ansEqOk R r L es e = true := by simpa using List.all_eq_true.mp h0.1.2 e he
  simp only [ansEqOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true] at h0
  obtain ⟨⟨⟨⟨-, a2⟩, a4⟩, a5⟩, a6⟩ := h0
  have hrefs : Inox.Bridge.refsOf e = [] := by simp [Inox.Bridge.refsOf, a4]
  have hsig : sigOf e ∈ sigsR r := List.mem_append_left _ (List.mem_map_of_mem he)
  have hnd := hS.nodup
  have hfun : Inox.Encoded.FunIn (sigOf e).name [] ((sigOf e).params.map Prod.fst) (bodyOf e)
      (linkProgram R r L) := by
    refine ⟨(sigOf e).params.map Prod.snd, (sigOf e).ret, ?_⟩
    have hnd' : ((sigsOf r.equations).map Sig.name).Nodup := by
      rw [show sigsR r = sigsOf r.equations ++ freeSigs r from rfl, List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have h := lookup_fun_append_left (freeDefs (freeSigs r) (freeBodies R r L))
      (lookup_funOf hnd' e he)
    simpa only [funOf, hrefs, wrapRefs] using h
  have hty := eqCheck_of_P (List.all_eq_true.mp hsrc.1.1.2 e he) a2
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at hty
  obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hty.1.2
  have hbty : Inox.Bridge.HasTy (dataOf r) (sigsR r) (sigOf e).params (bodyOf e) (sigOf e).ret := by
    rw [kind_spec hk0]
    exact infer_sound hDk hDf _ _ _ k0 (hty.2.trans hk0)
  intro vs hvs n v hc bs hbs
  have hv := (call_ty' hO hL hS hP n).1 (sigOf e) hsig a2 [] vs v hvs hc
  obtain ⟨params, body, bs', m, w, hf, hb, hwv, hm⟩ := H.body_eq hO hTW hg hc (fun f o ks k h => by
      obtain ⟨n, h1, h2⟩ := funs_name h
      obtain ⟨h3, h4⟩ := nameAt_spec h1
      have h6 := a6 _ h2
      simpa [h3, h4, h] using h6) (eqTy_of_check hDk a5) hv
    fun params body bs1 m v' hf hb hv' => by
      obtain ⟨_, _, h1⟩ := hf
      obtain ⟨_, _, h2⟩ := hfun
      cases h1.symm.trans h2
      refine (ev hO hL hS hP.2.1 (call_ty' hO hL hS hP m) hbty (.Env [] bs1) v' ?_ hv').1
      intro x T hx u hu
      obtain ⟨u1, hu1, huT⟩ := Inox.Bridge.bind_lookup _ _ bs1 hb hvs x T hx
      rw [lookup_var_det hu hu1]; exact huT
  obtain ⟨_, _, h1⟩ := hf
  obtain ⟨_, _, h2⟩ := hfun
  cases h1.symm.trans h2
  cases hb.symm.trans hbs
  exact ⟨m, w, by rw [hrefs]; exact hm m (Int.le_refl _), hwv⟩

end

end Inox.Joined
