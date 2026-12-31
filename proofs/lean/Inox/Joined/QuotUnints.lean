/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.UnintInstances
public import Inox.Joined.Applications.Checks
public import Inox.Joined.LinkCodes
public import Inox.Joined.QuotApps
public import Inox.Joined.LamFirstOrder
import all Inox.Semantics

@[expose] public section


/-!
# The uninterpreted functions of the input next to quotients

The link lowers a call of an uninterpreted function to an application of a constant of the query, by the
dispatcher of its type. The graph `unintsBy` answers this constant with the code of the interpretation of
the function (`unintsBy_mem`), and `unintLow_of` gives what the lowering asks of the graph of the query
(`UnintLow`), where the graph that the input is read with answers the interpretations by their results, as
it answers the function values of the variables.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (classGraph resultApps resultUnints)

variable [FunTyping] [ByResults]

/-- The graph of the constants of the uninterpreted functions of the link: the codes of their interpretations. -/
noncomputable def unintsBy (cd : Ty → Value → Int) (R : InputRead) (L : Link) (G : Graph) : Graph where
  call c := match L.υ.find? (·.2 == c) with
  | some (f, _) => some fun _ => .Ok (.IntV (cd (interpTy R (L.fn f) (L.unintTargs f))
      (interpAt R (L.fn f) (L.unintTargs f))))
  | none => G c
  app := G.app
  sel := G.sel

variable {cd : Ty → Value → Int} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {G : Graph}

instance [h : G.Unfolds] : (unintsBy cd R L G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (unintsBy cd R L G).Reads := ⟨h.sel⟩

omit [FunTyping] [ByResults] in
theorem unintsBy_none {c : Id} (h : ∀ p ∈ L.υ, p.2 ≠ c) : unintsBy cd R L G c = G c := by
  simp only [unintsBy]
  rw [List.find?_eq_none.mpr fun p hp => by simpa using h p hp]

omit [FunTyping] in
theorem unintsBy_mem (hn : (L.υ.map Prod.snd).Nodup) {f c : Id} (h : (f, c) ∈ L.υ) :
    unintsBy cd R L G c = some fun _ => .Ok (.IntV (cd (interpTy R (L.fn f) (L.unintTargs f))
      (interpAt R (L.fn f) (L.unintTargs f)))) := by
  simp only [unintsBy]
  cases hq : L.υ.find? (·.2 == c) with
  | none => exact absurd (List.find?_eq_none.mp hq _ h) (by simp)
  | some q =>
    obtain rfl : q = (f, c) := eq_of_nodup_map hn (List.mem_of_find?_eq_some hq) h
      (by simpa using List.find?_some hq)
    rfl

omit [FunTyping] [ByResults] in
theorem interpClosure_clo (T : Ty) (ps : List Id) (b : Expr) :
    ∃ Ts, interpClosure T ps b = .ClosureV (interpParams ps Ts) b (.Env [] []) := ⟨_, rfl⟩

omit [FunTyping] [ByResults] in
/-- The applications of the closure of an interpretation are those of its closure at a type. -/
theorem fapply_interpClo {P : Program} (n : Int) (T : Ty) (f : Id) (θ : List Ty) (ps : List Id) (pts : List Ty)
    (rt : Ty) (b : Expr) (vs : List Value) :
    fapply noGraph O P n (interpClo (.Interpretation f θ ps pts rt b)) vs =
      fapply noGraph O P n (interpClosure T ps b) vs := by
  simp only [interpClo, interpClosure]
  rw [fapplyA_closure, fapplyA_closure]
  simp only [param_ids_interpParams]

/-- The interpretation of an uninterpreted function that the link names an instance of is a function value of
the type of its dispatcher, which has a code there. -/
theorem interp_codeTy [PerLink O R L] [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hU : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {f c g : Id} (hc : (f, c) ∈ L.υ)
    (hg : L.ψ.lookup f = some g) {i : Interpretation}
    (hi : lookup_interpretation R.interps (L.fn f) (L.unintTargs f) = .Ok i)
    (hlo : R.loose (interpTy R (L.fn f) (L.unintTargs f)) = false) :
    ∃ T ps pts rt b, i = .Interpretation (L.fn f) (L.unintTargs f) ps pts rt b ∧
      interpAt R (L.fn f) (L.unintTargs f) = interpClosure T ps b ∧
      erase (interpTy R (L.fn f) (L.unintTargs f)) = erase (L.dTy R g) ∧
      (∀ E, O.has_type R.program (.Env [] E) (interpClosure T ps b) (erase (L.dTy R g)) = true) ∧
      CodeTy O R L g (interpClosure T ps b) := by
  obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -⟩ := (unintsCheck_spec hU).2 _ _ hc
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = L.fn f := by simpa using List.find?_some hfd
  subst hff
  have hlen : tps.length = (L.unintTargs f).length ∧
      L.xTy R f = some (plainTy (tyAt (tps.zip (L.unintTargs f)) T)) := by
    rcases hθs : L.θs.lookup f with _ | θ'
    · obtain ⟨rfl, hfn⟩ := htp0 hθs
      rw [hfn] at hfd
      simp only [Link.unintTargs, hθs, Option.getD_none]
      exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
    · obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
      simp only [Link.unintTargs, hθs, Option.getD_some]
      exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
  obtain ⟨hmi, ps, pts, rt, b, rfl⟩ := lookup_interpretation_mem hi
  have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
  have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
  have hw : interpAt R (L.fn f) (L.unintTargs f) =
      interpClosure (tyAt (tps.zip (L.unintTargs f)) T) ps b := by
    simp only [interpAt, hi, hty, htps]
  have hfT := (hit.2.2 (L.fn f) tps T hfm _ ps _ _ b hmi hlen.1).1
  have hht := (hit.2.2 (L.fn f) tps T hfm _ ps _ _ b hmi hlen.1).2.1
  obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
  rw [hlen.2] at hxT
  have happ : L.appTy R g = some (plainTy (tyAt (tps.zip (L.unintTargs f)) T)) := hgT.trans hxT.symm
  have hdT : erase (interpTy R (L.fn f) (L.unintTargs f)) = erase (L.dTy R g) := by
    rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
  have hfn : isFnTy (tyAt (tps.zip (L.unintTargs f)) T) = true := by
    rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
  have hE : ∀ E, O.has_type R.program (.Env [] E) (interpClosure (tyAt (tps.zip (L.unintTargs f)) T) ps b)
      (erase (L.dTy R g)) = true := fun E => by
    rw [Link.dTy, happ, Option.getD_some, erase_plainTy]
    exact has_type_erase_isFn hO hTW hfn (fnOk_spec htot
      (by rw [← hlo]; simp only [interpTy, htps, hty])) hht E
  refine ⟨_, ps, pts, rt, b, rfl, hw, hdT, hE, codeTy_of_typed happ (funTyped_plain hO hfT) fun _ E => ?_⟩
  have := hE E
  rwa [Link.dTy, happ, Option.getD_some] at this

omit [FunTyping] [ByResults] in
/-- Where the graph of the input answers the closure of an interpretation by its results, the calls of the
uninterpreted function are the applications of its closure at any type. -/
theorem unintEvalAt_class {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop} {f f' : Id}
    {θ θ' : List Ty} {ps : List Id} {pts : List Ty} {rt : Ty} {b : Expr} {T : Ty}
    (hi : lookup_interpretation R.interps f θ = .Ok (.Interpretation f' θ' ps pts rt b))
    (h1 : F (interpClo (.Interpretation f' θ' ps pts rt b))) (h2 : F (interpClosure T ps b)) (n : Int)
    (vs : List Value) :
    unintEvalAt (classGraph O R.program ch A F) O R.program n f θ vs =
      fapply (classGraph O R.program ch A F) O R.program n (interpClosure T ps b) vs := by
  have hu : (classGraph O R.program ch A F).unint f θ =
      resultApps O R.program F (interpClo (.Interpretation f' θ' ps pts rt b)) := by
    simp only [classGraph, resultUnints, InputRead.program, Inox.Quotient.interps, hi]
  have ha : (classGraph O R.program ch A F).app (interpClosure T ps b) =
      resultApps O R.program F (interpClosure T ps b) := rfl
  have e : resultApps O R.program F (interpClo (.Interpretation f' θ' ps pts rt b)) =
      resultApps O R.program F (interpClosure T ps b) := by
    classical
    rw [Inox.Quotient.resultApps_some h1, Inox.Quotient.resultApps_some h2]
    have key : ∀ {g g' : List Value → Int → Result Value}, g = g' →
        (fun vs => if h : ∃ v n, g vs n = Result.Ok v then Result.Ok h.choose else Result.OutOfFuel) =
          fun vs => if h : ∃ v n, g' vs n = Result.Ok v then Result.Ok h.choose else Result.OutOfFuel :=
      fun h => h ▸ rfl
    exact congrArg some (key (funext fun vs => funext fun n => fapply_interpClo n T f' θ' ps pts rt b vs))
  rw [Inox.Quotient.resultApps_some h2] at ha e
  rw [e] at hu
  obtain ⟨Ts, hT⟩ := interpClosure_clo T ps b
  generalize interpClosure T ps b = w at hT hu ha ⊢
  subst hT
  rw [unintEvalAt, fapplyA, hu, ha]

omit [FunTyping] [ByResults] in
/-- An uninterpreted function whose call has a value has an interpretation, whatever interpretations the graph
of the input answers. -/
theorem unintEvalAt_class_ok {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop} {f : Id}
    {θ : List Ty} {n : Int} {vs : List Value} {v : Value}
    (hv : unintEvalAt (classGraph O R.program ch A F) O R.program n f θ vs = .Ok v) :
    ∃ i, lookup_interpretation R.interps f θ = .Ok i := by
  cases hi : lookup_interpretation R.interps f θ with
  | Ok i => exact ⟨i, rfl⟩
  | _ =>
    simp only [unintEvalAt, classGraph, resultUnints, InputRead.program, Inox.Quotient.interps, hi] at hv
    split at hv <;> cases hv

omit [FunTyping] [ByResults] in
/-- A call of an uninterpreted function in the semantics is an application of the closure of its
interpretation. -/
theorem unintSem_apply {f f' : Id} {θ' : List Ty} {ps : List Id} {pts : List Ty} {rt : Ty} {b : Expr} {T : Ty}
    (hi : lookup_interpretation R.interps f [] = .Ok (.Interpretation f' θ' ps pts rt b)) {n : Int}
    {vs : List Value} {v : Value} (hv : unintSem O R.program n f vs = .Ok v) :
    apply O R.program true n (interpClosure T ps b) vs = .Ok v := by
  simp only [unintSem, InputRead.program, hi] at hv
  split at hv
  · cases hv
  next hn =>
  split at hv
  · next bs hbs =>
    obtain ⟨Ts, hT⟩ := interpClosure_clo T ps b
    rw [hT, apply]
    simp only [hn, dite_false, param_ids_interpParams, hbs, append_env_nil]
    exact hv
  · cases hv
  · cases hv

/-- **The graph `unintsBy` gives what the lowering of the calls of uninterpreted functions asks** (`UnintLow`),
where the graph of the input answers their interpretations by their results and, under partial functions,
the link names no instances at type arguments, which may have no interpretation. -/
theorem unintLow_of [PerLink O R L] [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hU : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {C : Codes} (hC : C.code = (codesT O R.program cd).code)
    {Cd : Vals} {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop}
    (hlo : ∀ p ∈ L.υ, R.loose (interpTy R (L.fn p.1) (L.unintTargs p.1)) = false ∧
      (R.total = true ∨ L.θs.lookup p.1 = none))
    (hF : ∀ f c g i, (f, c) ∈ L.υ → L.ψ.lookup f = some g →
      lookup_interpretation R.interps (L.fn f) (L.unintTargs f) = .Ok i → ∀ w,
      (∀ n vs, fapply noGraph O R.program n (interpClo i) vs = fapply noGraph O R.program n w vs) →
      erase (interpTy R (L.fn f) (L.unintTargs f)) = erase (L.dTy R g) →
      (∀ E, O.has_type R.program (.Env [] E) w (erase (L.dTy R g)) = true) → CodeTy O R L g w →
      Cd.code g w ∧ F w ∧ F (interpClo i))
    (hG : ∀ f c, (f, c) ∈ L.υ → G c = some fun _ => .Ok (.IntV (cd (interpTy R (L.fn f) (L.unintTargs f))
      (interpAt R (L.fn f) (L.unintTargs f))))) :
    UnintLow (linkCT O cd R L) (L.sig R) C Cd (classGraph O R.program ch A F) G O R.program := by
  intro f θ c g hu hp
  obtain ⟨n, hn, rfl, rfl, hc, hg⟩ := unintAt_key hu
  have hm := Inox.Lowered.mem_of_lookup hc
  obtain ⟨i, hi⟩ : ∃ i, lookup_interpretation R.interps (L.fn n) (L.unintTargs n) = .Ok i := by
    rcases hp with hp | ⟨_, _, _, h⟩ | ⟨h0, m, vs, r, h⟩
    · have hθ := (hlo _ hm).2.resolve_left (by
        intro h; simp [partialFns, InputRead.program, h] at hp)
      obtain ⟨⟨f', tps, T0, hfd, htp0, -⟩, -⟩ := (unintsCheck_spec hU).2 _ _ hm
      obtain ⟨rfl, -⟩ := htp0 hθ
      have hff : f' = L.fn n := by simpa using List.find?_some hfd
      subst hff
      obtain ⟨ps0, _, _, b0, hmi0⟩ := hit.2.1 _ _ (List.mem_of_find?_eq_some hfd)
      simp only [Link.unintTargs, hθ, Option.getD_none]
      exact lookup_interpretation_some hmi0
    · exact unintEvalAt_class_ok h
    · rw [h0]
      cases hi : lookup_interpretation R.interps (L.fn n) [] with
      | Ok i => exact ⟨i, rfl⟩
      | _ =>
        simp only [unintSem, InputRead.program, hi] at h
        split at h <;> cases h
  obtain ⟨T, ps, pts, rt, b, rfl, hw, hdT, hE, hcd⟩ := interp_codeTy hO hTW hit hU hψ hm hg hi (hlo _ hm).1
  obtain ⟨h1, h2, h3⟩ := hF _ _ _ _ hm hg hi _ (fun m vs => fapply_interpClo m T _ _ _ _ _ _ vs) hdT hE hcd
  obtain ⟨B0, hB0, hb0⟩ := codesT_code (O := O) (P := R.program) cd (interpTy R (L.fn n) (L.unintTargs n))
    (interpClosure T ps b)
  obtain ⟨B, hB, hb⟩ := codesAt_mk (CT := linkCT O cd R L) (h := g) (C := C)
    (show C.code _ = _ by rw [hC]; exact hB0) hb0 (linkCT_ct hdT _)
  refine ⟨_, _, B, _, h1, hB, hb, by rw [hG _ _ hm, hw], rfl, fun m vs r h => ?_, fun m vs h => ?_, fun h0 m vs r h => ?_⟩
  · rw [← h, unintEvalAt_class hi h3 h2]
  · rw [← h, unintEvalAt_class hi h3 h2]
  · rw [h0] at hi
    exact ⟨m, unintSem_apply hi h⟩

end Inox.Joined
