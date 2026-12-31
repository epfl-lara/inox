/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Table
import all Inox.Semantics

@[expose] public section


/-!
# A check that decides whether a program meets the conditions

`Decls.check` decides what the derivation of the assumption on quotients asks of a program and of
constraints, but for the laws: the bodies of the declared functions and the constraints have the
types that `J` gives them (`infer`), the sorts whose values are compared hold values that are, the
read functions are only used to read, and the invariants of the representations that are built with a
law, and of the values that templates build, are answered. Those of the other values that are built
have bodies of a declared type, and may be unfolded instead (`Decls.invSig`).

What stays to prove is the laws of the equivalences, of the members and of the constructors
(`Decls.Laws`), which Stainless proves of the program, and the discipline of the function values.
`assumption_of_check` gives the assumption from these.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

theorem length_interpParams : ∀ (ps : List Id) (Ts : List Ty),
    (Inox.Joined.interpParams ps Ts).length = ps.length
  | [], _ => by simp [Inox.Joined.interpParams]
  | _ :: ps, [] => by simp [Inox.Joined.interpParams, length_interpParams ps []]
  | _ :: ps, _ :: Ts => by simp [Inox.Joined.interpParams, length_interpParams ps Ts]

section
variable (P : Program) (dc : Decls)

/-- The type arguments of the functions that are answered. -/
def Decls.A (f : Id) : Option (List Ty) := (dc.ans.find? fun p => p.1 == f).map (·.2)

/-- `e` has the type `U`, by the table of `σ`. -/
def Decls.has (σ : List Param) (Γ : List (Id × ST)) (e : Expr) (U : ST) : Bool :=
  match infer (dc.table P σ) Γ U.isRep e with
  | some T => coe (dc.table P σ) T U
  | none => false

/-- The body of a function has the declared type, unless it has it by a law. A function with a law is
answered, or reads no representation where no function that it calls is answered (`heldByB`). -/
def Decls.sigOk (s : Sig) : Bool :=
  (readB P s.f).isNone &&
    (match dc.A s.f with | some θ => tysBeq s.θ θ | none => !s.law || heldByB P dc.A s.f) &&
    (s.law || match lookup_fun (funs P) s.f with
      | .Ok (.FunDef _ xs params _ _ body) => s.Ts.length == params.length &&
          dc.has P (zip_params xs s.θ) (params.zip s.Ts) body s.U
      | _ => true)

/-- The candidates `cs` of types of bodies that check (`sigOk`) along with each other and the
declarations of `dc`, within `n` rounds: each round drops those that don't. What it keeps have no law,
so they ask for no law of their functions (`laws_of_entries`), and `Decls.check` checks them again. -/
def Decls.bodySigs : Nat → List Sig → List Sig
  | 0, _ => []
  | n + 1, cs =>
    let d := { dc with sigs := dc.sigs ++ cs }
    let ks := cs.filter fun s => !s.law && d.sigOk P s
    if ks.length == cs.length then ks else Decls.bodySigs n ks

theorem Decls.mem_bodySigs : ∀ {n : Nat} {cs : List Sig} {s : Sig}, s ∈ dc.bodySigs P n cs →
    s ∈ cs ∧ s.law = false
  | 0, _, _, h => by simp [Decls.bodySigs] at h
  | n + 1, cs, s, h => by
    simp only [Decls.bodySigs] at h
    split at h
    · obtain ⟨hm, hk⟩ := List.mem_filter.1 h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
      exact ⟨hm, hk.1⟩
    · obtain ⟨hm, hk⟩ := Decls.mem_bodySigs h
      exact ⟨(List.mem_filter.1 hm).1, hk⟩

/-- Lists of `k` types of `ts`. -/
def tyTuples (ts : List Ty) : Nat → List (List Ty)
  | 0 => [[]]
  | k + 1 => (tyTuples ts k).flatMap fun θ => ts.map fun t => θ ++ [t]

/-- The candidate types of the bodies of the functions of a program at type arguments of `ts`: the
erased types of their parameters and of their results, as the check types the variables (`stT`). -/
def bodyCands (E : Bool → Id → Bool) (ts : List Ty) : List FunDef → List Sig
  | [] => []
  | .FunDef f xs _ pts r _ :: fs =>
    (tyTuples ts xs.length).map (fun θ =>
      ⟨f, θ, (subst_types (zip_params xs θ) pts).map (fun t => stT E (erase t)),
        stT E (erase (subst_type (zip_params xs θ) r)), false⟩) ++ bodyCands E ts fs

/-- The interpretation of an uninterpreted function has the declared type, where function values are applied. -/
def Decls.intOk (p : Id × List Ty × List ST × ST) : Bool :=
  !dc.opq && tysBeq p.2.1 p.2.1 && (interps P).all fun
    | .Interpretation f θ params _ _ body => !(p.1 == f && tysBeq p.2.1 θ) ||
        (p.2.2.1.length == params.length && dc.has P [] (params.zip p.2.2.1) body p.2.2.2)

/-- The invariant of the constructor is answered at the type arguments, or reads no representation
where no function that it calls is answered (`heldByB`). -/
def Decls.invOk (c : Id) (θ : List Ty) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s _) =>
    match lookup_sort (sorts P) s with
    | .Ok (.Sort _ _ (some i) _) =>
      match dc.A i with
      | some θ' => tysBeq (erase_all θ') θ
      | none => heldByB P dc.A i
    | _ => true
  | _ => true

/-- The invariant of the constructor has a body of a declared type, at the type arguments, that is a
truth of the values of the sort, whose invariant may not hold. The sort has no equivalence, and its
fields are of types that the check accepts. Such an invariant need not be answered. -/
def Decls.invSig (c : Id) (θ : List Ty) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s _) =>
    (sort_equality P c).isNone && (dc.ft P c θ).isSome &&
    (match fieldTysB P c θ with
      | some ts => ts.all (okB dc.E dc.data)
      | none => false) &&
    match lookup_sort (sorts P) s with
    | .Ok (.Sort _ _ (some i) _) => (lookup_fun (funs P) i matches .Ok _) && dc.sigs.any fun p =>
      p.f == i && tysBeq p.θ θ && !p.law && ST.sameL p.Ts [.raw s θ] && isTruthy (some p.U)
    | _ => true
  | _ => false

/-- The sorts whose values are compared hold values that are, and quotients one representation. -/
def Decls.ctorOk (c : Id) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s fs) =>
    (!dc.E true s || cmpA dc.E true (param_types fs)) &&
    (!dc.E false s || (sort_equality P c).isSome || cmpA dc.E false (param_types fs)) &&
    ((sort_equality P c).isNone || fs.length == 1)
  | _ => true

/-- The values of a sort that aren't compared are of types that the check accepts. -/
def Decls.dataOk (p : Id × List Ty) : Bool :=
  tysBeq p.2 p.2 && allCtors P p.1 fun c => match fieldTysB P c p.2 with
    | some ts => (sort_equality P c).isNone && ts.all (okB dc.E dc.data)
    | none => true

/-- The sorts that quantifiers range over have no invariant and fields of data. -/
def Decls.detOk (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c => match lookup_ctor (ctors P) c with
    | .Ok (.Constructor _ s fs) =>
      (match lookup_sort (sorts P) s with
        | .Ok (.Sort _ _ inv _) => inv.isNone
        | _ => true) && simpleA (param_types fs) &&
        match fieldTysB P c p.2 with
          | some ts => detBs (inList dc.det) ts
          | none => true
    | _ => true

/-- A function that is answered has a body of a declared type, on values of its parameters. -/
def Decls.ansOk (p : Id × List Ty) : Bool :=
  (readB P p.1).isNone && match lookup_fun (funs P) p.1 with
    | .Ok (.FunDef _ xs _ ptypes _ _) =>
      let ts := erase_all (subst_types (zip_params xs p.2) ptypes)
      xs.length == p.2.length && ts.all (okB dc.E dc.data) &&
        dc.sigs.any fun s => s.f == p.1 && tysBeq s.θ p.2 && !s.law && ST.sameL s.Ts (stA dc.E ts) &&
          s.U.plain
    | _ => false

/-- The program and the constraints `qs` on the variables `vars` meet the conditions. -/
def Decls.check (vars : List (Id × Ty)) (qs : List Expr) : Bool :=
  (dc.ans.isEmpty || (ctors P).any fun k => (sort_equality P (ctorId k)).isSome) &&
  dc.cmpS.all (dc.cmp.contains ·) && (ctors P).all (fun k => dc.ctorOk P (ctorId k)) &&
  dc.data.all (dc.dataOk P) && dc.det.all (dc.detOk P) && dc.sigs.all (dc.sigOk P) && dc.ints.all (dc.intOk P) &&
  dc.claws.all (fun p => dc.invOk P p.1 p.2.1) && dc.cons.all (fun p => dc.invOk P p.1 p.2) &&
  dc.ans.all (dc.ansOk P) && vars.all (fun p => okB dc.E dc.data (erase p.2)) &&
  qs.all fun q => isTruthy (infer (dc.table P [])
    (vars.map fun p => (p.1, stT dc.E (erase p.2))) false q)

/-- What a program that is checked must satisfy: the laws of the functions, of the constructors and
of the templates that are declared, and that the declared plain types are of representations. -/
structure Decls.Laws (O : Oracle) (Rep : Id → List Ty → Value → Prop) : Prop where
  funs : LawRel (dc.rules P O) O P Rep (SameTys O)
  funsDef : LawDef (dc.rules P O) O P Rep (SameTys O)
  ctors : CtorRel (dc.rules P O) O P Rep (SameTys O)
  ctorsDef : CtorDef (dc.rules P O) O P Rep (SameTys O)
  exps : ∀ {t Ts U}, (t, Ts, U) ∈ dc.exps → ExpLaw (dc.rules P O) O P Rep (SameTys O) t Ts U
  reps : ∀ {g θ T x y}, (g, θ, T) ∈ dc.reps → R (dc.rules P O) O P Rep (SameTys O) T x y →
    RepR O P Rep g θ x y
  /-- The representations are those of equivalences of the program. -/
  sort : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality P c = some f
  /-- The representations are of the types that the program declares for them. -/
  mayRep : ∀ f θ v, Rep f θ v → mayRep P v = true
  /-- Where quantifiers range over the sorts that are compared, these have fields of such types and
  invariants that the typing determines. -/
  detq : dc.detq = true → DetFields O P (fun s ts => dc.E true s && cmpA dc.E true ts) ∧
    InvDet O P (fun s ts => dc.E true s && cmpA dc.E true ts) := by exact nofun

/-- What the function values `dc.fn`, which are related to themselves whatever their code, must
satisfy: they are among those that the graph answers, `F`, and have related results on related
arguments. Those of `F` are answered as their class. -/
structure Decls.Fns (O : Oracle) (Rep : Id → List Ty → Value → Prop) (F : Value → Prop) : Prop where
  ans : ∀ {Ts U f}, dc.fn Ts U f → F f
  res : ∀ {Ts U f vs vs' n v}, dc.fn Ts U f → RL (dc.rules P O) O P Rep (SameTys O) Ts vs vs' →
    fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
      R (dc.rules P O) O P Rep (SameTys O) U v w
  cls : (dc.rules P O).Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w
  /-- The function values that are answered are closures, and where there are any the check takes applications. -/
  clo : (∃ v, F v) → dc.opq = false ∧ ∀ v, F v → ∃ ps b e, v = .ClosureV ps b e
  /-- The interpretations of the uninterpreted functions of `uint` are of `fn`. -/
  unint : HasQuotients P → ∀ {f θ Ts U i}, dc.uint f θ = some (Ts, U) → lookup_interpretation (interps P) f θ = .Ok i →
    dc.opq = false ∧ dc.fn Ts U (Inox.Joined.interpClo i)

theorem Decls.Fns.none {O : Oracle} {Rep : Id → List Ty → Value → Prop}
    (h : dc.fn = fun _ _ _ => False) (hu : dc.uint = fun _ _ => none) : dc.Fns P O Rep fun _ => False where
  ans := by simp [h]
  res := by simp [h]
  cls _ _ _ _ := id
  clo h := h.elim fun _ h => h.elim
  unint := by simp [hu]

end

section
variable {P : Program} {dc : Decls} {O : Oracle}

theorem A_mem {f : Id} {θ : List Ty} (h : dc.A f = some θ) : (f, θ) ∈ dc.ans := by
  simp only [Decls.A, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, η⟩, h, rfl⟩ := h
  have := List.find?_some h
  simp only [beq_iff_eq] at this
  subst this
  exact List.mem_of_find?_eq_some h

section
variable (hO : O.Sound)
include hO

theorem has_ok {xs : List Id} {θ : List Ty} {tys : List TypeBinding} {Γ : List (Id × ST)}
    {e : Expr} {U : ST} (hs : SameTys O tys (bind_types xs θ []))
    (h : dc.has P (zip_params xs θ) Γ e U = true) : J (dc.rules P O) O P tys Γ e U := by
  unfold Decls.has at h
  split at h
  · next hi =>
    have hK := table_sound (P := P) (dc := dc) hO hs
    exact coe_sound hK h (infer_sound hK _ _ _ hi)
  · cases h

theorem body_ok (h : ∀ s ∈ dc.sigs, dc.sigOk P s = true) {f : Id} {tys : List TypeBinding}
    {Ts : List ST} {U : ST} {g : Id} {tparams params : List Id} {ptypes : List Ty} {r : Ty}
    {body : Expr} (hB : (dc.rules P O).Body f tys Ts U)
    (hf : lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body)) :
    Ts.length = params.length ∧ J (dc.rules P O) O P tys (params.zip Ts) body U := by
  obtain ⟨s, hm, rfl, rfl, rfl, hl, hs⟩ := hB
  have := h s hm
  simp only [Decls.sigOk, hl, hf, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  simp only [tparamsOf, hf] at hs
  exact ⟨this.2.1, has_ok hO hs this.2.2⟩

omit hO in
theorem lookup_interpretation_mem {f g : Id} {θ ts : List Ty} {params : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} : ∀ {is : List Interpretation}, lookup_interpretation is f θ =
      .Ok (.Interpretation g ts params pts r body) → .Interpretation f θ params pts r body ∈ is
  | [], h => by simp [lookup_interpretation] at h
  | .Interpretation g' us ps _ _ b :: is, h => by
    simp only [lookup_interpretation] at h
    split at h
    · next e => cases h; rw [e.1, e.2]; exact .head _
    · exact .tail _ (lookup_interpretation_mem h)

theorem int_ok (h : ∀ p ∈ dc.ints, dc.intOk P p = true) {f : Id} {θ : List Ty}
    {Ts : List ST} {U : ST} {g : Id} {ts : List Ty} {params : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hB : (f, θ, Ts, U) ∈ dc.ints)
    (hf : lookup_interpretation (interps P) f θ = .Ok (.Interpretation g ts params pts r body)) :
    dc.opq = false ∧ Ts.length = params.length ∧ J (dc.rules P O) O P [] (params.zip Ts) body U := by
  have := h _ hB
  simp only [Decls.intOk, Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨h0, h1⟩, h2⟩ := this
  have := List.all_eq_true.1 h2 _ (lookup_interpretation_mem hf)
  simp only [h1, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at this
  exact ⟨h0, this.1, has_ok (xs := []) (θ := []) hO (.refl _) this.2⟩

theorem inv_ok {c : Id} {θ : List Ty} (h : dc.invOk P c θ = true) {k s : Id} {fs : List Param}
    {n : Id} {tparams : List Id} {i : Id} {eq : Option Id}
    (hk : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort n tparams (some i) eq)) :
    (∃ θ', dc.A i = some θ' ∧ tag O [] θ' = θ) ∨ HeldBy P dc.A i := by
  simp only [Decls.invOk, hk, hs] at h
  split at h
  · next θ' hA => exact .inl ⟨θ', hA, by rw [tag, resolveAll_nil hO.toSoundRest, tysBeq_eq _ _ h]⟩
  · exact .inr (heldByB_sound h)

omit hO in
theorem inst_ok (h : ∀ s ∈ dc.sigs, dc.sigOk P s = true) {law : Bool} {f : Id} {θ : List Ty}
    {g : Id} {tparams params : List Id} {ptypes : List Ty} {r : Ty} {body : Expr}
    {tys : List TypeBinding} {Ts : List ST} {U : ST} (hA : dc.A f = some θ)
    (hf : lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body))
    (hB : dc.Has P O law f tys Ts U) : SameTys O tys (bind_types tparams θ []) ∧
      dc.Has P O law f (bind_types tparams θ []) Ts U := by
  obtain ⟨s, hm, rfl, h1, h2, hl, hs⟩ := hB
  have := h s hm
  simp only [Decls.sigOk, hA, Bool.and_eq_true] at this
  cases tysBeq_eq _ _ this.1.2
  have e : tparamsOf P s.f = tparams := by simp [tparamsOf, hf]
  rw [e] at hs
  exact ⟨hs, s, hm, rfl, h1, h2, hl, e.symm ▸ .refl _⟩

/-- The program meets what is asked of its functions and constructors. -/
theorem checked_of_check {P0 : Program} (hT : O.TypingWF P0) {Rep : Id → List Ty → Value → Prop}
    (hB : ∀ {tys bs ps xs}, simpleA (resolveA tys (param_types ps)) = true →
      (∀ t ∈ resolveA tys (param_types ps), bndB dc.E dc.data dc.detV dc.qfn t = true) →
      (O.WFC (.params_have_types P (.Env tys bs) xs ps) →
        O.params_have_types P (.Env tys bs) xs ps = true) →
      Near (dc.rules P O) O P Rep (SameTys O) (stA dc.E (resolveA tys (param_types ps))) xs)
    (hL : dc.Laws P O Rep) {F : Value → Prop} (hF : dc.Fns P O Rep F) (hQ : HasQuotients P)
    (h1 : ∀ s ∈ dc.sigs, dc.sigOk P s = true) (h2 : ∀ p ∈ dc.ints, dc.intOk P p = true)
    (h3 : ∀ p ∈ dc.claws, dc.invOk P p.1 p.2.1 = true)
    (h4 : ∀ p ∈ dc.cons, dc.invOk P p.1 p.2 = true) (h5 : ∀ p ∈ dc.ans, dc.ansOk P p = true) :
    Checked (dc.rules P O) O P Rep (SameTys O) dc.A F where
  ok := {
    rept := hL.reps
    tag := fun h => h.tag hO _
    bind := fun h => h.bind hO _ _
    body := fun h hf => body_ok hO h1 h hf
    interp := fun {f θ Ts U i} h hf => by
      rcases h with h | h
      · obtain ⟨g, ts, params, pts, r, body⟩ := i
        obtain ⟨h0, h1, h2⟩ := int_ok hO h2 h hf
        refine ⟨by simp [Decls.rules, h0], .clo [] (fun _ => .prop) ?_ ?_ (.refl _) rfl ?_ ?_ ?_⟩
        · rw [length_interpParams]; exact h1
        · rw [Inox.Joined.param_ids_interpParams, List.append_nil]; exact h2
        all_goals simp [look]
      · obtain ⟨h0, h1⟩ := hF.unint hQ h hf
        exact ⟨by simp [Decls.rules, h0], .opq (.inr h1)⟩
    total := fun h => h.1
    bnd := fun {tys Γ ps Ts tys' vs vs' xs} h ht _ => by
      have e := ht.all hO (param_types ps)
      simp only [Decls.rules, Intended.soundRest_resolve_all_eq hO.toSoundRest] at h e
      obtain ⟨-, h1, h2, rfl⟩ := h
      have q := sq_bound (P := P) (vs := sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vs))
        (vs' := sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vs')) (xs := xs) h1 e
      exact ⟨⟨fun ⟨β, d⟩ => ⟨β, d.inv hT.rhs_sq q⟩,
        fun ⟨β, d⟩ => ⟨β, d.inv hT.rhs_sq (QEquiv.sq_equivalence.symm q)⟩⟩,
        hT.respecting _ _ q, hB h1 h2⟩
    ext := False.elim
    exp := fun h => hL.exps h.1
    expSel := fun h s hs => not_isRep_of_sels h.2 hs }
  refl := .refl
  eucl := .eucl
  lawRel := hL.funs
  lawDef := hL.funsDef
  ctorRel := hL.ctors
  ctorDef := hL.ctorsDef
  sort := hL.sort
  fnAns _ := hF.ans
  fnRes _ := hF.res
  fnClass := hF.cls
  fnClo h := ⟨by simp [Decls.rules, (hF.clo h).1], fun h' => (hF.clo h).2 _ (hF.ans h'), hL.mayRep⟩
  inv hc hk hs := by
    rcases hc with ⟨_, _, h⟩ | h
    · exact inv_ok hO (h3 _ h) hk hs
    · exact inv_ok hO (h4 _ h) hk hs
  noRead := by
    intro f sel hr
    rw [← readB_eq] at hr
    have no : ∀ law tys Ts U, ¬ dc.Has P O law f tys Ts U := by
      rintro law tys Ts U ⟨s, hm, rfl, -⟩
      have := h1 s hm
      simp [Decls.sigOk, hr] at this
    refine ⟨?_, fun tys Ts U => ⟨no _ _ _ _, no _ _ _ _⟩⟩
    cases hA : dc.A f with
    | none => rfl
    | some θ =>
      have := h5 _ (A_mem hA)
      simp [Decls.ansOk, hr] at this
  answered := by
    rintro f tys Ts U ⟨s, hm, rfl, -, -, hl, -⟩
    have := h1 s hm
    cases hA : dc.A s.f with
    | some θ => exact .inl (by simp)
    | none =>
      simp only [Decls.sigOk, hA, hl, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
      exact .inr (heldByB_sound this.1.2)
  inst hA hf := ⟨inst_ok h1 hA hf, inst_ok h1 hA hf⟩

end

theorem sortsCmp_ok (h1 : ∀ s ∈ dc.cmpS, dc.cmp.contains s = true)
    (h2 : ∀ k ∈ ctors P, dc.ctorOk P (ctorId k) = true) : SortsCmp dc.E P := by
  have key : ∀ {c c' s fields}, lookup_ctor (ctors P) c = .Ok (.Constructor c' s fields) →
      _ := fun {c c' s fields} hk => by
    obtain ⟨h3, h4⟩ := lookup_ctor_spec hk
    have := h2 _ h3
    rw [h4] at this
    simp only [Decls.ctorOk, hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at this
    exact this
  cases P with
  | Program fs cs ss is eqm ft =>
  refine .of_ctors (fun s h => ?_) (fun b c c' s fields hk hb hq => ?_)
    fun c c' s fields f hk he => ?_
  · simp only [Decls.E, ite_true] at h
    simpa [Decls.E] using h1 s (by simpa using h)
  · obtain ⟨⟨h3, h4⟩, -⟩ := key hk
    cases b with
    | true => exact h3.resolve_left (by simp [hb])
    | false =>
      refine h4.resolve_left ?_
      rw [hq.resolve_left (by simp)]; simp [hb]
  · obtain ⟨-, h3⟩ := key hk
    rw [he] at h3
    simpa using h3

theorem dataOk_beq {p : Id × List Ty} (h : dc.dataOk P p = true) : tysBeq p.2 p.2 = true := by
  simp only [Decls.dataOk, Bool.and_eq_true] at h; exact h.1

theorem sortsOk_ok (h : ∀ p ∈ dc.data, dc.dataOk P p = true) :
    SortsOk dc.E P fun s ts => (s, ts) ∈ dc.data := by
  intro c s θ ts hc hW hf
  have h' := h _ hW
  simp only [Decls.dataOk, Bool.and_eq_true] at h'
  have := allCtors_ok h'.2 hc
  simp only [fieldTysB_eq, hf, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact ⟨this.1, fun t ht => okB_ok (List.all_eq_true.1 this.2 t ht)⟩

theorem detSorts_ok (h : ∀ p ∈ dc.det, dc.detOk P p = true) : DetSorts P (inList dc.det) := by
  intro s θ c k fs hm hk
  have hc : ctorSort P c = some s := by
    cases P; simp only [ctors] at hk; simp only [ctorSort, hk]
  have := allCtors_ok (h _ (inList_mem hm)) hc
  simp only [hk, Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨fun n xs inv eq hl => ?_, h2, fun ts hf => ?_⟩
  · simpa [hl] using h1
  · simpa [fieldTysB_eq, hf] using h3

/-- The sorts whose typing is determined (`Decls.detV`) have fields of such types and invariants that the
typing determines. -/
theorem detV_ok {O : Oracle} (h : ∀ p ∈ dc.det, dc.detOk P p = true)
    (hq : dc.detq = true → DetFields O P (fun s ts => dc.E true s && cmpA dc.E true ts) ∧
      InvDet O P (fun s ts => dc.E true s && cmpA dc.E true ts)) :
    DetFields O P dc.detV ∧ InvDet O P dc.detV := by
  have hd := detSorts_ok (P := P) h
  have l : ∀ s ts, inList dc.det s ts = true → dc.detV s ts = true := fun s ts h => by
    simp [Decls.detV, h]
  have r : dc.detq = true → ∀ s ts, (dc.E true s && cmpA dc.E true ts) = true → dc.detV s ts = true :=
    fun hq s ts h => by simp only [Decls.detV, hq, h, Bool.true_and, Bool.or_true]
  refine ⟨fun s θ c k fs hs hc => ?_, fun {s θ c k fs n ys f eq xs args tys} hs hθ hc hl => ?_⟩
  · simp only [Decls.detV, Bool.or_eq_true, Bool.and_eq_true] at hs
    rcases hs with hs | ⟨hq', hs⟩
    · obtain ⟨-, h1, h2⟩ := hd s θ c k fs hs hc
      exact ⟨fun t m => FieldOk.simple (simpleA_mem h1 t m), fun ts e => detBs_mono l (h2 ts e)⟩
    · obtain ⟨h1, h2⟩ := (hq hq').1 s θ c k fs (by simp [hs]) hc
      exact ⟨h1, fun ts e => detBs_mono (r hq') (h2 ts e)⟩
  · simp only [Decls.detV, Bool.or_eq_true, Bool.and_eq_true] at hs
    rcases hs with hs | ⟨hq', hs⟩
    · exact DetSorts.inv hd hs hθ hc hl
    · exact (hq hq').2 (by simp [hs]) hθ hc hl

/-- A program that the check accepts meets what is asked of its functions and constructors, if the
laws that are declared hold, and the function values, where quantifiers range over them, are
of the classes of some that obey the discipline. -/
theorem checked_prog_classes {P0 : Program} {F : Value → Prop} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hD : dc.Laws P O Rep) (hF : dc.Fns P O Rep F)
    (hR : dc.qfn = true → ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O))
    (hQ : HasQuotients P) : Checked (dc.rules P O) O P Rep (SameTys O) dc.A F := by
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, c3⟩, c3'⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, -⟩, -⟩ := hc
  have hV := detV_ok c3' hD.detq
  exact checked_of_check hO hT (fun h1 h2 h3 => rl_bound hO hT hL hS (sortsCmp_ok c1 c2)
    (sortsOk_ok c3) hV.1 hV.2 rfl
    (fun c s θ ts hs hm h => by
      simp only [Decls.rules, ft_data hs hm (dataOk_beq (c3 _ hm)), fieldTysB_eq, h, Option.map_some])
    hQ hR h2 h1 h3) hD hF hQ c4 c5 c6 c7 c8

/-- A program that the check accepts meets what is asked of its functions and constructors, if the
laws that are declared hold. -/
theorem checked_prog {P0 : Program} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hD : dc.Laws P O Rep) (hR : ReadDiscipline dc.E (dc.rules P O) O P Rep (SameTys O))
    {F : Value → Prop} (hF : dc.Fns P O Rep F) (hQ : HasQuotients P) :
    Checked (dc.rules P O) O P Rep (SameTys O) dc.A F :=
  checked_prog_classes hc hO hT hL hS hD hF (fun _ => hR.classes) hQ

/-- The declared type of an invariant is one that it is checked to have, at type arguments that
resolve without refinements. -/
theorem invSig_ok (hO : O.Sound) {c : Id} {tps : List Ty} {tys : List TypeBinding}
    (h : dc.invSig P c (tag O tys tps) = true) (ht : O.resolve_all tys tps = tag O tys tps) :
    ∃ s ts, ctorSort P c = some s ∧ sort_equality P c = none ∧
      fieldTys P c (tag O tys tps) = some ts ∧ (∀ t ∈ ts, okB dc.E dc.data t = true) ∧
      dc.ft P c (tag O tys tps) = some (stA dc.E ts) ∧
      InvOk (dc.rules P O) P tys c tps (.raw s (tag O tys tps)) := by
  unfold Decls.invSig at h
  split at h
  case h_2 => cases h
  next k s fs hk =>
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h3
  case h_2 => cases h3
  next ts hts =>
  refine ⟨s, ts, by cases P; simp only [ctors] at hk; simp only [ctorSort, hk], h1,
    (fieldTysB_eq P c _).symm.trans hts, List.all_eq_true.1 h3, ?_, ?_⟩
  · unfold Decls.ft at h2 ⊢
    split at h2
    · cases h2
    · next hs => simp [hs, hts]
  · intro k' s' fs' n tparams i eq e1 e2
    rw [hk] at e1; cases e1
    simp only [e2, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h4
    obtain ⟨hf', p, hm, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := h4
    obtain ⟨V, hV, hT⟩ := truthy_of h9
    cases hV
    refine ⟨p.U, ?_, hT⟩
    cases hf : lookup_fun (funs P) p.f with
    | Ok d =>
      obtain ⟨g, tparams, params, ptypes, r, body⟩ := d
      refine ⟨g, tparams, params, ptypes, r, body, h5 ▸ hf,
        .inl ⟨p, hm, h5, ST.sameL_eq h8, rfl, h7, ?_⟩⟩
      rw [show tparamsOf P i = tparams by simp [tparamsOf, ← h5, hf]]
      exact sameTys_bind hO (by rw [ht, resolveAll_nil hO.toSoundRest, tysBeq_eq _ _ h6])
    | _ => simp [← h5, hf] at hf'

/-- What is constructed where the chosen members are read, in a program that the check accepts,
satisfies its invariant in the program, whether the graph answers the invariant or unfolds it. The
fields are of the erased types that are declared. -/
theorem inv_checked {P0 : Program} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hD : dc.Laws P O Rep) (hR : ReadDiscipline dc.E (dc.rules P O) O P Rep (SameTys O))
    {F : Value → Prop} (hF : dc.Fns P O Rep F) (hN : ¬ HasQuotients P → F = fun _ => False)
    {ch : Value → Value} (hch : Choice O P (fieldShapes P) Rep ch) {X : Asm}
    (hX : X.Le (asmC (classGraph O P ch dc.A F) O P)) {n : Int} {c : Id} {tps ts : List Ty}
    {tys : List TypeBinding} {bs : List Binding} {xs : List Value} {v : Value}
    (hv : fconstructA X (classGraph O P ch dc.A F) O P n (.Env tys bs) c tps xs = .Ok v)
    (hi : dc.invSig P c (tag O tys tps) = true) (ht : O.resolve_all tys tps = tag O tys tps)
    (hf : fieldTys P c (tag O tys tps) = some ts) (hl : xs.length = ts.length)
    (hx : ∀ p ∈ xs.zip ts, HasE O P p.2 p.1) (hst : ∀ p ∈ xs.zip ts, Stored O P p.2 p.1) :
    v = .ADTV c (tag O tys tps) xs ∧ InvHolds O P c (tag O tys tps) xs := by
  have hc' := hc
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  by_cases hQ : HasQuotients P
  · obtain ⟨s, ts', h1, h2, h3, h4, h5, h6⟩ := invSig_ok hO hi ht
    rw [hf] at h3; cases h3
    refine inv_unfolded hO hL (checked_prog hc' hO hT hL hS hD hR hF hQ) hch hX h6
      (r_raw h1 h2 h5 (.of (by rw [stA_length, hl]) (by rw [stA_length, hl])
        fun i T a b e1 e2 e3 => ?_)) hv
    rw [e2] at e3; cases e3
    obtain ⟨t, ht, rfl⟩ := stA_get e1
    have m : (a, t) ∈ xs.zip ts := mem_zip_iff.2 ⟨i, e2, ht⟩
    exact r_refl hO hL hS (sortsCmp_ok c1 c2) (sortsOk_ok c3) rfl (fun c s θ ts hs hm h => by
      simp only [Decls.rules, ft_data hs hm (dataOk_beq (c3 _ hm)), fieldTysB_eq, h, Option.map_some])
      hQ hR hT (hx (a, t) m) (hst (a, t) m) (okB_ok (h4 t (List.of_mem_zip (a := a) m).2))
  · have hA : dc.A = fun _ => none := by
      rcases Bool.or_eq_true _ _ ▸ c0 with h | h
      · funext f; simp [Decls.A, List.isEmpty_iff.1 h]
      · obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
        obtain ⟨g, h⟩ := Option.isSome_iff_exists.1 h
        exact absurd ⟨_, g, h⟩ hQ
    rw [hA, hN hQ, classGraph_of_noEq hQ] at hv hX
    exact ⟨fconstruct_eq hv, inv_self (fconstruct_ok hO hX hv)⟩

/-- `assumption_of_check_fns`, where the solver reads any choice `ch` of the members of the classes. -/
theorem assumption_of_check_fns_at {P0 : Program} {F I : Value → Prop} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} {ch : Value → Value} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : dc.Laws P O Rep) (hF : dc.Fns P O Rep F) (hN : ¬ HasQuotients P → F = fun _ => False)
    (hA : dc.qfn = true → ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O))
    (hR : ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O) I)
    (hch : HasQuotients P → Choice O P (fieldShapes P) Rep ch) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs F I (ch := ch) := by
  have hck := checked_prog_classes hc hO hT hL hS hD hF hA
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, c8⟩, c9⟩, c10⟩ := hc
  refine quotientAssumption_of_classes_at (D := dc.rules P O) (E := dc.E) (Te := SameTys O)
    (W := fun s ts => (s, ts) ∈ dc.data) hO hT hL hS hE hR (fun hn => ⟨?_, hN hn⟩)
    hck (sortsCmp_ok c1 c2) (sortsOk_ok c3) rfl
    (fun c s θ ts hs hm h => by
        simp only [Decls.rules, ft_data hs hm (dataOk_beq (c3 _ hm)), fieldTysB_eq, h, Option.map_some]) (fun _ _ h => h) ?_ (fun _ h => h) ?_ ?_ ?_ hch
  · rcases Bool.or_eq_true _ _ ▸ c0 with h | h
    · funext f; simp [Decls.A, List.isEmpty_iff.1 h]
    · obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
      obtain ⟨g, h⟩ := Option.isSome_iff_exists.1 h
      exact absurd ⟨_, g, h⟩ hn
  · intro c θ Ts hf T hm
    simp only [Decls.rules, Decls.ft] at hf
    split at hf
    · cases hf
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨ts, -, rfl⟩ := hf
    exact stA_plain ts T hm
  · intro f θ hA
    have := c8 _ (A_mem hA)
    simp only [Decls.ansOk, Bool.and_eq_true] at this
    obtain ⟨-, h⟩ := this
    split at h
    case h_2 => cases h
    next g xs params ptypes r body hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, s, hm, ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h
    have e : erase_all (resolveA (bind_types xs θ []) ptypes) =
        erase_all (subst_types (zip_params xs θ) ptypes) := by
      rw [← QEquiv.erase_subst_resolveA _ hO.toSoundRest, env_subst_closed hO.toSoundRest]
    refine ⟨g, xs, params, ptypes, r, body, s.U, hf, h1, fun t ht => okB_ok (h2 t (e ▸ ht)),
      ⟨s, hm, h3, ?_, rfl, h5, ?_⟩, ST.plain_ok h7⟩
    · rw [e]; exact ST.sameL_eq h6
    · simp only [tparamsOf, hf]
      rw [tysBeq_eq _ _ h4]; exact .refl _
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    rw [QEquiv.resolveT_nil]
    exact okB_ok (c9 p hp)
  · intro q hq
    obtain ⟨T, hT, h⟩ := truthy_of (c10 q hq)
    refine ⟨T, h, ?_⟩
    have := infer_sound (table_sound (P := P) (dc := dc) (xs := []) (θ := []) hO (.refl _)) _ _ _ hT
    rwa [show (vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t =>
      stT dc.E (erase (resolveT [] t))) = vars.map fun p => (p.1, stT dc.E (erase p.2)) by
        simp only [QEquiv.resolveT_nil, List.map_map, List.zip_map']; rfl]

/-- The assumption of the solver on a program with quotients that the check accepts, from the laws
that are declared and the discipline, asked of the classes of the function values of the input,
those of `I`, and of all where quantifiers range over them (`dc.qfn`). The applications of the
function values of `F` are answered by their results. -/
theorem assumption_of_check_fns {P0 : Program} {F I : Value → Prop} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : dc.Laws P O Rep) (hF : dc.Fns P O Rep F) (hN : ¬ HasQuotients P → F = fun _ => False)
    (hA : dc.qfn = true → ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O))
    (hR : ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O) I) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs F I :=
  assumption_of_check_fns_at hc hO hT hL hS hE hD hF hN hA hR fun hq => by
    rw [leastX_eq_least hO hL]; exact choice_least hO hL

/-- The assumption of the solver on a program with quotients that the check accepts, from the laws
that are declared and the discipline, asked of the classes of its function values. -/
theorem assumption_of_check_classes {P0 : Program} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : dc.Laws P O Rep) (hR : ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep
      (SameTys O)) (hn : dc.fn = fun _ _ _ => False := by rfl)
    (hu : dc.uint = fun _ _ => none := by rfl) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs :=
  assumption_of_check_fns hc hO hT hL hS hE hD (.none _ _ hn hu) (fun _ => rfl) (fun _ => hR) hR

/-- The assumption of the solver on a program with quotients that the check accepts, from the laws
that are declared and the discipline of its function values. -/
theorem assumption_of_check {P0 : Program} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : dc.Laws P O Rep) (hR : ReadDiscipline dc.E (dc.rules P O) O P Rep (SameTys O))
    (hn : dc.fn = fun _ _ _ => False := by rfl)
    (hu : dc.uint = fun _ _ => none := by rfl) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs :=
  assumption_of_check_classes hc hO hT hL hS hE hD hR.classes hn hu

/-- The assumption of the solver on a program with quotients that the check accepts, from the laws
that are declared, where the check rejects the applications of function values. -/
theorem assumption_of_check_opaque {P0 : Program} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true)
    (hq : dc.opq = true) (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : dc.Laws P O Rep) (hn : dc.fn = fun _ _ _ => False := by rfl)
    (hu : dc.uint = fun _ _ => none := by rfl) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs :=
  assumption_of_check hc hO hT hL hS hE hD (discipline_of_opaque hq) hn hu

end

end Inox.Quotient
