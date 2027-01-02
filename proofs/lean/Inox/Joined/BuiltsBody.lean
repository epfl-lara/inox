/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BuiltsTrivial
public import Inox.Quotient.InferSubst
public import Inox.Quotient.BuiltVeq
import all Inox.Semantics

@[expose] public section

/-!
# The bodies of functions with results of quotients that read any members alike

`QuotientsOk.builts` asks of each function that the constraints reach and of its body with
variables for some reads of representations (`BuiltForm`) that the results with the
representations of the chosen members of the classes for these variables and with any others
are equal. `bodyVeqB` checks the body of a function without type parameters, and its body after
the steps of `SameBody.norm`, at a shape, with a table that gives no type to the selections of the
representations by their fields (`noRepFields`): the reads of representations are then typed as
representations, and so are the variables that stand for them. `bodyData_of_form` gives
`builtVeq_of_check` what it asks of such a body: the types that the check infers after the
substitutions of the reads (`readNamed`) are those of the body before them, where the variables
of the reads have the types of the reads (`Quotient.infer_substChain`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Quotient

/-- The table `K`, without types for the selections of the representations of quotients by their
fields, nor for the instances of templates. -/
def noRepFields (P : Program) (K : Table) : Table :=
  { K with
    field := fun s θ sel => if isRepB P sel then none else K.field s θ sel
    exp := fun _ _ => none }

theorem noRepFields_sound {P : Program} {K : Table} {D : Quotient.Rules} {O : Oracle} {tys : List TypeBinding}
    (hK : K.Sound D O P tys) : (noRepFields P K).Sound D O P tys :=
  { hK with
    field := fun {s θ sel T} h => by
      simp only [noRepFields] at h
      split at h
      · cases h
      · exact hK.field h
    exp := fun h => by cases h }

/-- The body of the function `f`, and its body after the steps of `SameBody.norm`, have types of
shapes, at the instance `θ` of its type parameters, where its parameters have the types of the check there. -/
def bodyVeqAt (P : Program) (dc : Decls) (f : Id) (θ : List Ty) : Bool :=
  match lookup_fun (Inox.Quotient.funs P) f with
  | .Ok (.FunDef _ xs params ptypes _ body) =>
    let ts := erase_all (subst_types (zip_params xs θ) ptypes)
    let K := noRepFields P (dc.table P (zip_params xs θ))
    xs.length == θ.length && ts.all (okB dc.E dc.data) &&
      [body, Inox.SameBody.norm 1000 params body].all fun e =>
        match infer K (params.zip (stA dc.E ts)) false e with
        | some (.sh _) => true
        | _ => false
  | _ => false

/-- `bodyVeqAt` of a function without type parameters. -/
def bodyVeqB (P : Program) (dc : Decls) (f : Id) : Bool := bodyVeqAt P dc f []

/-- The functions `S` meet `bodyVeqB`. -/
def builtsBodyB (P : Program) (dc : Decls) (S : List Id) : Bool := S.all (bodyVeqB P dc)

/-- The parameters of the function `f` have types that hold no function, at the instance `θ` of its type
parameters. -/
def paramsNoFnAt (P : Program) (dc : Decls) (f : Id) (θ : List Ty) : Bool :=
  match lookup_fun (Inox.Quotient.funs P) f with
  | .Ok (.FunDef _ xs _ ptypes _ _) => (erase_all (subst_types (zip_params xs θ) ptypes)).all (detB (dataSort dc.E))
  | _ => false

/-- The parameters of the functions `S` have types that hold no function. -/
def paramsNoFnB (P : Program) (dc : Decls) (S : List Id) : Bool :=
  S.all fun f => paramsNoFnAt P dc f []

theorem table_fn (P : Program) (dc : Decls) (fn : List ST → ST → Value → Prop) (σ : List Param) :
    Decls.table P { dc with fn } σ = dc.table P σ := by
  have h : ∀ n, Decls.tableN P { dc with fn } σ n = dc.tableN P σ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Decls.tableN, ih]; rfl
  exact h _

theorem bodyVeqB_fn (P : Program) (dc : Decls) (fn : List ST → ST → Value → Prop) :
    bodyVeqAt P { dc with fn } = bodyVeqAt P dc := by
  funext f θ
  unfold bodyVeqAt
  simp only [table_fn]
  rfl

/-! ## The types of the reads -/

section
variable {P : Program} {K : Table}

/-- The type of a read of `g` of an expression of the type `T`, as the check infers it. -/
def readTy (P : Program) (K : Table) (g : Id) (T : Option ST) : Option ST :=
  match readB P g with
  | some sel =>
    match T with
    | some T => Quotient.repOf K (some T) sel
    | none => none
  | none =>
    match Quotient.repOf K T g with
    | some U => some U
    | none =>
      match adtOf K T with
      | some (s, θ) => K.field s θ g
      | none => none

theorem infer_readTerm (hK : ∀ Γ e, K.exp Γ e = none) (hr : ∀ g, K.read g = readB P g)
    (Γ : List (Id × ST)) (w : Bool) (g : Id) (tps : List Ty) (x : Expr) :
    infer K Γ w (readTerm P g tps x) = readTy P K g (infer K Γ false x) := by
  unfold readTerm readTy
  cases h : readB P g with
  | some sel =>
    simp only [Option.isSome_some, ite_true]
    rw [infer, hK]
    simp only [hr, h, inferL]
    cases infer K Γ false x <;> rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [infer, hK]
    rfl

theorem isErr_readTerm (g : Id) (tps : List Ty) (x : Expr) : isErr (readTerm P g tps x) = false := by
  unfold readTerm; split <;> rfl

/-- The types that `K` infers of the reads of `rs`, in the context `Γ` of the parameters. -/
def readTys (P : Program) (K : Table) (Γ : List (Id × ST)) (rs : NamedReads) : List (Option ST) :=
  rs.map fun r => infer K Γ false (readTerm P r.1.2.2 r.2 r.1.2.1)

/-- The substitutions of the reads of `rs`, as `readNamed` applies them. -/
def readChain (P : Program) (rs : NamedReads) : List (Id × Expr) :=
  rs.map fun r => (r.1.1, readTerm P r.1.2.2 r.2 r.1.2.1)

theorem readNamed_chain : ∀ (rs : NamedReads) (e : Expr), readNamed P rs e = substChain (readChain P rs) e
  | [], e => rfl
  | ((z, x, g), tps) :: rs, e => by
    simp only [readNamed, readChain, List.map_cons, substChain]
    congr 1
    funext e1
    exact readNamed_chain rs e1

theorem look_readCtx_notin {Γ : List (Id × ST)} {y : Id} :
    ∀ {rs : List (Id × Expr × Id)} {os : List (Option ST)}, y ∉ rs.map (·.1) →
      look (readCtx rs os Γ) y = look Γ y
  | [], os, _ => by cases os <;> rfl
  | r :: rs, [], _ => rfl
  | r :: rs, some T :: os, hy => by
    have e : y ≠ r.1 := fun e => hy (by simp [e])
    simp only [readCtx, look, e, ite_false]
    exact look_readCtx_notin fun h => hy (List.mem_cons_of_mem _ h)
  | r :: rs, none :: os, hy => by
    have e : y ≠ r.1 := fun e => hy (by simp [e])
    simp only [readCtx]
    rw [look_filter_ne]
    simp only [e, ite_false]
    exact look_readCtx_notin fun h => hy (List.mem_cons_of_mem _ h)

variable (hK : ∀ Γ e, K.exp Γ e = none) (hr : ∀ g, K.read g = readB P g)
  (hB : ∀ Γ Γ' ps, K.bnd Γ ps = K.bnd Γ' ps)
include hK hr hB

/-- The contexts of the reads where they have the types that the check infers of them are those of
`infer_substChain`. -/
theorem chainCtx_reads {Γ : List (Id × ST)} : ∀ (rs : NamedReads),
    (∀ r ∈ rs, ∀ r' ∈ rs, occurs_free r.1.1 r'.1.2.1 = false) →
    ChainCtx K (readChain P rs) (readCtx (rs.map (·.1)) (readTys P K Γ rs) Γ) Γ
  | [], _ => rfl
  | ((z, x, g), tps) :: rs, ha => by
    have ih := chainCtx_reads (Γ := Γ) rs fun r hr r' hr' => ha r (.tail _ hr) r' (.tail _ hr')
    have hx : infer K (readCtx (rs.map (·.1)) (readTys P K Γ rs) Γ) false x = infer K Γ false x :=
      infer_congr hK hB (fun y hy => look_readCtx_notin fun hm => by
        simp only [List.map_map, List.mem_map, Function.comp_def] at hm
        obtain ⟨r, hm, rfl⟩ := hm
        rw [ha r (.tail _ hm) ((z, x, g), tps) (.head _)] at hy
        cases hy) false
    have ht : ∀ w, infer K (readCtx (rs.map (·.1)) (readTys P K Γ rs) Γ) w (readTerm P g tps x) =
        infer K Γ false (readTerm P g tps x) := fun w => by
      rw [infer_readTerm hK hr, infer_readTerm hK hr, hx]
    have e1 : readTys P K Γ (((z, x, g), tps) :: rs) =
        infer K Γ false (readTerm P g tps x) :: readTys P K Γ rs := rfl
    refine ⟨_, ih, ?_, isErr_readTerm g tps x, by rw [ht, ht], fun y hy => ?_⟩
    · rw [List.map_cons, e1, ht false]
      cases infer K Γ false (readTerm P g tps x) with
      | some T => simp [readCtx, look]
      | none =>
        simp only [readCtx]
        rw [look_filter_ne]
        simp
    · rw [List.map_cons, e1]
      cases infer K Γ false (readTerm P g tps x) with
      | some T => simp [readCtx, look, hy]
      | none =>
        simp only [readCtx]
        rw [look_filter_ne]
        simp [hy]

end

/-! ## The data of `builtVeq_of_check` -/

section
variable {O : Oracle}

theorem table_bnd (P : Program) (dc : Decls) (σ : List Param) :
    ∀ Γ Γ' ps, (noRepFields P (dc.table P σ)).bnd Γ ps = (noRepFields P (dc.table P σ)).bnd Γ' ps := by
  intro Γ Γ' ps
  simp only [noRepFields, Decls.table]
  generalize (if dc.exps.isEmpty then 0 else dc.depth) = n
  cases n <;> rfl

theorem table_read (P : Program) (dc : Decls) (σ : List Param) :
    ∀ g, (noRepFields P (dc.table P σ)).read g = readB P g := by
  intro g
  simp only [noRepFields, Decls.table]
  generalize (if dc.exps.isEmpty then 0 else dc.depth) = n
  cases n <;> rfl

/-- The reads that the check types with a table without types for the selections of the
representations by their fields meet `ReadTyped`. -/
theorem readTyped_of {P : Program} {dc : Decls} {D : Quotient.Rules} {tys : List TypeBinding} {σ : List Param}
    (hK : (noRepFields P (dc.table P σ)).Sound D O P tys) {Γ : List (Id × ST)} :
    ∀ (rs : NamedReads), List.Forall₂ (fun rd o => ∀ T, o = some T → ReadTyped D O P tys Γ rd T)
      (rs.map (·.1)) (readTys P (noRepFields P (dc.table P σ)) Γ rs)
  | [] => .nil
  | ((z, x, g), tps) :: rs => by
    refine .cons (fun T hT => ?_) (readTyped_of hK rs)
    dsimp only at hT
    rw [infer_readTerm (fun _ _ => rfl) (table_read P dc σ)] at hT
    dsimp only
    cases hg : readB P g with
    | some sel =>
      simp only [readTy, hg] at hT
      cases h0 : infer (noRepFields P (dc.table P σ)) Γ false x with
      | none => rw [h0] at hT; cases hT
      | some T0 =>
        rw [h0] at hT
        obtain ⟨s, θ, g', rfl, h1, h2⟩ := repOf_sound hK (infer_sound hK Γ false x) (by rw [h0]; exact hT)
        refine .inl ⟨s, θ, sel, g', rfl, h1, .inl ?_, h2⟩
        rw [← readB_eq]; exact hg
    | none =>
      simp only [readTy, hg] at hT
      have hn : readFn P g = none := by rw [← readB_eq]; exact hg
      by_cases hr : IsRep P g
      · split at hT
        · next U hU =>
          cases hT
          obtain ⟨s, θ, g', rfl, h1, h2⟩ := repOf_sound hK (infer_sound hK Γ false x) hU
          exact .inl ⟨s, θ, g, g', rfl, h1, .inr ⟨hn, rfl, hr⟩, h2⟩
        · split at hT
          · simp only [noRepFields, (isRepB_iff (P := P)).2 hr, ite_true] at hT
            cases hT
          · cases hT
      · refine .inr fun sel hs => ?_
        rcases hs with hs | ⟨-, -, hs⟩
        · rw [hn] at hs; cases hs
        · exact hr hs

theorem sh_of_match {o : Option ST} (h : (match o with | some (.sh _) => true | _ => false) = true) :
    ∃ S, o = some (.sh S) := by
  split at h
  · next S => exact ⟨S, rfl⟩
  · cases h

/-- **What `builtVeq_of_check_at` asks of a body** with variables for its reads (`BuiltForm`), where the
function passes `bodyVeqAt` at the instance that its type arguments resolve to. -/
theorem bodyData_of_form {R : InputRead} {dc : Decls} {B : Built} (hO : O.Sound)
    (hb : bodyVeqAt R.program dc B.fn (O.resolve_all B.tenv B.targs) = true) {pc : Bool} (hB : R.BuiltForm O pc B) :
    ∃ g tparams params ptypes r body θ Os S,
      lookup_fun (funs R.program) B.fn = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = B.targs.length ∧ O.resolve_all B.tenv B.targs = θ ∧
        (erase_all (subst_types (zip_params tparams θ) ptypes)).all (okB dc.E dc.data) = true ∧
        List.Forall₂ (fun rd o => ∀ T, o = some T → ReadTyped (dc.rules R.program O) O R.program
          (bind_types tparams θ [])
          (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes)))) rd T) B.reads Os ∧
        J (dc.rules R.program O) O R.program (bind_types tparams θ []) (readCtx B.reads Os
          (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes))))) B.body (.sh S) := by
  obtain ⟨-, -, tparams, params, pts, ret, body, body0, body1, rs, hl, htl, -, hrs, hr, -, hap, -, -, -, hbody1, hpc, -⟩ := hB
  generalize hθ : O.resolve_all B.tenv B.targs = θ at hb
  unfold bodyVeqAt at hb
  rw [hl] at hb
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hb
  obtain ⟨⟨-, hok⟩, hi1, hi2⟩ := hb
  let K := noRepFields R.program (dc.table R.program (zip_params tparams θ))
  have hK : K.Sound (dc.rules R.program O) O R.program (bind_types tparams θ []) :=
    noRepFields_sound (table_sound (P := R.program) (dc := dc) hO (.refl _))
  let Γ := params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) pts)))
  have hap' : ∀ r ∈ rs, ∀ r' ∈ rs, occurs_free r.1.1 r'.1.2.1 = false := by
    intro r hr r' hr'
    have := List.all_eq_true.1 (List.all_eq_true.1 hap r hr) r' hr'
    simpa using this
  have hc := chainCtx_reads (P := R.program) (K := K) (Γ := Γ) (fun _ _ => rfl)
    (table_read R.program dc (zip_params tparams θ)) (table_bnd R.program dc (zip_params tparams θ)) rs hap'
  have hsub := infer_substChain (K := K) (fun _ _ => rfl) _ _ _ _ _
    ((readNamed_chain rs B.body).symm.trans hr) hc false
  have hU0 : ∃ S, infer K Γ false body0 = some (.sh S) := by
    rcases hbody1 with e | e <;> rw [e]
    · exact sh_of_match hi1
    · exact sh_of_match hi2
  have hU : ∃ S, infer K Γ false body1 = some (.sh S) := by
    obtain ⟨S, hS⟩ := hU0
    rcases hpc with rfl | ⟨-, hpc, -⟩
    · exact ⟨S, hS⟩
    · exact infer_pieces (fun _ _ => rfl) hS _ hpc
  obtain ⟨S, hS⟩ := hU
  rw [hsub] at hS
  refine ⟨B.fn, tparams, params, pts, ret, body, θ, readTys R.program K Γ rs, S, hl, htl, rfl, hok, ?_, ?_⟩
  · rw [← hrs]; exact readTyped_of hK rs
  · rw [← hrs]; exact infer_sound hK _ false _ hS

/-- The type arguments of a function that passes `bodyVeqB` resolve to no type. -/
theorem targs_of_bodyVeqB {R : InputRead} {dc : Decls} {B : Built} (hO : O.Sound)
    (hb : bodyVeqB R.program dc B.fn = true) {pc : Bool} (hB : R.BuiltForm O pc B) :
    O.resolve_all B.tenv B.targs = [] := by
  obtain ⟨-, -, tparams, params, pts, ret, body, body0, body1, rs, hl, htl, -⟩ := hB
  have h0 := hb
  unfold bodyVeqB bodyVeqAt at h0
  rw [hl] at h0
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil, List.length_eq_zero_iff] at h0
  obtain ⟨⟨⟨rfl, -⟩, -⟩, -⟩ := h0
  have : B.targs = [] := List.eq_nil_of_length_eq_zero htl.symm
  rw [this, Inox.Semantics.Intended.soundRest_resolve_all_eq hO.toSoundRest, Inox.Semantics.Intended.resolveA]

end

end Inox.Joined
