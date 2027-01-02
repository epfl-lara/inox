/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotTypes
public import Inox.Quotient.LamCongruent
public import Inox.Quotient.Stable
public import Inox.Quotient.ClassAdmission
public import Inox.Joined.LamsPure
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The lambdas that the query names by codes respect the quotients

`InputRead.QuotientsOk` asks two things of the lambdas of an input that the query may name by codes: that
their closures be congruent (`lams`), and that their bodies can't tell the members of a class apart
(`lamReads`). Both hold where the check of the program (`Quotient.Checked`) accepts the bodies of these
lambdas (`codedLamB`), in the context of the variables that they capture, whose values it relates to
themselves (`envR_of_lamEnv`): such a closure obeys the discipline (`lams_of_checked`), and the fundamental
theorem relates the result of its body with the one that reads the chosen members (`lamReads_of_checked`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono

/-- The check of an expression doesn't read `fn`. -/
theorem Decls.has_fn (P : Program) (dc : Decls) (fn : List ST → ST → Value → Prop) :
    Decls.has P { dc with fn } = dc.has P := by
  have h : ∀ σ n, Decls.tableN P { dc with fn } σ n = dc.tableN P σ n := fun σ n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Decls.tableN, ih]; rfl
  have h : ∀ σ, Decls.table P { dc with fn } σ = dc.table P σ := fun σ => h σ _
  funext σ Γ e U
  unfold Decls.has
  simp only [h]

section
variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

/-- Equivalent values are equal to the same ones. -/
theorem alike_ev (hc : Coded O P Rep) {F : Id → List Ty → Option (List Shape)} {S : Shape} {a b a' b' : Value}
    (h : Inox.Quotient.Alike O P F Rep S a b) (ha : equiv_value a a' = true) (hb : equiv_value b b' = true) :
    Inox.Quotient.Alike O P F Rep S a' b' :=
  have hR := hc.code.oracle
  ⟨⟨hasS_ev hR hc.rep h.1.1 ha, pos_ev hR h.1.2 ha⟩, ⟨hasS_ev hR hc.rep h.2.1.1 hb, pos_ev hR h.2.1.2 hb⟩,
    (veq_class hR (.step ha) (.step hb)).1 h.2.2⟩

/-- A function value that is equivalent to a congruent one is congruent. -/
theorem congruentFn_ev (hc : Coded O P Rep) {Ss : List Shape} {S : Shape} {f g : Value}
    (h : CongruentFn O P Rep Ss S f) (hg : equiv_value f g = true) : CongruentFn O P Rep Ss S g := by
  intro vs vs' h1 h2 h3 n v hv
  obtain ⟨v0, h0, e0⟩ := (Inox.SameValues.fapply_rr hc.code n (Equivalent.eqv_symm hg)
    (Equivalent.values_refl' vs)).ok hv
  obtain ⟨m, w0, hw0, r⟩ := h vs vs' h1 h2 h3 n v0 h0
  obtain ⟨w, hw, e⟩ := (Inox.SameValues.fapply_rr hc.code m hg (Equivalent.values_refl' vs')).ok hw0
  exact ⟨m, w, hw, alike_ev hc r (Equivalent.eqv_symm e0) e⟩

end

end Inox.Quotient

namespace Inox.Joined
open Inox.Semantics Inox.Quotient

/-- The representations of the program of an input that it compares. -/
abbrev InputRead.reps (O : Oracle) (R : InputRead) : Id → List Ty → Value → Prop :=
  LinkRep (cmpSorts R.program) O R.program

/-- The declarations `dc`, where the function values of the input that are answered are related to themselves. -/
abbrev InputRead.fnDecls (O : Oracle) (R : InputRead) (dc : Decls) : Decls :=
  dc.congruent O R.program (R.reps O) (R.Answers O)

/-- The erased type is one of values that the program compares, or of functions from such types to one of
such values. -/
def capLamT (E : Bool → Id → Bool) (T : Ty) : Bool :=
  cmpT E false T || match T with
    | .FunctionType ts u => cmpA E false ts && cmpT E false u
    | _ => false

/-- The types of the free variables of `e` in the context `Γ`. -/
def capST (E : Bool → Id → Bool) (Γ : List (Id × Ty)) (e : Expr) : List (Id × ST) :=
  ((fvE e).filter (occurs_free · e)).filterMap fun y => (ibVarTy Γ y).map fun T => (y, stT E (erase T))

/-- The check of the program with the declarations `dc` accepts the lambda of the parameters `ps` and the body
`b`, which captures variables of the context `Γ`, at the types `ts` and `u` of its parameters and results. -/
def codedLamB (dc : Decls) (P : Program) (Γ : List (Id × Ty)) (ps : List Param) (b : Expr) (ts : List Ty)
    (u : Ty) : Bool :=
  let E := cmpSorts P
  cmpA E false ts && cmpT E false u && ts.length == ps.length &&
  (fvE (.Lambda ps b)).all (fun y => !occurs_free y (.Lambda ps b) || (ibVarTy Γ y).any fun T => capLamT E (erase T)) &&
  dc.has P [] ((param_ids ps).zip (stA E ts) ++ capST E Γ (.Lambda ps b)) b (stT E u)

theorem look_capST {E : Bool → Id → Bool} {Γ : List (Id × Ty)} {e : Expr} {x : Id} {S : ST}
    (h : look (capST E Γ e) x = some S) :
    occurs_free x e = true ∧ ∃ T, ibVarTy Γ x = some T ∧ S = stT E (erase T) := by
  have key : ∀ {ys : List Id}, look (ys.filterMap fun y => (ibVarTy Γ y).map fun T => (y, stT E (erase T))) x =
      some S → x ∈ ys ∧ ∃ T, ibVarTy Γ x = some T ∧ S = stT E (erase T) := by
    intro ys
    induction ys with
    | nil => intro h; cases h
    | cons y ys ih =>
      intro h
      rw [List.filterMap_cons] at h
      cases hy : ibVarTy Γ y with
      | none =>
        simp only [hy, Option.map_none] at h
        exact (ih h).imp (List.mem_cons_of_mem _) id
      | some T =>
        simp only [hy, Option.map_some, look] at h
        split at h
        · next e =>
          subst e; cases h
          exact ⟨.head _, T, hy, rfl⟩
        · exact (ih h).imp (List.mem_cons_of_mem _) id
  obtain ⟨h1, h2⟩ := key h
  exact ⟨(List.mem_filter.1 h1).2, h2⟩

/-- The variables of an expression that reads the same ones as another are trimmed to the same ones. -/
theorem trim_occ {e e' : Expr} (h : ∀ y, occurs_free y e = occurs_free y e') : ∀ (xs : List Id) (vs : List Binding),
    trim_vars e xs vs = trim_vars e' xs vs
  | _, [] => by simp only [trim_vars]
  | xs, .Binding x v :: vs => by simp only [trim_vars, h x, trim_occ h _ vs]

/-- An instance of a lambda has its free variables. -/
theorem LamInst.occ {O : Oracle} {tys : List TypeBinding} {ps ps1 : List Param} {b b1 : Expr}
    (h : LamInst O tys ps b ps1 b1) (y : Id) :
    occurs_free y (.Lambda ps1 b1) = occurs_free y (.Lambda ps b) := by
  rcases h with ⟨h, -⟩ | ⟨Θ, he, -, -, h⟩
  · cases h; rfl
  · rw [← h]; exact Inox.TypeSubst.occ_inst (σ := Inox.TypeSubst.instS Θ) he y _

/-- The closure of an instance of a lambda, in no types, is equivalent to that of the lambda in the types that it
is an instance at. -/
theorem LamInst.ev {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} {ps ps1 : List Param} {b b1 : Expr}
    (h : LamInst O tys ps b ps1 b1) (vs : List Binding) :
    equiv_value (.ClosureV ps1 b1 (capture (.Env [] vs) (.Lambda ps1 b1)))
      (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))) = true := by
  have ht := trim_occ h.occ [] vs
  rcases h with ⟨h, rfl | hn⟩ | ⟨Θ, he, hr, hX, h⟩
  · cases h; exact Equivalent.eqv_refl _
  · cases h; exact ev_lam_tys hn [] tys _
  · simp only [Inox.TypeSubst.esubst, Expr.Lambda.injEq] at hX h
    obtain ⟨rfl, rfl⟩ := h
    simp only [capture, ht]
    exact Equivalent.eqv_symm (Inox.TypeSubst.ev_inst_clo (fun a u hu => by
      rw [← Intended.soundRest_resolve_eq hO.toSoundRest]; exact hr a u hu) he hX.1 hX.2 _)

section
variable {O : Oracle} {R : InputRead} {dc : Decls}

theorem congruentFn_of_T {ts : List Ty} {u : Ty} {f : Value} (h1 : cmpA (cmpSorts R.program) false ts = true)
    (h2 : cmpT (cmpSorts R.program) false u = true) :
    CongruentT O R.program (R.reps O) ts u f ↔ CongruentFn O R.program (R.reps O) (shapeA ts) (shapeT u) f := by
  refine congruentT_iff (fun t ht => ?_) (fnFree_of_cmpT h2) (adtCmp_of_cmpT h2)
  have h : cmpT (cmpSorts R.program) false t = true := by
    clear h2
    induction ts with
    | nil => cases ht
    | cons s ts ih =>
      simp only [cmpA, Bool.and_eq_true] at h1
      rcases List.mem_cons.1 ht with rfl | ht
      · exact h1.1
      · exact ih h1.2 ht
  exact ⟨fnFree_of_cmpT h, adtCmp_of_cmpT h⟩

variable (hO : O.Sound) (hTW : O.TypingWF R.program) (hS : SortsCmp (cmpSorts R.program) R.program)
  (hL : Laws O R.program (R.reps O))
include hO hTW hS hL

/-- A value of a type that the program compares is of its shape. -/
theorem good_of_type {T : Ty} {v : Value} (h : O.has_type R.program (.Env [] []) v (erase T) = true)
    (hc : cmpT (cmpSorts R.program) false (erase T) = true) :
    Inox.Quotient.Good O R.program (fieldShapes R.program) (R.reps O) (shapeT (erase T)) v :=
  have h' := tyV_of_type hTW hO (erase_erase T) h
  ⟨hasS_of_hasE hS hO hL (fun _ _ _ h => h) h'.1 hc, pos_of_hasE hTW hO hS h'.1 hc h'.2⟩

/-- The check relates the values of the captured variables to themselves. -/
theorem envR_of_lamEnv {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {ts : List Ty} {u : Ty}
    (hc : codedLamB dc R.program Γ ps b ts u = true) {vs : List Binding} (hv : R.LamEnv O Γ ps b vs) :
    EnvR ((R.fnDecls O dc).rules R.program O) O R.program (R.reps O) (SameTys O)
      (capST (cmpSorts R.program) Γ (.Lambda ps b)) vs vs := by
  simp only [codedLamB, Bool.and_eq_true] at hc
  have hc := List.all_eq_true.1 hc.1.2
  refine ⟨(CapR.refl (D := (R.fnDecls O dc).rules R.program O) (O := O) (P := R.program) (Rep := (R.reps O)) (Te := SameTys O)).binds,
    fun x S v w hx h1 h2 => ?_⟩
  cases h1.symm.trans h2
  obtain ⟨hf, T, hT, rfl⟩ := look_capST hx
  have hc := hc x (fvE_sound _ hf)
  simp only [hf, hT, Bool.not_true, Bool.false_or, Option.any_some, capLamT, Bool.or_eq_true] at hc
  rcases hv x v hf h1 with ⟨h, -⟩ | ⟨T', hT', h⟩
  · rw [hT] at h; cases h
  rw [hT] at hT'; cases hT'
  rcases h with ⟨h1, h2, -⟩ | ⟨ts', u', he, h1, -, h3⟩
  · rw [stT_cmp h2]
    exact .sh (Inox.Quotient.alike_refl hO hL (good_of_type hO hTW hS hL h1 h2))
  · rw [he] at hc ⊢
    simp only [cmpT, Bool.false_eq_true, false_or, Bool.and_eq_true] at hc
    exact .opq (.inr ⟨h3, _, _, stA_cmp hc.1, stT_cmp hc.2, (congruentFn_of_T hc.1 hc.2).1 h1⟩)

omit hO hTW hS hL in
/-- The body of a lambda of the check has the type of its results. -/
theorem j_of_codedLam (hO : O.Sound) {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {ts : List Ty} {u : Ty}
    (hc : codedLamB dc R.program Γ ps b ts u = true) :
    J ((R.fnDecls O dc).rules R.program O) O R.program [] ((param_ids ps).zip (stA (cmpSorts R.program) ts) ++
      capST (cmpSorts R.program) Γ (.Lambda ps b)) b (stT (cmpSorts R.program) u) := by
  simp only [codedLamB, Bool.and_eq_true] at hc
  refine has_ok (dc := (R.fnDecls O dc)) (xs := []) (θ := []) hO (fun _ => rfl) ?_
  rw [show Decls.has R.program (R.fnDecls O dc) = dc.has R.program from Decls.has_fn _ _ _]
  exact hc.2

variable (hRsp : O.Respects) (hop : dc.opq = false)
  (h : Quotient.Checked ((R.fnDecls O dc).rules R.program O) O R.program (R.reps O) (SameTys O) (fun _ => none) (R.Answers O))
include hop h

include hRsp in
/-- **The lambdas that the query names by codes are congruent** where the check accepts them, or, if they have
type parameters, accepts them with the types of these in their place: their closures are then equivalent. -/
theorem lams_of_checked {Γ : List (Id × Ty)} {ps ps1 : List Param} {b b1 : Expr} {ts : List Ty} {u : Ty}
    {tys : List TypeBinding} (hi : LamInst O tys ps b ps1 b1)
    (hc : codedLamB dc R.program Γ ps1 b1 ts u = true) {vs : List Binding} (hv : R.LamEnv O Γ ps b vs) :
    CongruentT O R.program (R.reps O) ts u (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))) := by
  have hocc := hi.occ
  have he := envR_of_lamEnv hO hTW hS hL hc fun y w hy hw => hv y w (hocc y ▸ hy) hw
  have hj := j_of_codedLam hO hc
  simp only [codedLamB, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨c2, c3⟩, c4⟩, -⟩, -⟩ := hc
  have hs := respRep_typed (P := R.program) (C := CmpArgs (cmpSorts R.program)) hTW.toAnswered
  have hcd : Inox.Quotient.Coded O R.program (R.reps O) := coded_of hO hRsp hTW (Inox.Rules.extRespects_of_answered hTW.toAnswered) hs
  have hlen : (stA (cmpSorts R.program) ts).length = ps1.length := by
    rw [stA_cmp c2, List.length_map, shapeA_length, c4]
  have r0 := r_clo (Rep := (R.reps O)) (Te := SameTys O) hlen hj (h.refl []) .refl (he.capture (.Lambda ps1 b1))
  rw [stA_cmp c2, stT_cmp c3] at r0
  exact (congruentFn_of_T c2 c3).2 (congruentFn_ev hcd (congruentFn_of_rel hO hL h (by simp [Decls.rules, hop]) rfl r0)
    (hi.ev hO vs))

/-- The body of a lambda that the check accepts has related results, on the graphs `noGraph` and `G'`, in the
environment of the chosen members of the classes of the captured values and in that of these values. -/
theorem capBody_of_checked {G' : Graph} {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {ts : List Ty} {u : Ty}
    (hC : Calls ((R.fnDecls O dc).rules R.program O) O R.program (R.reps O) (SameTys O) noGraph G')
    (hch : Choice O R.program (fieldShapes R.program) (R.reps O) (linkCh (cmpSorts R.program) O R (R.Answers O)))
    (hF : ∀ v, R.Answers O v → ∃ ps b e, v = .ClosureV ps b e)
    (hc : codedLamB dc R.program Γ ps b ts u = true) {vs : List Binding} (hv : R.LamEnv O Γ ps b vs)
    {us us' : List Value} (hus : Inox.Quotient.ArgsRel O R.program (R.reps O) ts us us') {n : Int} {v : Value}
    (hf : fapply noGraph O R.program n (.ClosureV ps b (capture (.Env []
      (vs.map (Inox.Quotient.mapBind (linkCap (cmpSorts R.program) O R (R.Answers O))))) (.Lambda ps b))) us = .Ok v) :
    ∃ bs m w, bind_all (param_ids ps) us' = .Ok bs ∧
      feval G' O R.program m (.Env [] (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) b = .Ok w ∧
        Inox.Quotient.Alike O R.program (fieldShapes R.program) (R.reps O) (shapeT u) v w := by
  have he := envR_of_lamEnv hO hTW hS hL hc hv
  have hj := j_of_codedLam hO hc
  simp only [codedLamB, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨c2, c3⟩, c4⟩, -⟩, -⟩ := hc
  have hn : ¬ ((R.fnDecls O dc).rules R.program O).Opaque := by simp [Decls.rules, hop]
  have he : EnvR ((R.fnDecls O dc).rules R.program O) O R.program (R.reps O) (SameTys O)
      (capST (cmpSorts R.program) Γ (.Lambda ps b))
      (vs.map (mapBind (linkCap (cmpSorts R.program) O R (R.Answers O)))) (vs.map (mapBind id)) := he.map fun T a b hr =>
    r_capRep hO hL h.sort (fun _ _ _ hv => typed_mayRep hTW hO hv) hn (fun hf => hF _ hf.1) hr (fun w => by
      simp only [linkCap, capMem, funext (capOf_with hch.cap)]
      split
      · exact .inr rfl
      · exact .inl rfl) (fun _ => .inl rfl)
  have he := he.capture (.Lambda ps b)
  rw [show vs.map (mapBind id) = vs from by
    conv => rhs; rw [← List.map_id vs]
    exact List.map_congr_left fun b _ => by cases b; rfl] at he
  have hr : Inox.Quotient.RL ((R.fnDecls O dc).rules R.program O) O R.program (R.reps O) (SameTys O) (stA (cmpSorts R.program) ts) us us' := by
    obtain ⟨l1, l2, hus⟩ := argsRel_iff.1 hus
    rw [stA_cmp c2]
    refine RL.of (by rw [List.length_map, shapeA_length, l1]) (by rw [List.length_map, shapeA_length, l2])
      fun i T a a' e1 e2 e3 => ?_
    rw [shapeA_eq_map, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at e1
    obtain ⟨t, e1, rfl⟩ := e1
    have ht := cmpA_mem c2 t (List.mem_of_getElem? e1)
    exact .sh ((argRel_data (fnFree_of_cmpT ht) (adtCmp_of_cmpT ht)).1 (hus i t a a' e1 e2 e3))
  simp only [capture] at hf he
  rw [fapplyA, show noGraph.app _ = none from rfl] at hf
  dsimp only at hf
  split at hf
  · cases hf
  cases hb : bind_all (param_ids ps) us with
  | Ok bs =>
    rw [hb] at hf
    dsimp only at hf
    obtain ⟨bs', hb', he⟩ := he.bind hr hb
    obtain ⟨w, hw, r⟩ := (fundamental hO hL h.ok hC _ hj (h.refl []) he).1 v hf
    obtain ⟨m, hm⟩ := hw.at
    rw [stT_cmp c3] at r
    exact ⟨bs', m, w, hb', hm, r_sh.1 r⟩
  | _ => rw [hb] at hf; cases hf

/-- **The closures of these lambdas that capture the chosen members of classes stand for those that capture the
values**, where the check accepts them. -/
theorem lamCaps_of_checked {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {ts : List Ty} {u : Ty}
    (hch : Choice O R.program (fieldShapes R.program) (R.reps O) (linkCh (cmpSorts R.program) O R (R.Answers O)))
    (hF : ∀ v, R.Answers O v → ∃ ps b e, v = .ClosureV ps b e)
    (hc : codedLamB dc R.program Γ ps b ts u = true) {vs : List Binding} (hv : R.LamEnv O Γ ps b vs)
    {us us' : List Value} (hus : Inox.Quotient.ArgsRel O R.program (R.reps O) ts us us') {n : Int} {v : Value}
    (hf : fapply noGraph O R.program n (.ClosureV ps b (capture (.Env []
      (vs.map (Inox.Quotient.mapBind (linkCap (cmpSorts R.program) O R (R.Answers O))))) (.Lambda ps b))) us = .Ok v) :
    ∃ m w, fapply noGraph O R.program m (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) us' = .Ok w ∧
      ResRel O R.program (R.reps O) u v w := by
  obtain ⟨bs, m, w, hb, hw, r⟩ := capBody_of_checked hO hTW hS hL hop h (calls_self hO hL h) hch hF hc hv hus hf
  simp only [codedLamB, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨-, c3⟩, -⟩, -⟩, -⟩ := hc
  refine ⟨max m 1 + 1, w, ?_, (resRel_data (fnFree_of_cmpT c3) (adtCmp_of_cmpT c3)).2 r⟩
  simp only [capture]
  rw [fapplyA_closure, dite_eq_right (by omega), hb]
  simp only [Int.add_sub_cancel]
  exact (Inox.FMono.feval_mono_all hO (Int.le_max_left m 1) _ _).ok hw

/-- **The bodies of the lambdas that the query names by codes can't tell the members of a class apart** where the
check accepts them. -/
theorem lamReads_of_checked {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {ts : List Ty} {u : Ty}
    (hch : Choice O R.program (fieldShapes R.program) (R.reps O) (linkCh (cmpSorts R.program) O R (R.Answers O)))
    (hF : ∀ v, R.Answers O v → ∃ ps b e, v = .ClosureV ps b e)
    (hc : codedLamB dc R.program Γ ps b ts u = true) {vs : List Binding} (hv : R.LamEnv O Γ ps b vs)
    {us : List Value} (hl : us.length = ts.length) (hus : ∀ (i : Nat) t a, ts[i]? = some t → us[i]? = some a →
      GoodArg O R.program (R.reps O) t a) {n : Int} {v : Value}
    (hf : fapply noGraph O R.program n (.ClosureV ps b (capture (.Env []
      (vs.map (Inox.Quotient.mapBind (linkCap (cmpSorts R.program) O R (R.Answers O))))) (.Lambda ps b))) us = .Ok v) :
    BodyReads (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program u ps b
      (capture (.Env [] vs) (.Lambda ps b)) us v := by
  have hc' := hc
  simp only [codedLamB, Bool.and_eq_true, beq_iff_eq] at hc'
  obtain ⟨⟨⟨⟨c2, c3⟩, -⟩, -⟩, -⟩ := hc'
  have hrel : Inox.Quotient.ArgsRel O R.program (R.reps O) ts us us := argsRel_iff.2 ⟨hl, hl, fun i t a a' e1 e2 e3 => by
    cases e2.symm.trans e3
    have ht := cmpA_mem c2 t (List.mem_of_getElem? e1)
    exact (argRel_data (fnFree_of_cmpT ht) (adtCmp_of_cmpT ht)).2
      (Inox.Quotient.alike_refl hO hL ((goodArg_data (fnFree_of_cmpT ht) (adtCmp_of_cmpT ht)).1 (hus i t a e1 e2)))⟩
  intro bs tys vs' hb henv
  simp only [capture, Env.Env.injEq] at henv
  obtain ⟨rfl, rfl⟩ := henv
  obtain ⟨bs', m, w, hb', hm, r⟩ := capBody_of_checked hO hTW hS hL hop h (calls_chosen hO hL h hch) hch hF hc hv hrel hf
  cases hb.symm.trans hb'
  exact ⟨m, w, hm, .inl ⟨by simp [resFnFree, fnFree_of_cmpT c3, show adtsCmpT R.program u = true from adtCmp_of_cmpT c3],
    r.2.2⟩⟩

end

end Inox.Joined
