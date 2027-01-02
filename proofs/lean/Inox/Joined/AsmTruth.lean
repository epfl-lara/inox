/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmLevels
public import Inox.Joined.AsmDual
public import Inox.Joined.PureTys
public import Inox.ConstFns
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.NoAsmTypesDet
public import Inox.Quotient.Bound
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
# The truth of propositions whose operands are of given parts

`PropR` says of a proposition that its operands are Boolean expressions that type check and are of the parts `Q`
(`ValueParts.lean`), and that its quantifiers are over closed types whose values hold no functions, so that its
typings are determined, and the same in all environments of the same type bindings (`params_det`). Its definition reads its operands' truths
only positively: it holds, or fails, with other answers in another environment where they do (`prop_rhs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.AsmConverse Inox.TypeSubst

/-- A closed type without refinements whose values hold no functions, of sorts whose typings are determined (`SortsOk`). -/
def QuantTy (P : Program) (T : Ty) : Prop := ∃ L, SortsOk P L ∧ FcL P L (fun _ => false) T

/-- A type that a quantifier of an assumption may be over: with the type bindings `tys`, it stands for a closed type without
refinements whose values hold no functions. -/
def QuantOk (P : Program) (tys : List TypeBinding) (T : Ty) : Prop := QuantTy P (Intended.resolveT tys T)

/-- The expression `e` assumes nothing, and its lambdas are pure and name types that stand for declared types without
refinements with the type bindings `tys`. -/
def LamsPlain (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (tys : List TypeBinding)
    (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  (∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → typesE (argAt (pSs P) tys) (.Lambda ps b) = true) ∧ ∀ Δ p, ¬AsmOf P GT σ Γ e Δ p

section
variable (P : Program) (Q : Parts) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
  (tys : List TypeBinding)

mutual
/-- `e` is a Boolean expression of the parts `Q` that type checks, or a proposition of `PropR`. Its lambdas are
of `LamsPlain`, so that the semantics admits their closures. -/
inductive OperR : List (Id × Ty) → Expr → Prop
  | bool {Γ : List (Id × Ty)} {e : Expr} {U : Ty} (ht : tcE (pCs P) (pSs P) GT σ Γ e = some U) (hU : erase U = .BooleanType)
      (hq : partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true)
      (hl : LamsPlain P GT σ tys Γ e) : OperR Γ e
  | prop {Γ : List (Id × Ty)} {p : Expr} (h : PropR Γ p) : OperR Γ p

/-- The operands of the proposition `p` are of `OperR`, and its quantifiers over types of `QuantOk`. -/
inductive PropR : List (Id × Ty) → Expr → Prop
  | all {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} (hp : ∀ T ∈ param_types ps, QuantOk P tys T)
      (hb : OperR (paramCtx σ ps ++ Γ) b) : PropR Γ (.Forall ps b)
  | and {Γ : List (Id × Ty)} {es : List Expr} (h : ∀ e ∈ es, OperR Γ e) : PropR Γ (.PropAnd es)
  | or {Γ : List (Id × Ty)} {es : List Expr} (h : ∀ e ∈ es, OperR Γ e) : PropR Γ (.PropOr es)
  | not {Γ : List (Id × Ty)} {a : Expr} (h : OperR Γ a) : PropR Γ (.PropNot a)
  | implies {Γ : List (Id × Ty)} {a b : Expr} (ha : OperR Γ a) (hb : OperR Γ b) : PropR Γ (.PropImplies a b)
  | equals {Γ : List (Id × Ty)} {a b : Expr} (ha : OperR Γ a) (hb : OperR Γ b) : PropR Γ (.PropEquals a b)
  | ite {Γ : List (Id × Ty)} {c a b : Expr} (hc : OperR Γ c) (ha : OperR Γ a) (hb : OperR Γ b) : PropR Γ (.PropIf c a b)
end
end

/-! ## Values related to themselves -/

/-- Types closed under the types of the parts of their values, without those of function values. -/
structure SelfTys (P : Program) (G : Ty → Prop) : Prop where
  tuple : ∀ {Ts}, G (.TupleType Ts) → ∀ T ∈ Ts, G T
  set : ∀ {T}, G (.SetType T) → G T
  bag : ∀ {T}, G (.BagType T) → G T
  map : ∀ {K V}, G (.MapType K V) → G K ∧ G V
  adt : ∀ {s tps c Fs}, G (.ADTType s tps) → ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ T ∈ erase_all Fs, G T
  refine : ∀ {x T p}, G (.RefinementType x T p) → G T

section
set_option linter.unusedSectionVars false
variable {A : Ask} {P : Program} {G : Ty → Prop} (hG : SelfTys P G) {X : List Ty → Ty → Value → Value → Prop}
  (hF : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {tys : List TypeBinding} {vs : List Binding}, GTOk P GT → tcE (pCs P) (pSs P) GT σ (paramCtx σ ps ++ Γ) b = some U →
    CtxBound Γ vs (.Lambda ps b) → CtxVA A P Γ vs →
    (∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → G (erase T) → TRs P X (erase T) a a) → TyAgree σ tys →
    CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U) (.ClosureV ps b (.Env tys vs)) →
    G (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)) →
    TRs P X (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys vs)))
include hG hF

mutual
/-- Values of type-checked closures are related to themselves, if the closures in them are. -/
theorem tcv_sole : ∀ {T : Ty} {v : Value}, TCVA A P T v → G T → TRs P X T v v
  | _, _, .base h, _ => .base h
  | _, _, .tuple h, hT => .tuple (tcvl_sole h (hG.tuple hT))
  | _, _, .adt (hA := _) hF' h heq hta, hT => .adt hF' (tcvl_sole h (hG.adt hT hF')) heq hta
  | _, _, .prop .., _ => .any (hs := ⟨id, trivial⟩)
  | _, _, .set (hA := _) h hok, hT => .set (tcve_sole h (hG.set hT)) ⟨hok, hok⟩
  | _, _, .bag (hA := _) h ht, hT => .bag (hsd := ⟨fun _ _ => ht⟩) (tcvb_sole h (hG.bag hT))
  | _, _, .map (hA := _) h hd hok, hT =>
    .map (tcvm_sole h (hG.map hT).1 (hG.map hT).2) (tcv_sole hd (hG.map hT).2) ⟨hok.1, hok.1, hok.2⟩
  | _, _, .refine h, hT => .refine (tcv_sole h (hG.refine hT))
  | _, _, .clo (hA := _) GT hGT σ Γ hb hbd hval hag, hT => by
    rename_i hA
    exact hF hGT hb hbd hval (fun x T a hx ha hg => tcv_sole (hval x T a hx ha) hg) hag hA.out hT
theorem tcvl_sole : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → (∀ T ∈ Ts, G T) → TRLs P X Ts xs xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hT => .cons (tcv_sole h (hT _ (.head _))) (tcvl_sole t fun T h => hT T (.tail _ h))
theorem tcve_sole : ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → G T →
    TREq (fun _ => False) P (some (soleLeaf X)) T xs xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hT => .cons (tcv_sole h hT) (tcve_sole t hT)
theorem tcvb_sole : ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → G T →
    TRBq (fun _ => False) P (some (soleLeaf X)) T xs xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hT => .cons (tcv_sole h hT) (tcvb_sole t hT)
theorem tcvm_sole : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → G K → G V →
    TRMq (fun _ => False) P (some (soleLeaf X)) K V xs xs
  | _, _, _, .nil, _, _ => .nil
  | _, _, _, .cons h hv t, hK, hV => .cons (tcv_sole h hK) (tcv_sole hv hV) (tcvm_sole t hK hV)
end
end

theorem selfTys_all {P : Program} : SelfTys P fun _ => True :=
  ⟨fun _ _ _ => trivial, id, id, fun _ => ⟨trivial, trivial⟩, fun _ _ _ _ => trivial, id⟩

/-- The types of values without functions that assumed quantifiers range over. -/
theorem selfTys_fc {P : Program} : SelfTys P (QuantTy P) where
  tuple := fun ⟨L, hL, h⟩ T hT => ⟨L, hL, fcTys_iff.1 (by simpa only [FcL, fcTy] using h) T hT⟩
  set := fun ⟨L, hL, h⟩ => ⟨L, hL, by simpa only [FcL, fcTy] using h⟩
  bag := fun ⟨L, hL, h⟩ => by simp [FcL, fcTy, shPrim] at h
  map := fun ⟨L, hL, h⟩ => by
    simp only [FcL, fcTy, Bool.and_eq_true] at h; exact ⟨⟨L, hL, h.1⟩, ⟨L, hL, h.2⟩⟩
  adt {s tps c Fs} := fun ⟨L, hL, h⟩ hF T hT => by
    have hc : ∃ c0 fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) := by
      unfold ctorTys at hF
      split at hF
      · split at hF
        · next h1 _ h2 => simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact ⟨_, _, h2.1 ▸ h1⟩
        · cases hF
      · cases hF
    obtain ⟨c0, fs, hc⟩ := hc
    obtain ⟨_, _, _, _, _, _, Fs', hF', -, hall⟩ := sorts_ctor hL h hc
    cases hF.symm.trans hF'
    exact ⟨L, hL, hall T hT⟩
  refine := fun ⟨L, hL, h⟩ => by simp [FcL, fcTy, shPrim] at h

section
variable {O : Oracle} {P : Program} {Q : Parts} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {tys : List TypeBinding}

theorem quant_types : ∀ {Ts : List Ty}, (∀ T ∈ Ts, QuantOk P tys T) → ∀ T ∈ Intended.resolveA tys Ts, QuantTy P T
  | [], _, _, h => by simp [Intended.resolveA] at h
  | T :: Ts, h, U, hU => by
    rw [Intended.resolveA] at hU
    rcases List.mem_cons.1 hU with rfl | hU
    · exact h T (.head _)
    · exact quant_types (fun V hV => h V (.tail _ hV)) U hU

/-- Values that quantifiers over types of `QuantOk` range over are related to themselves. -/
theorem quant_sole {A : Ask} {X : List Ty → Ty → Value → Value → Prop} {Ts : List Ty} (hT : ∀ T ∈ Ts, QuantTy P T)
    {xs : List Value} (h : TCVLA A P Ts xs) : TRLs P X Ts xs xs :=
  tcvl_sole selfTys_fc (fun _ _ _ _ _ _ _ ⟨_, _, h⟩ => by simp [FcL, fcTy, shPrim] at h) h hT

theorem fc_erase_all : ∀ {Ts : List Ty}, (∀ T ∈ Ts, QuantTy P T) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by rw [erase_all, (h T (.head _)).elim fun _ h => fc_erase h.2, fc_erase_all fun U hU => h U (.tail _ hU)]

/-- The types of the variables of a quantifier, in contexts, are those that they stand for. -/
theorem quant_closed (hag : TyAgree σ tys) {Ts : List Ty} (h : ∀ T ∈ Ts, QuantOk P tys T) :
    erase_all (Ts.map (esubst fun x => σ.lookup x)) = Intended.resolveA tys Ts := by
  rw [← tyAgree_map hag, fc_erase_all (quant_types h)]

theorem PropR.form {Γ : List (Id × Ty)} {p : Expr} (h : PropR P Q GT σ tys Γ p) : Inox.FMono.propForm p = true := by
  cases h <;> rfl

theorem fc_simple {T : Ty} (h : QuantTy P T) : Inox.Quotient.simpleT T = true := by
  have hs : ∀ {Ts : List Ty}, (∀ T ∈ Ts, Inox.Quotient.simpleT T = true) → Inox.Quotient.simpleA Ts = true := by
    intro Ts
    induction Ts with
    | nil => intro _; rfl
    | cons T Ts ih => intro h; simp only [Inox.Quotient.simpleA, h T (.head _), ih fun U hU => h U (.tail _ hU), Bool.and_self]
  refine fcTy_rec (motive := fun T => Inox.Quotient.simpleT T = true) ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h.choose_spec.2
  · intro T h; cases T <;> simp_all [shPrim, Inox.Quotient.simpleT]
  · intro x hx; cases hx
  · intro Ts h; simpa only [Inox.Quotient.simpleT] using hs h
  · intro T h; simpa only [Inox.Quotient.simpleT] using h
  · intro K V hK hV; simp only [Inox.Quotient.simpleT, hK, hV, Bool.and_self]
  · intro s Ts _ _ h; simpa only [Inox.Quotient.simpleT] using hs h

theorem quant_simple : ∀ {Ts : List Ty}, (∀ T ∈ Ts, QuantTy P T) → Inox.Quotient.simpleA Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [Inox.Quotient.simpleA, fc_simple (h T (.head _)), quant_simple fun U hU => h U (.tail _ hU), Bool.and_self]

/-- The typings of values at closed types without functions are determined, and give values of type-checked closures. -/
theorem params_det_closed (hO : O.Sound) (hT : O.Answered) {ps : List Param}
    (hp : ∀ T ∈ param_types ps, QuantTy P T) (env : Env) (xs : List Value) :
    (∃ β, O.DetC SQ (.params_have_types P env xs ps) β) ∧
      (O.DetC SQ (.params_have_types P env xs ps) true → TCVL O P (param_types ps) xs) := by
  obtain ⟨⟨β, h⟩, i⟩ := params_ok (O := O) (P := P) (Q := fun T x => TCV O P T x) xs ps env (by
    intro env' he x _ T hT
    obtain ⟨tys', w⟩ := env'
    obtain ⟨L, hL, hq⟩ := hp T hT
    obtain ⟨w1, i1⟩ := sortsTy_ok hO hL _ x (Nat.lt_succ_self _) 1 noS tys' w (fun _ => false) T (sen_none _ _) hq
    exact ⟨w1, fun h => by have := (i1 h).1; rwa [dsubst_noS] at this⟩)
  have hc := Oracle.Det.detC (S := SQ) sq_equivalence hT.rhs_sq h
  refine ⟨⟨β, hc⟩, fun hd => ?_⟩
  cases Oracle.DetC.classFun sq_equivalence hT.rhs_sq hd (sq_equivalence.refl _) hc
  exact tcvl_iff_forall₂.2 (i h)

/-- The typing of values at types of `QuantOk` is determined, and gives values of type-checked closures. -/
theorem params_det (hO : O.Sound) (hT : O.Answered) {ps : List Param} (hp : ∀ T ∈ param_types ps, QuantOk P tys T)
    (vs : List Binding) (xs : List Value) :
    (∃ β, O.DetC SQ (.params_have_types P (.Env tys vs) xs ps) β) ∧
      (O.DetC SQ (.params_have_types P (.Env tys vs) xs ps) true → TCVL O P (Intended.resolveA tys (param_types ps)) xs) := by
  have hq := quant_types hp
  have hlen : (param_ids ps).length = (Intended.resolveA tys (param_types ps)).length := by
    simp [resolveA_length, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
  have ht := (Inox.Encoded.param_types_zip hlen).1
  have hs : SQ (.params_have_types P (.Env tys vs) xs ps) (.params_have_types P (.Env [] []) xs
      (zip_params (param_ids ps) (Intended.resolveA tys (param_types ps)))) :=
    Inox.Quotient.sq_bound (quant_simple hq) (by rw [ht, Inox.QEquiv.resolveA_nil])
  obtain ⟨⟨β, h1⟩, h2⟩ := params_det_closed hO hT (ps := zip_params (param_ids ps) (Intended.resolveA tys (param_types ps)))
    (by rw [ht]; exact hq) (.Env [] []) xs
  exact ⟨⟨β, h1.inv hT.rhs_sq (sq_equivalence.symm hs)⟩, fun h => ht ▸ h2 (h.inv hT.rhs_sq hs)⟩

/-- They are the same in environments of the same type bindings. -/
theorem params_same (hT : O.Answered) {ps : List Param} (hp : ∀ T ∈ param_types ps, QuantOk P tys T)
    {vs1 vs2 : List Binding} {xs : List Value} {β : Bool}
    (h : O.DetC SQ (.params_have_types P (.Env tys vs1) xs ps) β) :
    O.DetC SQ (.params_have_types P (.Env tys vs2) xs ps) β :=
  h.inv hT.rhs_sq (Inox.Quotient.sq_bound (quant_simple (quant_types hp)) rfl)

/-! ## Truths with other answers -/

section
variable {qa1 qa2 : Question → Bool} {c1 c2 : Env}

theorem lists_mono : ∀ {es : List Expr},
    (∀ e ∈ es, ∀ pos, qa1 (asksHolds P pos c1 e) = true → qa2 (asksHolds P pos c2 e) = true) →
    (all_hold_with O qa1 P c1 es = true → all_hold_with O qa2 P c2 es = true) ∧
      (some_holds_with O qa1 P c1 es = true → some_holds_with O qa2 P c2 es = true) ∧
      (all_fail_with O qa1 P c1 es = true → all_fail_with O qa2 P c2 es = true) ∧
      (some_fails_with O qa1 P c1 es = true → some_fails_with O qa2 P c2 es = true)
  | [], _ => ⟨id, id, id, id⟩
  | e :: es, h => by
    obtain ⟨h1, h2, h3, h4⟩ := lists_mono (es := es) fun e he => h e (.tail _ he)
    have ha : qa1 (.holds P c1 e) = true → qa2 (.holds P c2 e) = true := h e (.head _) true
    have hb : qa1 (.fails P c1 e) = true → qa2 (.fails P c2 e) = true := h e (.head _) false
    simp only [all_hold_with, some_holds_with, all_fail_with, some_fails_with, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun h => ⟨ha h.1, h1 h.2⟩, fun h => h.imp ha fun h => ⟨hb h.1, h2 h.2⟩, fun h => ⟨hb h.1, h3 h.2⟩,
      fun h => h.imp hb fun h => ⟨ha h.1, h4 h.2⟩⟩
end

/-- Free variables of the operands of a proposition, but those that it binds, are its own. -/
def SubFree (a p : Expr) : Prop := ∀ z, occurs_free z a = true → occurs_free z p = true

/-- With total functions, that is the truth of the body. -/
theorem bodyHolds_total (hO : O.Sound) (hpp : progPartial P = false) {qa : Question → Bool} {env : Env} {b : Expr}
    (ha : qa (.holds P env b) = true) (hr : O.rhsWith qa (.holds P env b) = true) : BodyHolds O P qa env b := by
  refine ⟨fun _ => ha, fun (hq : progPartial P = true) => absurd hq (by simp [hpp]), fun n r hr' => ?_⟩
  obtain ⟨m, v, hm, hv⟩ := (rhs_holds_iff (pos := true)).1 hr
  have := Inox.BridgeWith.eval_det hO (by rw [hr']; simp) (by rw [hm]; simp)
  rw [hr', hm] at this
  cases this
  simpa only [valT, ite_true] using hv

/-- The operands of a proposition that it binds no variables in. -/
def propKids : Expr → List Expr
  | .PropAnd es | .PropOr es => es
  | .PropNot a => [a]
  | .PropImplies a b | .PropEquals a b => [a, b]
  | .PropIf c a b => [c, a, b]
  | _ => []

/-- **The definition of a proposition reads the truths of its operands only positively.** `qa1` answers for the
environment `vs1` and `qa2` for `vs2`. -/
theorem prop_rhs {qa1 qa2 : Question → Bool}
    {vs1 vs2 : List Binding} {Γ : List (Id × Ty)} {p : Expr} (h : PropR P Q GT σ tys Γ p)
    (hop : ∀ e ∈ propKids p, sizeOf e < sizeOf p → OperR P Q GT σ tys Γ e → SubFree e p → ∀ pos,
      qa1 (asksHolds P pos (.Env tys (cvars tys vs1 p)) e) = true → qa2 (asksHolds P pos (.Env tys (cvars tys vs2 p)) e) = true)
    (hall : ∀ ps b, p = .Forall ps b → (∀ T ∈ param_types ps, QuantOk P tys T) → OperR P Q GT σ tys (paramCtx σ ps ++ Γ) b → ∀ xs,
      qa1 (.params_have_types P (.Env tys (cvars tys vs1 (.Forall ps (.BooleanLiteral true)))) xs ps) =
        qa2 (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) xs ps) ∧
      (qa2 (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) xs ps) = true →
        ∀ bs, bind_all (param_ids ps) xs = .Ok bs →
          (qa1 (.fails P (.Env tys (append_env bs (cvars tys vs1 p))) b) = true →
            qa2 (.fails P (.Env tys (append_env bs (cvars tys vs2 p))) b) = true) ∧
          (BodyHolds O P qa1 (.Env tys (append_env bs (cvars tys vs1 p))) b →
            BodyHolds O P qa2 (.Env tys (append_env bs (cvars tys vs2 p))) b))) (pos : Bool) :
    O.rhsWith qa1 (propQ P pos (.Env tys vs1) p) = true → O.rhsWith qa2 (propQ P pos (.Env tys vs2) p) = true := by
  have hf : SubFree p p := fun _ h => h
  cases h with
  | all hp hb =>
    rename_i ps b
    have hall := hall ps b rfl hp hb
    cases pos
    · simp only [propQ, Bool.false_eq_true, ite_false]
      intro h
      obtain ⟨xs, bs, h1, h2, h3⟩ := rhs_forall_fails.1 h
      rw [(hall xs).1] at h1
      exact rhs_forall_fails.2 ⟨xs, bs, h1, h2, ((hall xs).2 h1 bs h2).1 h3⟩
    · simp only [propQ, ite_true]
      intro h
      refine rhs_forall_iff.2 fun xs hx => ?_
      obtain ⟨bs, hbs, hh⟩ := rhs_forall_iff.1 h xs (by rw [(hall xs).1]; exact hx)
      exact ⟨bs, hbs, ((hall xs).2 hx bs hbs).2 hh⟩
  | and h =>
    have := lists_mono (O := O) (P := P) (es := _) fun e he => hop e he (by
      simp only [propKids] at he; have := List.sizeOf_lt_of_mem he; simp; omega) (h e he)
      fun z hz => by simp only [occurs_free]; exact occurs_free_exprs_of_mem hz he
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env]
    · exact this.2.2.2
    · exact this.1
  | or h =>
    have := lists_mono (O := O) (P := P) (es := _) fun e he => hop e he (by
      simp only [propKids] at he; have := List.sizeOf_lt_of_mem he; simp; omega) (h e he)
      fun z hz => by simp only [occurs_free]; exact occurs_free_exprs_of_mem hz he
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env]
    · exact this.2.2.1
    · exact this.2.1
  | not h =>
    have h1 := hop _ (by simp [propKids]) (by simp) h fun z hz => by simp only [occurs_free, hz]
    have ht := h1 true; have hf := h1 false
    simp only [asksHolds, ite_true, Bool.false_eq_true, ite_false] at ht hf
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env]
    · exact ht
    · exact hf
  | implies ha hb =>
    have h1 := hop _ (by simp [propKids]) (by simp; omega) ha fun z hz => by simp only [occurs_free, hz, Bool.true_or]
    have h2 := hop _ (by simp [propKids]) (by simp) hb fun z hz => by simp only [occurs_free, hz, Bool.or_true]
    have ht1 := h1 true; have hf1 := h1 false; have ht2 := h2 true; have hf2 := h2 false
    simp only [asksHolds, ite_true, Bool.false_eq_true, ite_false] at ht1 hf1 ht2 hf2
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.and_eq_true, Bool.or_eq_true]
    · exact fun h => ⟨ht1 h.1, hf2 h.2⟩
    · exact fun h => h.imp hf1 fun h => ⟨ht1 h.1, ht2 h.2⟩
  | equals ha hb =>
    have h1 := hop _ (by simp [propKids]) (by simp; omega) ha fun z hz => by simp only [occurs_free, hz, Bool.true_or]
    have h2 := hop _ (by simp [propKids]) (by simp) hb fun z hz => by simp only [occurs_free, hz, Bool.or_true]
    have ht1 := h1 true; have hf1 := h1 false; have ht2 := h2 true; have hf2 := h2 false
    simp only [asksHolds, ite_true, Bool.false_eq_true, ite_false] at ht1 hf1 ht2 hf2
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.and_eq_true, Bool.or_eq_true]
    · exact fun h => h.imp (fun h => ⟨ht1 h.1, hf2 h.2⟩) fun h => ⟨hf1 h.1, ht2 h.2⟩
    · exact fun h => h.imp (fun h => ⟨ht1 h.1, ht2 h.2⟩) fun h => ⟨hf1 h.1, hf2 h.2⟩
  | ite hc ha hb =>
    have h0 := hop _ (by simp [propKids]) (by simp; omega) hc fun z hz => by simp only [occurs_free, hz, Bool.true_or]
    have h1 := hop _ (by simp [propKids]) (by simp; omega) ha fun z hz => by simp only [occurs_free, hz, Bool.true_or, Bool.or_true]
    have h2 := hop _ (by simp [propKids]) (by simp) hb fun z hz => by simp only [occurs_free, hz, Bool.or_true]
    have ht0 := h0 true; have hf0 := h0 false
    have ht1 := h1 true; have hf1 := h1 false; have ht2 := h2 true; have hf2 := h2 false
    simp only [asksHolds, ite_true, Bool.false_eq_true, ite_false] at ht0 hf0 ht1 hf1 ht2 hf2
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.and_eq_true, Bool.or_eq_true]
    · exact fun h => h.imp (fun h => ⟨ht0 h.1, hf1 h.2⟩) fun h => ⟨hf0 h.1, hf2 h.2⟩
    · exact fun h => h.imp (fun h => ⟨ht0 h.1, ht1 h.2⟩) fun h => ⟨hf0 h.1, ht2 h.2⟩

end

end Inox.Joined
