/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypeOfBridge
public import Inox.DeclaredErase
public import Inox.Joined.EqElems
public import Inox.Joined.LamTREval
public import Inox.Joined.TcvEquiv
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
# Admissible values are type-checked values

A value that `semantics.md` admits at a type (`admissible`: it is equivalent to a value whose
closures, and the closures they capture, have bodies that its erased type check accepts, with
function instances whose bodies it accepts) is a value of `TCW` at the erased type
(`tcv_of_admissible`), as equivalent values are alike (`tcva_ev`), which the typed relation relates to
itself (`tcv_tr`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Equivalent (EV EVs EB EM eqv_symm)

theorem base_value_eq (t : Ty) (v : Value) :
    (base_value t v && value_in_range v) = baseV t v := by
  cases t <;> cases v <;> simp [base_value, baseV, value_in_range] <;> rfl

theorem lookup_var_size : ∀ {vars : List Binding} {x : Id} {a : Value},
    lookup_var vars x = .Ok a → sizeOf a < sizeOf vars
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, x, a, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := lookup_var_size h; simp; omega

theorem bound_of_ctx_bound {vars : List Binding} {x : Id} : ∀ {ctx : List Param},
    ctx_bound ctx vars = true → (ctx_type ctx x).isSome = true → ∃ a, lookup_var vars x = .Ok a
  | [], _, h => by simp [ctx_type] at h
  | .Param y t :: rest, hb, h => by
    simp only [ctx_bound, Bool.and_eq_true] at hb
    simp only [ctx_type] at h
    by_cases hxy : x = y
    · subst hxy
      split at hb
      · rename_i a ha; exact ⟨a, ha⟩
      · simp at hb
    · simp only [hxy] at h
      exact bound_of_ctx_bound hb.2 h

theorem covers_of {ctx : List Param} {e : Expr} {x : Id} {a : Value} (hx : occurs_free x e = true) :
    ∀ {vars : List Binding}, ctx_covers ctx vars e = true → lookup_var vars x = .Ok a →
      (ctx_type ctx x).isSome = true
  | [], _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, hc, h => by
    simp only [ctx_covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', is_some_type_eq] at hc
    simp only [lookup_var] at h
    by_cases hxy : x = y
    · subst hxy
      rcases hc.1 with h1 | h1
      · rw [hx] at h1; cases h1
      · exact h1
    · simp only [hxy, dite_false] at h
      exact covers_of hx hc.2 h

/-- A context of variables that the environment binds, that types those of them that `e` reads. -/
theorem ctxBound_of {ctx : List Param} {vars : List Binding} {e : Expr}
    (hb : ctx_bound ctx vars = true) (hc : ctx_covers ctx vars e = true) :
    CtxBound (ctxL ctx) vars e := by
  intro x hx
  rw [← ctx_type_eq]
  exact ⟨bound_of_ctx_bound hb, fun ⟨_, ha⟩ => covers_of hx hc ha⟩

open Classical in
/-- A context of variables that the environment binds, that types the free variables of `e`. -/
theorem ctxBound_of_vars {ctx : List Param} {vars : List Binding} {e : Expr}
    (hb : ctx_bound ctx vars = true) (hc : ctx_vars ctx e = true) :
    CtxBound (ctxL ctx) vars e := by
  intro x hx
  rw [← ctx_type_eq]
  refine ⟨bound_of_ctx_bound hb, fun _ => ?_⟩
  have h1 := of_decide_eq_true hc x
  simp only [hx, Bool.not_true, Bool.false_or, is_some_type_eq] at h1
  exact h1

/-- The values that a closure or a proposition captures and reads, and that are not hidden by an
earlier binding, are checked at the erased types of the context. -/
theorem captured_vals {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry}
    {ctx : List Param} : ∀ {seen : List Id} {vars : List Binding},
    captured_typed O P gt L ctx seen vars = true → ∀ x T a, mem_id x seen = false →
    ibVarTy (ctxL ctx) x = some T → lookup_var vars x = .Ok a →
    value_checks O P gt L (erase T) a = true
  | _, [], _, x, T, a, _, _, ha => by simp [lookup_var] at ha
  | seen, .Binding y w :: rest, hk, x, T, a, hs, hx, ha => by
    simp only [captured_typed] at hk
    simp only [lookup_var] at ha
    by_cases hy : mem_id y seen = true
    · simp only [hy, ↓reduceDIte] at hk
      have hxy : x ≠ y := fun h => by subst h; simp [hs] at hy
      simp only [hxy, ↓reduceDIte] at ha
      exact captured_vals hk x T a hs hx ha
    · simp only [hy, ↓reduceDIte, Bool.false_eq_true, Bool.and_eq_true] at hk
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceDIte, Result.Ok.injEq] at ha
        subst ha
        have h1 := hk.1
        rw [ctx_type_eq, hx] at h1
        exact h1
      · simp only [hxy, ↓reduceDIte] at ha
        exact captured_vals hk.2 x T a (by simp [mem_id, hxy, hs]) hx ha

theorem tcvl_of_checks {A : Ask} {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry} :
    ∀ {ts : List Ty} {xs : List Value}, erase_all ts = ts →
    (∀ a ∈ xs, ∀ t, erase t = t → value_checks O P gt L t a = true → TCVA A P t a) →
    values_check O P gt L ts xs = true → TCVLA A P ts xs
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, _, h => by simp [values_check] at h
  | _ :: _, [], _, _, h => by simp [values_check] at h
  | t :: ts, a :: xs, he, ih, h => by
    simp only [values_check, Bool.and_eq_true] at h
    simp only [erase_all, List.cons.injEq] at he
    exact .cons (ih a (.head _) t he.1 h.1)
      (tcvl_of_checks he.2 (fun b hb => ih b (.tail _ hb)) h.2)

theorem tcve_of_checks {A : Ask} {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry} {t : Ty}
    (he : erase t = t) : ∀ {xs : List Value},
    (∀ a ∈ xs, ∀ t, erase t = t → value_checks O P gt L t a = true → TCVA A P t a) →
    all_check O P gt L t xs = true → TCVEA A P t xs
  | [], _, _ => .nil
  | a :: xs, ih, h => by
    simp only [all_check, Bool.and_eq_true] at h
    exact .cons (ih a (.head _) t he h.1) (tcve_of_checks he (fun b hb => ih b (.tail _ hb)) h.2)

theorem tcvb_of_checks {A : Ask} {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry} {t : Ty}
    (he : erase t = t) : ∀ {xs : List BagEntry},
    (∀ a k, BagEntry.BagEntry a k ∈ xs → ∀ t, erase t = t → value_checks O P gt L t a = true →
      TCVA A P t a) →
    bag_check O P gt L t xs = true → TCVBA A P t xs
  | [], _, _ => .nil
  | .BagEntry a k :: xs, ih, h => by
    simp only [bag_check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons (ih a k (.head _) t he h.1.2)
      (tcvb_of_checks he (fun b j hb => ih b j (.tail _ hb)) h.2)

theorem tcvm_of_checks {A : Ask} {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry} {k w : Ty}
    (hk : erase k = k) (hw : erase w = w) : ∀ {xs : List MapEntry},
    (∀ a c, MapEntry.MapEntry a c ∈ xs → ∀ t, erase t = t →
      (value_checks O P gt L t a = true → TCVA A P t a) ∧
      (value_checks O P gt L t c = true → TCVA A P t c)) →
    map_check O P gt L k w xs = true → TCVMA A P k w xs
  | [], _, _ => .nil
  | .MapEntry a c :: xs, ih, h => by
    simp only [map_check, Bool.and_eq_true] at h
    exact .cons ((ih a c (.head _) k hk).1 h.1.1) ((ih a c (.head _) w hw).2 h.1.2)
      (tcvm_of_checks hk hw (fun b d hb => ih b d (.tail _ hb)) h.2)

/-- Erased types are not refinements. -/
theorem erase_ne_refinement {x : Id} {S : Ty} {p : Expr} : ∀ T : Ty,
    erase T ≠ .RefinementType x S p
  | .RefinementType _ T _ => by simp only [erase]; exact erase_ne_refinement T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType
  | .TupleType _ | .ADTType _ _ | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _
  | .PiType _ _ | .SigmaType _ _ => by simp [erase]

/-- What `A` asks holds of each value that the semantics admits: at a type of functions, as
`TCVA` asks it of closures (`CloAsk`), so that the closure may be opaque. -/
def AskChecked (A : Ask) (O : Oracle) (P : Program) : Prop :=
  (∀ T v, erase T = T → (∀ Ts U, T ≠ .FunctionType Ts U) →
    admissible O P (O.lambdas P) T v = true → A T v) ∧
  ∀ Ts U ps b e, admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
    CloAsk A Ts U (.ClosureV ps b e)

theorem askChecked_none {O O' : Oracle} {P : Program} : AskChecked (.none O') O P :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => .inl trivial⟩

/-- The oracle admits each admissible closure: one that type checks (`Oracle.TypingWF` gives it). -/
def AdmitsChecked (O : Oracle) (P : Program) : Prop := ∀ T ps b e,
  admissible O P (O.lambdas P) T (.ClosureV ps b e) = true → admitted O P T (.ClosureV ps b e) = true

/-- The oracle admits each admissible closure, or marks it opaque. -/
def AdmitsOrOpaque (O : Oracle) (P : Program) : Prop := ∀ Ts U ps b e,
  admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
    admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true ∨ O.Opaque P Ts U (.ClosureV ps b e)

theorem AdmitsChecked.orOpaque {O : Oracle} {P : Program} (h : AdmitsChecked O P) : AdmitsOrOpaque O P :=
  fun _ _ _ _ _ ha => .inl (h _ _ _ _ ha)

/-- What `Ask.admitted` asks of the closure of a type-checked body that is admissible, of an oracle
that admits it or marks it opaque. -/
theorem AdmitsOrOpaque.cloAsk {O : Oracle} {P : Program} (h : AdmitsOrOpaque O P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (ha : admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true) :
    CloAsk (.admitted O P) Ts U (.ClosureV ps b e) :=
  (h _ _ _ _ _ ha).imp id fun ho => opaqueAsk_opaqueTy.2 ⟨ha, ho⟩

/-- The oracle admits each admissible closure of a pure body, or marks it opaque. -/
def AdmitsPure (O : Oracle) (P : Program) : Prop := ∀ Ts U ps b e, pure_expr (pSs P) b = true →
  admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
    admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true ∨ O.Opaque P Ts U (.ClosureV ps b e)

theorem AdmitsOrOpaque.pure {O : Oracle} {P : Program} (h : AdmitsOrOpaque O P) : AdmitsPure O P :=
  fun Ts U ps b e _ ha => h Ts U ps b e ha

theorem AdmitsChecked.pure {O : Oracle} {P : Program} (h : AdmitsChecked O P) : AdmitsPure O P :=
  h.orOpaque.pure

/-- `AdmitsPure` as `TCVA` asks it of a closure. -/
theorem AdmitsPure.cloAsk {O : Oracle} {P : Program} (h : AdmitsPure O P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env} (hp : pure_expr (pSs P) b = true)
    (ha : admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true) :
    CloAsk (.admitted O P) Ts U (.ClosureV ps b e) :=
  (h _ _ _ _ _ hp ha).imp id fun ho => opaqueAsk_opaqueTy.2 ⟨ha, ho⟩

/-- Lists of equivalent values are of distinct elements alike. -/
def DistinctEv (O : Oracle) (P : Program) : Prop := ∀ {n : Int} {xs ys : List Value}, EVs xs ys →
  distinct_values O P n xs = distinct_values O P n ys

theorem distinctEv_of_respects {O : Oracle} (hR : O.Respects) {P : Program} : DistinctEv O P :=
  Inox.QEquiv.distinct_eq hR

theorem distinct_ev {O : Oracle} {P : Program} (hR : DistinctEv O P) {xs ys : List Value}
    (h : ∃ n, distinct_values O P n xs = .Ok true) (he : EVs xs ys) :
    ∃ n, distinct_values O P n ys = .Ok true :=
  let ⟨n, hn⟩ := h
  ⟨n, (hR he).symm.trans hn⟩

theorem bag_counts_ev : ∀ {xs ys : List BagEntry}, EB xs ys → (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) →
    ∀ x k, BagEntry.BagEntry x k ∈ ys → 0 < k
  | [], [], _, _ => fun _ _ h => by simp at h
  | [], _ :: _, h, _ => by simp [EB] at h
  | _ :: _, [], h, _ => by simp [EB] at h
  | .BagEntry a j :: xs, .BagEntry b k :: ys, h, hk => by
    simp only [EB, Inox.Equivalent.bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, -⟩, h⟩ := h
    intro x k' hx
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; exact hk a _ (.head _)
    · exact bag_counts_ev h (fun y i hy => hk y i (.tail _ hy)) x k' hx

theorem bag_counts_of_checks {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry} {t : Ty} :
    ∀ {xs : List BagEntry}, bag_check O P gt L t xs = true → ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k
  | [], _ => fun _ _ h => by simp at h
  | .BagEntry a j :: xs, h => by
    simp only [bag_check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x k hx
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; exact h.1.1
    · exact bag_counts_of_checks h.2 x k hx

theorem bag_elem_type_eq {P : Program} (T : Ty) :
    bag_elem_type P T = eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T := by
  cases P; simp only [bag_elem_type, eq_type_eq, eq_sorts_eq, pCs, pSs]

/-- The semantics admits closures equivalent to admitted ones at their types. -/
def AdmittedEv (O : Oracle) (P : Program) : Prop := ∀ Ts U v w, EV v w →
  admitted O P (.FunctionType Ts U) w = true → admitted O P (.FunctionType Ts U) v = true

/-- Closures equivalent to opaque ones are opaque alike. -/
def OpaqueEv (O : Oracle) (P : Program) : Prop := ∀ Ts U v w, EV v w →
  O.Opaque P Ts U w → O.Opaque P Ts U v

theorem _root_.Inox.Semantics.Oracle.NoOpaque.ev {O : Oracle} {P : Program} (h : O.NoOpaque P) :
    OpaqueEv O P := fun _ _ _ _ _ hw => absurd hw (h _ _ _)

/-- An oracle that admits each admissible closure admits equivalent closures alike. -/
theorem AdmitsChecked.ev {O : Oracle} {P : Program} (hAd : AdmitsChecked O P) : AdmittedEv O P := by
  intro Ts U v w hev hw
  have ha := (Inox.QEquiv.admissible_ev P _ (.FunctionType Ts U) hev).trans
    (Inox.Semantics.admissible_of_admitted hw)
  cases w with
  | ClosureV ps b e =>
    cases e
    obtain ⟨ps', b', tys, vs, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    exact hAd _ _ _ _ ha
  | _ => simp [admitted] at hw

/-- What `Ask.admitted` asks holds of equivalent values alike, where the semantics admits equivalent
closures alike. -/
theorem askEv_admitted_at {O : Oracle} {P : Program} (hR : DistinctEv O P) (hAe : AdmittedEv O P)
    (T : Ty) (hOe : (∃ ps U, T = .PiType ps U) → OpaqueEv O P) :
    ∀ v w, EV v w → Ask.admitted O P T w → Ask.admitted O P T v := by
  intro v w hev hw
  cases T with
  | FunctionType Ts U => exact hAe Ts U v w hev hw
  | SetType T =>
    cases w with
    | SetV t xs =>
      obtain ⟨_, _, rfl, -, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
      exact distinct_ev hR hw hv
    | _ => cases v <;> first | trivial | (obtain ⟨_, _, h, _⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev; cases h)
  | BagType T =>
    cases w with
    | BagV t xs =>
      obtain ⟨_, _, rfl, -, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
      exact ⟨hw.1, bag_counts_ev hv hw.2.1, distinct_ev hR hw.2.2 (Inox.QEquiv.bag_elems_ev hv)⟩
    | _ => cases v <;> first | trivial | (obtain ⟨_, _, h, _⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev; cases h)
  | MapType K V =>
    cases w with
    | MapV k t xs d =>
      obtain ⟨_, _, _, _, rfl, -, -, hv, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
      exact distinct_ev hR hw (Inox.QEquiv.map_keys_ev hv)
    | _ => cases v <;> first | trivial | (obtain ⟨_, _, _, _, h, _⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev; cases h)
  | «PiType» ps U => exact fun Ts e => ⟨(Inox.QEquiv.admissible_ev P _ _ hev).trans (hw Ts e).1,
      hOe ⟨ps, U, rfl⟩ Ts U v w hev (hw Ts e).2⟩
  | _ => simp [Ask.admitted]

/-- What `Ask.admitted` asks holds of equivalent values alike, where the semantics admits equivalent
closures alike and they are opaque alike. -/
theorem askEv_admitted {O : Oracle} {P : Program} (hR : DistinctEv O P) (hAe : AdmittedEv O P)
    (hOe : OpaqueEv O P) : AskEv (.admitted O P) :=
  fun T => askEv_admitted_at hR hAe T fun _ => hOe

open Classical in
/-- What `Ask.admitted` asks holds of the values that the semantics admits, if the oracle admits each
closure that type checks. -/
theorem askChecked_admitted {O : Oracle} {P : Program} (hR : DistinctEv O P) (hAe : AdmittedEv O P)
    (hAd : AdmitsOrOpaque O P) : AskChecked (.admitted O P) O P := by
  refine ⟨?_, fun _ _ _ _ _ ha => hAd.cloAsk ha⟩
  intro T v he hT h
  unfold admissible at h
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hev, -, hk⟩ := hg
  rw [he] at hk
  refine askEv_admitted_at hR hAe T (fun ⟨_, _, e⟩ => by subst e; simp [erase] at he) v w hev ?_
  unfold value_checks at hk
  cases T with
  | FunctionType Ts U => exact absurd rfl (hT Ts U)
  | SetType T =>
    cases w with
    | SetV t xs =>
      simp only [Bool.and_eq_true] at hk
      obtain ⟨n, hn⟩ := of_decide_eq_true hk.1.2.2
      exact ⟨n, of_decide_eq_true hn⟩
    | _ => simp at hk
  | BagType T =>
    cases w with
    | BagV t xs =>
      simp only [Bool.and_eq_true] at hk
      obtain ⟨n, hn⟩ := of_decide_eq_true hk.2
      exact ⟨by rw [← bag_elem_type_eq]; exact hk.1.1.2, bag_counts_of_checks hk.1.2, n, of_decide_eq_true hn⟩
    | _ => simp at hk
  | MapType K V =>
    cases w with
    | MapV k t xs d =>
      simp only [Bool.and_eq_true] at hk
      obtain ⟨n, hn⟩ := of_decide_eq_true hk.1.2.2
      exact ⟨n, of_decide_eq_true hn⟩
    | _ => simp at hk
  | «PiType» => simp [erase] at he
  | _ => simp [Ask.admitted]

/-- What `Ask.admissible` asks holds of equivalent values alike. -/
theorem askEv_admissible_at {O : Oracle} {P : Program} (hR : DistinctEv O P) (T : Ty) :
    ∀ v w, EV v w → Ask.admissible O P T w → Ask.admissible O P T v := by
  intro v w hev hw
  cases T with
  | FunctionType Ts U => exact (Inox.QEquiv.admissible_ev P _ (.FunctionType Ts U) hev).trans hw
  | SetType T =>
    cases w with
    | SetV t xs =>
      obtain ⟨_, _, rfl, -, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
      exact distinct_ev hR hw hv
    | _ => cases v <;> first | trivial | (obtain ⟨_, _, h, _⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev; cases h)
  | BagType T =>
    cases w with
    | BagV t xs =>
      obtain ⟨_, _, rfl, -, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
      exact ⟨hw.1, bag_counts_ev hv hw.2.1, distinct_ev hR hw.2.2 (Inox.QEquiv.bag_elems_ev hv)⟩
    | _ => cases v <;> first | trivial | (obtain ⟨_, _, h, _⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev; cases h)
  | MapType K V =>
    cases w with
    | MapV k t xs d =>
      obtain ⟨_, _, _, _, rfl, -, -, hv, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
      exact distinct_ev hR hw (Inox.QEquiv.map_keys_ev hv)
    | _ => cases v <;> first | trivial | (obtain ⟨_, _, _, _, h, _⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev; cases h)
  | «PiType» ps U => exact fun Ts e => (Inox.QEquiv.admissible_ev P _ _ hev).trans (hw Ts e)
  | _ => simp [Ask.admissible]

/-- What `Ask.admissible` asks holds of equivalent values alike. -/
theorem askEv_admissible {O : Oracle} {P : Program} (hR : DistinctEv O P) :
    AskEv (.admissible O P) :=
  fun T => askEv_admissible_at hR T

open Classical in
/-- What `Ask.admissible` asks holds of the values that the semantics admits. -/
theorem askChecked_admissible {O : Oracle} {P : Program} (hR : DistinctEv O P) :
    AskChecked (.admissible O P) O P := by
  refine ⟨?_, fun _ _ _ _ _ ha => .inl ha⟩
  intro T v he _ h
  have h0 := h
  unfold admissible at h
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hev, -, hk⟩ := hg
  rw [he] at hk
  refine askEv_admissible_at hR T v w hev ?_
  have h1 := (Inox.QEquiv.admissible_ev P (O.lambdas P) T hev).symm.trans h0
  unfold value_checks at hk
  cases T with
  | FunctionType Ts U => exact h1
  | SetType T =>
    cases w with
    | SetV t xs =>
      simp only [Bool.and_eq_true] at hk
      obtain ⟨n, hn⟩ := of_decide_eq_true hk.1.2.2
      exact ⟨n, of_decide_eq_true hn⟩
    | _ => simp at hk
  | BagType T =>
    cases w with
    | BagV t xs =>
      simp only [Bool.and_eq_true] at hk
      obtain ⟨n, hn⟩ := of_decide_eq_true hk.2
      exact ⟨by rw [← bag_elem_type_eq]; exact hk.1.1.2, bag_counts_of_checks hk.1.2, n, of_decide_eq_true hn⟩
    | _ => simp at hk
  | MapType K V =>
    cases w with
    | MapV k t xs d =>
      simp only [Bool.and_eq_true] at hk
      obtain ⟨n, hn⟩ := of_decide_eq_true hk.1.2.2
      exact ⟨n, of_decide_eq_true hn⟩
    | _ => simp at hk
  | «PiType» => simp [erase] at he
  | _ => simp [Ask.admissible]

/-- What `A` asks of closures, sets, bags and maps includes what `Ask.admissible` asks. -/
class AsksAdmissible (A : Ask) (O : Oracle) (P : Program) : Prop where
  out : ∀ T v, A T v → Ask.admissible O P T v

instance {O : Oracle} {P : Program} : AsksAdmissible (.admissible O P) O P := ⟨fun _ _ h => h⟩

instance {O : Oracle} {P : Program} : AsksAdmissible (.admitted O P) O P :=
  ⟨fun T v h => by
    cases T <;> first
      | exact Inox.Semantics.admissible_of_admitted h
      | exact opaqueAdmAsk_of h
      | (cases v <;> exact h)⟩

/-- What an ask of admissible values asks of a closure of a type-checked body. -/
theorem CloAsk.admissible {A : Ask} {O : Oracle} {P : Program} [AsksAdmissible A O P] {Ts : List Ty}
    {U : Ty} {f : Value} (h : CloAsk A Ts U f) :
    Inox.Semantics.admissible O P (O.lambdas P) (.FunctionType Ts U) f = true :=
  h.elim (AsksAdmissible.out (O := O) (P := P) _ _) fun h =>
    opaqueAdmAsk_opaqueTy.mp (AsksAdmissible.out (O := O) (P := P) _ _ h)

/-- `CloAsk` of an ask of admissible values is that of `Ask.admissible`. -/
theorem CloAsk.toAdmissible {A : Ask} {O : Oracle} {P : Program} [AsksAdmissible A O P] {Ts : List Ty}
    {U : Ty} {f : Value} (h : CloAsk A Ts U f) : CloAsk (.admissible O P) Ts U f :=
  h.imp (AsksAdmissible.out _ _) (AsksAdmissible.out _ _)

/-- What `A` asks of values other than closures is at most what `Ask.admitted` asks. -/
class AsksData (A : Ask) (O : Oracle) (P : Program) : Prop where
  out : ∀ T v, (∀ Ts U, T ≠ .FunctionType Ts U) → Ask.admitted O P T v → A T v

instance {O : Oracle} {P : Program} : AsksData (.admitted O P) O P := ⟨fun _ _ _ h => h⟩

instance {O : Oracle} {P : Program} : AsksData (.admissible O P) O P :=
  ⟨fun T v hT h => by
    cases T <;> first
      | exact absurd rfl (hT _ _)
      | exact opaqueAdmAsk_of h
      | (cases v <;> exact h)⟩

/-- `askEv_admitted`, of an oracle that admits each closure that type checks. -/
theorem askEv_of_admits {O : Oracle} {P : Program} (hR : DistinctEv O P)
    (hAd : ∀ T ps b e, admissible O P (O.lambdas P) T (.ClosureV ps b e) = true →
      admitted O P T (.ClosureV ps b e) = true) (hOe : OpaqueEv O P) : AskEv (.admitted O P) :=
  askEv_admitted hR (AdmitsChecked.ev hAd) hOe

/-- `askChecked_admitted`, of an oracle that admits each closure that type checks. -/
theorem askChecked_of_admits {O : Oracle} {P : Program} (hR : DistinctEv O P)
    (hAd : ∀ T ps b e, admissible O P (O.lambdas P) T (.ClosureV ps b e) = true →
      admitted O P T (.ClosureV ps b e) = true) : AskChecked (.admitted O P) O P :=
  askChecked_admitted hR (AdmitsChecked.ev hAd) (AdmitsChecked.orOpaque hAd)

/-- What a value checks at depends on the erasure of a type of functions. -/
theorem value_checks_fn_erase {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry}
    {Ts : List Ty} {U : Ty} {v : Value} :
    value_checks O P gt L (erase (.FunctionType Ts U)) v = value_checks O P gt L (.FunctionType Ts U) v := by
  simp only [erase]
  unfold value_checks
  rw [erase_erase, erase_all_erase_all]

set_option linter.unusedTactic false in
/-- Contexts of declared types type their variables at declared types. -/
theorem ctxDecl_of_declared {ss : List ADTSort} {e : Expr} : ∀ {c : List Param},
    declared_params ss c = true → CtxDecl ss (ctxL c) e
  | [], _ => fun x T hx _ => by simp [ibVarTy] at hx
  | .Param y t :: c, h => fun x T hx hf => by
    simp only [declared_params, Bool.and_eq_true] at h
    simp only [ctxL_cons, ibVarTy] at hx
    split at hx
    · cases hx; exact declared_erase _ _ h.1
    · exact ctxDecl_of_declared h.2 x T hx hf

theorem declared_ctx_lookup {ss : List ADTSort} {x : Id} {u : Ty} : ∀ {c : List Param},
    declared_params ss c = true → ctx_type c x = some u → declared_type ss u = true
  | [], _, hx => by simp [ctx_type_eq, ibVarTy] at hx
  | .Param y t :: c, h, hx => by
    simp only [declared_params, Bool.and_eq_true] at h
    rw [ctx_type_eq, ctxL_cons] at hx
    simp only [ibVarTy] at hx
    split at hx
    · cases hx; exact h.1
    · exact declared_ctx_lookup h.2 (by rw [ctx_type_eq]; exact hx)

/-- A declared context stays declared when declared types replace its type parameters, and without its
refinements. -/
theorem declared_zip_subst {ss : List ADTSort} {c sub : List Param}
    (hc : declared_params ss c = true) (hs : declared_params ss sub = true) :
    declared_params ss (zip_params (param_ids c) (erase_all (subst_params sub c))) = true := by
  have hs' : ∀ x u, ctx_type sub x = some u → declared_type ss u = true :=
    fun _ _ h => declared_ctx_lookup hs h
  induction c with
  | nil => simp [param_ids, subst_params, zip_params, declared_params]
  | cons p c ih =>
    obtain ⟨y, t⟩ := p
    simp only [declared_params, Bool.and_eq_true] at hc
    simp only [param_ids, subst_params, erase_all, zip_params, declared_params, Bool.and_eq_true]
    exact ⟨declared_erase _ _ (declared_subst hs' t hc.1), ih hc.2⟩

open Classical in
set_option maxHeartbeats 1000000 in
/-- A value that the semantics checks at `t`, with instances whose bodies type check, is a value of
`TCW` at `t`, which has no refinements. -/
theorem tcva_of_checks {A : Ask} {O : Oracle} (hO : O.SoundRest) {P : Program} {gt : List Inst}
    (hAd : AskChecked A O P) (hgt : instances_ok P gt gt = true) :
    ∀ n, ∀ v : Value, sizeOf v < n → ∀ t, erase t = t →
      value_checks O P gt (O.lambdas P) t v = true → TCVA A P t v := by
  have hGT := gtOk_of_instances_ok hgt
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    have IHv : ∀ a, sizeOf a < sizeOf v → ∀ t, erase t = t →
        value_checks O P gt (O.lambdas P) t a = true → TCVA A P t a :=
      fun a ha t he h => ihn a (by omega) t he h
    suffices H : ∀ m, ∀ t, sizeOf t < m → erase t = t →
        value_checks O P gt (O.lambdas P) t v = true → TCVA A P t v from
      fun t => H _ t (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ihm =>
      intro t ht he h
      cases P with
      | Program fs cs ss is eqs x =>
      have h0 := h
      have hadm0 : admissible O (.Program fs cs ss is eqs x) (O.lambdas (.Program fs cs ss is eqs x)) t v =
          true := decide_eq_true ⟨v, gt, by
        rw [Bool.and_eq_true, Bool.and_eq_true, he]
        exact ⟨Inox.Equivalent.eqv_refl _, hgt, h0⟩⟩
      have hA : (∀ Ts U, t ≠ .FunctionType Ts U) → Asked (A t v) := fun hT => ⟨hAd.1 t v he hT hadm0⟩
      unfold value_checks at h
      cases t with
      | TupleType ts =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i xs
        exact .tuple (tcvl_of_checks (by simpa [erase] using he) (fun a ha => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp; omega)) h)
      | ADTType s tps =>
        have : Asked (A _ _) := hA (fun _ _ h => by cases h)
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i c t' xs
        split at h
        · rename_i fs hfs
          rw [field_types_eq] at hfs
          obtain ⟨Fs', hF', heF⟩ := ctorTys_erase hfs
          have het : erase_all tps = tps := by simpa [erase] using he
          rw [het] at hF' h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, heq, hety⟩, h⟩ := h
          have := tcvl_of_checks (erase_all_erase_all _) (fun a ha => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp; omega)) h
          rw [← heF] at this
          rw [equality_ok_eq] at heq
          refine .adt hF' this (fun hs => (eqEv_erase heF.symm).mp ⟨?_, _, hGT, heq⟩) rfl
          rw [sort_has_equality_eq, eq_sorts_eq, eq_types_eq, Bool.or_eq_true] at hety
          rcases hety with h' | h'
          · simp [show sortEq ss s = true from hs] at h'
          · exact h'
        · cases h
      | PropType =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i e tys vars
        obtain ⟨ctx, hctx⟩ := of_decide_eq_true h
        simp only [Bool.and_eq_true] at hctx
        obtain ⟨⟨hcv, hbd⟩, hk⟩ := hctx
        have hCB := ctxBound_of_vars hbd hcv
        rw [ctx_vars_eq] at hcv
        refine .prop (ctxL ctx) (fun z hz => List.all_eq_true.mp hcv z hz) hCB (fun y T a hy ha => ?_)
        exact IHv a (by have := lookup_var_size ha; simp; omega) _ (erase_erase T)
          (captured_vals hk y T a rfl hy ha)
      | SetType u =>
        have : Asked (A _ _) := hA (fun _ _ h => by cases h)
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i t' xs
        simp only [Bool.and_eq_true] at h
        have hu : erase u = u := by simpa [erase] using he
        exact .set (tcve_of_checks hu (fun a ha => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp; omega)) h.2)
          (storedOk_iff.mpr ⟨by simpa using h.1.1, h.1.2.1⟩)
      | BagType u =>
        have : Asked (A _ _) := hA (fun _ _ h => by cases h)
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i t' xs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hu : erase u = u := by simpa [erase] using he
        exact .bag (tcvb_of_checks hu (fun a k ha => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega)) h.1.2) h.1.1.1
      | MapType k w =>
        have : Asked (A _ _) := hA (fun _ _ h => by cases h)
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i k' t' xs d
        simp only [Bool.and_eq_true] at h
        simp only [erase, Ty.MapType.injEq] at he
        exact .map (tcvm_of_checks he.1 he.2 (fun a c ha t ht => ⟨IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t ht, IHv c
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t ht⟩) h.2.1)
          (IHv d (by simp) w he.2 h.2.2)
          ⟨storedOk_iff.mpr ⟨by simpa using h.1.1.1, h.1.2.1⟩, by simpa using h.1.1.2⟩
      | RefinementType y u p =>
        exact absurd he (by simp only [erase]; exact erase_ne_refinement _)
      | FunctionType ts u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i ps b tys vars
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hpt, h⟩ := h
        simp only [erase, Ty.FunctionType.injEq] at he
        obtain ⟨hte, hue⟩ := he
        have hpt' := of_decide_eq_true hpt
        rw [subst_types_map] at hpt'
        -- both rules type the body in a context whose captured values are checked
        have key : ∀ c : List Param, CtxBound (ctxL c) vars (.Lambda ps b) →
            declared_params (program_sorts (.Program fs cs ss is eqs x)) c = true →
            captured_typed O (.Program fs cs ss is eqs x) gt (O.lambdas (.Program fs cs ss is eqs x)) c [] vars = true →
            is_type (erase u) (type_of (.Program fs cs ss is eqs x) gt (env_subst O tys)
              (append_params (zip_params (param_ids ps)
                (erase_all (subst_types (env_subst O tys) (param_types ps)))) c) b) = true →
            TCVA A (.Program fs cs ss is eqs x) (.FunctionType ts u)
              (.ClosureV ps b (.Env tys vars)) := by
          intro c hbd hd hk hu
          simp only [is_type] at hu
          split at hu
          · rename_i U hU
            have hUu := of_decide_eq_true hu
            rw [type_of_eq fs cs ss is eqs x gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip,
              subst_types_map] at hU
            have hadm : CloAsk A
                (erase_all ((param_types ps).map (esubst fun x => (ctxL (env_subst O tys)).lookup x)))
                (erase U) (.ClosureV ps b (.Env tys vars)) := by
              rw [hpt']; subst hUu; rw [erase_erase, hte, hue]; exact hAd.2 _ _ _ _ _ hadm0
            have hc := TCVA.clo (A := A) (P := .Program fs cs ss is eqs x) (hA := ⟨hadm⟩) (tys := tys) (vs := vars)
              (instL gt) hGT (ctxL (env_subst O tys)) (ctxL c) hU hbd (fun y T a hy ha =>
                IHv a (by have := lookup_var_size ha; simp; omega) _ (erase_erase T)
                  (captured_vals hk y T a rfl hy ha)) (tyAgree_env_subst hO tys)
            subst hUu
            rwa [erase_erase, hpt', hte, hue] at hc
          · cases hu
        rcases h with h | h
        · obtain ⟨-, hc⟩ := h
          obtain ⟨c, hc⟩ := of_decide_eq_true hc
          obtain ⟨⟨⟨⟨hb, hcv⟩, hd⟩, hk⟩, hu⟩ := hc
          exact key c (ctxBound_of hb hcv) hd hk hu
        · obtain ⟨c, hc⟩ := of_decide_eq_true h
          obtain ⟨⟨⟨⟨-, hd⟩, hs⟩, ⟨hb, hcv⟩, hk⟩, hu⟩ := hc
          exact key _ (ctxBound_of hb hcv) (declared_zip_subst hd hs) hk hu
      | _ =>
        dsimp only at h
        clear hA hadm0 ihn ihm IHv hv ht hGT h0 hgt hAd
        exact .base (by
          rw [← base_value_eq]
          cases v <;> simp_all [base_value])

theorem askEv_none {O : Oracle} : AskEv (.none O) := fun _ _ _ _ _ => trivial

open Classical in
/-- A value that the semantics admits at `t` is a value of type-checked closures at the erased `t`,
with instances whose bodies type check, of what is asked of each closure that type checks. -/
theorem tcva_of_admissible {A : Ask} {O : Oracle} (hO : O.SoundRest) {P : Program}
    (hAd : AskChecked A O P) (hE : AskEv A) {t : Ty} {v : Value}
    (h : admissible O P (O.lambdas P) t v = true) : ∃ GT, GTOk P GT ∧ TCVA A P (erase t) v := by
  unfold admissible at h
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  exact ⟨_, gtOk_of_instances_ok hg.2.1, tcva_ev hO hE
    (tcva_of_checks hO hAd hg.2.1 _ w (Nat.lt_succ_self _) _ (erase_erase t) hg.2.2) hg.1⟩

/-- A value that the semantics admits at `t` is a value of `TCW` at the erased `t`, with instances
whose bodies type check. -/
theorem tcv_of_admissible {O : Oracle} (hO : O.SoundRest) {P : Program} {t : Ty} {v : Value}
    (h : admissible O P (O.lambdas P) t v = true) : ∃ GT, GTOk P GT ∧ TCW O P (erase t) v :=
  tcva_of_admissible hO askChecked_none askEv_none h

/-- A value that the semantics admits at `t` is a value of `TCV` at the erased `t`, if the oracle
admits each closure that type checks. -/
theorem tcad_of_admissible {O : Oracle} (hO : O.SoundRest) {P : Program}
    (hAd : AskChecked (.admitted O P) O P) (hE : AskEv (.admitted O P)) {t : Ty} {v : Value}
    (h : admissible O P (O.lambdas P) t v = true) : TCV O P (erase t) v :=
  let ⟨_, _, h⟩ := tcva_of_admissible hO hAd hE h; h

/-- What the semantics admits is of type-checked closures. -/
instance {O' O : Oracle} {P : Program} : AdmitsCaptured (.none O') O P :=
  ⟨fun hO _ _ h => (tcv_of_admissible hO (admissible_of_admitted h)).choose_spec.2,
    fun _ _ => trivial⟩

end Inox.Joined
