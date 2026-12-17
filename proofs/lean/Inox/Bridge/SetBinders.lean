/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Binders

/-!
# Quantifiers over sets

The parameter of a quantifier may be a set of elements of a type of `QBaseTy`. Its values for the
bridge (`HasV`) are those whose elements have the type; the program also asks that the elements
be distinct, which the SMT values of the bridge are where the elements' values are (`NodupV`).
Where they are, the program gives the value the type, whatever the environment
(`has_type_iff`), and each canonical SMT set of the sort of the type is the value of such a set
(`value_of_typeof`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

/-! ## Distinct values -/

/-- A list of values that the equality of the semantics compares by `κ` is of distinct values
when their values of `κ` are. -/
theorem distinct_of_eq {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {β : Type} [DecidableEq β]
    {κ : Value → β} :
    ∀ {xs : List Value}, (∀ a ∈ xs, ∀ b ∈ xs, O.value_eq P fuel a b = .Ok (decide (κ a = κ b))) →
      distinct_values O P fuel xs = .Ok (decide ((xs.map κ).Nodup))
  | [], _ => by simp [distinct_values]
  | x :: xs, h => by
    have hc : ∀ (ys : List Value), (∀ y ∈ ys, y ∈ xs) →
        O.set_contains P fuel ys x = .Ok (decide (∃ y ∈ ys, κ y = κ x)) := by
      intro ys hys
      induction ys with
      | nil => rw [hO.set_contains]; simp
      | cons y ys ih =>
        rw [hO.set_contains]
        simp only [h y (.tail _ (hys y (.head _))) x (.head _)]
        by_cases hy : κ y = κ x
        · have : ∃ z ∈ y :: ys, κ z = κ x := ⟨y, by simp, hy⟩
          simp [hy, this]
        · simp only [hy, decide_false, Bool.false_eq_true, dite_false]
          rw [ih (fun z hz => hys z (.tail _ hz))]
          simp [hy]
    simp only [distinct_values, hc xs (fun _ h => h),
      distinct_of_eq hO (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)), List.map_cons,
      List.nodup_cons, List.mem_map]
    by_cases hx : ∃ y ∈ xs, κ y = κ x
    · simp [hx]
    · simp [hx]

open Classical in
/-- A list without duplicates of the members of a list. -/
theorem exists_nodup {α : Type} (l : List α) : ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2⟩ := ih
    by_cases ha : a ∈ l'
    · refine ⟨l', h1, fun b => ?_⟩
      rw [h2, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact (h2 _).mp ha
        · exact h
    · exact ⟨a :: l', List.nodup_cons.mpr ⟨ha, h1⟩, fun b => by simp [h2]⟩

/-- The SMT values of the elements of a set are distinct. -/
def NodupV (D : List Data) : Value → Prop
  | .SetV _ xs => (xs.map (trV D)).Nodup
  | _ => True

/-! ## Well-foundedness -/

section WF
variable {O : Oracle} {P : Program} {env : Env}

theorem wf_all_have_type {t : Ty} (h : ∀ v, O.WF (.has_type P env v t)) :
    ∀ xs, O.WF (.all_have_type P env xs t)
  | [] => by wf_leaf
  | v :: xs => by wf_of [h v, wf_all_have_type h xs]

theorem wf_has_type_set {A : Ty} (h : ∀ xs, O.WF (.all_have_type P env xs A)) (v : Value) :
    O.WF (.has_type P env v (.SetType A)) := by
  cases v
  case SetV B xs => wf_of [h xs]
  all_goals wf_leaf

theorem wf_set_all (hO : O.Sound) {A B : Ty} {xs : List Value}
    (hw : O.WF (.has_type P env (.SetV B xs) (.SetType A)))
    (h : O.has_type P env (.SetV B xs) (.SetType A) = true) :
    O.WF (.all_have_type P env xs A) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw] at h'
  simp only [Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2.1, h'.2.2, h])

theorem wf_all_cons (hO : O.Sound) {t : Ty} {v : Value} {xs : List Value}
    (hw : O.WF (.all_have_type P env (v :: xs) t)) (h : O.all_have_type P env (v :: xs) t = true) :
    O.WF (.has_type P env v t) ∧ O.WF (.all_have_type P env xs t) := by
  have h' := h
  rw [hO.all_have_type _ _ _ _ hw, Bool.and_eq_true] at h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])⟩

/-- The elements of a list that the program gives a type, where that is well-founded, have it,
well-foundedly. -/
theorem all_have_type_mem_w (hO : O.Sound) {t : Ty} :
    ∀ {xs : List Value}, O.WF (.all_have_type P env xs t) → O.all_have_type P env xs t = true →
      ∀ x ∈ xs, O.WF (.has_type P env x t) ∧ O.has_type P env x t = true
  | [], _, _, _, hx => nomatch hx
  | v :: xs, hw, h, x, hx => by
    obtain ⟨hw1, hw2⟩ := wf_all_cons hO hw h
    have h' := h
    rw [hO.all_have_type _ _ _ _ hw, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hw1, h'.1⟩
    · exact all_have_type_mem_w hO hw2 h'.2 x hx

theorem all_have_type_iff (hO : O.Sound) {t : Ty} (hw : ∀ v, O.WF (.has_type P env v t)) :
    ∀ xs, O.all_have_type P env xs t = true ↔ ∀ x ∈ xs, O.has_type P env x t = true
  | [] => by rw [hO.all_have_type _ _ _ _ (wf_all_have_type hw [])]; simp
  | v :: xs => by
    rw [hO.all_have_type _ _ _ _ (wf_all_have_type hw _), Bool.and_eq_true,
      all_have_type_iff hO hw xs]
    simp

end WF

/-! ## Sets of values of base types -/

section Agree
variable {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem eqTy_base {A : Ty} (hE : SetEl D A) (hb : QBaseTy D A) : EqTy D A := by
  rcases hE with h | h
  · exact h
  · cases A <;> simp_all [IsFn, QBaseTy, simpleTy]

/-- The values of a type of `QBaseTy` aren't sets. -/
theorem nodupV_base {T : Ty} (hb : QBaseTy D T) {u : Value} (h : HasV D u T) : NodupV D u := by
  cases u
  case SetV B xs =>
    rcases hb with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨hs, -⟩
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · cases T <;> simp_all [HasV, simpleTy]
  all_goals trivial

/-- The program gives a set of elements of a type of `QBaseTy` its type, whatever the environment,
where it is a value of the type for the bridge whose elements' SMT values are distinct. -/
theorem has_type_set_iff (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {A : Ty} (hT : FragTy D (.SetType A)) (hb : QBaseTy D A) (env : Env)
    (u : Value) :
    O.has_type P env u (.SetType A) = true ↔ HasV D u (.SetType A) ∧ NodupV D u := by
  have hwA : ∀ v, O.WF (.has_type P env v A) := has_type_wf_base hD hPD hpl hT.1 hb
  rw [hO.has_type _ _ _ _ (wf_has_type_set (wf_all_have_type hwA) u)]
  cases u
  case SetV B xs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [resolve_frag hO _ A hT.1, erase_frag hT.1, all_have_type_iff hO hwA xs]
    have hiff : (∀ x ∈ xs, O.has_type P env x A = true) ↔ ∀ x ∈ xs, HasV D x A :=
      ⟨fun h x hx => hasV_of_has_type_base hO hD hPD hpl hT.1 hb (h x hx),
        fun h x hx => has_type_of_hasV_base hO hD hPD hpl hT.1 hb (h x hx) env⟩
    rw [hiff]
    constructor
    · rintro ⟨hB, hxs, fuel, hd⟩
      have hd' := distinct_of_eq (fuel := fuel) (κ := trV D) hO (P := P)
        fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_base hT.2 hb) (hxs a ha) (hxs b hb')
      rw [hd'] at hd
      simp only [Result.Ok.injEq, decide_eq_true_eq] at hd
      exact ⟨hasV_set_of' hB hT.1 hT.2 hxs, hd⟩
    · rintro ⟨hv, hn⟩
      obtain ⟨B', xs', he, hB, -, hxs⟩ := hasV_set hv
      cases he
      refine ⟨hB, hxs, 0, ?_⟩
      rw [distinct_of_eq (κ := trV D) hO
        fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_base hT.2 hb) (hxs a ha) (hxs b hb')]
      exact congrArg _ (decide_eq_true (p := ((xs.map (trV D)).Nodup)) hn)
  all_goals simp [HasV]

/-- The typing of values of a type of `QPrimTy` is well-founded, whatever the program. -/
theorem has_type_wf_prim {T : Ty} (hT : QPrimTy T) (u : Value) {env : Env} :
    O.WF (.has_type P env u T) := by
  rcases hT with rfl | rfl | ⟨sg, w, rfl⟩ | rfl <;> wf_leaf

/-- The program gives the values of a type of `QPrimTy` for the bridge their type, whatever the
program and the environment: their typing reads only their kind. -/
theorem has_type_of_hasV_prim (hO : O.Sound) {T : Ty} (hT : QPrimTy T) {u : Value}
    (h : HasV D u T) (env : Env) : O.has_type P env u T = true := by
  rcases hT with rfl | rfl | ⟨sg, w, rfl⟩ | rfl
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp_all [HasV]
  · exact has_type_bv_of_hasV hO h
  · exact (str_has_type_iff hO).mpr h

/-- The program gives a set of values of a type of `QPrimTy` its type, whatever the program and
the environment, where it is a value of the type for the bridge whose elements' SMT values are
distinct. -/
theorem has_type_set_prim (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {A : Ty}
    (hT : FragTy D (.SetType A)) (hA : QPrimTy A) (env : Env) {u : Value}
    (hv : HasV D u (.SetType A)) (hn : NodupV D u) : O.has_type P env u (.SetType A) = true := by
  have hwA : ∀ v, O.WF (.has_type P env v A) := fun v => has_type_wf_prim hA v
  rw [hO.has_type _ _ _ _ (wf_has_type_set (wf_all_have_type hwA) u)]
  obtain ⟨B', xs', he, hB, -, hxs⟩ := hasV_set hv
  cases he
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [resolve_frag hO _ A hT.1, erase_frag hT.1, all_have_type_iff hO hwA xs']
  refine ⟨hB, fun x hx => has_type_of_hasV_prim hO hA (hxs x hx) env, 0, ?_⟩
  rw [distinct_of_eq (κ := trV D) hO
    fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_base hT.2 hA.base) (hxs a ha) (hxs b hb')]
  exact congrArg _ (decide_eq_true (p := ((xs'.map (trV D)).Nodup)) hn)

/-- A canonical SMT value of the sort of a set of elements of a type of `QBaseTy` is that of a set
of the type whose elements' SMT values are distinct. -/
theorem value_of_typeof_set (hD : DataOk D) {A : Ty} (hT : FragTy D (.SetType A))
    (hb : QBaseTy D A) {uc : SmtUSortDom} {w : SmtValue}
    (h : __smtx_typeof_value w = trT D (.SetType A)) (hc : __smtx_value_canonical uc w = true) :
    ∃ u, trV D u = w ∧ HasV D u (.SetType A) ∧ NodupV D u := by
  simp only [trT] at h
  obtain ⟨m, rfl⟩ := set_value_canonical h
  obtain ⟨hm, hks⟩ := set_inv uc h hc
  have hex : ∀ l : List SmtValue, (∀ j ∈ l, j ∈ keys m) → ∀ j ∈ l, ∃ v, HasV D v A ∧ j = trV D v :=
    fun l hl j hj => by
      obtain ⟨v, hv, hvT⟩ := value_of_typeof_base hD hT.1 hb (hks j (hl j hj)).1
      exact ⟨v, hvT, hv.symm⟩
  obtain ⟨ws, hws, hmem⟩ := exists_nodup (keys m)
  obtain ⟨xs, hxs, rfl⟩ := exists_all (hex ws fun j hj => (hmem j).mp hj)
  obtain ⟨ys, hys, hkeys⟩ := exists_all (hex (keys m) fun _ h => h)
  refine ⟨.SetV A xs, ?_, hasV_set_of hT.1 hT.2 hxs, hws⟩
  rw [(trV_set_eq hD hT.1 hxs hys).mpr fun v => by rw [hmem v, hkeys]]
  simp only [trV, trVl_eq, erase_frag hT.1]
  rw [← hkeys]
  exact congrArg SmtValue.Set hm.symm

/-! ## The parameters of quantifiers -/

/-- The typing of values of the type of the parameter of a quantifier is well-founded. -/
theorem qbinder_wf (hD : DataOk D) (hPD : ProgData D P) (hpl : ProgPlain D P)
    {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) (u : Value) :
    O.WF (.has_type P env u T) := by
  rcases hB.data with hb | ⟨A, rfl, hb⟩
  · exact has_type_wf_base hD hPD hpl hB.ty hb u
  · exact wf_has_type_set (wf_all_have_type (has_type_wf_base hD hPD hpl hB.ty.1 hb)) u

/-- The program gives a value the type of the parameter of a quantifier, whatever the
environment, where it is a value of the type for the bridge whose elements' SMT values, for a
set, are distinct. -/
theorem has_type_iff (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) (hpl : ProgPlain D P)
    {x : Id} {T : Ty} (hB : QBinder D S x T) (env : Env) (u : Value) :
    O.has_type P env u T = true ↔ HasV D u T ∧ NodupV D u := by
  rcases hB.data with hb | ⟨A, rfl, hb⟩
  · exact ⟨fun h => let hv := hasV_of_has_type_base hO hD hPD hpl hB.ty hb h; ⟨hv, nodupV_base hb hv⟩,
      fun h => has_type_of_hasV_base hO hD hPD hpl hB.ty hb h.1 env⟩
  · exact has_type_set_iff hO hD hPD hpl hB.ty hb env u

/-- The program gives a type each of its values for the bridge whose elements' SMT values, for a
set, are distinct, whatever the environment: what instantiating a universal quantifier over the
type at a value of a model takes. -/
def QTyped (O : Oracle) (P : Program) (D : List Data) (T : Ty) : Prop :=
  ∀ env u, HasV D u T → NodupV D u → O.has_type P env u T = true

/-- In a program whose fields are not refined, the type of the parameter of a quantifier is
`QTyped`. -/
theorem QBinder.typed (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) (hpl : ProgPlain D P)
    {x : Id} {T : Ty} (hB : QBinder D S x T) : QTyped O P D T :=
  fun env u hv hn => (has_type_iff hO hD hPD hpl hB env u).mpr ⟨hv, hn⟩

/-- In any program, refined fields or not, the type of the parameter of a quantifier whose typing
reads no constructor (`dataFree`) is `QTyped`. -/
theorem QBinder.typed_dataFree (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {x : Id} {T : Ty} (hB : QBinder D S x T) (hf : dataFree T = true) : QTyped O P D T := by
  intro env u hv hn
  rcases hB.data with hb | ⟨A, rfl, hb⟩
  · exact has_type_of_hasV_prim hO (hb.prim hf) hv env
  · exact has_type_set_prim hO hD hPD hB.ty (hb.prim (by simpa [dataFree] using hf)) env hv hn

theorem hasV_of_has_type (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (h : O.has_type P env u T = true) : HasV D u T :=
  ((has_type_iff hO hD hPD hpl hB env u).mp h).1

/-- The value of Inox of the type of the parameter of a quantifier that the program gives it, in
datatypes whose fields may be refined, is a value of the type for the bridge. -/
theorem hasV_of_has_type_w (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (hw : O.WF (.has_type P env u T)) (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hB.data with hb | ⟨A, rfl, hb⟩
  · exact hasV_of_has_type_w_base hO hD hPD hB.ty hb hw h
  · cases u
    case SetV B xs =>
      have hwA := wf_set_all hO hw h
      have h' := h
      rw [hO.has_type _ _ _ _ hw] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [resolve_frag hO _ A hB.ty.1, erase_frag hB.ty.1] at h'
      have hall := all_have_type_mem_w hO hwA h'.2.1
      exact hasV_set_of' h'.1 hB.ty.1 hB.ty.2 fun x hx =>
        hasV_of_has_type_w_base hO hD hPD hB.ty.1 hb (hall x hx).1 (hall x hx).2
    all_goals (rw [hO.has_type _ _ _ _ hw] at h; simp at h)

/-- The elements of a list that the program gives a type have it, for an oracle of
`Oracle.TypingWF`. -/
theorem all_have_type_memC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P env xs t = true →
      ∀ x ∈ xs, O.has_type P env x t = true
  | [], _, _, hx => nomatch hx
  | v :: xs, h, x, hx => by
    rw [(hTW.so hO).all_have_type _ _ _ _ (hTW.wf (q := .all_have_type _ _ _ _) h),
      Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_memC hO hTW h.2 x hx

/-- `hasV_of_has_type_w`, for an oracle of `Oracle.TypingWF`. -/
theorem hasV_of_has_typeC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    (hPD : ProgData D P) {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hB.data with hb | ⟨A, rfl, hb⟩
  · exact hasV_of_has_type_w_baseC hO hTW hD hPD hB.ty hb h
  · cases u
    case SetV B xs =>
      have h' := h
      rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h)] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [resolve_frag hO _ A hB.ty.1, erase_frag hB.ty.1] at h'
      have hall := all_have_type_memC hO hTW h'.2.1
      exact hasV_set_of' h'.1 hB.ty.1 hB.ty.2 fun x hx =>
        hasV_of_has_type_w_baseC hO hTW hD hPD hB.ty.1 hb (hall x hx)
    all_goals (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h)

/-- A canonical value of Logos of the sort of the type of the parameter of a quantifier is that of
a value of Inox of its type, which the program gives the type. -/
theorem value_of_typeof (hD : DataOk D) {x : Id} {T : Ty} (hB : QBinder D S x T)
    {uc : SmtUSortDom} {w : SmtValue} (h : __smtx_typeof_value w = trT D T)
    (hc : __smtx_value_canonical uc w = true) :
    ∃ u, trV D u = w ∧ HasV D u T ∧ NodupV D u := by
  rcases hB.data with hb | ⟨A, rfl, hb⟩
  · obtain ⟨u, hu, hv⟩ := value_of_typeof_base hD hB.ty hb h
    exact ⟨u, hu, hv, nodupV_base hb hv⟩
  · exact value_of_typeof_set hD hB.ty hb h hc

end Agree

end Inox.Bridge
