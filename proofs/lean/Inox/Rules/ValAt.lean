/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NoSolution
public import Inox.Bridge.Binders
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
# Quantifiers over the values that Inox has of a type

A sort of Logos may have more values than the type of Inox that is lowered to it: those with irrational
numbers inside, and those without the invariants of the type. A quantifier of Logos may fail at one of these
only, where that of Inox holds. `valAt S t` is a term whose values, as `t` ranges over the sort `S`, are
those of the values of Inox, all of them (`ValsAt`). So a quantifier of Logos at `valAt` of its variable says
what that of Inox does, at any type.

`valAt` applies a function symbol that the intended model interprets (`withVals`). The symbol is a free
variable with a name that Logos reserves (`valName`): neither the steps, which give values to constants, nor the
quantifiers, whose variables have other names, change its value.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

theorem valName_reserved : ¬ Unreserved valName := by decide

/-- The term of the sort `S` whose values, for those of `t`, are the ones that Inox has. -/
def valAt (S : SmtType) (t : SmtTerm) : SmtTerm := .Apply (.Var valName (.FunType S S)) t

/-- The value of `valAt S` in the model `M` for the value `w`. -/
noncomputable def valOf (M : SmtModel) (S : SmtType) (w : SmtValue) : SmtValue :=
  __smtx_model_eval_apply M (native_model_var_lookup M valName (.FunType S S)) w

theorem eval_valAt (M : SmtModel) (S : SmtType) (t : SmtTerm) :
    __smtx_model_eval M (valAt S t) = valOf M S (__smtx_model_eval M t) := by
  rw [valAt, eval_apply_plain M rfl]
  simp only [__smtx_model_eval, valOf]

theorem typeof_valAt {D : List Data} (hD : DataOk D) {T : Ty} (hT : FragTy D T) {t : SmtTerm}
    (h : __smtx_typeof t = trT D T) : __smtx_typeof (valAt (trT D T) t) = trT D T := by
  have hw : __smtx_type_wf (.FunType (trT D T) (trT D T)) = true := by
    simp only [__smtx_type_wf, native_and, trT_component hD hT, trT_wf hD hT, Bool.and_self]
  simp [valAt, __smtx_typeof, __smtx_typeof_guard_wf, hw, native_ite, __smtx_typeof_apply, h, native_Teq,
    __smtx_typeof_guard, trT_ne hD hT]

section
variable [FunTyping] [FunCodes]

/-- The value `v` is one that the program gives the type `T`. -/
def Good (O : Oracle) (P : Program) (D : List Data) (T : Ty) (v : Value) : Prop :=
  HasV D v T ∧ ∀ E, O.has_type P (.Env [] E) v T = true

/-- The values of `valAt` at the sort of `T` in the model `M` are those of the values of `T`, where it has one. -/
structure ValsAt (O : Oracle) (P : Program) (D : List Data) (T : Ty) (M : SmtModel) : Prop where
  onto : ∀ v, Good O P D T v → valOf M (trT D T) (trV D v) = trV D v
  range : (∃ v, Good O P D T v) → ∀ w, __smtx_typeof_value w = trT D T →
    ∃ v, Good O P D T v ∧ valOf M (trT D T) w = trV D v

theorem ValsAt.of_same {O : Oracle} {P : Program} {D : List Data} {T : Ty} {M N : SmtModel}
    (h : ValsAt O P D T M) (hv : ∀ S, native_model_var_lookup N valName S = native_model_var_lookup M valName S)
    (hf : N.nativeFuns = M.nativeFuns) : ValsAt O P D T N := by
  have he : ∀ S w, valOf N S w = valOf M S w := fun S w => by
    have : __smtx_model_eval_apply N = __smtx_model_eval_apply M := by
      funext f i
      simp only [__smtx_model_eval_apply, native_eval_fun_apply, model_fun_lookup, hf]
    rw [valOf, valOf, hv, this]
  exact ⟨fun v hv => (he _ _).trans (h.onto v hv), fun hi w hw =>
    (h.range hi w hw).imp fun _ h => ⟨h.1, (he _ _).trans h.2⟩⟩

/-- The types among `Ts` that `valAt` tells the values of: of several with the same sort, the first. -/
def valTys (D : List Data) : List Ty → List Ty
  | [] => []
  | T :: Ts => T :: (valTys D Ts).filter fun U => decide (trT D U ≠ trT D T)

omit [FunTyping] [FunCodes] in
theorem valTys_inj {D : List Data} : ∀ {Ts : List Ty} {T U : Ty}, T ∈ valTys D Ts → U ∈ valTys D Ts →
    trT D T = trT D U → T = U
  | [], _, _, h, _, _ => by cases h
  | V :: Ts, T, U, h, h', he => by
    rcases List.mem_cons.mp h with rfl | h <;> rcases List.mem_cons.mp h' with rfl | h'
    · rfl
    · simp only [List.mem_filter, decide_eq_true_eq] at h'
      exact absurd he.symm h'.2
    · simp only [List.mem_filter, decide_eq_true_eq] at h
      exact absurd he h.2
    · exact valTys_inj (List.mem_of_mem_filter h) (List.mem_of_mem_filter h') he

/-! ## Some value of a type -/

/-- A value of the type `T`, within `n` levels of datatypes and tuples. -/
def someV (D : List Data) : Nat → Ty → Option Value
  | 0, _ => none
  | n + 1, T => match T with
    | .IntegerType => some (.IntV 0)
    | .BooleanType => some (.BoolV true)
    | .RealType => some (.RealV 0 1)
    | .BVType s w => some (.BVV s w 0)
    | .StringType => some (.StringV [])
    | .SetType A => some (.SetV A [])
    | .MapType A B => (someV D n B).map (.MapV A B [])
    | .TupleType Ts => (Ts.mapM (someV D n)).map .TupleV
    | .ADTType s [] => (findData D s).bind fun d => d.ctors.findSome? fun c =>
        match findCtor D c.1 with
        | some (d', _, fs) =>
          if d'.name = s then (fs.mapM fun f => someV D n f.2).map (.ADTV c.1 []) else none
        | none => none
    | _ => none

theorem someVs_ok {D : List Data} {α : Type} {f : α → Option Value} {g : α → Ty} : ∀ {l : List α},
    (∀ a ∈ l, ∀ v, f a = some v → HasV D v (g a) ∧ NodupV D v) →
    ∀ {vs : List Value}, l.mapM f = some vs → HasVs D vs (l.map g) ∧ NodupVs D vs
  | [], _, vs, h => by
    rw [List.mapM_nil] at h
    cases h
    exact ⟨trivial, trivial⟩
  | a :: l, hl, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have h1 := hl a (.head _) v hv
    have h2 := someVs_ok (fun b hb => hl b (.tail _ hb)) hws
    exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

theorem someV_ok {D : List Data} (hD : DataOk D) : ∀ (n : Nat) {T : Ty} {v : Value}, FragTy D T →
    someV D n T = some v → HasV D v T ∧ NodupV D v
  | 0, _, _, _, h => by cases h
  | n + 1, T, v, hT, h => by
    have ih := fun {U : Ty} {u : Value} => someV_ok hD n (T := U) (v := u)
    unfold someV at h
    split at h
    · cases h; exact ⟨trivial, trivial⟩
    · cases h; exact ⟨trivial, trivial⟩
    · cases h; exact ⟨⟨0, rfl, rfl⟩, trivial⟩
    · cases h; exact ⟨hasV_bv_of hT (le_refl _) (by positivity), trivial⟩
    · cases h; exact ⟨fun _ h => (nomatch h), trivial⟩
    · cases h
      exact ⟨hasV_set_of hT.1 hT.2 (fun _ h => nomatch h), List.nodup_nil, trivial⟩
    · next A B =>
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := ih hT.2.1 hd
      exact ⟨hasV_map_of hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 h1 (fun _ h => nomatch h),
        List.nodup_nil, h2, trivial⟩
    · next Ts =>
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
      have := someVs_ok (D := D) (g := id) (fun U hU v hv => ih (fragTys_iff.mp hT.1 U hU) hv) hvs
      rw [List.map_id] at this
      exact ⟨⟨hT, this.1⟩, this.2⟩
    · next s =>
      obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, -, h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      swap
      · cases h
      next d' i fs hc =>
      split at h
      swap
      · cases h
      next hn =>
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hd', hci⟩ := findCtor_spec hc
      have := someVs_ok (D := D) (g := Prod.snd) (fun f hf v hv =>
        ih (hD.fields d' hd' _ (List.mem_of_getElem? hci) f hf) hv) hvs
      exact ⟨⟨rfl, d', i, fs, hc, hn, this.1⟩, this.2⟩
    · cases h

/-! ## The model that interprets the symbols -/

/-- The value `w` is that of a value of a type of `Ts` with the sort `S`. -/
def IsVal (O : Oracle) (P : Program) (D : List Data) (Ts : List Ty) (S : SmtType) (w : SmtValue) : Prop :=
  ∃ T ∈ Ts, trT D T = S ∧ FragTy D T ∧ ∃ v, Good O P D T v ∧ trV D v = w

open Classical in
/-- The function of `valAt` at the sort `S`: `w` where it is the value of one of Inox, and otherwise another
that is, or `fb` where there is none. -/
noncomputable def valFn (O : Oracle) (P : Program) (D : List Data) (Ts : List Ty) (S : SmtType)
    (w fb : SmtValue) : SmtValue :=
  if IsVal O P D Ts S w then w else if h : ∃ u, IsVal O P D Ts S u then h.choose else fb

theorem valFn_cases {O : Oracle} {P : Program} {D : List Data} {Ts : List Ty} {S : SmtType} {w fb : SmtValue} :
    IsVal O P D Ts S (valFn O P D Ts S w fb) ∨
      ((∀ u, ¬ IsVal O P D Ts S u) ∧ valFn O P D Ts S w fb = fb) := by
  unfold valFn
  split
  · next h => exact .inl h
  split
  · next h => exact .inl h.choose_spec
  · next h => exact .inr ⟨fun u hu => h ⟨u, hu⟩, rfl⟩

/-- The identifier of the function of `valAt` at the sort `S`, which codes no function of a program. -/
def valId (cd : Codes) (S : SmtType) : ModelId := cd.code valName .None [.Fun 0 S S]

open Classical in
/-- The model `M` with the functions of `valAt` for the types `Ts`. -/
noncomputable def withVals (O : Oracle) (P : Program) (D : List Data) (Ts : List Ty) (cd : Codes) (M : SmtModel) :
    SmtModel where
  values := fun k => match k with
    | ⟨true, s, .FunType A B⟩ =>
      if s = valName ∧ A = B then .Fun (valId cd A) A A else M.values ⟨true, s, .FunType A B⟩
    | k => M.values k
  nativeFuns := fun fid A B i =>
    if fid = valId cd A ∧ A = B then valFn O P D Ts A i (M.nativeFuns fid A B i) else M.nativeFuns fid A B i
  usortDom := M.usortDom

theorem wf_withVals {O : Oracle} {P : Program} {D : List Data} (hD : DataOk D) (Ts : List Ty) (cd : Codes)
    {M : SmtModel} (h : model_wf M) : model_wf (withVals O P D Ts cd M) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun b s T hT => ?_, fun b s T hT => ?_, fun fid A B i hT hi => ?_, h4⟩
  · simp only [withVals]
    split
    · next heq =>
      cases heq
      split
      · next h => obtain ⟨-, rfl⟩ := h; rfl
      · exact h1 _ _ _ hT
    · exact h1 _ _ _ hT
  · simp only [withVals]
    split
    · next heq =>
      cases heq
      split
      · next h => obtain ⟨-, rfl⟩ := h; rfl
      · exact h2 _ _ _ hT
    · exact h2 _ _ _ hT
  · have hM := h3 fid A B i hT hi
    simp only [native_eval_fun_apply, model_fun_lookup] at hM ⊢
    by_cases hd : fid = native_default_fun_id
    · simp only [hd, ↓reduceIte] at hM ⊢; exact hM
    · simp only [hd, ↓reduceIte] at hM ⊢
      simp only [withVals]
      split
      · next hc =>
        obtain ⟨-, rfl⟩ := hc
        rcases valFn_cases (O := O) (P := P) (D := D) (Ts := Ts) (S := A) (w := i)
          (fb := M.nativeFuns fid A A i) with ⟨T, -, rfl, -, v, hv, he⟩ | ⟨-, he⟩
        · rw [← he]
          exact typed_trV hD M valName hv.1
        · rw [he]; exact hM
      · exact hM

/-- The functions of `valAt` in the intended model over `withVals`, whatever is built on it. -/
theorem valsAt_of {O : Oracle} {P : Program} {D : List Data} (hD : DataOk D) {Ts : List Ty} {cd : Codes}
    {M N : SmtModel} (hv : ∀ S, native_model_var_lookup N valName S =
      native_model_var_lookup (withVals O P D (valTys D Ts) cd M) valName S)
    (hf : ∀ S, N.nativeFuns (valId cd S) S S =
      (withVals O P D (valTys D Ts) cd M).nativeFuns (valId cd S) S S)
    {T : Ty} (hT : T ∈ valTys D Ts) (hF : FragTy D T) : ValsAt O P D T N := by
  have he : ∀ w, w ≠ .NotValue → valOf N (trT D T) w =
      valFn O P D (valTys D Ts) (trT D T) w (M.nativeFuns (valId cd (trT D T)) (trT D T) (trT D T) w) := by
    intro w hw
    rw [valOf, hv]
    simp only [native_model_var_lookup, withVals, and_self, ↓reduceIte]
    rw [eval_apply_fun _ hw]
    have hne : valId cd (trT D T) ≠ 0 := cd.ne _ _ _
    simp only [native_eval_fun_apply, native_default_fun_id, model_fun_lookup, hne, ↓reduceIte, hf]
    simp only [withVals, and_self, ↓reduceIte]
  refine ⟨fun v hv => ?_, fun ⟨u, hu⟩ w hw => ?_⟩
  · rw [he _ (trV_ne hD hv.1)]
    exact ite_eq_left ⟨T, hT, rfl, hF, v, hv, rfl⟩
  · rw [he w (by rintro rfl; exact trT_ne hD hF (hw.symm.trans rfl))]
    rcases valFn_cases (O := O) (P := P) (D := D) (Ts := valTys D Ts) (S := trT D T) (w := w)
      (fb := M.nativeFuns (valId cd (trT D T)) (trT D T) (trT D T) w) with ⟨U, hU, hS, -, v, hv, h⟩ | ⟨h, -⟩
    · cases valTys_inj hU hT hS
      exact ⟨v, hv, h.symm⟩
    · exact absurd ⟨T, hT, rfl, hF, u, hu, rfl⟩ (h (trV D u))

/-- The intended model over `withVals` has its functions. -/
theorem valsAt_star {O : Oracle} {P : Program} {D : List Data} {S : List Sig} (hS : SigOk D S)
    (I : Def → List SmtValue → SmtValue) {Ts : List Ty} {cd : Codes} {M : SmtModel}
    {N : SmtModel} (hv : ∀ s A, N.values ⟨true, s, A⟩ = (withVals O P D (valTys D Ts) cd M).values ⟨true, s, A⟩)
    {M0 : SmtModel} (hf : ∀ A, M0.nativeFuns (valId cd A) A A =
      (withVals O P D (valTys D Ts) cd M).nativeFuns (valId cd A) A A) :
    (∀ s A, (Model.star (defs D S) I M0 cd N).values ⟨true, s, A⟩ =
      (withVals O P D (valTys D Ts) cd M).values ⟨true, s, A⟩) ∧
    ∀ A, (Model.star (defs D S) I M0 cd N).nativeFuns (valId cd A) A A =
      (withVals O P D (valTys D Ts) cd M).nativeFuns (valId cd A) A A := by
  refine ⟨fun s A => by simp only [Model.star, ↓reduceIte, hv], fun A => ?_⟩
  rw [← hf]
  funext i
  have : Model.lookup (defs D S) valName .None = none := by
    unfold Model.lookup
    refine List.find?_eq_none.mpr fun d hd h => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have h := h.2
    simp only [Sig.toDef] at h
    cases hp : ptys D s.params with
    | nil => rw [hp] at h; exact trT_ne hS.data (hS.ret s hs) h
    | cons p ps => rw [hp] at h; cases h
  simp only [Model.star, fns, valId, cd.decode_code, this]

end

end Inox.Rules
