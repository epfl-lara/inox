module

public import Inox.Joined.GTMono
public import Inox.Joined.LamTROracle
public import Inox.Joined.ValueRange
public import Inox.Joined.ValueParts
public import Inox.Joined.EqElems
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
# Lemmas for "evaluation keeps the typed relation"

What the cases of `tr_step_s` (`Inox/Joined/LamTREval.lean`) use, and what each proves (`StepAt`).

A body that type checks (`tcE`), in two environments of `TEnv`, eventually has in the second a
value related (`TR`) to the one it has in the first (`tr_congr`). The proof is by induction on the
fuel, then on the body: values of the scalar types are the same on both sides, a
lambda's closures are related by `TRq.clo`, applications go through `tr_apply` and calls of the
instances of the program functions through `tr_call`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- `erase_tsubst_zip` for the erasing substitution. -/
theorem erase_esubst_zip (tps : List Id) (Us : List Ty) (T : Ty) :
    erase (esubst (fun x => (tps.zip Us).lookup x) T) =
      erase (esubst (fun x => (tps.zip (erase_all Us)).lookup x) T) :=
  erase_tsubst_zip tps Us (erase T)

section
variable {Ws : Oracle → Prop} {Os O Ot : Oracle} {P : Program} {l : Leaf}

/-- At the scalar types, related values are the same value of the type. -/
theorem tr_scalar {T : Ty} {a b : Value} (h : TRq Ws P l T a b)
    (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType) : b = a ∧ baseV T a = true := by
  cases h with
  | base h => exact ⟨rfl, h⟩
  | tuple => rcases hT with h | h | h <;> cases h
  | adt => rcases hT with h | h | h <;> cases h
  | fo | comp | sem => rcases hT with h | h | h <;> cases h
  | set _ | setS | bag _ | map _ _ | mapS _ _ | clo | prop | any | refine _ => rcases hT with h | h | h <;> cases h
  | perm _ _ ha hb hc =>
    refine ⟨?_, ?_⟩ <;> rcases hT with rfl | rfl | rfl <;>
      (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha) <;>
      (cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb) <;>
      simp_all [canonD, baseV]
  | permK _ _ ha hb hc =>
    refine ⟨?_, ?_⟩ <;> rcases hT with rfl | rfl | rfl <;>
      (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha) <;>
      (cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb) <;>
      simp_all [canonK, baseV]

theorem er_eq_of_tr {T : Ty} (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType)
    {r : Result Value} {g : Int → Result Value} (h : ER (TRq Ws P l T) r g) : ER Eq r g := by
  intro a ha
  obtain ⟨N, b, hab, hN⟩ := h a ha
  obtain ⟨hba, -⟩ := tr_scalar hab hT
  subst hba
  exact ⟨N, b, rfl, hN⟩

theorem scalarTy_eqTy {ss : List ADTSort} {E : List Id} {B : Bool} {T : Ty}
    (h : scalarTy T = true) : eqTy ss E B T = true := by
  cases T <;> simp_all [scalarTy, eqTy]

/-- The scalar type of a scalar value. -/
def tyOfV : Value → Ty
  | .IntV _ => .IntegerType
  | .BoolV _ => .BooleanType
  | .UnitV => .UnitType
  | .CharV _ => .CharType
  | .RealV _ _ => .RealType
  | .StringV _ => .StringType
  | .BVV s w _ => .BVType s w
  | .FPV e m _ => .FPType e m
  | .RoundingModeV _ => .RoundingModeType
  | .GenericV x _ => .TypeParameter x
  | _ => .UnitType

theorem baseV_ty {T : Ty} {v : Value} (h : baseV T v = true) (hs : scalarTy T = true) :
    T = tyOfV v := by
  cases T <;> cases v <;> simp_all [baseV, tyOfV, scalarTy]

/-- A scalar value that the first evaluation finds is eventually the value of the second. -/
theorem erase_sc {T : Ty} (h : scalarTy T = true) : erase T = T := by
  cases T <;> simp_all [scalarTy, erase]

theorem ev_sc {T : Ty} {r : Result Value} {g : Int → Result Value} (h : ER (TRq Ws P l (erase T)) r g)
    (hT : scalarTy T = true) {x : Value} (hx : r = .Ok x) :
    ∃ N, (∀ m, N ≤ m → g m = .Ok x) ∧ baseV T x = true := by
  rw [erase_sc hT] at h
  obtain ⟨N, b, hab, hN⟩ := h x hx
  have hv := tr_valTy hab
  have := tr_eq hab (scalarTy_eqTy hT)
  subst b
  refine ⟨N, hN, ?_⟩
  cases T <;> cases x <;> simp_all [scalarTy, valTy, baseV]

/-- A value of a scalar subresult, through `eval_int`, `eval_string`, `eval_rm`, `eval_bool`. -/
theorem ev_eq {α : Type} {r : Result α} {g : Int → Result α} (h : ER Eq r g) {x : α}
    (hx : r = .Ok x) : ∃ N, ∀ m, N ≤ m → g m = .Ok x := by
  obtain ⟨N, b, rfl, hN⟩ := h x hx
  exact ⟨N, hN⟩

theorem er_eq_sc {T : Ty} (hT : scalarTy T = true) {r : Result Value} {g : Int → Result Value}
    (h : ER (TRq Ws P l (erase T)) r g) : ER Eq r g := fun a ha =>
  let ⟨N, hN, _⟩ := ev_sc h hT ha
  ⟨N, a, rfl, hN⟩

theorem sc1_inv {r : Option Ty} {T : Ty} (h : sc1 r = some T) : r = some T ∧ scalarTy T = true := by
  unfold sc1 at h; split at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem sc2_inv {r1 r2 : Option Ty} {T : Ty} (h : sc2 r1 r2 = some T) :
    r1 = some T ∧ r2 = some T ∧ scalarTy T = true := by
  unfold sc2 at h; split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have := ebeq_sound hc.2
      subst this
      exact ⟨rfl, rfl, hc.1⟩
    · cases h
  · cases h

theorem isTy_inv {U : Ty} {r : Option Ty} (h : isTy U r = true) : r = some U := by
  unfold isTy at h; split at h
  · rw [ebeq_sound h]
  · cases h

/-- The characters of a string result are valid codes. -/
theorem str_vc {n : Int} {e1 : Env} {a : Expr} {g : Int → Result Value} {cs : List Int}
    (h : ER (TRq Ws P l (erase .StringType)) (eval Os P true n e1 a) g)
    (hv : eval_string Os P true n e1 a = .Ok cs) : valid_chars cs = true := by
  rw [eval_string] at hv
  split at hv
  · rename_i w hw
    split at hv
    · cases hv
      obtain ⟨_, _, hb⟩ := ev_sc h rfl hw
      simpa [baseV, value_in_range] using hb
    · cases hv
  all_goals cases hv

theorem er_string {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval Os P true n e1 a) (fun m => eval Ot P true m e2 a)) :
    ER Eq (eval_string Os P true n e1 a) (fun m => eval_string Ot P true m e2 a) := by
  intro v hv
  rw [eval_string] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_string, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_rm {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval Os P true n e1 a) (fun m => eval Ot P true m e2 a)) :
    ER Eq (eval_rm Os P true n e1 a) (fun m => eval_rm Ot P true m e2 a) := by
  intro v hv
  rw [eval_rm] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_rm, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_int {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval Os P true n e1 a) (fun m => eval Ot P true m e2 a)) :
    ER Eq (eval_int Os P true n e1 a) (fun m => eval_int Ot P true m e2 a) := by
  intro v hv
  rw [eval_int] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_int, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_bool {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval Os P true n e1 a) (fun m => eval Ot P true m e2 a)) :
    ER Eq (eval_bool Os P true n e1 a) (fun m => eval_bool Ot P true m e2 a) := by
  intro v hv
  rw [eval_bool] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_bool, hN m hm]⟩
    · cases hv
  all_goals cases hv

/-- A conjunction of Booleans that evaluate alike. -/
theorem er_and {n : Int} {e1 e2 : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ER Eq (eval_bool Os P true n e1 a) (fun m => eval_bool Ot P true m e2 a)) →
    ER (TRq Ws P l .BooleanType) (eval_and Os P true n e1 es) (fun m => eval_and Ot P true m e2 es)
  | [], _ => fun v hv => by
    rw [eval_and] at hv; cases hv
    exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval_and]⟩
  | a :: es, h => by
    intro v hv
    rw [eval_and] at hv
    split at hv
    · rename_i b hb
      obtain ⟨N1, b', hbb, h1⟩ := h a (.head _) b hb
      subst hbb
      by_cases hbt : b = true
      · simp only [hbt, dite_true] at hv
        obtain ⟨N2, w, hw, h2⟩ := er_and (fun x hx => h x (.tail _ hx)) v hv
        exact ⟨max N1 N2, w, hw, fun m hm => by
          dsimp only at *; rw [eval_and, h1 m (by omega)]; simp only [hbt, dite_true]
          exact h2 m (by omega)⟩
      · simp only [hbt] at hv; cases hv
        exact ⟨N1, _, .base rfl, fun m hm => by
          dsimp only at *; rw [eval_and, h1 m (by omega)]; simp [hbt]⟩
    all_goals cases hv

/-- A disjunction of Booleans that evaluate alike. -/
theorem er_or {n : Int} {e1 e2 : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ER Eq (eval_bool Os P true n e1 a) (fun m => eval_bool Ot P true m e2 a)) →
    ER (TRq Ws P l .BooleanType) (eval_or Os P true n e1 es) (fun m => eval_or Ot P true m e2 es)
  | [], _ => fun v hv => by
    rw [eval_or] at hv; cases hv
    exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval_or]⟩
  | a :: es, h => by
    intro v hv
    rw [eval_or] at hv
    split at hv
    · rename_i b hb
      obtain ⟨N1, b', hbb, h1⟩ := h a (.head _) b hb
      subst hbb
      by_cases hbt : b = true
      · simp only [hbt, dite_true] at hv; cases hv
        exact ⟨N1, _, .base rfl, fun m hm => by
          dsimp only at *; rw [eval_or, h1 m (by omega)]; simp only [hbt, dite_true]⟩
      · simp only [hbt] at hv
        obtain ⟨N2, w, hw, h2⟩ := er_or (fun x hx => h x (.tail _ hx)) v hv
        exact ⟨max N1 N2, w, hw, fun m hm => by
          dsimp only at *; rw [eval_or, h1 m (by omega)]; simp only [hbt]
          exact h2 m (by omega)⟩
    all_goals cases hv

theorem tcL_mem {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} : ∀ {es : List Expr} {As : List Ty},
    tcL cs ss GT σ Γ es = some As → ∀ a ∈ es, ∃ A ∈ As, tcE cs ss GT σ Γ a = some A
  | [], _, _, a, ha => by cases ha
  | e :: es, As, h, a, ha => by
    simp only [tcL] at h
    split at h
    · rename_i T Ts hT hTs
      cases h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨T, .head _, hT⟩
      · obtain ⟨A, hA, hA'⟩ := tcL_mem hTs a ha
        exact ⟨A, .tail _ hA, hA'⟩
    · cases h

/-- Selecting a field of related lists of fields. -/
theorem erase_all_map (f : Ty → Ty) : ∀ Ts : List Ty,
    erase_all (Ts.map f) = Ts.map fun T => erase (f T)
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, erase_all_cons, erase_all_map f Ts]

theorem erase_all_getElem? : ∀ (Ts : List Ty) (k : Nat), (erase_all Ts)[k]? = Ts[k]?.map erase
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: Ts, k + 1 => by simp only [erase_all_cons, List.getElem?_cons_succ]; exact erase_all_getElem? Ts k

/-- The fields of a constructor at erased type arguments, erased, are those at the type
arguments, erased. -/
theorem ctorTys_erase {cs : List Constructor} {ss : List ADTSort} {s c : Id} {tps Fs : List Ty}
    (h : ctorTys cs ss s tps c = some Fs) :
    ∃ Fs', ctorTys cs ss s (erase_all tps) c = some Fs' ∧ erase_all Fs' = erase_all Fs := by
  unfold ctorTys at h ⊢
  split at h
  · split at h
    · cases h
      refine ⟨_, by
        have h := ‹(_ && _) = true›
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp only [h.1, erase_all_len, h.2, beq_self_eq_true, Bool.and_self, ite_true]; rfl, ?_⟩
      rw [erase_all_map, erase_all_map]
      exact List.map_congr_left fun T _ => (erase_esubst_zip _ _ T).symm
    · cases h
  · cases h

/-- Fields related at their erased types relate the values of a data type at its erased type
arguments. -/
theorem tr_adt_erase {s c : Id} {tps Fs t : List Ty} {xs ys : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TRLq Ws P l (erase_all Fs) xs ys)
    (heq : sortEq (pSs P) s = true → EqEv P s (erase_all tps) Fs) (hta : t = erase_all tps) :
    TRq Ws P l (.ADTType s (erase_all tps)) (.ADTV c t xs) (.ADTV c t ys) := by
  obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
  exact .adt hF' (he ▸ h) (fun hs => (eqEv_erase he.symm).mp (heq hs)) hta

/-- The leaf relation asks no more of data than of their fields, at erased type arguments too. -/
theorem leafAsks_adt (hl : ∀ L, l = some L → LeafKeeps Ws P L) {s c : Id} {tps Fs t : List Ty}
    {xs : List Value} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : List.Forall₂ (leafAsks l) (erase_all Fs) xs)
    (heq : sortEq (pSs P) s = true → EqEv P s (erase_all tps) Fs) (hta : t = erase_all tps) :
    leafAsks l (.ADTType s (erase_all tps)) (.ADTV c t xs) := fun L hL => by
  obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
  subst hta
  exact (hl L hL).adt hF' (fun hs => (eqEv_erase he.symm).mp (heq hs))
    (he ▸ h.imp fun _ _ h => h L hL)

/-- A resolved type erases as the erasure of its substitution. -/
theorem resolve_tag (hO : O.SoundRest) {tys : List TypeBinding} {σ : List (Id × Ty)}
    (hag : TyAgree σ tys) (t : Ty) :
    erase (O.resolve tys t) = erase (erase (erase (esubst (fun x => σ.lookup x) t))) := by
  rw [Intended.soundRest_resolve_eq hO, tyAgree_erase hag, erase_erase, erase_erase]

/-- A construction records the type arguments of its type. -/
theorem construct_tags (hO : O.SoundRest) {tys : List TypeBinding} {σ : List (Id × Ty)}
    (hag : TyAgree σ tys) (tps : List Ty) :
    erase_all (O.resolve_all tys tps) = erase_all (erase_all (tps.map (esubst fun x => σ.lookup x))) := by
  rw [Intended.soundRest_resolve_all_eq hO, tyAgree_map hag, erase_all_erase_all]

theorem select_tr {sub : Ty → Ty} {sel : Id} : ∀ {fs : List Param} {Fs : List Ty}
    {xs ys : List Value} {v : Value},
    TRLq Ws P l Fs xs ys → Fs = (param_types fs).map sub → select_field fs xs sel = .Ok v →
    ∃ w T0, select_field fs ys sel = .Ok w ∧ pTyOf sel fs = some T0 ∧ TRq Ws P l (sub T0) v w
  | [], _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param f T :: fs, Fs, xs, ys, v, hxy, hF, h => by
    simp only [param_types, List.map_cons] at hF
    subst hF
    cases hxy with
    | cons hab t =>
      by_cases hf : f = sel
      · simp only [select_field, hf, dite_true, Result.Ok.injEq] at h ⊢
        subst h
        exact ⟨_, T, rfl, by simp [pTyOf], hab⟩
      · simp only [select_field, hf, dite_false] at h ⊢
        obtain ⟨w, T0, h1, h2, h3⟩ := select_tr t rfl h
        exact ⟨w, T0, h1, by simp [pTyOf, hf, h2], h3⟩

/-- The field type of `selTy` is the type of the field in each constructor of the sort. -/
theorem selTy_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {sel : Id}
    {T : Ty} (h : selTy cs ss s tps sel = some T) {c : Id} {fs : List Param} {T0 : Ty}
    (hk : Constructor.Constructor c s fs ∈ cs) (hp : pTyOf sel fs = some T0) :
    ∃ nm tparams inv eqf, lookup_sort ss s = .Ok (.Sort nm tparams inv eqf) ∧
      erase (esubst (fun x => (tparams.zip tps).lookup x) T0) = T := by
  unfold selTy at h
  split at h
  · rename_i nm tparams inv eqf hs
    split at h
    case isFalse => cases h
    refine ⟨nm, tparams, inv, eqf, hs, ?_⟩
    have hmem : erase (esubst (fun x => (tparams.zip tps).lookup x) T0) ∈
        cs.filterMap (fun k => match k with
          | .Constructor _ s' fs => if s' == s then
            (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip tps).lookup x) T0))
            else none) :=
      List.mem_filterMap.mpr ⟨_, hk, by simp [hp]⟩
    dsimp only at h
    revert hmem h
    generalize cs.filterMap _ = Ts
    intro h hmem
    split at h
    · rename_i U rest
      split at h
      · rename_i hall
        cases h
        rcases List.mem_cons.mp hmem with h1 | h1
        · exact h1
        · exact ebeq_sound (List.all_eq_true.mp hall _ h1)
      · cases h
    · cases h
  · cases h

/-- A variable that the first environment doesn't bind, the second doesn't, so neither do the
environments that a term captures from them. -/
theorem lookup_trim_stuck {e : Expr} {l1 l2 : List Binding} {x : Id}
    (h : lookup_var l1 x = .Stuck → lookup_var l2 x = .Stuck)
    (h1 : lookup_var (sort_bindings (trim_vars e [] l1)) x = .Stuck) :
    lookup_var (sort_bindings (trim_vars e [] l2)) x = .Stuck := by
  by_cases hx : occurs_free x e = true
  · rw [Inox.Canon.lookup_sort_trim hx] at h1 ⊢; exact h h1
  · exact Inox.Canon.lookup_not_mem fun v hm =>
      hx ((Inox.Canon.mem_trim e [] l2 x v).1 (Inox.Canon.mem_sort.mp hm)).1

/-- Environments are related in a context as in it without refinements. -/
theorem TEnvq.erased {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvq Ws P l Γ vs1 vs2) :
    TEnvq Ws P l (Γ.map fun p => (p.1, erase p.2)) vs1 vs2 := by
  have hm : ∀ {Γ : List (Id × Ty)} {z T}, ibVarTy (Γ.map fun p => (p.1, erase p.2)) z = some T →
      ∃ U, ibVarTy Γ z = some U ∧ erase T = erase U := by
    intro Γ z T
    induction Γ with
    | nil => intro h; cases h
    | cons p Γ ih =>
      obtain ⟨y, U⟩ := p
      simp only [List.map_cons, ibVarTy]
      split
      · intro h; cases h; exact ⟨U, rfl, erase_erase U⟩
      · exact ih
  refine ⟨fun x T a hx => ?_, fun x T a a' hx => ?_, fun x T hx => ?_⟩ <;> obtain ⟨U, hU, he⟩ := hm hx
  · exact h.1 x U a hU
  · rw [he]; exact h.2.1 x U a a' hU
  · exact h.2.2 x U hU

/-- Related environments give the variables of a term of `eqVars` the same values, so the
term captures the same environment from them. -/
theorem capture_eqVars {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvq Ws P l Γ vs1 vs2)
    {e : Expr} (he : eqVars (pCs P) (pSs P) Γ e = true) (tys : List TypeBinding) :
    capture (.Env tys vs1) e = capture (.Env tys vs2) e := by
  simp only [capture]
  congr 1
  refine Inox.Canon.sort_trim_eq fun z hz => ?_
  have hz' := List.all_eq_true.mp he z (fvE_sound e hz)
  cases hT : ibVarTy Γ z with
  | none => simp [hT] at hz'
  | some T =>
    simp only [hT] at hz'
    rcases Inox.Canon.lookup_cases vs1 z with ⟨a, h1⟩ | h1
    · have hne := h.1 z T a hT h1
      rcases Inox.Canon.lookup_cases vs2 z with ⟨a', h2⟩ | h2
      · rw [h1, h2, tr_eq (h.2.1 z T a a' hT h1 h2) (eqTy_erase hz')]
      · exact absurd h2 hne
    · rw [h1, h.2.2 z T hT h1]

/-- The environments that a term captures keep `TEnv`. -/
theorem tenv_trim {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvq Ws P l Γ vs1 vs2)
    (e : Expr) :
    TEnvq Ws P l Γ (sort_bindings (trim_vars e [] vs1)) (sort_bindings (trim_vars e [] vs2)) := by
  refine ⟨fun x T a hx hw => ?_, fun x T a b hx hw hw' => ?_,
    fun x T hx hw => lookup_trim_stuck (h.2.2 x T hx) hw⟩
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    rw [Inox.Canon.lookup_sort_trim hfr]
    exact h.1 x T a hx hw
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    rw [Inox.Canon.lookup_sort_trim hfr] at hw'
    exact h.2.1 x T a b hx hw hw'

/-- The environments that a term over variables of `Γ` captures from related environments are
related, so its proposition values are. -/
theorem tr_prop_capture {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvq Ws P l Γ vs1 vs2)
    {e : Expr} (hs : SideC l (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e)) (he : ctxVars Γ e = true)
    (tys : List TypeBinding) :
    TRq Ws P l .PropType (.PropV e (capture (.Env tys vs1) e)) (.PropV e (capture (.Env tys vs2) e)) := by
  simp only [capture]
  have t := tenv_trim h e
  have : SideC l (CtxBound Γ (sort_bindings (trim_vars e [] vs1)) e ∧
      CtxBound Γ (sort_bindings (trim_vars e [] vs2)) e) :=
    ⟨fun L h => ⟨(hs.out L h).1, (hs.out L h).2.1.trim, (hs.out L h).2.2.trim⟩⟩
  exact .prop Γ (fun z hz => List.all_eq_true.mp he z hz) t.1 t.2.1 t.2.2

/-- Type-checked lists of expressions have related values, given that their elements do. -/
theorem er_tlist {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {n : Int} :
    ∀ {es : List Expr} {Ts : List Ty}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T →
      ER (TRq Ws P l (erase T)) (eval Os P true n e1 a) (fun m => eval Ot P true m e2 a)) →
    ER (TRLq Ws P l (erase_all Ts)) (eval_list Os P true n e1 es) (fun m => eval_list Ot P true m e2 es)
  | [], Ts, h, _, v, hv => by
    rw [tcL] at h; cases h
    rw [eval_list] at hv; cases hv
    exact ⟨0, _, .nil, fun m _ => by dsimp only; rw [eval_list]⟩
  | a :: rest, Ts, h, IH, v, hv => by
    rw [tcL] at h
    split at h
    · rename_i T Us hT hUs
      cases h
      rw [eval_list] at hv
      split at hv
      · rename_i w hw
        split at hv
        · rename_i ws hws
          cases hv
          obtain ⟨N1, w', hww, h1⟩ := IH a (.head _) T hT w hw
          obtain ⟨N2, ws', hwws, h2⟩ := er_tlist hUs (fun b hb => IH b (.tail _ hb)) ws hws
          refine ⟨max N1 N2, _, .cons hww hwws, fun m hm => ?_⟩
          dsimp only at h1 h2 ⊢
          rw [eval_list, h1 m (by omega), h2 m (by omega)]
        all_goals cases hv
      all_goals cases hv
    · cases h

/-- Lists related at types that are all `T` are related at `T`. -/
theorem trl_all {T : Ty} : ∀ {As : List Ty} {xs ys : List Value}, TRLq Ws P l (erase_all As) xs ys →
    As.all (fun A => ebeq A T) = true → RL (TRq Ws P l (erase T)) xs ys
  | [], _, _, h, _ => by cases h; exact .nil
  | A :: As, _, _, h, hA => by
    simp only [erase_all_cons] at h
    cases h with
    | cons h t =>
    simp only [List.all_cons, Bool.and_eq_true] at hA
    have := ebeq_sound hA.1
    subst this
    exact .cons h (trl_all t hA.2)

theorem tcP_cons {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} {K V : Ty} {k c : Expr} {rest : List ExprPair}
    (h : tcP cs ss GT σ Γ K V (.ExprPair k c :: rest) = true) :
    tcE cs ss GT σ Γ k = some K ∧ tcE cs ss GT σ Γ c = some V ∧ tcP cs ss GT σ Γ K V rest = true := by
  rw [tcP] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, h3⟩
  · split at h1
    · rename_i K' hK; rw [hK, ebeq_sound h1]
    · cases h1
  · split at h2
    · rename_i V' hV; rw [hV, ebeq_sound h2]
    · cases h2

theorem tcP_mem {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {K V : Ty} : ∀ {es : List ExprPair}, tcP cs ss GT σ Γ K V es = true →
      ∀ {k c : Expr}, ExprPair.ExprPair k c ∈ es →
        tcE cs ss GT σ Γ k = some K ∧ tcE cs ss GT σ Γ c = some V
  | .ExprPair a b :: es, h, k, c, hm => by
    obtain ⟨h1, h2, h3⟩ := tcP_cons h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ⟨h1, h2⟩
    · exact tcP_mem h3 hm

section
variable {n : Int} {e1 e2 : Env}

theorem er_tset {a : Expr} {T : Ty}
    (h : ER (TRq Ws P l (.SetType T)) (eval Os P true n e1 a) (fun m => eval Ot P true m e2 a)) :
    ER (TRq Ws P l (.SetType T)) (eval_set Os P true n e1 a) (fun m => eval_set Ot P true m e2 a) := by
  intro v hv
  rw [eval_set] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      cases hww with
      | base h => simp [baseV] at h
      | set h' hok => exact ⟨N, _, .set h' hok, fun m hm => by dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
      | setS hT hx hy h' hm' hok =>
        exact ⟨N, _, .setS hT hx hy h' hm' hok, fun m hm => by
          dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
      | perm hT hKc ha hb hc =>
        cases w'
        case SetV =>
          exact ⟨N, _, .perm hT hKc ha hb hc, fun m hm => by
            dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
        all_goals simp [valTy, baseV] at hb
      | permK hT hKc ha hb hc =>
        cases w'
        case SetV =>
          exact ⟨N, _, .permK hT hKc ha hb hc, fun m hm => by
            dsimp only at hN ⊢; rw [eval_set, hN m hm]⟩
        all_goals simp [valTy, baseV] at hb
    · cases hv
  all_goals cases hv

theorem er_tbag {a : Expr} {T : Ty}
    (h : ER (TRq Ws P l (.BagType T)) (eval Os P true n e1 a) (fun m => eval Ot P true m e2 a)) :
    ER (TRq Ws P l (.BagType T)) (eval_bag Os P true n e1 a) (fun m => eval_bag Ot P true m e2 a) := by
  intro v hv
  rw [eval_bag] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      cases hww with
      | base h => simp [baseV] at h
      | bag h' => exact ⟨N, _, .bag h', fun m hm => by dsimp only at hN ⊢; rw [eval_bag, hN m hm]⟩
      | perm hT | permK hT => simp [foTy] at hT
    · cases hv
  all_goals cases hv

end

theorem value_eq_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).value_eq = O.value_eq := rfl

theorem values_eq_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).values_eq = O.values_eq := rfl

theorem set_contains_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).set_contains = O.set_contains := rfl

theorem subset_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).subset = O.subset := rfl

theorem bag_get_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).bag_get = O.bag_get := rfl

theorem sub_bag_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).sub_bag = O.sub_bag := rfl

theorem map_get_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).map_get = O.map_get := rfl

theorem same_entries_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).same_entries = O.same_entries := rfl

theorem resolve_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).resolve = O.resolve := rfl

theorem resolve_params_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).resolve_params = O.resolve_params := rfl

theorem resolve_all_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).resolve_all = O.resolve_all := rfl

theorem lambdas_with (O : Oracle) (qa : Question → Bool) : (O.withAnswers qa).lambdas = O.lambdas := rfl

/-! ## Operations on collections, which ask no questions -/

section
set_option smartUnfolding false

theorem set_insert_with (O : Oracle) (qa : Question → Bool) : set_insert (O.withAnswers qa) = set_insert O := by
  with_unfolding_all rfl

theorem set_insert_all_with (O : Oracle) (qa : Question → Bool) : set_insert_all (O.withAnswers qa) = set_insert_all O := by
  with_unfolding_all rfl

theorem set_filter_with (O : Oracle) (qa : Question → Bool) : set_filter (O.withAnswers qa) = set_filter O := by
  with_unfolding_all rfl

theorem bag_remove_with (O : Oracle) (qa : Question → Bool) : bag_remove (O.withAnswers qa) = bag_remove O := by
  with_unfolding_all rfl

theorem bag_set_with (O : Oracle) (qa : Question → Bool) : bag_set (O.withAnswers qa) = bag_set O := by
  with_unfolding_all rfl

theorem bag_merge_with (O : Oracle) (qa : Question → Bool) : bag_merge (O.withAnswers qa) = bag_merge O := by
  with_unfolding_all rfl

theorem bag_add_all_with (O : Oracle) (qa : Question → Bool) : bag_add_all (O.withAnswers qa) = bag_add_all O := by
  with_unfolding_all rfl

theorem map_remove_with (O : Oracle) (qa : Question → Bool) : map_remove (O.withAnswers qa) = map_remove O := by
  with_unfolding_all rfl

theorem map_put_with (O : Oracle) (qa : Question → Bool) : map_put (O.withAnswers qa) = map_put O := by
  with_unfolding_all rfl

theorem map_without_with (O : Oracle) (qa : Question → Bool) : map_without (O.withAnswers qa) = map_without O := by
  with_unfolding_all rfl

theorem map_take_with (O : Oracle) (qa : Question → Bool) : map_take (O.withAnswers qa) = map_take O := by
  with_unfolding_all rfl

end

/-- Replaces the operations that ask no questions by those of the oracle without the answers. -/
macro "wa" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| try simp only [value_eq_with, values_eq_with, set_contains_with, subset_with, bag_get_with, sub_bag_with, map_get_with, same_entries_with, resolve_with, resolve_params_with, resolve_all_with, lambdas_with, set_insert_with, set_insert_all_with, set_filter_with, bag_remove_with, bag_set_with, bag_merge_with, bag_add_all_with, map_remove_with, map_put_with, map_without_with, map_take_with] $[$l]?)

variable (hO : O.SoundRest) (hM : CallMono O P) {n : Int} (hC : EqResp O P n)
include hO hM hC

/-- The entries of a type-checked bag literal are related. -/
theorem er_tbag_entries {qs qt : Question → Bool} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {T : Ty}
    (hT : eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true) :
    ∀ {es : List ExprPair} {acc acc' : List BagEntry}, RB (TRq Ws P l (erase T)) acc acc' →
    tcP (pCs P) (pSs P) GT σ Γ T .IntegerType es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRq Ws P l (erase U)) (eval (O.withAnswers qs) P true n e1 a) (fun m => eval (O.withAnswers qt) P true m e2 a)) →
    ER (RB (TRq Ws P l (erase T))) (eval_bag_entries (O.withAnswers qs) P true n e1 acc es)
      (fun m => eval_bag_entries (O.withAnswers qt) P true m e2 acc' es)
  | [], _, _, ha, _, _, v, hv => by
    rw [eval_bag_entries] at hv; cases hv
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [eval_bag_entries]⟩
  | .ExprPair k c :: rest, acc, acc', ha, hP, h, v, hv => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_bag_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i i hi
        split at hv
        · rename_i acc2 hacc
          rw [bag_set_with] at hacc
          refine absorbV (h k c (.head _) k (.head _) _ hk w hw) ?_
          intro w' hww
          refine absorbV (er_int (er_eq_of_tr (by simp)
            (h k c (.head _) c (.tail _ (.head _)) _ hc)) i hi) ?_
          intro i' hii; subst hii
          refine absorbV (rr_bag_set (tr_hv_eqTy hO hM hC hT) i ha hww acc2 hacc) ?_
          intro acc2' ha2
          refine absorbV (er_tbag_entries hT ha2 hr (fun k' c' hm => h k' c' (.tail _ hm)) v hv) ?_
          intro w2 hw2
          exact closeV 0 w2 (fun m _ h4 h3 h2 h1 => by
            dsimp only at *; rw [eval_bag_entries, h1, h2]; dsimp only
            rw [bag_set_with, h3]; exact h4) hw2
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- The entries of a type-checked map literal are related. -/
theorem er_tmap_entries {qs qt : Question → Bool} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {K V : Ty} (hK' : CompP P (erase K)) :
    ∀ {es : List ExprPair} {acc acc' : List MapEntry}, RM (TRq Ws P l (erase K)) (TRq Ws P l (erase V)) acc acc' →
    tcP (pCs P) (pSs P) GT σ Γ K V es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRq Ws P l (erase U)) (eval (O.withAnswers qs) P true n e1 a) (fun m => eval (O.withAnswers qt) P true m e2 a)) →
    ER (RM (TRq Ws P l (erase K)) (TRq Ws P l (erase V))) (eval_map_entries (O.withAnswers qs) P true n e1 acc es)
      (fun m => eval_map_entries (O.withAnswers qt) P true m e2 acc' es)
  | [], _, _, ha, _, _, v, hv => by
    rw [eval_map_entries] at hv; cases hv
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [eval_map_entries]⟩
  | .ExprPair k c :: rest, acc, acc', ha, hP, h, v, hv => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_map_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i x hx
        split at hv
        · rename_i acc2 hacc
          rw [map_put_with] at hacc
          refine absorbV (h k c (.head _) k (.head _) _ hk w hw) ?_
          intro w' hww
          refine absorbV (h k c (.head _) c (.tail _ (.head _)) _ hc x hx) ?_
          intro x' hxx
          refine absorbV (rr_map_put (sr_hv hO hM hC (erase K)) (rm_sr_comp hK' ha) (sr_of_comp hK' hww) hxx acc2 hacc) ?_
          intro acc2' ha2
          replace ha2 := rm_tr ha2
          refine absorbV (er_tmap_entries hK' ha2 hr (fun k' c' hm => h k' c' (.tail _ hm)) v hv) ?_
          intro w2 hw2
          exact closeV 0 w2 (fun m _ h4 h3 h2 h1 => by
            dsimp only at *; rw [eval_map_entries, h1, h2]; dsimp only
            rw [map_put_with, h3]; exact h4) hw2
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

end



set_option hygiene false in
/-- An expression is among the subexpressions of the one that it is part of, whose free variables are then its
free variables too. -/
macro "so" : tactic => `(tactic| first
  | omega
  | exact ⟨by simp [kidsE], fun x hx => by simp [occurs_free, hx], by simp [hQ]⟩
  | exact ⟨fun _ h => h, fun x hx => by simp [occurs_free, hx], by simp [hQ]⟩
  | exact ⟨fun _ h => by simp [kidsE, h], fun x hx => by simp [occurs_free, hx], by simp [hQ]⟩)

set_option hygiene false in
/-- The result of a scalar operator is a value of its type, given its operands' (`hbx`, `hby`,
`hbz`) and its evaluation (`hv`): cases on the operands and the operator's definition. -/
macro "sc_fin" : tactic => `(tactic| (
  have hRx := vr_of_baseV hbx
  (try have hRy := vr_of_baseV hby)
  (try have hRz := vr_of_baseV hbz)
  have hTx := baseV_ty hbx (by first | assumption | rfl)
  (try have hTy := baseV_ty hby (by first | assumption | rfl))
  (try have hTz := baseV_ty hbz (by first | assumption | rfl))
  clear hbx; (try clear hby); (try clear hbz)
  cases x <;> (try cases y) <;> (try cases z) <;>
    (try simp only [tyOfV, Ty.BVType.injEq, Ty.FPType.injEq] at hTx) <;>
    (try simp only [tyOfV, Ty.BVType.injEq, Ty.FPType.injEq] at hTy) <;>
    (try simp only [tyOfV, Ty.BVType.injEq, Ty.FPType.injEq] at hTz) <;>
    (try simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
      arith_neg, bv_binary, bit_op, fp_binary, fp_rel, fp_class, bv_cast, fp_cast] at hv) <;>
    (repeat' split at hv) <;> (try (cases hv; done)) <;>
    (try (obtain ⟨_, rfl⟩ := real_ok hv)) <;>
    (try simp only [Result.Ok.injEq] at hv) <;>
    (try rcases hTx with ⟨rfl, rfl⟩) <;> (try rcases hTy with ⟨rfl, rfl⟩) <;>
    (try rcases hTz with ⟨rfl, rfl⟩) <;> subst_vars <;>
    (try cases ‹Value.BVV _ _ _ = Value.BVV _ _ _›) <;>
    (try cases ‹Value.FPV _ _ _ = Value.FPV _ _ _›) <;>
    (try simp only [value_in_range, fp_bits_ok, fp_format, Bool.and_eq_true, decide_eq_true_eq] at hRx) <;>
    (try simp only [value_in_range, fp_bits_ok, fp_format, Bool.and_eq_true, decide_eq_true_eq] at hRy) <;>
    (try simp only [value_in_range, fp_bits_ok, fp_format, Bool.and_eq_true, decide_eq_true_eq] at hRz) <;>
    (try simp only [erase]) <;> (try (exact baseV_bv (by omega) _)) <;>
    simp_all [baseV, erase, baseV_bv, vr_rat, vr_real_neg, vr_fp_op, vr_fp_neg, vr_fp_abs,
      vr_fp_max, vr_fp_fma, vr_fp_round_integral, vr_fp_sqrt, vr_fp_canonical, vr_real_neg2,
      vr_bvv, vr_bit_and, vr_bit_or, vr_bit_xor, vr_bv_not, vr_bv_div_pow2]))

set_option hygiene false in
/-- The result of a form whose operands go through `eval_int`, `eval_string`, `eval_bool`. -/
macro "sc_ok" : tactic => `(tactic| (
  (repeat' split at hv) <;> (try cases hv) <;> simp [baseV, bv, erase]))

set_option hygiene false in
/-- The result of a comparison is a Boolean. -/
macro "sc_bool" : tactic => `(tactic| (
  cases x <;> (try cases y) <;>
  (try simp only [arith_lt, arith_le, fp_rel, fp_class] at hv) <;> (repeat' split at hv) <;>
    (try (cases hv; done)) <;> (try simp only [Result.Ok.injEq] at hv) <;> subst_vars <;>
    simp [baseV, erase]))

set_option hygiene false in
/-- A scalar operand `a` of type `T` (`hT`, scalar by `hsc`) that the first evaluation finds
(`hx`) is eventually found by the second (`h2` from `N`), a value of its type (`hb`). -/
macro "sc_op " hx:ident hT:term:max hsc:term:max N:ident h2:ident hb:ident : tactic => `(tactic|
  obtain ⟨$N, $h2, $hb⟩ := ev_sc (IH _ _ (by so) $hT) $hsc $hx)

set_option hygiene false in
/-- The same through one of `eval_int`, `eval_string`, `eval_rm`, `eval_bool` (`er`). -/
macro "sc_opw " er:ident hx:ident hT:term:max N:ident h2:ident : tactic => `(tactic|
  obtain ⟨$N, $h2⟩ := ev_eq ($er (er_eq_sc (by rfl) (IH _ _ (by so) $hT))) $hx)


/-- The function that checks the invariant of the constructor `c`, if its sort has one. -/
def ctorInv : Program → Id → Option Id
  | .Program _ cs ss _ _ _, c => match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => match lookup_sort ss s with
      | .Ok (.Sort _ _ inv _) => inv
      | _ => none
    | _ => none

/-- Related values that the leaf relation asks for. -/
def TRasked (Ws : Oracle → Prop) (P : Program) (l : Leaf) (T : Ty) (v w : Value) : Prop :=
  TRq Ws P l T v w ∧ leafAsks l T v ∧ leafAsks l T w

/-- Related lists of values that the leaf relation asks for. -/
def TRLasked (Ws : Oracle → Prop) (P : Program) (l : Leaf) (Ts : List Ty) (vs ws : List Value) :
    Prop :=
  TRLq Ws P l Ts vs ws ∧ List.Forall₂ (leafAsks l) Ts vs ∧ List.Forall₂ (leafAsks l) Ts ws

theorem er_with {α β : Type} {R : α → β → Prop} {G1 : α → Prop} {G2 : β → Prop} {r : Result α}
    {g : Int → Result β} (h : ER R r g) (h1 : ∀ a, r = .Ok a → G1 a)
    (h2 : ∀ m b, g m = .Ok b → G2 b) : ER (fun a b => R a b ∧ G1 a ∧ G2 b) r g := fun a ha => by
  obtain ⟨N, b, hab, hN⟩ := h a ha
  exact ⟨N, b, ⟨hab, h1 a ha, h2 N b (hN N (Int.le_refl _))⟩, hN⟩

/-- Values of type-checked expressions satisfy at their types what each of them satisfies. -/
theorem forall₂_eval_list {O : Oracle} {P : Program} {G : Ty → Value → Prop}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {env : Env} {n : Int} :
    ∀ {es : List Expr} {Ts : List Ty} {vs : List Value}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
      (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T → ∀ v, eval O P true n env a = .Ok v →
        G (erase T) v) →
      eval_list O P true n env es = .Ok vs → List.Forall₂ G (erase_all Ts) vs
  | [], Ts, vs, h, _, hv => by
    rw [tcL] at h; cases h
    rw [eval_list] at hv; cases hv
    rw [erase_all]; exact .nil
  | e :: es, Ts, vs, h, hG, hv => by
    rw [tcL] at h
    split at h
    · rename_i T Us hT hUs
      cases h
      rw [eval_list] at hv
      split at hv
      · rename_i w hw
        split at hv
        · rename_i ws hws
          cases hv
          rw [erase_all]
          exact .cons (hG e (.head _) T hT w hw)
            (forall₂_eval_list hUs (fun a ha => hG a (.tail _ ha)) hws)
        all_goals cases hv
      all_goals cases hv
    · cases h

/-- What keeping the typed relation in the evaluation of an expression of the parts `Q` with the
fuel `n` asks of what evaluation doesn't do by itself: applications and calls keep the relation,
and the closures of a lambda in related environments are related. What the leaf relation asks of
arguments holds of the values of expressions in environments of such values. The environments
of evaluation are those of the invariant `I`, which `Let` keeps. The two evaluations may use other
answers to questions than the relation (`near`): what the first assumes, of the assumptions of `Q`, holds
for the second, of related values (`asm`). -/
structure StepOk (Ws : Oracle → Prop) (Os O Ot : Oracle) (P : Program) (l : Leaf) (n : Int)
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (Q : Parts)
    (I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop) : Prop where
  app : ∀ {Ts : List Ty} {U : Ty} {f g : Value} {xs ys : List Value},
    TRq Ws P l (.FunctionType Ts U) f g → TRLq Ws P l Ts xs ys →
      List.Forall₂ (leafAsks l) Ts xs → List.Forall₂ (leafAsks l) Ts ys →
      ER (TRq Ws P l U) (apply Os P true n f xs) (fun m => apply Ot P true m g ys)
  call : ∀ {g : Id} {tps Ts : List Ty} {U : Ty}, Q.call g = true →
    findInst GT g tps = some (Ts, U) → ∀ (tps0 : List Ty) (tenv : List TypeBinding)
      {xs ys : List Value}, TRLq Ws P l (erase_all Ts) xs ys →
      List.Forall₂ (leafAsks l) (erase_all Ts) xs → List.Forall₂ (leafAsks l) (erase_all Ts) ys →
      (∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) →
      Side l (erase_all (Intended.resolveA tenv tps0) = tps) →
      ER (TRq Ws P l (erase U)) (call Os P true n g tps0 tenv xs)
        (fun m => call Ot P true m g tps0 tenv ys)
  interp : ∀ {f : Id} {tps Ts : List Ty} {U : Ty}, Q.call f = true →
    findInterp GT f tps = some (Ts, U) → ∀ (tps0 : List Ty) (tenv : List TypeBinding)
      {xs ys : List Value}, TRLq Ws P l (erase_all Ts) xs ys →
      List.Forall₂ (leafAsks l) (erase_all Ts) xs → List.Forall₂ (leafAsks l) (erase_all Ts) ys →
      erase_all (O.resolve_all tenv tps0) = tps →
      ER (TRq Ws P l (erase U)) (callInterp Os P true n f tps0 tenv xs)
        (fun m => callInterp Ot P true m f tps0 tenv ys)
  ctor : ∀ {c g : Id}, Q.ctor c = true → ctorInv P c = some g → Q.call g = true
  lam : ∀ {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs1 vs2 : List Binding}, Q.lam Γ ps b = true →
    (∃ ws1 ws2, I tys Γ ws1 ws2 ∧ ∀ x, occurs_free x (.Lambda ps b) = true →
      lookup_var vs1 x = lookup_var ws1 x ∧ lookup_var vs2 x = lookup_var ws2 x) →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U →
    TEnvq Ws P l Γ vs1 vs2 → leafEnv l Γ vs1 → leafEnv l Γ vs2 → TyAgree σ tys → leafTys l σ tys →
    Side l (CtxBound Γ vs1 (.Lambda ps b) ∧ CtxBound Γ vs2 (.Lambda ps b)) →
    TRq Ws P l (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2))
  prop : Q.prop = true → ∀ L, l = some L → L.syn
  keeps : ∀ L, l = some L → LeafKeeps Ws P L
  asks : ∀ {W : Oracle} {Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs ws1 ws2 : List Binding}
    {m : Int} {v : Value}, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true → I tys Γ ws1 ws2 →
    (vs = ws1 ∧ W = Os ∨ vs = ws2 ∧ W = Ot) → leafEnv l Γ vs → Side l (CtxBound Γ vs e) →
    TyAgree σ tys → leafTys l σ tys → eval W P true m (.Env tys vs) e = .Ok v →
    leafAsks l (erase T) v
  near : (∃ qs, Os = O.withAnswers qs) ∧ ∃ qt, Ot = O.withAnswers qt
  asm : ∀ {Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding},
    Q.asm Γ p = true → (eqVars (pCs P) (pSs P) Γ p = true ∨ assumedAt GT σ Γ p = true) → TEnvq Ws P l Γ vs1 vs2 → leafEnv l Γ vs1 → leafEnv l Γ vs2 →
    TyAgree σ tys → leafTys l σ tys → Side l (CtxBound Γ vs1 p ∧ CtxBound Γ vs2 p) →
    I tys Γ vs1 vs2 → Os.assumption_holds P (capture (.Env tys vs1) p) p = true →
    Ot.assumption_holds P (capture (.Env tys vs2) p) p = true
  icons : ∀ {tys : List TypeBinding} {Γ : List (Id × Ty)} {ws1 ws2 : List Binding} (y : Id) (U : Ty)
    (a a' : Value), I tys Γ ws1 ws2 → I tys ((y, U) :: Γ) (.Binding y a :: ws1) (.Binding y a' :: ws2)

/-- What `tr_step_s` proves of an expression: its evaluation with the fuel `n` keeps the typed relation. -/
def StepAt (Ws : Oracle → Prop) (Os _O Ot : Oracle) (P : Program) (l : Leaf) (n : Int)
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (Q : Parts)
    (I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop) (e : Expr) : Prop :=
  ∀ Γ T tys vs1 vs2,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq Ws P l Γ vs1 vs2 → leafEnv l Γ vs1 →
    leafEnv l Γ vs2 → TyAgree σ tys → leafTys l σ tys →
    Side l (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) →
    partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true → I tys Γ vs1 vs2 →
    ER (TRq Ws P l (erase T)) (eval Os P true n (.Env tys vs1) e) (fun m => eval Ot P true m (.Env tys vs2) e)

/-- The file of `Inox/Joined/LamTREval/` that proves `StepAt` of an expression: the expressions are
split by their forms so that the files build side by side. -/
def evalPart : Expr → Nat
  | .IntegerLiteral .. | .BooleanLiteral .. | .UnitLiteral .. | .Variable .. | .Let ..
  | .IfExpr .. | .Assume .. | .And .. | .Or .. | .ADTSelector .. | .Plus .. | .Minus ..
  | .Times .. | .Division .. | .Remainder .. | .Modulo .. => 0
  | .BVAnd .. | .BVOr .. | .BVXor .. | .BVShiftLeft .. | .BVAShiftRight .. | .BVLShiftRight .. => 1
  | .FPMax .. | .FPMin .. | .LessThan .. | .LessEquals .. | .GreaterThan .. | .GreaterEquals ..
  | .FPEquals .. | .FPLessThan .. | .FPGreaterThan .. | .FPLessEquals .. | .FPGreaterEquals ..
  | .UMinus .. | .BVNot .. | .FPUMinus .. | .FPAbs .. | .FPIsZero .. | .FPIsInfinite ..
  | .FPIsNaN .. | .FPIsNegative .. | .FPIsPositive .. | .FPIsNormal .. | .FPIsSubnormal .. => 2
  | .BVNarrowingCast .. | .BVWideningCast .. | .BVUnsignedToSigned .. | .BVSignedToUnsigned ..
  | .BVToInt .. | .FPFromBinary .. | .FPToReal .. | .CharLiteral .. | .BVLiteral ..
  | .FPLiteral .. | .StringLiteral .. | .RoundNearestTiesToEven .. | .RoundNearestTiesToAway ..
  | .RoundTowardPositive .. | .RoundTowardNegative .. | .RoundTowardZero .. | .FractionLiteral ..
  | .Implies .. | .StringConcat .. | .SubString .. | .StringLength .. | .IntToBV .. => 3
  | .FPAdd .. | .FPSub .. | .FPMul .. | .FPDiv .. | .FPFMA .. | .FPRound .. | .Sqrt ..
  | .FPCast .. | .FPToBV .. => 4
  | .Not .. | .Tuple .. | .TupleSelect .. | .IsConstructor .. | .Lambda .. | .Application ..
  | .FunctionInvocation .. | .UninterpretedCall .. | .ADT .. | .Equals .. | .FiniteSet .. => 5
  | _ => 6

/-- The keys and values of entries. -/
def pairExprs : List ExprPair → List Expr
  | [] => []
  | .ExprPair k v :: es => k :: v :: pairExprs es

theorem pairExprs_mem {k v : Expr} : ∀ {es : List ExprPair}, ExprPair.ExprPair k v ∈ es →
    k ∈ pairExprs es ∧ v ∈ pairExprs es
  | .ExprPair a b :: es, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [pairExprs]
    · have := pairExprs_mem h
      simp [pairExprs, this.1, this.2]

theorem sizeOf_pairExprs {a : Expr} : ∀ {es : List ExprPair}, a ∈ pairExprs es → sizeOf a < sizeOf es
  | .ExprPair k v :: es, h => by
    simp only [pairExprs, List.mem_cons] at h
    simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec]
    rcases h with rfl | rfl | h
    · omega
    · omega
    · have := sizeOf_pairExprs h; omega

/-- The subexpressions of `e` that its evaluation evaluates by itself: not the bodies of lambdas, nor what
propositions are made of. -/
def kidsE : Expr → List Expr
  | .Let _ a b | .Assume a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .FPMax a b | .FPMin a b | .LessThan a b | .LessEquals a b | .GreaterThan a b
  | .GreaterEquals a b | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b
  | .FPGreaterEquals a b | .StringConcat a b | .FPRound a b | .Sqrt a b | .FPCast _ _ a b
  | .FPToBV _ _ a b | .Implies a b | .Equals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetDifference a b | .SetUnion a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b => [a, b]
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => [a, b, c]
  | .FPFMA a b c d => [a, b, c, d]
  | .UMinus a | .BVNot a | .FPUMinus a | .FPAbs a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a | .BVNarrowingCast a _
  | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a
  | .StringLength a | .FPFromBinary _ _ a | .FPToReal a | .Not a | .ADTSelector a _ | .TupleSelect a _
  | .IsConstructor a _ | .PropAssume _ a => [a]
  | .And es | .Or es | .Tuple es | .ADT _ _ es | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es
  | .FiniteSet es _ => es
  | .Application f es => f :: es
  | .FiniteBag es _ => pairExprs es
  | .FiniteMap es d _ _ => d :: pairExprs es
  | _ => []

theorem sizeOf_kidsE {a e : Expr} (h : a ∈ kidsE e) : sizeOf a < sizeOf e := by
  cases e <;> simp only [kidsE, List.mem_cons, List.not_mem_nil, or_false] at h <;> simp <;>
    first
      | omega
      | (subst h; omega)
      | (rcases h with rfl | rfl <;> omega)
      | (rcases h with rfl | rfl | rfl <;> omega)
      | (rcases h with rfl | rfl | rfl | rfl <;> omega)
      | (have := List.sizeOf_lt_of_mem h; omega)
      | (have := sizeOf_pairExprs h; omega)
      | (rcases h with rfl | h
         · omega
         · first
            | (have := List.sizeOf_lt_of_mem h; omega)
            | (have := sizeOf_pairExprs h; omega))

/-- The forms whose evaluation is more than an operation on the values of the subexpressions: the relation
is kept in them by what `StepOk` asks. -/
def hardE : Expr → Bool
  | .Let .. | .Application .. | .FunctionInvocation .. | .UninterpretedCall .. | .ADT .. | .Lambda ..
  | .PropAssume .. | .PropAnd .. | .PropOr .. | .PropImplies .. | .PropNot .. | .PropEquals .. | .PropIf ..
  | .Forall .. | .ExtEquals .. | .ExtElementOfSet .. | .ExtSubsetOf .. => true
  | _ => false

end Inox.Joined
