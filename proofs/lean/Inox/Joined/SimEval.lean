/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SimVal
public import Inox.Joined.LamTREval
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
# The run of a term after a step follows the run before it
-/

namespace Inox.Joined.Follow

open Inox.Semantics Inox.Bridge
open Inox.Simplified (Fact)

section
variable {O : Oracle} {P : Program} {S : Prop}

theorem VR.function {v w : Value} : ∀ (_ : VR O P S v w), contains_function w = contains_function v := by
  suffices H : ∀ s (v w : Value), sizeOf v < s → VR O P S v w → contains_function w = contains_function v from
    fun h => H _ v w (Nat.lt_succ_self _) h
  intro s
  induction s with
  | zero => intro v w h; omega
  | succ s ih =>
    have hl : ∀ {xs ys : List Value}, sizeOf xs < s + 1 → RL (VR O P S) xs ys →
        any_contains_function ys = any_contains_function xs := by
      intro xs ys hs h
      induction h with
      | nil => rfl
      | cons h _ iht =>
        simp only [List.cons.sizeOf_spec] at hs
        rw [any_contains_function, any_contains_function, ih _ _ (by omega) h, iht (by omega)]
    have hb : ∀ {xs ys : List BagEntry}, sizeOf xs < s + 1 → RB (VR O P S) xs ys →
        any_contains_function_bag ys = any_contains_function_bag xs := by
      intro xs ys hs h
      induction h with
      | nil => rfl
      | cons h _ iht =>
        simp only [List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at hs
        rw [any_contains_function_bag, any_contains_function_bag, ih _ _ (by omega) h, iht (by omega)]
    have hm : ∀ {xs ys : List MapEntry}, sizeOf xs < s + 1 → RM (VR O P S) (VR O P S) xs ys →
        any_contains_function_map ys = any_contains_function_map xs := by
      intro xs ys hs h
      induction h with
      | nil => rfl
      | cons h hv _ iht =>
        simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
        rw [any_contains_function_map, any_contains_function_map, ih _ _ (by omega) h,
          ih _ _ (by omega) hv, iht (by omega)]
    intro v w hs h
    have h := h.inv
    cases v <;> simp only at h
    case TupleV xs =>
      obtain ⟨ys, rfl, h⟩ := h
      simp only [Value.TupleV.sizeOf_spec] at hs
      rw [contains_function, contains_function, hl (by omega) h]
    case ADTV c t xs =>
      obtain ⟨ys, rfl, h, _⟩ := h
      simp only [Value.ADTV.sizeOf_spec] at hs
      rw [contains_function, contains_function, hl (by omega) h]
    case SetV t xs =>
      obtain ⟨ys, rfl, h⟩ := h
      simp only [Value.SetV.sizeOf_spec] at hs
      rw [contains_function, contains_function, hl (by omega) h]
    case BagV t xs =>
      obtain ⟨ys, rfl, h⟩ := h
      simp only [Value.BagV.sizeOf_spec] at hs
      rw [contains_function, contains_function, hb (by omega) h]
    case MapV k t xs d =>
      obtain ⟨ys, d', rfl, h, hd⟩ := h
      simp only [Value.MapV.sizeOf_spec] at hs
      rw [contains_function, contains_function, hm (by omega) h, ih _ _ (by omega) hd]
    case ClosureV => obtain ⟨_, _, _, rfl⟩ := h; rw [contains_function, contains_function]
    case PropV => obtain ⟨_, _, rfl⟩ := h; simp only [contains_function]
    all_goals rw [h]

/-- A run with any fuel is followed by the runs with more. -/
theorem sim_mono {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) {n : Int} {r : Int → Result α}
    (h : ∀ m, n ≤ m → Le (r n) (r m)) : Sim S R (r n) r :=
  ⟨fun a e => ⟨n, a, hR a, fun m hm => (h m hm).ok e⟩, fun _ e => ⟨n, fun m hm => (h m hm).stuck e⟩⟩

/-! ## The equality of values -/

/-- Related values of the type `T`. -/
def VT (O : Oracle) (P : Program) (S : Prop) (T : Ty) (v w : Value) : Prop := VR O P S v w ∧ TCW O P T w

theorem rl_vt {T : Ty} {xs ys : List Value} (h : RL (VR O P S) xs ys) (hT : TCWE O P T ys) :
    RL (VT O P S T) xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => cases hT with | cons hT ht => exact .cons ⟨h, hT⟩ (ih ht)

theorem rb_vt {T : Ty} {xs ys : List BagEntry} (h : RB (VR O P S) xs ys) (hT : TCWB O P T ys) :
    RB (VT O P S T) xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => cases hT with | cons hT ht => exact .cons ⟨h, hT⟩ (ih ht)

theorem rm_vt {K T : Ty} {xs ys : List MapEntry} (h : RM (VR O P S) (VR O P S) xs ys)
    (hT : TCWM O P K T ys) : RM (VT O P S K) (VT O P S T) xs ys := by
  induction h with
  | nil => exact .nil
  | cons h hv _ ih => cases hT with | cons hT hT' ht => exact .cons ⟨h, hT⟩ ⟨hv, hT'⟩ (ih ht)

theorem sim_values_eq (hO : O.SoundRest) {n : Int} {s : Nat} (HV : ∀ T, SimEq O P S (VT O P S T) n s) :
    ∀ {Ts : List Ty} {xs xs' ys ys' : List Value}, (∀ x ∈ xs, sizeOf x < s) →
    (∀ y ∈ ys, sizeOf y < s) → RL (VR O P S) xs xs' → RL (VR O P S) ys ys' → TCWL O P Ts xs' →
    TCWL O P Ts ys' → Sim S Eq (O.values_eq P n xs ys) (fun m => O.values_eq P m xs' ys')
  | _, _, _, _, _, _, _, .nil, .nil, _, _ => by
    simp only [hO.values_eq]; exact .const (fun _ => rfl) _
  | _, _, _, _, _, _, _, .nil, .cons _ _, _, _ => by
    simp only [hO.values_eq]; exact .const (fun _ => rfl) _
  | _, _, _, _, _, _, _, .cons _ _, .nil, _, _ => by
    simp only [hO.values_eq]; exact .const (fun _ => rfl) _
  | T :: Ts, x :: _, x' :: _, y :: _, y' :: _, hsx, hsy, .cons hx tx, .cons hy ty, .cons hT tT,
      .cons hU tU => by
    have ih := sim_values_eq hO HV (fun z hz => hsx z (.tail _ hz)) (fun z hz => hsy z (.tail _ hz))
      tx ty tT tU
    rw [hO.values_eq]
    refine Sim.late 0 (fun m _ => by rw [hO.values_eq]) ?_
    follow HV T x y x' y' (hsx x (.head _)) (hsy y (.head _)) ⟨hx, hT⟩ ⟨hy, hU⟩ with a b N hab hr hg
    subst hab
    split
    · exact ih
    · exact .const (fun _ => rfl) _

/-- A value of a type is one of the type without its refinements. -/
theorem tcv_strip : ∀ {T : Ty} {v : Value}, TCW O P T v → TCW O P (unrefTy T) v
  | .RefinementType x T p, v, h => by
    rw [unrefTy]
    cases h with
    | base h => simp [baseV] at h
    | refine h => exact tcv_strip h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType .., _, h | .FPType .., _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType .., _, h | .FunctionType .., _, h | .ADTType .., _, h | .PropType, _, h
  | .PiType .., _, h | .SigmaType .., _, h => h

theorem VR.form {v w : Value} (h : VR O P S v w) : w.ctorIdx = v.ctorIdx := by
  have h := h.inv
  cases v <;> simp only at h
  case TupleV | SetV | BagV | ADTV => obtain ⟨_, rfl, _⟩ := h; rfl
  case MapV => obtain ⟨_, _, rfl, _⟩ := h; rfl
  case ClosureV => obtain ⟨_, _, _, rfl⟩ := h; rfl
  case PropV => obtain ⟨_, _, rfl⟩ := h; rfl
  all_goals rw [h]

/-- The comparison of values of different forms gets stuck. -/
theorem value_eq_form (hO : O.SoundRest) {a b : Value} (h : a.ctorIdx ≠ b.ctorIdx) (n : Int) :
    O.value_eq P n a b = .Stuck := by
  rw [hO.value_eq]
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

/-- A constructor of a sort with an equality has it. -/
theorem ctor_isSome {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hs : sortEq (pSs P) s = true) :
    (sort_equality P c).isSome = true := by
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  simp only [ctorTys, pCs, pSs] at hF hs
  split at hF
  · next hk hl =>
    split at hF
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, _⟩ := h
      simpa only [sortEq, sort_equality, hk, hl] using hs
    · cases hF
  · cases hF

/-- The constructors of a sort have the equality of the sort. -/
theorem sort_equality_same {s : Id} {tps tps' : List Ty} {c d : Id} {Fs Fs' : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hF' : ctorTys (pCs P) (pSs P) s tps' d = some Fs') : sort_equality P c = sort_equality P d := by
  have key : ∀ {c : Id} {tps Fs : List Ty}, ctorTys (pCs P) (pSs P) s tps c = some Fs →
      sort_equality P c = match lookup_sort (pSs P) s with
        | .Ok (.Sort _ _ _ eq) => eq
        | _ => none := by
    intro c tps Fs h
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [ctorTys, pCs, pSs] at h
    split at h
    · next hk hl =>
      split at h
      · next hs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨rfl, _⟩ := hs
        simp only [sort_equality, hk, hl, pSs]
      · cases h
    · cases h
  rw [key hF, key hF']

/-- The equality gives related values of a type the same results. -/
theorem sim_value_eq (hO : EvalOk O P) (n : Int) : ∀ s T, SimEq O P S (VT O P S T) n s := by
  intro s
  induction s with
  | zero => intro T a _ _ _ h; omega
  | succ s HV =>
    intro T a b a' b' hs hs' ⟨ha, hT⟩ ⟨hb, hU⟩
    have hO' := hO.rest
    replace hT := tcv_strip hT
    replace hU := tcv_strip hU
    have hn := (unref_fo_valTy (cs := []) (ss := []) (E := []) T .UnitV).2.2
    revert hn hT hU
    generalize unrefTy T = T
    intro hT hU hn
    by_cases hf : a.ctorIdx = b.ctorIdx
    case neg =>
      rw [value_eq_form hO' hf]
      exact Sim.late 0 (fun m _ => value_eq_form hO' (by rwa [ha.form, hb.form]) m) .stuck
    have ha1 := ha.inv
    have hb1 := hb.inv
    clear ha hb
    rename' ha1 => ha, hb1 => hb
    rw [hO'.value_eq]
    refine Sim.late 0 (fun m _ => by rw [hO'.value_eq]) ?_
    have hmem : ∀ {xs : List Value}, sizeOf xs < s + 1 → ∀ x ∈ xs, sizeOf x < s := fun h x hx => by
      have := List.sizeOf_lt_of_mem hx; omega
    cases a <;> simp only at ha
    case TupleV xs =>
      obtain ⟨xs', rfl, ha⟩ := ha
      cases b <;> simp only at hb
      case TupleV ys =>
        obtain ⟨ys', rfl, hb⟩ := hb
        simp only [Value.TupleV.sizeOf_spec] at hs hs'
        cases hT with
        | base h => cases T <;> simp [baseV] at h
        | refine => exact absurd rfl (hn _ _ _)
        | tuple hT =>
          cases hU with
          | base h => simp [baseV] at h
          | tuple hU => exact sim_values_eq hO' HV (hmem (by omega)) (hmem (by omega)) ha hb hT hU
      all_goals cases hf
    case SetV t xs =>
      obtain ⟨xs', rfl, ha⟩ := ha
      cases b <;> simp only at hb
      case SetV t' ys =>
        obtain ⟨ys', rfl, hb⟩ := hb
        simp only [Value.SetV.sizeOf_spec] at hs hs'
        cases hT with
        | base h => cases T <;> simp [baseV] at h
        | refine => exact absurd rfl (hn _ _ _)
        | set hT =>
          cases hU with
          | base h => simp [baseV] at h
          | set hU =>
            have ha := rl_vt ha hT
            have hb := rl_vt hb hU
            follow sim_subset hO' (HV _) (hmem (by omega)) hb (hmem (by omega)) ha with u u' N hu hr hg
            subst hu
            split
            · exact sim_subset hO' (HV _) (hmem (by omega)) ha (hmem (by omega)) hb
            · exact .ok rfl
      all_goals cases hf
    case BagV t xs =>
      obtain ⟨xs', rfl, ha⟩ := ha
      cases b <;> simp only at hb
      case BagV t' ys =>
        obtain ⟨ys', rfl, hb⟩ := hb
        simp only [Value.BagV.sizeOf_spec] at hs hs'
        have hm : ∀ {xs : List BagEntry}, sizeOf xs < s + 1 →
            ∀ x k, BagEntry.BagEntry x k ∈ xs → sizeOf x < s := fun h x k hx => by
          have := List.sizeOf_lt_of_mem hx; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
        cases hT with
        | base h => cases T <;> simp [baseV] at h
        | refine => exact absurd rfl (hn _ _ _)
        | bag hT =>
          cases hU with
          | base h => simp [baseV] at h
          | bag hU =>
            have ha := rb_vt ha hT
            have hb := rb_vt hb hU
            follow sim_sub_bag hO' (HV _) (hm (by omega)) hb (hm (by omega)) ha with u u' N hu hr hg
            subst hu
            split
            · exact sim_sub_bag hO' (HV _) (hm (by omega)) ha (hm (by omega)) hb
            · exact .ok rfl
      all_goals cases hf
    case MapV k t xs d =>
      obtain ⟨xs', d', rfl, ha, hd⟩ := ha
      cases b <;> simp only at hb
      case MapV k' t' ys e =>
        obtain ⟨ys', e', rfl, hb, he⟩ := hb
        simp only [Value.MapV.sizeOf_spec] at hs hs'
        have hm : ∀ {xs : List MapEntry}, sizeOf xs < s + 1 →
            ∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < s ∧ sizeOf v < s := fun h x k hx => by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        cases hT with
        | base h => cases T <;> simp [baseV] at h
        | refine => exact absurd rfl (hn _ _ _)
        | map hT hTd =>
          cases hU with
          | base h => simp [baseV] at h
          | map hU hUd =>
            have ha := rm_vt ha hT
            have hb := rm_vt hb hU
            have key := fun {ks ks' : List MapEntry} (hk : sizeOf ks < s + 1) =>
              sim_same_entries hO' (HV _) (HV _) (hm (xs := xs) (by omega)) (hm (xs := ys) (by omega))
                (d := d) (e := e) (by omega) (by omega) ha hb ⟨hd, hTd⟩ ⟨he, hUd⟩ (ks' := ks')
                (fun x v hx => (hm hk x v hx).1)
            follow HV _ d e d' e' (by omega) (by omega) ⟨hd, hTd⟩ ⟨he, hUd⟩ with u u' N hu hr hg
            subst hu
            split
            · follow key (by omega) ha with w w' N hw hr hg
              subst hw
              split
              · exact key (by omega) hb
              · exact .ok rfl
            · follow sim_keys_cover hO' (HV _) k (fun x v h => (hm (by omega) x v h).1)
                (fun x v h => (hm (by omega) x v h).1) ha hb with c c' N hc hr hg
              subst hc
              split
              · follow key (by omega) ha with w w' N hw hr hg
                subst hw
                split
                · exact key (by omega) hb
                · exact .ok rfl
              · exact .ok rfl
      all_goals cases hf
    case ADTV c t xs =>
      obtain ⟨xs', rfl, ha, hae⟩ := ha
      cases b <;> simp only at hb
      case ADTV d t' ys =>
        obtain ⟨ys', rfl, hb, hbe⟩ := hb
        simp only [Value.ADTV.sizeOf_spec] at hs hs'
        cases hT with
        | base h => cases T <;> simp [baseV] at h
        | refine => exact absurd rfl (hn _ _ _)
        | adt hF hT =>
          cases hU with
          | base h => simp [baseV] at h
          | adt hF' hU =>
            dsimp only
            cases hq : sort_equality P c with
            | none =>
              dsimp only
              split
              · next e =>
                subst e
                cases hF.symm.trans hF'
                exact sim_values_eq hO' HV (hmem (by omega)) (hmem (by omega)) ha hb hT hU
              · exact .ok rfl
            | some f =>
              have he : sort_equality P d ≠ none := by rw [sort_equality_same hF' hF, hq]; simp
              rw [hae (by simp [hq]), hbe he]
              dsimp only
              split
              · next x =>
                split
                · next y =>
                  have hc : Sim S Eq (call O P false n f t [] [x, y])
                      (fun m => call O P false m f t [] [x, y]) :=
                    sim_mono (r := fun m => call O P false m f t [] [x, y]) (fun _ => rfl)
                      fun m hm => hO.call false n m hm f t [] _
                  follow hc with r r' N h hr hg
                  subst h
                  exact .const (fun _ => rfl) _
                · exact .stuck
              · exact .stuck
      all_goals cases hf
    case ClosureV => obtain ⟨_, _, _, h⟩ := ha; subst h; exact .stuck
    case PropV => obtain ⟨_, _, h⟩ := ha; subst h; exact .stuck
    all_goals
      subst ha
      cases b <;> first
        | (cases hf; done)
        | (simp only at hb; subst hb; exact .const (fun _ => rfl) _)

/-! ## Environments before and after a step -/

/-- The environments bind the same variables, to related values. -/
structure EnvR (O : Oracle) (P : Program) (S : Prop) (vs vs' : List Binding) : Prop where
  dom : ∀ x, (∃ a, lookup_var vs x = .Ok a) ↔ ∃ a, lookup_var vs' x = .Ok a
  rel : ∀ x a a', lookup_var vs x = .Ok a → lookup_var vs' x = .Ok a' → VR O P S a a'

/-- What the simulation asks of the environments of a term of the variables `Γ`. -/
structure Two (O : Oracle) (P : Program) (S : Prop) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (tys : List TypeBinding) (vs vs' : List Binding) : Prop where
  gt : GTOk P GT
  tys : TyAgree σ tys
  val : CtxW O P Γ vs'
  env : EnvR O P S vs vs'

theorem EnvR.refl (vs : List Binding) : EnvR O P S vs vs :=
  ⟨fun _ => Iff.rfl, fun x a a' h h' => by rw [h] at h'; cases h'; exact .refl _⟩

theorem EnvR.cons {vs vs' : List Binding} (h : EnvR O P S vs vs') (x : Id) {v v' : Value}
    (hv : VR O P S v v') : EnvR O P S (.Binding x v :: vs) (.Binding x v' :: vs') := by
  constructor <;> intro y <;> simp only [lookup_var] <;> split
  · simp
  · exact h.dom y
  · intro a a' h h'; cases h; cases h'; exact hv
  · exact h.rel y

/-- Parameters are bound to related arguments in both environments, or in none. -/
theorem EnvR.bind {vs vs' : List Binding} (h : EnvR O P S vs vs') : ∀ {ids : List Id}
    {xs xs' : List Value}, RL (VR O P S) xs xs' →
    (bind_all ids xs = .Stuck ∧ bind_all ids xs' = .Stuck) ∨ ∃ bs bs', bind_all ids xs = .Ok bs ∧
      bind_all ids xs' = .Ok bs' ∧ EnvR O P S (append_env bs vs) (append_env bs' vs')
  | [], _, _, .nil => .inr ⟨[], [], rfl, rfl, h⟩
  | [], _, _, .cons _ _ => .inl (by simp [bind_all])
  | _ :: _, _, _, .nil => .inl (by simp [bind_all])
  | x :: ids, _, _, .cons hv tv => by
    simp only [bind_all]
    rcases h.bind (ids := ids) tv with ⟨h1, h2⟩ | ⟨bs, bs', h1, h2, h3⟩
    · simp [h1, h2]
    · simp only [h1, h2]
      exact .inr ⟨_, _, rfl, rfl, by simp only [append_env]; exact h3.cons x hv⟩

/-- The variables that are bound to arguments don't depend on the environment. -/
theorem lookup_bound {vs vs' : List Binding} {z : Id} : ∀ {ids : List Id} {xs : List Value}
    {bs : List Binding}, bind_all ids xs = .Ok bs → (z ∉ ids → lookup_var vs z = lookup_var vs' z) →
    lookup_var (append_env bs vs) z = lookup_var (append_env bs vs') z
  | [], [], _, hb, h => by cases hb; simp only [append_env]; exact h (by simp)
  | [], _ :: _, _, hb, _ => by simp [bind_all] at hb
  | _ :: _, [], _, hb, _ => by simp [bind_all] at hb
  | x :: ids, v :: xs, bs, hb, h => by
    rw [bind_all] at hb
    split at hb <;> cases hb
    next bs hb =>
    simp only [append_env, lookup_var]
    split
    · rfl
    · next hx => exact lookup_bound hb fun hz => h (by simp [hx, hz])

/-- The body of a closure runs in what the closure captured as in the environment of the lambda. -/
theorem eval_captured {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs bs : List Binding}
    {xs : List Value} (hb : bind_all (param_ids ps) xs = .Ok bs) (n : Int) :
    eval O P true n (.Env tys (append_env bs (env_vars (capture (.Env tys vs) (.Lambda ps b))))) b =
      eval O P true n (.Env tys (append_env bs vs)) b := by
  refine Inox.Local.eval_local (fun z hz => lookup_bound hb fun hi => ?_) n
  simp only [capture, env_vars]
  refine Inox.Canon.lookup_sort_trim ?_ vs
  have : mem_id z (param_ids ps) = false := by
    cases h : mem_id z (param_ids ps)
    · rfl
    · exact absurd (Inox.Canon.mem_id_iff.1 h) hi
  simp [occurs_free, hz, this]

/-- The runs of related terms `e` and `e'`. -/
abbrev Run (O : Oracle) (P : Program) (S : Prop) (n : Int) (tys : List TypeBinding)
    (vs vs' : List Binding) (e e' : Expr) : Prop :=
  Sim S (VR O P S) (eval O P true n (.Env tys vs) e) (fun m => eval O P true m (.Env tys vs') e')

/-- The term is the same after the step, or the facts of the path to the step hold. -/
def Stepped (O : Oracle) (P : Program) (S : Prop) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (tys : List TypeBinding) (vs' : List Binding) (e e' : Expr) : Prop :=
  e = e' ∨ ∃ Fs, (σ = [] → tys = []) ∧ Bnd Γ vs' ∧ PathH O P Fs (.Env tys vs') ∧ XR O P S GT σ Γ Fs e e'

/-- With the fuel `n`, the runs of type-checked terms after a step follow those before it. -/
def SimH (O : Oracle) (P : Program) (S : Prop) (n : Int) : Prop :=
  ∀ GT σ Γ tys vs vs', Two O P S GT σ Γ tys vs vs' → ∀ e e' T,
    tcE (pCs P) (pSs P) GT σ Γ e' = some T → CtxBound Γ vs' e' → Stepped O P S GT σ Γ tys vs' e e' →
    Run O P S n tys vs vs' e e'

/-- Runs that have less fuel by one. -/
theorem Sim.pred {α β : Type} {R : α → β → Prop} {r : Result α} {g : Int → Result β}
    (h : Sim S R r g) : Sim S R r (fun m => g (m - 1)) := by
  refine ⟨fun a e => ?_, fun hS e => ?_⟩
  · obtain ⟨N, b, hb, hN⟩ := h.1 a e; exact ⟨N + 1, b, hb, fun m hm => hN _ (by omega)⟩
  · obtain ⟨N, hN⟩ := h.2 hS e; exact ⟨N + 1, fun m hm => hN _ (by omega)⟩

section
variable (hO : EvalOk O P) {n : Int} (H : 0 < n → SimH O P S (n - 1))
include hO H

theorem sim_apply {Ts : List Ty} {U : Ty} {f f' : Value} (hf : VR O P S f f')
    (hT : TCW O P (.FunctionType Ts U) f') {xs xs' : List Value} (hx : RL (VR O P S) xs xs')
    (hX : TCWL O P Ts xs') :
    Sim S (VR O P S) (apply O P true n f xs) (fun m => apply O P true m f' xs') := by
  by_cases hn : n ≤ 0
  · have hc : ∃ ps b E, f = .ClosureV ps b E := by
      obtain ⟨ps, b, E, rfl⟩ := tcv_closure hT
      have h := hf.form
      cases f <;> first | cases h; done | exact ⟨_, _, _, rfl⟩
    obtain ⟨ps, b, ⟨tys, vs⟩, rfl⟩ := hc
    rw [apply, dite_eq_left hn]
    exact .oof
  replace H := H (by omega)
  cases hf with
  | tuple | adt | set | bag | map | prop => obtain ⟨_, _, _, h⟩ := tcv_closure hT; cases h
  | refl =>
    cases hT with
    | base h => simp [baseV] at h
    | clo GT hGT σ Γ hb hbd hval hag =>
      rename_i ps b tys vs U _
      rw [apply, dite_eq_right hn]
      refine Sim.late 1 (fun m hm => by rw [apply, dite_eq_right (by omega)]) ?_
      rcases (EnvR.refl (O := O) (P := P) (S := S) vs).bind (ids := param_ids ps) hx with
        ⟨h1, h2⟩ | ⟨bs, bs', h1, h2, hE⟩
      · simp only [h1, h2]; exact .stuck
      · simp only [h1, h2]
        refine Sim.pred (H GT σ _ tys _ _ ⟨hGT, hag, ?_, hE⟩ b b _ hb ?_ (.inl rfl))
        · exact ctxV_bind (Ts := erase_all _) hval (by rwa [erase_all_erase_all]) h2
        · exact .bind (by simp [erase_all_len, Inox.Typing.param_ids_length',
              Inox.QEquiv.param_types_length]) h2 fun x hx hxb =>
            hbd x (by simp [occurs_free, hx, hxb])
  | clo GT hGT σ Γ Fs hb hval hag hdom hrel hB hXR hE hE' =>
    rename_i ps b b' tys vs vs' _ _ U'
    have hTs := tcv_params hO.rest hT
    subst hE hE'
    simp only [capture, env_types] at hTs
    rw [show erase_all (O.resolve_all tys (param_types ps)) = lamTys σ ps from askedTys_eq hO hag ps] at hTs
    subst hTs
    have e1 : capture (.Env tys vs) (.Lambda ps b) =
        .Env tys (env_vars (capture (.Env tys vs) (.Lambda ps b))) := rfl
    have e2 : capture (.Env tys vs') (.Lambda ps b') =
        .Env tys (env_vars (capture (.Env tys vs') (.Lambda ps b'))) := rfl
    rw [e1, e2, apply, dite_eq_right hn]
    refine Sim.late 1 (fun m hm => by rw [apply, dite_eq_right (by omega)]) ?_
    rcases (EnvR.mk hdom hrel).bind (ids := param_ids ps) hx with ⟨h1, h2⟩ | ⟨bs, bs', h1, h2, hE⟩
    · simp only [h1, h2]; exact .stuck
    · simp only [h1, h2, eval_captured h1, eval_captured h2]
      refine Sim.pred (H GT σ _ tys _ _ ⟨hGT, hag, ?_, hE⟩ b b' _ hb ?_ ?_)
      · exact ctxV_bind hval (by rw [lamTys, erase_all_erase_all]; exact hX) h2
      · exact .bind (by simp [lamTys, erase_all_len, Inox.Typing.param_ids_length',
            Inox.QEquiv.param_types_length]) h2 fun x hx hxb =>
          hB x (by simp [occurs_free, hx, hxb])
      · refine hXR.imp id fun ⟨h0, hb', hP, hr⟩ => ⟨_, h0, ?_, dropPath_hold hP fun y hy => ?_, hr⟩
        · rw [append_env_list]
          exact bnd_bind hb' (by simp [lamTys, erase_all_len, param_ids_length, param_types_count]) h2
        · exact Inox.Bridge.lookup_bind_not vs' h2 hy

/-- A call of an instance of `GT` on related values. -/
theorem sim_call {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs xs' : List Value} (hx : RL (VR O P S) xs xs')
    (hX : TCWL O P (erase_all Ts) xs')
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) :
    Sim S (VR O P S) (call O P true n g tps0 tenv xs) (fun m => call O P true m g tps0 tenv xs') := by
  by_cases hn : n ≤ 0
  · rw [call, dite_eq_left hn]; exact .oof
  replace H := H (by omega)
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  obtain ⟨nm, tparams, ids, _, _, body, hl, hlen, -, hok⟩ := hGT.fn hmem hq1
  rw [hqe] at hok hlen
  rw [call, dite_eq_right hn]
  refine Sim.late 1 (fun m hm => by rw [call, dite_eq_right (by omega)]) ?_
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  simp only [progFuns] at hl
  simp only [hl]
  rcases (EnvR.refl (O := O) (P := .Program fs cs ss is eqs x) (S := S) []).bind (ids := ids) hx with
    ⟨h1, h2⟩ | ⟨bs, bs', h1, h2, hE⟩
  · simp only [h1, h2]; exact .stuck
  · simp only [h1, h2]
    have hE' := ctxV_bind (ctxV_nil (vs := [])) hX h2
    have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen h2
      fun x _ _ => by simp [ibVarTy, lookup_var]
    simp only [append_env_nil, List.append_nil] at hE' hB hE
    exact Sim.pred (H GT _ _ _ _ _ ⟨hGT, tyAgree_zip_erase (by rw [hq2]; exact hag tparams), hE', hE⟩
      body body _ hok hB (.inl rfl))

/-- A call of an instance of `GT` of an uninterpreted function on related values. -/
theorem sim_interp {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {f : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInterp GT f tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs xs' : List Value} (hx : RL (VR O P S) xs xs')
    (hX : TCWL O P (erase_all Ts) xs') (htps : erase_all (O.resolve_all tenv tps0) = tps) :
    Sim S (VR O P S) (callInterp O P true n f tps0 tenv xs)
      (fun m => callInterp O P true m f tps0 tenv xs') := by
  by_cases hn : n ≤ 0
  · rw [callInterp, dite_eq_left hn]; exact .oof
  replace H := H (by omega)
  unfold findInterp findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  obtain ⟨-, _, _, ids, _, _, body, hl, hlen, -, hok⟩ := hGT.unint hmem hq1
  rw [hq2, ← htps] at hl
  rw [hqe] at hok hlen
  rw [callInterp, dite_eq_right hn]
  refine Sim.late 1 (fun m hm => by rw [callInterp, dite_eq_right (by omega)]) ?_
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  simp only [pIs] at hl
  simp only [hl]
  rcases (EnvR.refl (O := O) (P := .Program fs cs ss is eqs x) (S := S) []).bind (ids := ids) hx with
    ⟨h1, h2⟩ | ⟨bs, bs', h1, h2, hE⟩
  · simp only [h1, h2]; exact .stuck
  · simp only [h1, h2]
    have hE' := ctxV_bind (ctxV_nil (vs := [])) hX h2
    have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen h2
      fun x _ _ => by simp [ibVarTy, lookup_var]
    simp only [append_env_nil, List.append_nil] at hE' hB hE
    exact Sim.pred (H GT _ _ _ _ _ ⟨hGT, tyAgree_nil, hE', hE⟩ body body _ hok hB (.inl rfl))

end

end

end Inox.Joined.Follow
