/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ForallTyped
public import Inox.TypedTerms.Witnessed
public import Inox.Lowered.SplitSound
import all Inox.FEval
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
# Quantifiers whose bodies are propositions

Where a quantifier of the input whose body compares function values by their values holds, the
quantifier of the query that `lowerForallP` lowers it to holds: its parameters stand for values of the
types of those of the input where the guards of the query hold (`GuardUp`), at which the body of the
quantifier of the input holds.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Vals} {CT : DCodes}

/-- Expressions that are propositions evaluate to a value that holds them. -/
theorem propForm_not_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {b : Expr} (h : Inox.FMono.propForm b = true) : fevalA A G O P m env b ≠ .Stuck := by
  cases b <;> simp only [Inox.FMono.propForm, Bool.false_eq_true] at h <;> rw [fevalA] <;> simp

private theorem feval_boolA_ok_inv {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {env : Env} {e : Expr} {b : Bool} (h : feval_boolA A G O P m env e = .Ok b) :
    fevalA A G O P m env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  cases he : fevalA A G O P m env e with
  | Ok v =>
    rw [he] at h; cases v <;> simp at h; subst h; rfl
  | Stuck => rw [he] at h; cases h
  | OutOfFuel => rw [he] at h; cases h

/-- The body of a quantifier under guards that aren't all `true` holds as a proposition. -/
theorem underGuardsP_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV false)) :
    ftruthA A G O P m env (underGuardsP gs b) = .Ok true := by
  unfold underGuardsP
  split
  · next hg => rw [List.isEmpty_iff.mp hg] at h; simp [feval_andA] at h
  · next hg =>
    split
    · rw [ftruthA, Inox.FMono.ftruth_of_bool (feval_boolA_ok_inv (andOfE_eval (by simpa using hg) h))]; rfl
    · exact Inox.FMono.ftruth_of_bool (by rw [fevalA, andOfE_eval (by simpa using hg) h]; rfl)

/-- The body of a quantifier under guards that are `true` holds where the body alone does. -/
theorem underGuardsP_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hp : Inox.FMono.propForm b = true → ftruthA A G O P m env b = .Ok true)
    (hb : Inox.FMono.propForm b = false → fevalA A G O P m env b = .Ok (.BoolV true)) :
    ftruthA A G O P m env (underGuardsP gs b) = .Ok true := by
  unfold underGuardsP
  split
  · by_cases hpb : Inox.FMono.propForm b = true
    · exact hp hpb
    · exact Inox.FMono.ftruth_of_bool (hb (Bool.eq_false_iff.mpr hpb))
  · next hg =>
    split
    · next hpb =>
      rw [ftruthA, Inox.FMono.ftruth_of_bool (feval_boolA_ok_inv (andOfE_eval (by simpa using hg) h))]
      simpa using hp hpb
    · next hpb =>
      exact Inox.FMono.ftruth_of_bool (by
        rw [fevalA, andOfE_eval (by simpa using hg) h]
        simp [feval_boolA, hb (Bool.eq_false_iff.mpr hpb)])

/-- A Boolean body under guards that are `true` gets stuck where the body alone gets stuck. -/
theorem underGuardsP_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hpb : Inox.FMono.propForm b = false) (hb : fevalA A G O P m env b = .Stuck) :
    fevalA A G O P m env (underGuardsP gs b) = .Stuck := by
  unfold underGuardsP
  split
  · exact hb
  · next hg =>
    simp only [hpb, Bool.false_eq_true, ↓reduceIte]
    rw [fevalA, andOfE_eval (by simpa using hg) h]
    simp [feval_boolA, hb]

/-- Stripping pairs of propositional negations preserves truth. -/
theorem stripPropNotNot_truth {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int}
    {env : Env} : ∀ (n : Nat) {e : Expr} {r : Bool},
      ftruthA A G O P f env e = .Ok r →
      ftruthA A G O P f env (stripPropNotNot n e) = .Ok r
  | 0, _, _, h => h
  | n + 1, e, _, h => by
    cases e with
    | PropNot a =>
      cases a with
      | PropNot a' => exact stripPropNotNot_truth n (ftruth_propNot_propNot h)
      | _ => exact h
    | _ => exact h

/-- If `impDisj? b = some (q1, r)` and `b` holds, then either `q1` holds, or `q1` fails and `r`
holds. -/
theorem impDisj?_spec {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int}
    {env : Env} {b q1 r : Expr}
    (h : impDisj? b = some (q1, r))
    (ht : ftruthA A G O P f env b = .Ok true) :
    ftruthA A G O P f env q1 = .Ok true ∨
      (ftruthA A G O P f env q1 = .Ok false ∧ ftruthA A G O P f env r = .Ok true) := by
  unfold impDisj? at h
  cases b with
  | PropImplies l r0 =>
    dsimp only at h
    split at h
    · next a hl =>
      split at h
      · next ts bt ha =>
        cases h
        rw [ftruthA] at ht
        cases htl : ftruthA A G O P f env l with
        | Ok bl =>
          have hna : ftruthA A G O P f env (.PropNot a) = .Ok bl := by
            rw [← hl]; exact stripPropNotNot_truth 100 htl
          rw [ftruthA] at hna
          cases hta : ftruthA A G O P f env a with
          | Ok ba =>
            rw [hta] at hna; cases hna
            have hq : ftruthA A G O P f env (.Forall ts bt) = .Ok ba := by
              rw [← ha]; exact stripPropNotNot_truth 100 hta
            rw [htl] at ht
            cases ba with
            | true => exact .inl hq
            | false =>
              simp only [Bool.not_false] at ht
              exact .inr ⟨hq, ht⟩
          | Stuck => rw [hta] at hna; cases hna
          | OutOfFuel => rw [hta] at hna; cases hna
        | Stuck => rw [htl] at ht; cases ht
        | OutOfFuel => rw [htl] at ht; cases ht
      · cases h
    · cases h
  | PropOr es =>
    cases es with
    | cons l rest =>
      cases rest with
      | cons r0 rest0 =>
        cases rest0 with
        | nil =>
          dsimp only at h
          split at h
          · next ts bt hl =>
            cases h
            rw [ftruthA, ftruth_anyA] at ht
            cases htl : ftruthA A G O P f env l with
            | Ok bl =>
              have hq : ftruthA A G O P f env (.Forall ts bt) = .Ok bl := by
                rw [← hl]; exact stripPropNotNot_truth 100 htl
              rw [htl] at ht
              cases bl with
              | true => exact .inl hq
              | false =>
                simp only [Bool.false_eq_true, ftruth_anyA] at ht
                cases htr : ftruthA A G O P f env r with
                | Ok br =>
                  rw [htr] at ht
                  cases br with
                  | true => exact .inr ⟨hq, rfl⟩
                  | false => simp at ht
                | Stuck => rw [htr] at ht; cases ht
                | OutOfFuel => rw [htr] at ht; cases ht
            | Stuck => rw [htl] at ht; cases ht
            | OutOfFuel => rw [htl] at ht; cases ht
          · cases h
        | cons => cases h
      | nil => cases h
    | nil => cases h
  | _ => cases h

/-- Characterizes `disjBody? b' = some (q1', r', isProp)`. -/
theorem disjBody?_spec {b' q1' r' : Expr} {isProp : Bool} (h : disjBody? b' = some (q1', r', isProp)) :
    (∃ ts' bt', q1' = .Forall ts' bt') ∧
    (isProp = true → Inox.FMono.propForm b' = true ∧
      (b' = .PropOr [q1', r'] ∨ b' = .PropImplies (.BooleanLiteral true) (.PropOr [q1', r']))) ∧
    (isProp = false → Inox.FMono.propForm b' = false ∧
      (b' = .Or [.PropAssume q1' (.BooleanLiteral true), r'] ∨
       b' = .Implies (.BooleanLiteral true) (.Or [.PropAssume q1' (.BooleanLiteral true), r']))) := by
  cases b' with
  | PropOr es =>
    cases es with
    | cons a rest =>
      cases a with
      | Forall ts' bt' =>
        cases rest with
        | cons r0 rest0 =>
          cases rest0 with
          | nil =>
            simp only [disjBody?, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨⟨ts', bt', rfl⟩, fun _ => ⟨rfl, .inl rfl⟩, fun h => by cases h⟩
          | cons => simp [disjBody?] at h
        | nil => simp [disjBody?] at h
      | _ => simp [disjBody?] at h
    | nil => simp [disjBody?] at h
  | PropImplies g d =>
    cases g with
    | BooleanLiteral bv =>
      cases bv with
      | true =>
        cases d with
        | PropOr es =>
          cases es with
          | cons a rest =>
            cases a with
            | Forall ts' bt' =>
              cases rest with
              | cons r0 rest0 =>
                cases rest0 with
                | nil =>
                  simp only [disjBody?, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  exact ⟨⟨ts', bt', rfl⟩, fun _ => ⟨rfl, .inr rfl⟩, fun h => by cases h⟩
                | cons => simp [disjBody?] at h
              | nil => simp [disjBody?] at h
            | _ => simp [disjBody?] at h
          | nil => simp [disjBody?] at h
        | _ => simp [disjBody?] at h
      | false => simp [disjBody?] at h
    | _ => simp [disjBody?] at h
  | Or es =>
    cases es with
    | cons a rest =>
      cases a with
      | PropAssume q bd =>
        cases q with
        | Forall ts' bt' =>
          cases bd with
          | BooleanLiteral bv =>
            cases bv with
            | true =>
              cases rest with
              | cons r0 rest0 =>
                cases rest0 with
                | nil =>
                  simp only [disjBody?, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  exact ⟨⟨ts', bt', rfl⟩, (fun h => absurd h Bool.false_ne_true), fun _ => ⟨rfl, .inl rfl⟩⟩
                | cons => simp [disjBody?] at h
              | nil => simp [disjBody?] at h
            | false => simp [disjBody?] at h
          | _ => simp [disjBody?] at h
        | _ => simp [disjBody?] at h
      | _ => simp [disjBody?] at h
    | nil => simp [disjBody?] at h
  | Implies g d =>
    cases g with
    | BooleanLiteral bv =>
      cases bv with
      | true =>
        cases d with
        | Or es =>
          cases es with
          | cons a rest =>
            cases a with
            | PropAssume q bd =>
              cases q with
              | Forall ts' bt' =>
                cases bd with
                | BooleanLiteral bv2 =>
                  cases bv2 with
                  | true =>
                    cases rest with
                    | cons r0 rest0 =>
                      cases rest0 with
                      | nil =>
                        simp only [disjBody?, Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl, rfl⟩ := h
                        exact ⟨⟨ts', bt', rfl⟩, (fun h => absurd h Bool.false_ne_true), fun _ => ⟨rfl, .inr rfl⟩⟩
                      | cons => simp [disjBody?] at h
                    | nil => simp [disjBody?] at h
                  | false => simp [disjBody?] at h
                | _ => simp [disjBody?] at h
              | _ => simp [disjBody?] at h
            | _ => simp [disjBody?] at h
          | nil => simp [disjBody?] at h
        | _ => simp [disjBody?] at h
      | false => simp [disjBody?] at h
    | _ => simp [disjBody?] at h
  | _ => simp [disjBody?] at h

private theorem noFreeIn_spec {xs : List Id} {e : Expr} (h : noFreeIn xs e = true) {x : Id}
    (hx : x ∈ xs) : occurs_free x e = false := by
  have := List.all_eq_true.mp h x hx
  simpa using this

private theorem occurs_free_of_lookup_some {σ : List (Id × Expr)} {x : Id} {w : Expr}
    (h : σ.lookup x = some w) : x ∈ σ.map Prod.fst := by
  have hm := Inox.Lowered.mem_of_lookup h
  exact List.mem_map.mpr ⟨(x, w), hm, rfl⟩

private theorem lookup_eq_none_of_not_mem_map {σ : List (Id × Expr)} {x : Id}
    (h : x ∉ σ.map Prod.fst) : σ.lookup x = none := by
  cases hl : σ.lookup x with
  | none => rfl
  | some w => exact absurd (occurs_free_of_lookup_some hl) h

private theorem feval_setA_ok_iff {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {env : Env} {e : Expr} {s : Value} :
    feval_setA A G O P m env e = .Ok s ↔
      (∃ B xs, s = .SetV B xs) ∧ fevalA A G O P m env e = .Ok s := by
  constructor
  · intro h
    rw [feval_setA] at h
    cases he : fevalA A G O P m env e with
    | Ok v =>
      rw [he] at h; cases v <;> simp at h
      subst h; exact ⟨⟨_, _, rfl⟩, rfl⟩
    | Stuck => rw [he] at h; cases h
    | OutOfFuel => rw [he] at h; cases h
  · rintro ⟨⟨B, xs, rfl⟩, he⟩
    rw [feval_setA, he]

private theorem lookup_of_nodup_mem : ∀ {σ : List (Id × Expr)} {p : Id × Expr},
    (σ.map Prod.fst).Nodup → p ∈ σ → σ.lookup p.1 = some p.2
  | [], _, _, hp => by cases hp
  | q :: σ, p, hnd, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.lookup_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp
    · have hne : p.1 ≠ q.1 := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
      simp only [beq_false_of_ne hne]
      exact lookup_of_nodup_mem hnd.2 hp'

private theorem lookup_append_env_mem_eq : ∀ {ids : List Id} {vs : List Value}
    {bs v1 v2 : List Binding} {z : Id},
    bind_all ids vs = .Ok bs → z ∈ ids → lookup_var (append_env bs v1) z = lookup_var (append_env bs v2) z
  | [], [], _, _, _, _, _, hz => by cases hz
  | [], _ :: _, _, _, _, _, hb, _ => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, _, hb, _ => by simp [bind_all] at hb
  | x :: ids, v :: vs, bs, v1, v2, z, hb, hz => by
    rw [Inox.Semantics.bind_all.eq_def] at hb
    dsimp only at hb
    cases hb0 : bind_all ids vs with
    | Ok bs0 =>
      rw [hb0] at hb
      cases hb
      by_cases hzx : z = x
      · simp [append_env, lookup_var, hzx]
      · simp only [append_env, lookup_var, hzx, dite_false]
        exact lookup_append_env_mem_eq hb0 ((List.mem_cons.mp hz).resolve_left hzx)
    | Stuck => rw [hb0] at hb; cases hb
    | OutOfFuel => rw [hb0] at hb; cases hb

private theorem feval_app_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {f : Expr} {as : List Expr} {v : Value} (h : feval G O P m env (.Application f as) = .Ok v) :
    ∃ fv vs, feval G O P m env f = .Ok fv ∧ feval_listA (asmC G O P) G O P m env as = .Ok vs := by
  rw [fevalA] at h
  cases hf : fevalA (asmC G O P) G O P m env f with
  | Ok fv =>
    rw [hf] at h
    cases has : feval_listA (asmC G O P) G O P m env as with
    | Ok vs => exact ⟨fv, vs, rfl, rfl⟩
    | Stuck => rw [has] at h; cases h
    | OutOfFuel => rw [has] at h; cases h
  | Stuck => rw [hf] at h; cases h
  | OutOfFuel => rw [hf] at h; cases h

private theorem feval_finv_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {f : Id} {tps : List Ty} {as : List Expr} {v : Value}
    (h : feval G O P m env (.FunctionInvocation f tps as) = .Ok v) :
    ∃ vs, feval_listA (asmC G O P) G O P m env as = .Ok vs := by
  rw [fevalA] at h
  cases has : feval_listA (asmC G O P) G O P m env as with
  | Ok vs => exact ⟨vs, rfl⟩
  | Stuck => rw [has] at h; cases h
  | OutOfFuel => rw [has] at h; cases h

private theorem feval_eq_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {a b : Expr} {v : Value} (h : feval G O P m env (.Equals a b) = .Ok v) :
    ∃ av bv, feval G O P m env a = .Ok av ∧ feval G O P m env b = .Ok bv := by
  rw [fevalA] at h
  cases ha : fevalA (asmC G O P) G O P m env a with
  | Ok av =>
    rw [ha] at h
    cases hb : fevalA (asmC G O P) G O P m env b with
    | Ok bv => exact ⟨av, bv, rfl, rfl⟩
    | Stuck => rw [hb] at h; cases h
    | OutOfFuel => rw [hb] at h; cases h
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

private theorem feval_not_ok' {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {a : Expr} {v : Value} (h : feval G O P m env (.Not a) = .Ok v) :
    ∃ ab, feval G O P m env a = .Ok (.BoolV ab) := by
  rw [fevalA] at h
  cases ha : feval_boolA (asmC G O P) G O P m env a with
  | Ok ab => exact ⟨ab, feval_boolA_ok_inv ha⟩
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

private theorem feval_adt_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {c : Id} {tps : List Ty} {as : List Expr} {v : Value}
    (h : feval G O P m env (.ADT c tps as) = .Ok v) :
    ∃ vs, feval_listA (asmC G O P) G O P m env as = .Ok vs := by
  rw [fevalA] at h
  cases has : feval_listA (asmC G O P) G O P m env as with
  | Ok vs => exact ⟨vs, rfl⟩
  | Stuck => rw [has] at h; cases h
  | OutOfFuel => rw [has] at h; cases h

private theorem feval_isctor_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {a : Expr} {c : Id} {v : Value} (h : feval G O P m env (.IsConstructor a c) = .Ok v) :
    ∃ av, feval G O P m env a = .Ok av := by
  rw [fevalA] at h
  cases ha : fevalA (asmC G O P) G O P m env a with
  | Ok av => exact ⟨av, rfl⟩
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

private theorem feval_sel_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {a : Expr} {s : Id} {v : Value} (h : feval G O P m env (.ADTSelector a s) = .Ok v) :
    ∃ av, feval G O P m env a = .Ok av := by
  rw [fevalA] at h
  cases ha : fevalA (asmC G O P) G O P m env a with
  | Ok av => exact ⟨av, rfl⟩
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

private theorem feval_tup_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {as : List Expr} {v : Value} (h : feval G O P m env (.Tuple as) = .Ok v) :
    ∃ vs, feval_listA (asmC G O P) G O P m env as = .Ok vs := by
  rw [fevalA] at h
  cases has : feval_listA (asmC G O P) G O P m env as with
  | Ok vs => exact ⟨vs, rfl⟩
  | Stuck => rw [has] at h; cases h
  | OutOfFuel => rw [has] at h; cases h

private theorem feval_tupsel_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {a : Expr} {i : Int} {v : Value} (h : feval G O P m env (.TupleSelect a i) = .Ok v) :
    ∃ av, feval G O P m env a = .Ok av := by
  rw [fevalA] at h
  cases ha : fevalA (asmC G O P) G O P m env a with
  | Ok av => exact ⟨av, rfl⟩
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

private theorem feval_elem_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {a s : Expr} {v : Value} (h : feval G O P m env (.ElementOfSet a s) = .Ok v) :
    ∃ av sv, feval G O P m env a = .Ok av ∧ feval G O P m env s = .Ok sv := by
  rw [fevalA] at h
  cases ha : fevalA (asmC G O P) G O P m env a with
  | Ok av =>
    rw [ha] at h
    cases hs : feval_setA (asmC G O P) G O P m env s with
    | Ok sv => exact ⟨av, sv, rfl, (feval_setA_ok_iff.mp hs).2⟩
    | Stuck => rw [hs] at h; cases h
    | OutOfFuel => rw [hs] at h; cases h
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

private theorem feval_sub_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {a b : Expr} {v : Value} (h : feval G O P m env (.SubsetOf a b) = .Ok v) :
    ∃ av bv, feval G O P m env a = .Ok av ∧ feval G O P m env b = .Ok bv := by
  rw [fevalA] at h
  cases ha : feval_setA (asmC G O P) G O P m env a with
  | Ok av =>
    rw [ha] at h
    cases hb : feval_setA (asmC G O P) G O P m env b with
    | Ok bv => exact ⟨av, bv, (feval_setA_ok_iff.mp ha).2, (feval_setA_ok_iff.mp hb).2⟩
    | Stuck => rw [hb] at h; cases h
    | OutOfFuel => rw [hb] at h; cases h
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

private theorem feval_mapp_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {mp k : Expr} {v : Value} (h : feval G O P m env (.MapApply mp k) = .Ok v) :
    ∃ mv kv, feval G O P m env mp = .Ok mv ∧ feval G O P m env k = .Ok kv := by
  rw [fevalA] at h
  cases hm : fevalA (asmC G O P) G O P m env mp with
  | Ok mv =>
    rw [hm] at h
    cases hk : fevalA (asmC G O P) G O P m env k with
    | Ok kv => exact ⟨mv, kv, rfl, rfl⟩
    | Stuck => rw [hk] at h; cases h
    | OutOfFuel => rw [hk] at h; cases h
  | Stuck => rw [hm] at h; cases h
  | OutOfFuel => rw [hm] at h; cases h

private theorem feval_mupd_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {mp k vl : Expr} {v : Value} (h : feval G O P m env (.MapUpdated mp k vl) = .Ok v) :
    ∃ mv kv vv, feval G O P m env mp = .Ok mv ∧ feval G O P m env k = .Ok kv ∧ feval G O P m env vl = .Ok vv := by
  rw [fevalA] at h
  cases hm : fevalA (asmC G O P) G O P m env mp with
  | Ok mv =>
    rw [hm] at h
    cases hk : fevalA (asmC G O P) G O P m env k with
    | Ok kv =>
      rw [hk] at h
      cases hv : fevalA (asmC G O P) G O P m env vl with
      | Ok vv => exact ⟨mv, kv, vv, rfl, rfl, rfl⟩
      | Stuck => rw [hv] at h; cases h
      | OutOfFuel => rw [hv] at h; cases h
    | Stuck => rw [hk] at h; cases h
    | OutOfFuel => rw [hk] at h; cases h
  | Stuck => rw [hm] at h; cases h
  | OutOfFuel => rw [hm] at h; cases h

private theorem feval_app_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {f f' : Expr} {as as' : List Expr} {v : Value}
    (hf : ∀ fv, feval G O P m e1 f' = .Ok fv → feval G O P m e2 f = .Ok fv)
    (has : ∀ vs, feval_listA (asmC G O P) G O P m e1 as' = .Ok vs → feval_listA (asmC G O P) G O P m e2 as = .Ok vs)
    (hr : feval G O P m e1 (.Application f' as') = .Ok v) :
    feval G O P m e2 (.Application f as) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 f' with
  | Ok fv =>
    rw [h1] at hr
    cases h2 : feval_listA (asmC G O P) G O P m e1 as' with
    | Ok vs => rw [h2] at hr; rw [hf fv h1, has vs h2]; dsimp only at hr ⊢; exact hr
    | Stuck => rw [h2] at hr; cases hr
    | OutOfFuel => rw [h2] at hr; cases hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_finv_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {v1 v2 : List Binding}
    {f : Id} {tps : List Ty} {as as' : List Expr} {v : Value}
    (has : ∀ vs, feval_listA (asmC G O P) G O P m (.Env [] v1) as' = .Ok vs →
      feval_listA (asmC G O P) G O P m (.Env [] v2) as = .Ok vs)
    (hr : feval G O P m (.Env [] v1) (.FunctionInvocation f tps as') = .Ok v) :
    feval G O P m (.Env [] v2) (.FunctionInvocation f tps as) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h2 : feval_listA (asmC G O P) G O P m (.Env [] v1) as' with
  | Ok vs => rw [h2] at hr; rw [has vs h2]; dsimp only [env_types] at hr ⊢; exact hr
  | Stuck => rw [h2] at hr; cases hr
  | OutOfFuel => rw [h2] at hr; cases hr

private theorem feval_eq_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {a a' b b' : Expr} {v : Value}
    (ha : ∀ av, feval G O P m e1 a' = .Ok av → feval G O P m e2 a = .Ok av)
    (hb : ∀ bv, feval G O P m e1 b' = .Ok bv → feval G O P m e2 b = .Ok bv)
    (hr : feval G O P m e1 (.Equals a' b') = .Ok v) :
    feval G O P m e2 (.Equals a b) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 a' with
  | Ok av =>
    rw [h1] at hr
    cases h2 : fevalA (asmC G O P) G O P m e1 b' with
    | Ok bv => rw [h2] at hr; rw [ha av h1, hb bv h2]; dsimp only at hr ⊢; exact hr
    | Stuck => rw [h2] at hr; cases hr
    | OutOfFuel => rw [h2] at hr; cases hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_not_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {a a' : Expr} {v : Value}
    (ha : ∀ av, feval G O P m e1 a' = .Ok av → feval G O P m e2 a = .Ok av)
    (hr : feval G O P m e1 (.Not a') = .Ok v) :
    feval G O P m e2 (.Not a) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : feval_boolA (asmC G O P) G O P m e1 a' with
  | Ok ab =>
    rw [h1] at hr
    have ha' := ha _ (feval_boolA_ok_inv h1)
    simp only [feval_boolA, ha']; dsimp only at hr ⊢; exact hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_adt_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {v1 v2 : List Binding}
    {c : Id} {tps : List Ty} {as as' : List Expr} {v : Value}
    (has : ∀ vs, feval_listA (asmC G O P) G O P m (.Env [] v1) as' = .Ok vs →
      feval_listA (asmC G O P) G O P m (.Env [] v2) as = .Ok vs)
    (hr : feval G O P m (.Env [] v1) (.ADT c tps as') = .Ok v) :
    feval G O P m (.Env [] v2) (.ADT c tps as) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h2 : feval_listA (asmC G O P) G O P m (.Env [] v1) as' with
  | Ok vs =>
    rw [h2] at hr
    rw [has vs h2]
    dsimp only at hr ⊢
    have hfc : fconstructA (asmC G O P) G O P m (.Env [] v1) c tps vs =
        fconstructA (asmC G O P) G O P m (.Env [] v2) c tps vs := by
      unfold fconstructA; simp only [env_types]
    rw [← hfc]; exact hr
  | Stuck => rw [h2] at hr; cases hr
  | OutOfFuel => rw [h2] at hr; cases hr

private theorem feval_isctor_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {a a' : Expr} {c : Id} {v : Value}
    (ha : ∀ av, feval G O P m e1 a' = .Ok av → feval G O P m e2 a = .Ok av)
    (hr : feval G O P m e1 (.IsConstructor a' c) = .Ok v) :
    feval G O P m e2 (.IsConstructor a c) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 a' with
  | Ok av => rw [h1] at hr; rw [ha av h1]; dsimp only at hr ⊢; exact hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_sel_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {a a' : Expr} {s : Id} {v : Value}
    (ha : ∀ av, feval G O P m e1 a' = .Ok av → feval G O P m e2 a = .Ok av)
    (hr : feval G O P m e1 (.ADTSelector a' s) = .Ok v) :
    feval G O P m e2 (.ADTSelector a s) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 a' with
  | Ok av => rw [h1] at hr; rw [ha av h1]; dsimp only at hr ⊢; exact hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_tup_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {as as' : List Expr} {v : Value}
    (has : ∀ vs, feval_listA (asmC G O P) G O P m e1 as' = .Ok vs → feval_listA (asmC G O P) G O P m e2 as = .Ok vs)
    (hr : feval G O P m e1 (.Tuple as') = .Ok v) :
    feval G O P m e2 (.Tuple as) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h2 : feval_listA (asmC G O P) G O P m e1 as' with
  | Ok vs => rw [h2] at hr; rw [has vs h2]; dsimp only at hr ⊢; exact hr
  | Stuck => rw [h2] at hr; cases hr
  | OutOfFuel => rw [h2] at hr; cases hr

private theorem feval_tupsel_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {a a' : Expr} {i : Int} {v : Value}
    (ha : ∀ av, feval G O P m e1 a' = .Ok av → feval G O P m e2 a = .Ok av)
    (hr : feval G O P m e1 (.TupleSelect a' i) = .Ok v) :
    feval G O P m e2 (.TupleSelect a i) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 a' with
  | Ok av => rw [h1] at hr; rw [ha av h1]; dsimp only at hr ⊢; exact hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_elem_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {a a' s s' : Expr} {v : Value}
    (ha : ∀ av, feval G O P m e1 a' = .Ok av → feval G O P m e2 a = .Ok av)
    (hs : ∀ sv, feval G O P m e1 s' = .Ok sv → feval G O P m e2 s = .Ok sv)
    (hr : feval G O P m e1 (.ElementOfSet a' s') = .Ok v) :
    feval G O P m e2 (.ElementOfSet a s) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 a' with
  | Ok av =>
    rw [h1] at hr
    cases h2 : feval_setA (asmC G O P) G O P m e1 s' with
    | Ok sv =>
      rw [h2] at hr
      obtain ⟨hSh, hEq⟩ := feval_setA_ok_iff.mp h2
      rw [ha av h1, feval_setA_ok_iff.mpr ⟨hSh, hs sv hEq⟩]; dsimp only at hr ⊢; exact hr
    | Stuck => rw [h2] at hr; cases hr
    | OutOfFuel => rw [h2] at hr; cases hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_sub_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {a a' b b' : Expr} {v : Value}
    (ha : ∀ av, feval G O P m e1 a' = .Ok av → feval G O P m e2 a = .Ok av)
    (hb : ∀ bv, feval G O P m e1 b' = .Ok bv → feval G O P m e2 b = .Ok bv)
    (hr : feval G O P m e1 (.SubsetOf a' b') = .Ok v) :
    feval G O P m e2 (.SubsetOf a b) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : feval_setA (asmC G O P) G O P m e1 a' with
  | Ok av =>
    rw [h1] at hr
    cases h2 : feval_setA (asmC G O P) G O P m e1 b' with
    | Ok bv =>
      rw [h2] at hr
      obtain ⟨hSh1, hEq1⟩ := feval_setA_ok_iff.mp h1
      obtain ⟨hSh2, hEq2⟩ := feval_setA_ok_iff.mp h2
      rw [feval_setA_ok_iff.mpr ⟨hSh1, ha av hEq1⟩, feval_setA_ok_iff.mpr ⟨hSh2, hb bv hEq2⟩]; dsimp only at hr ⊢; exact hr
    | Stuck => rw [h2] at hr; cases hr
    | OutOfFuel => rw [h2] at hr; cases hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_mapp_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {mp mp' k k' : Expr} {v : Value}
    (hm : ∀ mv, feval G O P m e1 mp' = .Ok mv → feval G O P m e2 mp = .Ok mv)
    (hk : ∀ kv, feval G O P m e1 k' = .Ok kv → feval G O P m e2 k = .Ok kv)
    (hr : feval G O P m e1 (.MapApply mp' k') = .Ok v) :
    feval G O P m e2 (.MapApply mp k) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 mp' with
  | Ok mv =>
    rw [h1] at hr
    cases h2 : fevalA (asmC G O P) G O P m e1 k' with
    | Ok kv => rw [h2] at hr; rw [hm mv h1, hk kv h2]; dsimp only at hr ⊢; exact hr
    | Stuck => rw [h2] at hr; cases hr
    | OutOfFuel => rw [h2] at hr; cases hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem feval_mupd_eq {G : Graph} {O : Oracle} {P : Program} {m : Int} {e1 e2 : Env}
    {mp mp' k k' vl vl' : Expr} {v : Value}
    (hm : ∀ mv, feval G O P m e1 mp' = .Ok mv → feval G O P m e2 mp = .Ok mv)
    (hk : ∀ kv, feval G O P m e1 k' = .Ok kv → feval G O P m e2 k = .Ok kv)
    (hv : ∀ vv, feval G O P m e1 vl' = .Ok vv → feval G O P m e2 vl = .Ok vv)
    (hr : feval G O P m e1 (.MapUpdated mp' k' vl') = .Ok v) :
    feval G O P m e2 (.MapUpdated mp k vl) = .Ok v := by
  rw [fevalA] at hr ⊢
  cases h1 : fevalA (asmC G O P) G O P m e1 mp' with
  | Ok mv =>
    rw [h1] at hr
    cases h2 : fevalA (asmC G O P) G O P m e1 k' with
    | Ok kv =>
      rw [h2] at hr
      cases h3 : fevalA (asmC G O P) G O P m e1 vl' with
      | Ok vv => rw [h3] at hr; rw [hm mv h1, hk kv h2, hv vv h3]; dsimp only at hr ⊢; exact hr
      | Stuck => rw [h3] at hr; cases hr
      | OutOfFuel => rw [h3] at hr; cases hr
    | Stuck => rw [h2] at hr; cases hr
    | OutOfFuel => rw [h2] at hr; cases hr
  | Stuck => rw [h1] at hr; cases hr
  | OutOfFuel => rw [h1] at hr; cases hr

private theorem substMatch_wits_step {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {vars : List Binding} {σ : List (Id × Expr)} {n : Nat}
    (ih : ∀ c0 r' : Expr, sizeOf c0 < n → ∀ {v : Value}, substMatch σ c0 r' = true →
      feval G O P m (.Env [] vars) r' = .Ok v →
      ∀ x w, σ.lookup x = some w → occurs_free x c0 = true →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u)
    (ihL : ∀ as bs : List Expr, sizeOf as < n → ∀ {vs : List Value}, substMatchL σ as bs = true →
      feval_listA (asmC G O P) G O P m (.Env [] vars) bs = .Ok vs →
      ∀ x w, σ.lookup x = some w → occurs_free_exprs x as = true →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u)
    (c0 r' : Expr) (hsz : sizeOf c0 < n + 1) {v : Value} (hsm : substMatch σ c0 r' = true)
    (hr : feval G O P m (.Env [] vars) r' = .Ok v)
    (x : Id) (w : Expr) (hlx : σ.lookup x = some w) (hfx : occurs_free x c0 = true) :
    ∃ u, feval G O P m (.Env [] vars) w = .Ok u := by
  unfold substMatch at hsm
  split at hsm
  · next t y =>
    cases hly : σ.lookup y with
    | some w0 =>
      rw [hly] at hsm
      have hwt := Inox.Lowered.exprEq_eq _ _ _ hsm
      simp only [occurs_free, decide_eq_true_eq] at hfx; subst hfx
      rw [hly] at hlx; cases hlx
      exact ⟨v, hwt.symm ▸ hr⟩
    | none =>
      rw [hly] at hsm
      simp only [occurs_free, decide_eq_true_eq] at hfx; subst hfx
      rw [hly] at hlx; cases hlx
  · next f as f' as' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, _, hf, has⟩ := feval_app_ok hr
    simp only [occurs_free, Bool.or_eq_true] at hfx
    rcases hfx with hfx | hfx
    · exact ih f f' (by simp at hsz; omega) hsm.1 hf x w hlx hfx
    · exact ihL as as' (by simp at hsz; omega) hsm.2 has x w hlx hfx
  · next f tps as f' tps' as' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, has⟩ := feval_finv_ok hr
    have hnf : occurs_free_types x tps = false := by
      have h := List.all_eq_true.mp hsm.1.2 x (occurs_free_of_lookup_some hlx)
      simpa using h
    simp only [occurs_free, hnf, Bool.false_or] at hfx
    exact ihL as as' (by simp at hsz; omega) hsm.2 has x w hlx hfx
  · next a b a' b' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, _, ha, hb⟩ := feval_eq_ok hr
    simp only [occurs_free, Bool.or_eq_true] at hfx
    rcases hfx with hfx | hfx
    · exact ih a a' (by simp at hsz; omega) hsm.1 ha x w hlx hfx
    · exact ih b b' (by simp at hsz; omega) hsm.2 hb x w hlx hfx
  · next a a' =>
    obtain ⟨_, ha⟩ := feval_not_ok' hr
    simp only [occurs_free] at hfx
    exact ih a a' (by simp at hsz; omega) hsm ha x w hlx hfx
  · next c tps as c' tps' as' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, has⟩ := feval_adt_ok hr
    have hnf : occurs_free_types x tps = false := by
      have h := List.all_eq_true.mp hsm.1.2 x (occurs_free_of_lookup_some hlx)
      simpa using h
    simp only [occurs_free, hnf, Bool.false_or] at hfx
    exact ihL as as' (by simp at hsz; omega) hsm.2 has x w hlx hfx
  · next a c a' c' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, ha⟩ := feval_isctor_ok hr
    simp only [occurs_free] at hfx
    exact ih a a' (by simp at hsz; omega) hsm.2 ha x w hlx hfx
  · next a s a' s' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, ha⟩ := feval_sel_ok hr
    simp only [occurs_free] at hfx
    exact ih a a' (by simp at hsz; omega) hsm.2 ha x w hlx hfx
  · next as as' =>
    obtain ⟨_, has⟩ := feval_tup_ok hr
    simp only [occurs_free] at hfx
    exact ihL as as' (by simp at hsz; omega) hsm has x w hlx hfx
  · next a i a' i' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, ha⟩ := feval_tupsel_ok hr
    simp only [occurs_free] at hfx
    exact ih a a' (by simp at hsz; omega) hsm.2 ha x w hlx hfx
  · next a s a' s' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, _, ha, hs⟩ := feval_elem_ok hr
    simp only [occurs_free, Bool.or_eq_true] at hfx
    rcases hfx with hfx | hfx
    · exact ih a a' (by simp at hsz; omega) hsm.1 ha x w hlx hfx
    · exact ih s s' (by simp at hsz; omega) hsm.2 hs x w hlx hfx
  · next a b a' b' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, _, ha, hb⟩ := feval_sub_ok hr
    simp only [occurs_free, Bool.or_eq_true] at hfx
    rcases hfx with hfx | hfx
    · exact ih a a' (by simp at hsz; omega) hsm.1 ha x w hlx hfx
    · exact ih b b' (by simp at hsz; omega) hsm.2 hb x w hlx hfx
  · next mp k mp' k' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, _, hm, hk⟩ := feval_mapp_ok hr
    simp only [occurs_free, Bool.or_eq_true] at hfx
    rcases hfx with hfx | hfx
    · exact ih mp mp' (by simp at hsz; omega) hsm.1 hm x w hlx hfx
    · exact ih k k' (by simp at hsz; omega) hsm.2 hk x w hlx hfx
  · next mp k vl mp' k' vl' =>
    simp only [Bool.and_eq_true] at hsm
    obtain ⟨_, _, _, hm, hk, hv⟩ := feval_mupd_ok hr
    simp only [occurs_free, Bool.or_eq_true] at hfx
    rcases hfx with hmp | hk' | hvl
    · exact ih mp mp' (by simp at hsz; omega) hsm.1.1 hm x w hlx hmp
    · exact ih k k' (by simp at hsz; omega) hsm.1.2 hk x w hlx hk'
    · exact ih vl vl' (by simp at hsz; omega) hsm.2 hv x w hlx hvl
  · next a b =>
    simp only [Bool.and_eq_true] at hsm
    have hnf := noFreeIn_spec hsm.2 (occurs_free_of_lookup_some hlx)
    simp [hnf] at hfx

private theorem substMatchL_wits_step {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {vars : List Binding} {σ : List (Id × Expr)} {n : Nat}
    (ih : ∀ c0 r' : Expr, sizeOf c0 < n → ∀ {v : Value}, substMatch σ c0 r' = true →
      feval G O P m (.Env [] vars) r' = .Ok v →
      ∀ x w, σ.lookup x = some w → occurs_free x c0 = true →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u)
    (ihL : ∀ as bs : List Expr, sizeOf as < n → ∀ {vs : List Value}, substMatchL σ as bs = true →
      feval_listA (asmC G O P) G O P m (.Env [] vars) bs = .Ok vs →
      ∀ x w, σ.lookup x = some w → occurs_free_exprs x as = true →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u)
    (as bs : List Expr) (hsz : sizeOf as < n + 1) {vs : List Value} (hsm : substMatchL σ as bs = true)
    (hvs : feval_listA (asmC G O P) G O P m (.Env [] vars) bs = .Ok vs)
    (x : Id) (w : Expr) (hlx : σ.lookup x = some w) (hfx : occurs_free_exprs x as = true) :
    ∃ u, feval G O P m (.Env [] vars) w = .Ok u := by
  cases as with
  | nil => simp [occurs_free_exprs] at hfx
  | cons a as =>
    cases bs with
    | nil => simp [substMatchL] at hsm
    | cons b bs =>
      simp only [substMatchL, Bool.and_eq_true] at hsm
      rw [feval_listA] at hvs
      cases hb : fevalA (asmC G O P) G O P m (.Env [] vars) b with
      | Ok bv =>
        rw [hb] at hvs
        cases hbs : feval_listA (asmC G O P) G O P m (.Env [] vars) bs with
        | Ok bvs =>
          simp only [occurs_free_exprs, Bool.or_eq_true] at hfx
          rcases hfx with hfx | hfx
          · exact ih a b (by simp at hsz; omega) hsm.1 hb x w hlx hfx
          · exact ihL as bs (by simp at hsz; omega) hsm.2 hbs x w hlx hfx
        | Stuck => rw [hbs] at hvs; cases hvs
        | OutOfFuel => rw [hbs] at hvs; cases hvs
      | Stuck => rw [hb] at hvs; cases hvs
      | OutOfFuel => rw [hb] at hvs; cases hvs

private theorem substMatch_wits_all {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {vars : List Binding} {σ : List (Id × Expr)} : ∀ n : Nat,
    (∀ c0 r' : Expr, sizeOf c0 < n → ∀ {v : Value}, substMatch σ c0 r' = true →
      feval G O P m (.Env [] vars) r' = .Ok v →
      ∀ x w, σ.lookup x = some w → occurs_free x c0 = true →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u) ∧
    (∀ as bs : List Expr, sizeOf as < n → ∀ {vs : List Value}, substMatchL σ as bs = true →
      feval_listA (asmC G O P) G O P m (.Env [] vars) bs = .Ok vs →
      ∀ x w, σ.lookup x = some w → occurs_free_exprs x as = true →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u)
  | 0 => ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
  | n + 1 =>
    let ⟨ih, ihL⟩ := substMatch_wits_all n
    ⟨substMatch_wits_step ih ihL, substMatchL_wits_step ih ihL⟩

/-- Every variable bound in `σ` that occurs free in `c0` has its witness expression evaluate to a
value whenever `r'` evaluates to a value and `substMatch σ c0 r' = true`. -/
private theorem substMatch_wits {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {vars : List Binding} {σ : List (Id × Expr)} (c0 r' : Expr) {v : Value}
    (hsm : substMatch σ c0 r' = true) (hr : feval G O P m (.Env [] vars) r' = .Ok v)
    (x : Id) (w : Expr) (hlx : σ.lookup x = some w) (hfx : occurs_free x c0 = true) :
    ∃ u, feval G O P m (.Env [] vars) w = .Ok u :=
  (substMatch_wits_all (sizeOf c0 + 1)).1 c0 r' (Nat.lt_succ_self _) hsm hr x w hlx hfx

mutual
/-- If `substMatch σ c0 r' = true` and `vars'` binds each variable in `σ` to the value of its
witness expression in `vars` while agreeing with `vars` elsewhere, then `c0` in `vars'` evaluates
to the same result as `r'` in `vars`. -/
private theorem substMatch_eval {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {vars vars' : List Binding} {σ : List (Id × Expr)}
    (hB : ∀ x w, σ.lookup x = some w →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u ∧ lookup_var vars' x = .Ok u)
    (hN : ∀ x, σ.lookup x = none → lookup_var vars' x = lookup_var vars x) :
    ∀ (c0 r' : Expr) {v : Value}, substMatch σ c0 r' = true →
      feval G O P m (.Env [] vars) r' = .Ok v →
      feval G O P m (.Env [] vars') c0 = .Ok v
  | c0, r', v, hsm, hr => by
    unfold substMatch at hsm
    split at hsm
    · next t y =>
      cases hly : σ.lookup y with
      | some w0 =>
        rw [hly] at hsm
        have hwt := Inox.Lowered.exprEq_eq _ _ _ hsm
        obtain ⟨u, hu, hlu⟩ := hB y w0 hly
        rw [hwt] at hu
        have : u = v := Result.Ok.inj (hu.symm.trans hr)
        subst this
        rw [fevalA]; exact hlu
      | none =>
        rw [hly] at hsm
        cases r' with
        | Variable z =>
          simp only [beq_iff_eq] at hsm; subst hsm
          rw [fevalA] at hr ⊢
          simp only [env_vars] at hr ⊢
          rw [hN y hly]; exact hr
        | _ => cases hsm
    · next f as f' as' =>
      simp only [Bool.and_eq_true] at hsm
      exact feval_app_eq (fun _ => substMatch_eval hB hN f f' hsm.1)
        (fun _ => substMatchL_eval hB hN as as' hsm.2) hr
    · next f tps as f' tps' as' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hsm
      obtain ⟨⟨⟨rfl, htps⟩, _⟩, hasm⟩ := hsm
      have htps' := Inox.Lowered.tysEqB_eq htps; subst htps'
      exact feval_finv_eq (fun _ => substMatchL_eval hB hN as as' hasm) hr
    · next a b a' b' =>
      simp only [Bool.and_eq_true] at hsm
      exact feval_eq_eq (fun _ => substMatch_eval hB hN a a' hsm.1)
        (fun _ => substMatch_eval hB hN b b' hsm.2) hr
    · next a a' =>
      exact feval_not_eq (fun _ => substMatch_eval hB hN a a' hsm) hr
    · next c tps as c' tps' as' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hsm
      obtain ⟨⟨⟨rfl, htps⟩, _⟩, hasm⟩ := hsm
      have htps' := Inox.Lowered.tysEqB_eq htps; subst htps'
      exact feval_adt_eq (fun _ => substMatchL_eval hB hN as as' hasm) hr
    · next a c a' c' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hsm
      obtain ⟨rfl, ham⟩ := hsm
      exact feval_isctor_eq (fun _ => substMatch_eval hB hN a a' ham) hr
    · next a s a' s' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hsm
      obtain ⟨rfl, ham⟩ := hsm
      exact feval_sel_eq (fun _ => substMatch_eval hB hN a a' ham) hr
    · next as as' =>
      exact feval_tup_eq (fun _ => substMatchL_eval hB hN as as' hsm) hr
    · next a i a' i' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hsm
      obtain ⟨rfl, ham⟩ := hsm
      exact feval_tupsel_eq (fun _ => substMatch_eval hB hN a a' ham) hr
    · next a s a' s' =>
      simp only [Bool.and_eq_true] at hsm
      exact feval_elem_eq (fun _ => substMatch_eval hB hN a a' hsm.1)
        (fun _ => substMatch_eval hB hN s s' hsm.2) hr
    · next a b a' b' =>
      simp only [Bool.and_eq_true] at hsm
      exact feval_sub_eq (fun _ => substMatch_eval hB hN a a' hsm.1)
        (fun _ => substMatch_eval hB hN b b' hsm.2) hr
    · next mp k mp' k' =>
      simp only [Bool.and_eq_true] at hsm
      exact feval_mapp_eq (fun _ => substMatch_eval hB hN mp mp' hsm.1)
        (fun _ => substMatch_eval hB hN k k' hsm.2) hr
    · next mp k vl mp' k' vl' =>
      simp only [Bool.and_eq_true] at hsm
      exact feval_mupd_eq (fun _ => substMatch_eval hB hN mp mp' hsm.1.1)
        (fun _ => substMatch_eval hB hN k k' hsm.1.2)
        (fun _ => substMatch_eval hB hN vl vl' hsm.2) hr
    · next a b =>
      simp only [Bool.and_eq_true] at hsm
      have hab := Inox.Lowered.exprEq_eq _ _ _ hsm.1
      subst hab
      exact (Inox.FLocal.feval_local (v1 := vars') (v2 := vars) (fun z hz =>
        hN z (lookup_eq_none_of_not_mem_map fun hm => by
          have := noFreeIn_spec hsm.2 hm
          simp [this] at hz)) m).trans hr

/-- `substMatch_eval` across aligned argument lists. -/
private theorem substMatchL_eval {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {vars vars' : List Binding} {σ : List (Id × Expr)}
    (hB : ∀ x w, σ.lookup x = some w →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u ∧ lookup_var vars' x = .Ok u)
    (hN : ∀ x, σ.lookup x = none → lookup_var vars' x = lookup_var vars x) :
    ∀ (as bs : List Expr) {vs : List Value}, substMatchL σ as bs = true →
      feval_listA (asmC G O P) G O P m (.Env [] vars) bs = .Ok vs →
      feval_listA (asmC G O P) G O P m (.Env [] vars') as = .Ok vs
  | [], [], _, _, hvs => by rw [feval_listA] at hvs ⊢; exact hvs
  | a :: as, b :: bs, _, hsm, hvs => by
    simp only [substMatchL, Bool.and_eq_true] at hsm
    rw [feval_listA] at hvs ⊢
    cases hb : fevalA (asmC G O P) G O P m (.Env [] vars) b with
    | Ok bv =>
      rw [hb] at hvs
      cases hbs : feval_listA (asmC G O P) G O P m (.Env [] vars) bs with
      | Ok bvs =>
        rw [hbs] at hvs
        rw [substMatch_eval hB hN a b hsm.1 hb, substMatchL_eval hB hN as bs hsm.2 hbs]; dsimp only; exact hvs
      | Stuck => rw [hbs] at hvs; cases hvs
      | OutOfFuel => rw [hbs] at hvs; cases hvs
    | Stuck => rw [hb] at hvs; cases hvs
    | OutOfFuel => rw [hb] at hvs; cases hvs
  | [], _ :: _, _, hsm, _ | _ :: _, [], _, hsm, _ => by simp [substMatchL] at hsm
end

private theorem collect_wits {G : Graph} {O : Oracle} {P : Program} {m : Int} {vars : List Binding} :
    ∀ (σ : List (Id × Expr)),
      (∀ p ∈ σ, ∃ u, feval G O P m (.Env [] vars) p.2 = .Ok u) →
      ∃ ws, List.Forall₂ (fun p u => feval G O P m (.Env [] vars) p.2 = .Ok u) σ ws
  | [], _ => ⟨[], .nil⟩
  | p :: σ, h => by
    obtain ⟨u, hu⟩ := h p (.head _)
    obtain ⟨ws, hws⟩ := collect_wits σ (fun q hq => h q (.tail _ hq))
    exact ⟨u :: ws, .cons hu hws⟩

private theorem forall₂_lookup_wit {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {vars : List Binding} {σ : List (Id × Expr)} {ws : List Value} {bsw : List Binding}
    (hnd : (σ.map Prod.fst).Nodup)
    (hws : List.Forall₂ (fun p u => feval G O P m (.Env [] vars) p.2 = .Ok u) σ ws)
    (hb : bind_all (σ.map Prod.fst) ws = .Ok bsw) :
    ∀ x w, σ.lookup x = some w →
      ∃ u, feval G O P m (.Env [] vars) w = .Ok u ∧ lookup_var (append_env bsw vars) x = .Ok u := by
  induction hws generalizing bsw with
  | nil => intro x w h; cases h
  | @cons p u σ' ws' hu _ ih =>
    intro x w hx
    simp only [List.map_cons, List.nodup_cons] at hnd hb
    rw [Inox.Semantics.bind_all.eq_def] at hb
    dsimp only at hb
    cases hb0 : bind_all (σ'.map Prod.fst) ws' with
    | Ok bs0 =>
      rw [hb0] at hb
      cases hb
      rw [List.lookup_cons] at hx
      by_cases hxp : x = p.1
      · subst hxp
        simp only [beq_self_eq_true] at hx; cases hx
        exact ⟨u, hu, by simp [append_env, lookup_var]⟩
      · simp only [beq_false_of_ne hxp] at hx
        obtain ⟨u', hu', hlu'⟩ := ih hnd.2 hb0 x w hx
        exact ⟨u', hu', by simp only [append_env, lookup_var, hxp, dite_false]; exact hlu'⟩
    | Stuck => rw [hb0] at hb; cases hb
    | OutOfFuel => rw [hb0] at hb; cases hb

private theorem witnessSubst_spec {ts' : List Param} {c0 r' : Expr} {σ : List (Id × Expr)}
    (h : witnessSubst ts' c0 r' = some σ) :
    (param_ids ts').Nodup ∧ σ.map Prod.fst = param_ids ts' ∧
    (∀ p ∈ σ, noFreeIn (param_ids ts') p.2 = true ∧ occurs_free p.1 c0 = true) ∧
    substMatch σ c0 r' = true := by
  unfold witnessSubst at h
  dsimp only at h
  split at h
  · next hws =>
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hws
    exact ⟨hws.1.1.1, hws.1.1.2, hws.1.2, hws.2⟩
  · cases h

private theorem negBody_ftruth_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int}
    {env : Env} {bt' c0 : Expr} (h : negBody? bt' = some c0)
    (hc : fevalA A G O P m env c0 = .Ok (.BoolV true)) :
    ftruthA A G O P m env bt' = .Ok false := by
  unfold negBody? at h
  cases bt' with
  | Not c =>
    cases h
    exact Inox.FMono.ftruth_of_bool (by rw [fevalA]; simp [feval_boolA, hc])
  | PropNot c =>
    cases h
    rw [ftruthA, Inox.FMono.ftruth_of_bool hc]; rfl
  | _ => cases h

/-- Under the parameters of a quantifier, the variables in scope are values of their declared types
(`LetCtx.under`). -/
theorem declV_under [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps) {Δ : Id → Option Ty} {vars : List Binding}
    (h : DeclV O Ps Δ vars) : ∀ {ps : List Param} {us : List Value} {bs : List Binding},
      DataTyped O Ps ps us → bind_all (param_ids ps) us = .Ok bs →
      DeclV O Ps (fun x => (declTy Ps (declParams ps) Δ x).filter fun T =>
        (((declParams ps).lookup x).isNone || !isFnTy T)) (append_env bs vars)
  | [], us, bs, _, hb, x, T, hx => by
    cases us with
    | nil =>
      simp only [param_ids, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact h x T (Option.filter_eq_some_iff.mp hx).1
    | cons => simp [param_ids, bind_all] at hb
  | .Param y U :: ps, [], _, _, hb, _, _, _ => by simp [param_ids, bind_all] at hb
  | .Param y U :: ps, v :: vs, bs, ht, hb, x, T, hx => by
    simp only [param_ids] at hb
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      simp only [append_env, lookup_var]
      by_cases hxy : x = y
      · subst hxy
        refine ⟨v, by simp only [dite_true], ?_⟩
        obtain ⟨hx, hn⟩ := Option.filter_eq_some_iff.mp hx
        simp only [declTy, declParams, List.map_cons, List.lookup_cons_self] at hx
        split at hx
        · next hok =>
          cases hx
          simp only [Bool.and_eq_true] at hok
          simp only [declParams, List.map_cons, List.lookup_cons_self, Option.isNone_some, Bool.false_or,
            Bool.not_eq_true'] at hn
          obtain ⟨E, hE⟩ := ht.1 hn
          exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hok.1.1) hok.1.2 (eqCovB_ok hok.2) hE
        · cases hx
      · simp only [hxy, dite_false]
        refine declV_under hO hTW h ht.2 hb0 x T ?_
        simpa only [declTy, declParams, List.map_cons, List.lookup_cons, beq_false_of_ne hxy] using hx
    · cases hb
    · cases hb

/-- The variables of the context `c` have the values `vars` in the input, which the query has in
`bsX`. -/
def LowCtxOk (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (c : LetCtx) (vars bsX : List Binding) : Prop :=
  (∃ B, EnvOk G O P S.cmap C S.kinds Cd B c.Γ (.Env [] vars) (.Env [] bsX) CT) ∧
    DeclV O Ps c.Δ vars

/-- The quantifiers that `A` lowers hold in the query where they do in the input, in the contexts
whose environments are of `Top` at the top level. -/
def QuantsOk (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (Good Top : List Binding → Prop) (A : LetCtx → Expr → Expr → Bool) : Prop :=
  ∀ c vars bsX, Good bsX → LowCtxOk G O Ps P S C Cd CT c vars bsX → (c.top = true → Top vars) →
    ∀ e e', A c e e' = true →
    (∃ f, ftruth noGraph O Ps f (.Env [] vars) e = .Ok true) →
    ∃ N : Int, ∀ m, N ≤ m → feval G O P m (.Env [] bsX) e' = .Ok (.BoolV true)

/-- What `impDisj?` reads is a proposition. -/
theorem impDisj?_propForm {b : Expr} {p : Expr × Expr} (h : impDisj? b = some p) :
    Inox.FMono.propForm b = true := by
  unfold impDisj? at h
  split at h <;> first | rfl | cases h

/-- The quantifiers of the input whose bodies are propositions are lowered by `lowerForallP` to
quantifiers that hold where they do, given that `plow` lowers the bodies to what holds where they do,
for the quantifiers in them that `lowerForallP` lowers. `Good` are the environments of the query, which
the parameters extend. At the top level, where the environment of the input is `E0`, the guards of
`tysD`, of types that mention the variables `vs`, are of `GuardUpD` in `E0`. -/
theorem lowerForallP_sound [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps) {M : List (Id × List Ty × Id)}
    {tys : List (Id × LK × Ty)} {tysD : List (Id × LK × Ty × List (Id × Expr))} {vs : List Id}
    {E0 : List Binding} {ge fe : Ty → Option (Ty × LK)} {D : List Data} {Rf : List Refinement}
    {Sq : List Sig} {Γt : List (Id × Ty)}
    {plow plowQ : (LetCtx → Expr → Expr → Bool) → LetCtx → Expr → Expr → Bool}
    (hPart : partialFns P = true)
    (hUp : ∀ γ x T p k g, guardedParam S M tys ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ GuardUp G O Ps P S C Cd CT g T T' k)
    (hUpD : ∀ bad γ x T p k g, guardedParamD S M tys tysD vs bad ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ (GuardUp G O Ps P S C Cd CT g T T' k ∨
        (∀ y ∈ bad, occurs_free_type y T = false) ∧ GuardUpD G O Ps P S C Cd CT E0 g T T' k))
    {Good : List Binding → Prop}
    (hGood : ∀ bsX xs ws bs, Good bsX → bind_all xs ws = .Ok bs → (∀ x ∈ xs, Γt.lookup x = none) →
      Good (append_env bs bsX))
    (hWit : ∀ (ns : List Id) (qs' ts' : List Param) (σ : List (Id × Expr))
        (bsX bs' : List Binding) (vs' ws : List Value) (m : Int),
      Good bsX →
      witPlainFields D Rf ns = true →
      (qs'.map pparam).all (fun p => witPlainB D ns p.2) = true →
      (param_ids qs').Nodup →
      (∀ x ∈ param_ids qs', Γt.lookup x = none) →
      bind_all (param_ids qs') vs' = .Ok bs' →
      O.params_have_types P (capture (.Env [] bsX) (.Forall qs' (.BooleanLiteral true))) vs' qs' = true →
      witParamTyOk D Sq ns (qs'.map pparam ++ Γt) ts' σ = true →
      List.Forall₂ (fun p w => feval G O P m (.Env [] (append_env bs' bsX)) p.2 = .Ok w) σ ws →
      ∀ penv', O.WFC (.params_have_types P penv' ws ts') ∧ O.params_have_types P penv' ws ts' = true)
    (hPlow : ∀ A, QuantsOk G O Ps P S C Cd CT Good (· = E0) A → ∀ c vars bsX, Good bsX →
      LowCtxOk G O Ps P S C Cd CT c vars bsX → c.top = false → ∀ q q', plow A c q q' = true →
      (∃ f, ftruth noGraph O Ps f (.Env [] vars) q = .Ok true) →
      ∃ N : Int, ∀ m, N ≤ m → PH O G P D Sq Γt (.Env [] bsX) m q')
    (hPlowQ : ∀ A, QuantsOk G O Ps P S C Cd CT Good (· = E0) A → ∀ c vars bsX, Good bsX →
      LowCtxOk G O Ps P S C Cd CT c vars bsX → c.top = false → ∀ q q', plowQ A c q q' = true →
      (∃ f, ftruth noGraph O Ps f (.Env [] vars) q = .Ok true) →
      EvAt (fun m => ftruth G O P m (.Env [] bsX) q') true)
    {plowS : LetCtx → Expr → Expr → Bool}
    (hPlowS : ∀ c vars bsX, Good bsX → LowCtxOk G O Ps P S C Cd CT c vars bsX → c.top = false →
      ∀ q q', plowS c q q' = true → partialFns Ps = true → ∀ m,
      feval noGraph O Ps m (.Env [] vars) q = .Stuck → ∃ m', feval G O P m' (.Env [] bsX) q' = .Stuck)
    (hPP : partialFns Ps = true → partialFns P = true) :
    ∀ n, QuantsOk G O Ps P S C Cd CT Good (· = E0)
      (lowerForallP S (declTy Ps) M tys tysD vs ge fe D Rf Sq Γt plow plowQ plowS n) := by
  intro n
  induction n with
  | zero => intro c vars bsX _ _ _ e e' h; simp [lowerForallP] at h
  | succ n ih =>
  intro c vars bsX hg ⟨⟨B, hΓ⟩, hΔ⟩ hTop e e' h ht
  have hUpC : ∀ bad γ x T p k g, guardedParamD S M tys (c.depTys tysD) vs bad ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ (GuardUp G O Ps P S C Cd CT g T T' k ∨
        (vars = E0 ∧ ∀ y ∈ bad, occurs_free_type y T = false) ∧ GuardUpD G O Ps P S C Cd CT E0 g T T' k) := by
    intro bad γ x T p k g hg
    by_cases hct : c.top = true
    · simp only [LetCtx.depTys, hct, ite_true] at hg
      obtain ⟨T', rfl, hu⟩ := hUpD _ _ _ _ _ _ _ hg
      exact ⟨T', rfl, hu.imp_right fun ⟨hb, hd⟩ => ⟨⟨hTop hct, hb⟩, hd⟩⟩
    · simp only [LetCtx.depTys, hct, Bool.false_eq_true, ite_false, guardedParamD_nil] at hg
      obtain ⟨T', rfl, hu⟩ := hUp _ _ _ _ _ _ hg
      exact ⟨T', rfl, .inl hu⟩
  unfold lowerForallP at h
  split at h
  case h_2 => cases h
  case h_1 _ _ _ ps b ps' e1 hn =>
  cases hn
  split at h
  case h_2 => cases h
  case h_1 qs' ks gs hps =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpS, hnd⟩, hfr⟩, hbranch⟩ := h
  generalize hb' : (if (guardsE (param_ids qs') gs).isEmpty = true then e1 else concl e1) = b' at *
  obtain ⟨fuel, ht⟩ := ht
  have hfr' : ∀ x ∈ param_ids qs', Γt.lookup x = none := fun x hx => by
    simpa using List.all_eq_true.mp hfr x hx
  have hGP : GuardPsD G O Ps P S C Cd CT E0
      (fun T => vars = E0 ∧ ∀ y ∈ param_ids ps, occurs_free_type y T = false) ps qs' ks gs :=
    guardPsD_of (fun x T p k g hg => hUpC _ _ x T p k g hg) hps
  have hup := guarded_upD hO hTW hGP
    (Z := fun z => vars = E0 ∧ z ∉ param_ids ps ∧ occurs_free z (.Forall ps (.BooleanLiteral true)) = true)
    (fun x hx hz => hz.2.1 hx)
    (fun y T hm hQ z hz => ⟨hQ.1, fun hzp => by simp [hQ.2 z hzp] at hz, by
      simp only [occurs_free, Bool.or_eq_true]
      exact .inl (occurs_free_params_of_mem hm hz fun hzp => by simp [hQ.2 z hzp] at hz)⟩)
    (capture (.Env [] bsX) (.Forall qs' (.BooleanLiteral true)))
  rcases Bool.or_eq_true_iff.mp hbranch with hstd | hwit
  rcases Bool.or_eq_true_iff.mp hstd with hstd | hstd
  · -- the body lowered to a Boolean expression
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstd
    obtain ⟨⟨⟨hq, hfe⟩, hsh⟩, hpl⟩ := hstd
    have hq := Inox.Lowered.exprEq_eq _ _ _ hq
    refine passume_true hO ⟨0, fun f _ => ?_⟩
    rw [hq, Inox.FMono.ftruth_forall]
    refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' hns => ?_
    obtain ⟨bbs, hbbs, hus⟩ := hup.2 vs' (hvs' (hTW.wfc (hup.1 vs')))
    obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (guardPsD_len hGP hbbs)
    have hlk := lookup_bind_all bsX hnd hbs'
    obtain ⟨N0, hN0, hge⟩ := guardsE_eval (xs := param_ids qs') hbbs
    have hge : ∀ m : Int, N0 ≤ m → feval_andA (asmC G O P) G O P m
        (.Env [] (append_env bs' bsX)) (guardsE (param_ids qs') gs) =
          .Ok (.BoolV (bbs.all id)) := fun m hm =>
      hge m hm _ hlk
    cases hall : bbs.all id with
    | false =>
      refine ⟨N0, ?_⟩
      simp only [ftinstanceA, hbs']
      exact Inox.FMono.ftruth_of_bool (underGuards_false (hall ▸ hge N0 (Int.le_refl _)))
    | true =>
      obtain ⟨us, hPs, hDV, hDT⟩ := hus hall
        (capture (.Env [] vars) (.Forall ps (.BooleanLiteral true))) (by simp [capture, env_types])
        fun z ⟨hv, _, hz⟩ => by
          rw [← hv]
          exact Inox.Local.agree_capture _ _ _ z hz
      have hfr' : ∀ x ∈ param_ids qs', Γt.lookup x = none := fun x hx => by
        simpa using List.all_eq_true.mp hfr x hx
      obtain ⟨m, hm⟩ := forall_true_open hO hTW ht _ hPs (by
        rintro hpI ⟨bs, hbs⟩ ⟨ms, hms⟩
        simp only [finstanceA, hbs] at hms
        rcases Bool.or_eq_true_iff.mp hpS with hpf | hpS
        · exact propForm_not_stuck hpf hms
        · -- a Boolean body that gets stuck: so does that of the query, whose instances don't
          obtain ⟨m', hm'⟩ := hPlowS _ _ _ (hGood _ _ _ _ hg hbs' hfr')
            ⟨⟨B, envOk_forallsV hΓ hDV hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩ rfl _ _ hpS hpI ms hms
          refine hns (hPP hpI) ⟨bs', hbs'⟩ ⟨max m' N0, ?_⟩
          simp only [finstanceA, hbs']
          exact underGuards_stuck (hall ▸ hge _ (le_max_right _ _))
            ((Inox.FMono.feval_mono_all hO (le_max_left _ _) _ _).stuck hm'))
      simp only [ftinstanceA] at hm
      split at hm
      · next bs hbs =>
        obtain ⟨N, hN⟩ := hPlow _ ih _ _ _ (hGood _ _ _ _ hg hbs' hfr')
          ⟨⟨B, envOk_forallsV hΓ hDV hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩ rfl _ _ hpl ⟨m, hm⟩
        refine ⟨max N N0, ?_⟩
        simp only [ftinstanceA, hbs']
        exact Inox.FMono.ftruth_of_bool (underGuards_true (hall ▸ hge _ (le_max_right _ _))
          ((hN _ (le_max_left _ _)).2 hfe hsh))
      · cases hm
      · cases hm
  · -- the body at its truth, where the query states it as a proposition
    simp only [Bool.and_eq_true] at hstd
    obtain ⟨⟨hq, hpQ⟩, hplQ⟩ := hstd
    have hq := Inox.Lowered.exprEq_eq _ _ _ hq
    refine passume_true hO ⟨0, fun f _ => ?_⟩
    rw [hq, Inox.FMono.ftruth_forall]
    refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' hns => ?_
    obtain ⟨bbs, hbbs, hus⟩ := hup.2 vs' (hvs' (hTW.wfc (hup.1 vs')))
    obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (guardPsD_len hGP hbbs)
    have hlk := lookup_bind_all bsX hnd hbs'
    obtain ⟨N0, hN0, hge⟩ := guardsE_eval (xs := param_ids qs') hbbs
    have hge : ∀ m : Int, N0 ≤ m → feval_andA (asmC G O P) G O P m
        (.Env [] (append_env bs' bsX)) (guardsE (param_ids qs') gs) =
          .Ok (.BoolV (bbs.all id)) := fun m hm =>
      hge m hm _ hlk
    cases hall : bbs.all id with
    | false =>
      refine ⟨N0, ?_⟩
      simp only [ftinstanceA, hbs']
      exact underGuardsP_false (hall ▸ hge N0 (Int.le_refl _))
    | true =>
      obtain ⟨us, hPs, hDV, hDT⟩ := hus hall
        (capture (.Env [] vars) (.Forall ps (.BooleanLiteral true))) (by simp [capture, env_types])
        fun z ⟨hv, _, hz⟩ => by
          rw [← hv]
          exact Inox.Local.agree_capture _ _ _ z hz
      have hfr' : ∀ x ∈ param_ids qs', Γt.lookup x = none := fun x hx => by
        simpa using List.all_eq_true.mp hfr x hx
      obtain ⟨m, hm⟩ := forall_true_open hO hTW ht _ hPs (by
        rintro hpI ⟨bs, hbs⟩ ⟨ms, hms⟩
        simp only [finstanceA, hbs] at hms
        rcases Bool.or_eq_true_iff.mp hpS with hpf | hpS
        · exact propForm_not_stuck hpf hms
        · -- a Boolean body that gets stuck: so would that of the query, which is a proposition
          obtain ⟨m', hm'⟩ := hPlowS _ _ _ (hGood _ _ _ _ hg hbs' hfr')
            ⟨⟨B, envOk_forallsV hΓ hDV hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩ rfl _ _ hpS hpI ms hms
          exact absurd hm' (propForm_not_stuck hpQ))
      simp only [ftinstanceA] at hm
      split at hm
      · next bs hbs =>
        obtain ⟨N, hN⟩ := hPlowQ _ ih _ _ _ (hGood _ _ _ _ hg hbs' hfr')
          ⟨⟨B, envOk_forallsV hΓ hDV hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩ rfl _ _ hplQ ⟨m, hm⟩
        refine ⟨max N N0, ?_⟩
        simp only [ftinstanceA, hbs']
        exact underGuardsP_true (hall ▸ hge _ (le_max_right _ _)) (fun _ => hN _ (le_max_left _ _))
          fun h => by rw [hpQ] at h; cases h
      · cases hm
      · cases hm
  · -- Witness-disjunction branch: `(¬q1) ==> r` or `q1 ∨ r` lowered to a disjunction with a quantifier premise
    simp only [Bool.and_eq_true] at hwit
    obtain ⟨⟨⟨hq, hwpf⟩, hqw⟩, hwmatch⟩ := hwit
    have hq := Inox.Lowered.exprEq_eq _ _ _ hq
    cases himp : impDisj? b with
    | none => simp [himp] at hwmatch
    | some p1 =>
      rcases p1 with ⟨q1, r⟩
      cases hdisj : disjBody? b' with
      | none => simp [himp, hdisj] at hwmatch
      | some p2 =>
        rcases p2 with ⟨q1', r', isProp⟩
        obtain ⟨⟨ts', bt', hq1'⟩, hdisjP, hdisjB⟩ := disjBody?_spec hdisj
        subst hq1'
        simp only [himp, hdisj] at hwmatch
        cases hneg : negBody? bt' with
        | none => simp [hneg] at hwmatch
        | some c0 =>
          simp only [hneg] at hwmatch
          cases hwsig : witnessSubst ts' c0 r' with
          | none => simp [hwsig] at hwmatch
          | some σ =>
            simp only [hwsig, Bool.and_eq_true, Bool.not_eq_true'] at hwmatch
            obtain ⟨⟨⟨⟨hwto, hfe⟩, hsh⟩, hrec⟩, hpl⟩ := hwmatch
            obtain ⟨hndT, hdom, hσall, hsm⟩ := witnessSubst_spec hwsig
            refine passume_true hO ⟨0, fun f _ => ?_⟩
            rw [hq, Inox.FMono.ftruth_forall]
            refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' hns => ?_
            have hvst : O.params_have_types P (capture (.Env [] bsX) (.Forall qs' (.BooleanLiteral true))) vs' qs' = true :=
              hvs' (hTW.wfc (hup.1 vs'))
            obtain ⟨bbs, hbbs, hus⟩ := hup.2 vs' hvst
            obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (guardPsD_len hGP hbbs)
            have hlk := lookup_bind_all bsX hnd hbs'
            obtain ⟨N0, hN0, hge⟩ := guardsE_eval (xs := param_ids qs') hbbs
            have hge : ∀ m : Int, N0 ≤ m → feval_andA (asmC G O P) G O P m
                (.Env [] (append_env bs' bsX)) (guardsE (param_ids qs') gs) =
                  .Ok (.BoolV (bbs.all id)) := fun m hm =>
              hge m hm _ hlk
            cases hall : bbs.all id with
            | false =>
              refine ⟨N0, ?_⟩
              simp only [ftinstanceA, hbs']
              exact underGuardsP_false (hall ▸ hge N0 (Int.le_refl _))
            | true =>
              obtain ⟨us, hPs, hDV, hDT⟩ := hus hall
                (capture (.Env [] vars) (.Forall ps (.BooleanLiteral true))) (by simp [capture, env_types])
                fun z ⟨hv, _, hz⟩ => by
                  rw [← hv]
                  exact Inox.Local.agree_capture _ _ _ z hz
              obtain ⟨m, hm⟩ := forall_true_open hO hTW ht _ hPs (by
                rintro - ⟨bs, hbs⟩ ⟨ms, hms⟩
                simp only [finstanceA, hbs] at hms
                exact propForm_not_stuck (impDisj?_propForm himp) hms)
              simp only [ftinstanceA] at hm
              split at hm
              · next bs hbs =>
                have hgood' := hGood _ _ _ _ hg hbs' hfr'
                rcases impDisj?_spec himp hm with hq1T | ⟨_, hrT⟩
                · -- Premise quantifier `q1` holds
                  obtain ⟨N1, hN1⟩ := ih _ _ _ hgood'
                    ⟨⟨B, envOk_forallsV hΓ hDV hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩
                    (fun hc => by simp [LetCtx.under] at hc) _ _ hrec ⟨m, hq1T⟩
                  have hq1e := hN1 N1 (Int.le_refl _)
                  obtain ⟨m1, hm1⟩ := (Inox.FMono.feval_propAssume_inv hO hq1e).1
                  have hq1_true : asmC G O P (.Env [] (append_env bs' bsX)) ts' bt' = some true :=
                    (Inox.FMono.ftruth_forall G O P m1 _ ts' bt' true).1 hm1
                  refine ⟨max N1 N0, ?_⟩
                  simp only [ftinstanceA, hbs']
                  refine underGuardsP_true (hall ▸ hge _ (le_max_right _ _)) (fun hpb => ?_) (fun hpb => ?_)
                  · have ⟨_, hor⟩ := hdisjP (by cases isProp with
                      | true => rfl
                      | false => have := (hdisjB rfl).1; simp [hpb] at this)
                    rcases hor with rfl | rfl
                    · rw [ftruthA, ftruth_anyA, (Inox.FMono.ftruth_forall G O P _ _ ts' bt' true).2 hq1_true]
                      simp only [↓reduceDIte]
                    · rw [ftruthA, Inox.FMono.ftruth_of_bool (by rw [fevalA])]
                      simp only [↓reduceDIte]
                      rw [ftruthA, ftruth_anyA, (Inox.FMono.ftruth_forall G O P _ _ ts' bt' true).2 hq1_true]
                      simp only [↓reduceDIte]
                  · have ⟨_, hor⟩ := hdisjB (by cases isProp with
                      | false => rfl
                      | true => have := (hdisjP rfl).1; simp [hpb] at this)
                    have hq1m := (Inox.FMono.feval_mono_all hO (le_max_left N1 N0) _ _).ok hq1e
                    rcases hor with rfl | rfl
                    · rw [fevalA, feval_orA]
                      simp [feval_boolA, hq1m]
                    · rw [fevalA]
                      simp [feval_boolA, fevalA, feval_orA, hq1m]
                · -- Conclusion `r` holds, witnessed by `σ`
                  obtain ⟨N2, hN2⟩ := hPlow _ ih _ _ _ hgood'
                    ⟨⟨B, envOk_forallsV hΓ hDV hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩
                    rfl _ _ hpl ⟨m, hrT⟩
                  have hre := (hN2 N2 (Int.le_refl _)).2 hfe hsh
                  have hndσ : (σ.map Prod.fst).Nodup := by rw [hdom]; exact hndT
                  obtain ⟨ws, hws⟩ := collect_wits σ fun p hp =>
                    substMatch_wits c0 r' hsm hre p.1 p.2 (lookup_of_nodup_mem hndσ hp) (hσall p hp).2
                  obtain ⟨bsw, hbsw⟩ := bind_all_len (σ.map Prod.fst) ws (by simp [hws.length_eq])
                  have hB := forall₂_lookup_wit hndσ hws hbsw
                  have hN' : ∀ x, σ.lookup x = none →
                      lookup_var (append_env bsw (append_env bs' bsX)) x = lookup_var (append_env bs' bsX) x :=
                    fun x hx => Inox.TypedTerms.lookup_append_env_none hbsw fun hm => by
                      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
                      have hl := lookup_of_nodup_mem hndσ hp
                      rw [hpx] at hl
                      simp [hx] at hl
                  have hc0 := substMatch_eval hB hN' c0 r' hsm hre
                  have hftf : ftinstance G O P N2 (.Env [] (append_env bs' bsX)) ts' ws bt' = .Ok false := by
                    have hbsw' : bind_all (param_ids ts') ws = .Ok bsw := by rw [← hdom]; exact hbsw
                    simp only [ftinstanceA, hbsw']
                    exact negBody_ftruth_false hneg hc0
                  have hwt := hWit _ qs' ts' σ bsX bs' vs' ws N2 hg hwpf hqw hnd hfr' hbs' hvst hwto hws
                  have hq1_false : asmC G O P (.Env [] (append_env bs' bsX)) ts' bt' = some false :=
                    (Inox.FLocal.asmC_false_iff hO).mpr ⟨ws, (hwt _).1, (hwt _).2, N2, hftf⟩
                  have hq1_as_false : (asmC G O P).as (.Env [] (append_env bs' bsX)) (.Forall ts' bt') = some false :=
                    (Inox.FMono.asmC_as_iff hO).mpr
                      ⟨N2, (Inox.FMono.ftruth_forall G O P N2 _ ts' bt' false).2 hq1_false⟩
                  cases isProp with
                  | true =>
                    have ⟨_, hor⟩ := hdisjP rfl
                    refine ⟨max N2 N0, ?_⟩
                    simp only [ftinstanceA, hbs']
                    refine underGuardsP_true (hall ▸ hge _ (le_max_right _ _)) (fun _ => ?_) (fun h => by
                      have := (hdisjP rfl).1; simp [h] at this)
                    have hrm := (Inox.FMono.feval_mono_all hO (le_max_left N2 N0) _ _).ok hre
                    have hrt := Inox.FMono.ftruth_of_bool hrm
                    have hq1_f := (Inox.FMono.ftruth_forall G O P (max N2 N0) _ ts' bt' false).2 hq1_false
                    rcases hor with rfl | rfl
                    · rw [ftruthA, ftruth_anyA, hq1_f]
                      simp only [Bool.false_eq_true, ↓reduceDIte, ftruth_anyA, hrt]
                    · rw [ftruthA, Inox.FMono.ftruth_of_bool (by rw [fevalA])]
                      simp only [↓reduceDIte]
                      rw [ftruthA, ftruth_anyA, hq1_f]
                      simp only [Bool.false_eq_true, ↓reduceDIte, ftruth_anyA, hrt]
                  | false =>
                    have ⟨hpb, hor⟩ := hdisjB rfl
                    have hst : fevalA (asmC G O P) G O P (max N2 N0) (.Env [] (append_env bs' bsX)) b' = .Stuck := by
                      rcases hor with rfl | rfl
                      · rw [fevalA, feval_orA]
                        simp [feval_boolA, fevalA, hq1_as_false]
                      · rw [fevalA]
                        simp [feval_boolA, fevalA, feval_orA, hq1_as_false]
                    exact absurd ⟨max N2 N0, by
                      simp only [finstanceA, hbs']
                      exact underGuardsP_stuck (hall ▸ hge _ (le_max_right _ _)) hpb hst⟩ (hns hPart ⟨bs', hbs'⟩)
              · cases hm
              · cases hm

/-- An assumption of the query of a proposition that is `true` from some fuel on says that the
proposition holds from some fuel on. -/
theorem passume_truth (hO : O.Sound) {env : Env} {q : Expr} {N : Int}
    (h : ∀ m, N ≤ m → feval G O P m env (.PropAssume q (.BooleanLiteral true)) = .Ok (.BoolV true)) :
    EvAt (fun m => ftruth G O P m env q) true := by
  have h1 := h N (Int.le_refl _)
  rw [fevalA] at h1
  split at h1
  · next ha =>
    obtain ⟨m0, hm0⟩ := (Inox.FMono.asmC_as_iff hO).mp ha
    exact ⟨m0, fun m hm => (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hm q env).ok hm0⟩
  · cases h1
  · cases h1

/-! ## Quantifiers that fail -/

/-- An integer wrapped by the constructor `c` is a value of the datatype `s'` of `wrapHas`. -/
theorem wrap_has (hO : O.Sound) (hTW : O.Answered) {Q : Program} {c s' : Id}
    (hc : wrapHas Q c s' = true) {E : Env} {i : Int}
    (hw : O.WF (.has_type Q E (.ADTV c [] [.IntV i]) (.ADTType s' []))) :
    O.has_type Q E (.ADTV c [] [.IntV i]) (.ADTType s' []) = true := by
  cases Q with
  | Program fns cs ss is eqs ft =>
  simp only [wrapHas, Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  split at h1
  · next f0 s2 x hl =>
    split at h2
    · next s3 eq hls =>
      rw [(hTW.so hO).has_type _ _ _ _ (hTW.wfc hw)]
      simp only [hl, hls]
      simp only [beq_iff_eq] at h1
      subst h1
      have hp : O.params_have_types (.Program fns cs ss is eqs ft) (.Env (bind_types [] [] (env_types E)) [])
          [.IntV i] [.Param x .IntegerType] = true :=
        (Inox.Steps.Quant.pht_cons_true_iff hO hTW).2
          ⟨by rw [has_type_kept hO rfl]; rfl, Inox.Steps.Quant.pht_nil hO _⟩
      simp [hp, hO.resolve_all]
    · cases h2
  · cases h1

/-- The values of the input of the types of the parameters of `downParams` are lowered to values of
the query of the types of its parameters. -/
theorem down_params (hO : O.Sound) (hTW : O.Answered)
    (hWW : ∀ a c s', S.wraps a = some (c, s') → ∀ E v, O.WF (.has_type P E v (.ADTType s' []))) :
    ∀ {ps : List Param} {xs : List Id} {qs : List Param} {ks : List LK},
      downParams S.wraps ps xs = some (qs, ks) → ks.all (downK S.wraps P) = true →
      ∀ {E : Env} {us : List Value}, env_types E = [] → O.params_have_types Ps E us ps = true →
      ∃ us', (∀ E', O.WF (.params_have_types P E' us' qs)) ∧
        (∀ E', O.params_have_types P E' us' qs = true) ∧ DataVs S.cmap S.kinds Cd C CT ks us us'
  | [], [], qs, ks, h, _, E, us, _, ht => by
    simp only [downParams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases us with
    | nil =>
      refine ⟨[], fun E' => by wf_leaf, fun E' => Inox.Steps.Quant.pht_nil hO _, trivial⟩
    | cons u us =>
      rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at ht
      simp at ht
  | [], _ :: _, _, _, h, _, _, _, _, _ | .Param _ _ :: _, [], _, _, h, _, _, _, _, _ => by
    simp [downParams] at h
  | .Param y T :: ps, x :: xs, qs, ks, h, hk, E, us, hE, ht => by
    simp only [downParams] at h
    split at h
    case h_2 => cases h
    case h_1 p k qs0 ks0 hp hps =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases us with
    | nil =>
      rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at ht
      simp at ht
    | cons u us =>
    obtain ⟨hu, hus⟩ := (Inox.Steps.Quant.pht_cons_true_iff hO hTW).1 ht
    obtain ⟨us', hW, hT, hD⟩ := down_params hO hTW hWW hps hk.2
      (by rw [Inox.Simplified.env_types_bind]; exact hE) hus
    obtain ⟨x', T'⟩ := p
    -- the value of the first parameter in the query
    have hfst : ∃ w, (∀ E', O.WF (.has_type P E' w T')) ∧ (∀ E', O.has_type P E' w T' = true) ∧
        Has S.kinds Cd k u ∧ VK S.cmap C k u w CT := by
      unfold downParam at hp
      split at hp
      · next a =>
        obtain ⟨⟨c, s'⟩, hw, he⟩ := Option.map_eq_some_iff.mp hp
        simp only [Prod.mk.injEq, Param.Param.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        have hl : lookup_type (env_types E) a = none := by rw [hE]; rfl
        obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW hl).mp hu
        have hc : wrapHas P c s' = true := by
          simp only [downK, hw, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hk
          exact hk.1.2
        exact ⟨.ADTV c [] [.IntV i], fun E' => hWW a c s' hw E' _,
          fun E' => wrap_has hO hTW hc (hWW a c s' hw E' _), .wrap i, ⟨i, [], rfl, rfl⟩⟩
      · next hnt =>
        split at hp
        · next hkt =>
          simp only [Option.some.injEq, Prod.mk.injEq, Param.Param.injEq] at hp
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
          rw [has_type_kept hO hkt] at hu
          obtain ⟨hk', -⟩ := has_primOf (K := S.kinds) (Cd := Cd) ⟨hkt, rfl⟩ hu
          exact ⟨u, fun E' => kept_wf hkt, fun E' => by rw [has_type_kept hO hkt]; exact hu, hk',
            vk_self (primK_sub _) hk'⟩
        · cases hp
    obtain ⟨w, hwW, hwT, hH, hV⟩ := hfst
    refine ⟨w :: us', fun E' => ?_, fun E' => ?_, hH, hV, hD⟩
    · exact wf_params_cons (hO.det_answer (hwW E')) fun _ => hW _
    · exact (Inox.Steps.Quant.pht_cons_true_iff hO hTW).2 ⟨hwT E', hT _⟩

/-- Values of the types of the parameters are of them, each in an environment without types. -/
theorem dataTyped_params (hO : O.Sound) (hTW : O.Answered) :
    ∀ {ps : List Param} {us : List Value} {vars : List Binding},
      O.params_have_types Ps (.Env [] vars) us ps = true → DataTyped O Ps ps us
  | [], _, _, _ | .Param _ _ :: _, [], _, _ => trivial
  | .Param x T :: ps, u :: us, vars, h => by
    obtain ⟨hu, hus⟩ := (Inox.Steps.Quant.pht_cons_true_iff hO hTW).1 h
    exact ⟨fun _ => ⟨vars, hu⟩, dataTyped_params hO hTW hus⟩

/-- **A quantifier that fails is lowered by `lowerForallN` to one that fails**: an instance of the
quantifier of the input at values of the types of its parameters fails, and the instance of the
quantifier of the query at the values that they are lowered to (`down_params`, `quantPs_down`), which its
guards hold of, fails too, where `low` lowers the bodies of the quantifiers to what fails where they do, and
`lowB` to Booleans that do. `Good` are the environments
of the query, which the parameters extend. -/
theorem lowerForallN_sound [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps) {Γt : List (Id × Ty)}
    {lowB : (Id → Option (Expr × LK)) → Expr → Expr → Bool} {low : LetCtx → Expr → Expr → Bool}
    (hWW : ∀ a c s', S.wraps a = some (c, s') → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    (hQ : QTysOk G O Ps P S C Cd CT)
    {Good : List Binding → Prop}
    (hGood : ∀ bsX xs ws bs, Good bsX → bind_all xs ws = .Ok bs → (∀ x ∈ xs, Γt.lookup x = none) →
      Good (append_env bs bsX))
    (hLowB : ∀ Γ vars bsX B, Good bsX →
      EnvOk G O P S.cmap C S.kinds Cd B Γ (.Env [] vars) (.Env [] bsX) CT →
      ∀ e e', lowB Γ e e' = true → (∃ f, ftruth noGraph O Ps f (.Env [] vars) e = .Ok false) →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m (.Env [] bsX) e' = .Ok (.BoolV false))
    (hLow : ∀ c vars bsX, Good bsX → LowCtxOk G O Ps P S C Cd CT c vars bsX → c.top = false →
      ∀ e e', low c e e' = true → (∃ f, ftruth noGraph O Ps f (.Env [] vars) e = .Ok false) →
      EvAt (fun m => ftruth G O P m (.Env [] bsX) e') false)
    {c : LetCtx} {vars bsX : List Binding} (hg : Good bsX)
    (hc : LowCtxOk G O Ps P S C Cd CT c vars bsX)
    {e e' : Expr} (h : lowerForallN S P Γt (declTy Ps) lowB low c e e' = true)
    (hf : ∃ f, ftruth noGraph O Ps f (.Env [] vars) e = .Ok false) :
    EvAt (fun m => ftruth G O P m (.Env [] bsX) e') false := by
  obtain ⟨⟨B, hΓ⟩, hΔ⟩ := hc
  unfold lowerForallN at h
  split at h
  case h_2 => cases h
  case h_1 ps b ps' b' =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnd, hfr⟩, h⟩ := h
  have hfr' : ∀ x ∈ param_ids ps', Γt.lookup x = none := fun x hx => by
    simpa using List.all_eq_true.mp hfr x hx
  obtain ⟨fuel, hf⟩ := hf
  -- an instance of the quantifier of the input fails
  obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1
    ((Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 hf)
  have hE0 : env_types (capture (.Env [] vars) (.Forall ps (.BooleanLiteral true))) = [] := by
    simp [capture, env_types]
  have hDT : DataTyped O Ps ps vs := by
    have h0 := hvs
    unfold capture at h0
    exact dataTyped_params hO hTW h0
  simp only [ftinstanceA] at hm
  split at hm
  case h_2 | h_3 => cases hm
  case h_1 bs hbs =>
  -- the contexts of the bodies
  have hctx : ∀ {us' : List Value} {bs' : List Binding} {ks : List LK},
      DataVs S.cmap S.kinds Cd C CT ks vs us' → bind_all (param_ids ps') us' = .Ok bs' →
      LowCtxOk G O Ps P S C Cd CT (c.under (declTy Ps) ps (param_ids ps') ks) (append_env bs vars)
        (append_env bs' bsX) := fun hD hbs' =>
    ⟨⟨B, envOk_forallsV hΓ hD hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    case h_2 => cases h
    case h_1 qs' ks hd =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨heq, hk⟩, hlow⟩ := h
    obtain rfl := Inox.Lowered.paramsEq_eq heq
    obtain ⟨us', hW, hT, hD⟩ := down_params hO hTW hWW hd hk hE0 hvs
    have hlen := hO.length_of_open (fun _ => hT (capture (.Env [] bsX) (.Forall qs' (.BooleanLiteral true))))
    obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') us' (by rw [hlen, ← param_ids_length])
    obtain ⟨N, hN⟩ := hLow _ _ _ (hGood _ _ _ _ hg hbs' hfr') (hctx hD hbs') rfl b b' hlow ⟨m, hm⟩
    refine ⟨0, fun f _ => ?_⟩
    rw [Inox.FMono.ftruth_forall]
    refine (Inox.FLocal.asmC_false_iff hO).2 ⟨us', hTW.wfc (hW _), hT _, N, ?_⟩
    simp only [ftinstanceA, hbs']
    exact hN N (Int.le_refl _)
  · split at h
    case h_2 => cases h
    case h_1 ks gs hks =>
    have hQP := quantKsAt_spec hks
    obtain ⟨us', bbs, hT, hgs, hall, hD⟩ := quantPs_down hO hTW hQ hQP _ vs (tyOk_nil O _) hvs
    obtain ⟨-, bs', hbs'⟩ := bind_quantPs hQP hD
    obtain ⟨N0, -, hN0⟩ := guards_bound (G := G) (.inr hnd) hgs
    have hge := fun m hm => hN0 m hm [] bsX bs' hbs'
    rw [hall] at hge
    have hgood' := hGood _ _ _ _ hg hbs' hfr'
    have hctx' := hctx hD hbs'
    suffices hb : EvAt (fun m => ftruth G O P m (.Env [] (append_env bs' bsX)) b') false by
      obtain ⟨N, hN⟩ := hb
      refine ⟨0, fun f _ => ?_⟩
      rw [Inox.FMono.ftruth_forall]
      refine (Inox.FLocal.asmC_false_iff hO).2
        ⟨us', wfc_quantPs hO hTW hQ hQP _ us', hT _, N, ?_⟩
      simp only [ftinstanceA, hbs']
      exact hN N (Int.le_refl _)
    split at h
    · exact hLow _ _ _ hgood' hctx' rfl b b' h ⟨m, hm⟩
    next hne =>
    have hne : guardsE (param_ids ps') gs ≠ [] := by simpa using hne
    split at h
    · next g b'' _ =>
      simp only [Bool.and_eq_true] at h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ h.1
      obtain ⟨⟨B', hE⟩, -⟩ := hctx'
      obtain ⟨N, hN⟩ := hLowB _ _ _ B' hgood' hE b b'' h.2 ⟨m, hm⟩
      refine ⟨max N N0, fun k hk => Inox.FMono.ftruth_of_bool ?_⟩
      rw [fevalA, andOfE_eval hne (hge k (le_trans (le_max_right _ _) hk))]
      simp [feval_boolA, hN k (le_trans (le_max_left _ _) hk)]
    · next g b'' _ =>
      simp only [Bool.and_eq_true] at h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ h.1
      obtain ⟨N, hN⟩ := hLow _ _ _ hgood' hctx' rfl b b'' h.2 ⟨m, hm⟩
      refine ⟨max N N0, fun k hk => ?_⟩
      show ftruthA _ _ _ _ _ _ _ = _
      rw [ftruthA, Inox.FMono.ftruth_of_bool (feval_boolA_ok_inv
        (andOfE_eval hne (hge k (le_trans (le_max_right _ _) hk))))]
      simpa using hN k (le_trans (le_max_left _ _) hk)
    · cases h

end Inox.Joined
