/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Exact
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Testers on variables of datatypes

Inox decides a tester `x is C` on a variable of a datatype by the testers around it: where the
conjuncts before it say that `x` is neither `A` nor `B`, and `C` is the last constructor of the
sort, the tester is `true`. `Exact.tester` decides it where the facts give the kind of `x`; here the
fact that `x` has the type of the datatype gives its sort, whose constructors the testers around
it narrow down (`candTy`, as `Exact.candidates`).
-/

namespace Inox.Steps.TesterTy

open Inox.Semantics Inox.Simplified Inox.Steps.Exact

/-- The constructors of the sort `s` that `a` may be of, where the facts hold. -/
def candTy (cs : List Constructor) (Fs : List Fact) (a : Expr) (s : Id) : List Id :=
  let all := cs.filterMap fun
    | .Constructor c s' _ => if s' == s then some c else none
  match all.find? (isLit Fs true a) with
  | some c => [c]
  | none => all.filter fun c => !isLit Fs false a c

/-- A tester on a variable of a type of datatypes that the testers around it decide. -/
def testerTy (cs : List Constructor) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .IsConstructor (.Variable x) c, .BooleanLiteral b => Fs.any fun
    | .typed y (.ADTType s _) =>
      y == x && (let l := candTy cs Fs (.Variable x) s; if b then l.all (· == c) else !l.contains c)
    | _ => false
  | _, _ => false

section
variable {As : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : _}

theorem candTy_mem {Fs : List Fact} {fuel : Int} {env : Env} {a : Expr} {s d : Id}
    {vtps : List Ty} {vs : List Value} {fs : List Param}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env)
    (ha : fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env a = .Ok (.ADTV d vtps vs))
    (hd : lookup_ctor cs d = .Ok (.Constructor d s fs)) : d ∈ candTy cs Fs a s := by
  have hall : d ∈ cs.filterMap fun
      | .Constructor c s' _ => if s' == s then some c else none := by
    obtain ⟨hm, -⟩ := lookup_ctor_mem hd
    exact List.mem_filterMap.mpr ⟨_, hm, by simp⟩
  unfold candTy
  simp only
  split
  · next c hc =>
    have := isLit_eval hF ha (List.find?_some hc)
    simp only [true_eq_decide_iff] at this
    simp [this]
  · refine List.mem_filter.mpr ⟨hall, ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    cases h : isLit Fs false a d with
    | false => rfl
    | true => have := isLit_eval hF ha h; simp at this

/-- A tester that `testerTy` decides keeps its value. -/
theorem testerTy_refines {Fs : List Fact} {t t' : Expr} (h : testerTy cs Fs t t' = true) :
    Refines (A := As) O (.Program fns cs ss is eqm ft) Fs t t' := by
  intro fuel env v hF hv
  unfold testerTy at h
  split at h
  · next x c b =>
    obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
    split at h
    · next y s tps =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hl⟩ := h
      obtain ⟨w, hw, hT⟩ := hF _ hf
      cases hT with
      | @adt d _ _ fs vs _ _ _ hc _ _ _ vtps _ =>
        have hx : fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env (.Variable y) =
            .Ok (.ADTV d vtps vs) := by cases env; simpa [fevalA, env_vars] using hw
        have hm := candTy_mem hF hx hc
        simp only [fevalA, hx] at hv ⊢
        cases hv
        cases b with
        | true =>
          simp only [ite_true] at hl
          have := beq_iff_eq.mp (List.all_eq_true.mp hl d hm)
          simp [this]
        | false =>
          simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hl
          have : c ≠ d := fun he => by subst he; simp [hm] at hl
          simp [this]
    · cases h
  · cases h

end

end Inox.Steps.TesterTy
