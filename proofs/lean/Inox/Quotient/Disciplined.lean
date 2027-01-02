/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Admits
import all Inox.Semantics

@[expose] public section


/-!
# The function values of checked code

In a program with quotients, the function values are the closures that obey the discipline
(`ReadDiscipline`): `R` relates them to themselves. `Disciplined` is this predicate, at the types of
the program, and an oracle that admits the closures that satisfy it, and no other, gives checked
code the function values that it creates:

- the evaluation of a lambda of checked code, where its variables have values related to
  themselves, is a closure that obeys the discipline (`disciplined_lam`);
- the results of checked code are related to themselves (`self_eval`), as are those of calls on
  arguments related to themselves (`self_call`) and of applications of function values that obey
  the discipline (`self_apply`), so that the function values among them obey it;
- so are the parts of these values, wherever the check gives them a type (`Part.self_rel`), as the
  function values in tuples, in fields and in maps.

A lambda obeys the discipline at the type of the program when the check gives it the type that
`stA` and `stT` give to it. The check may give it others, whose parameters or results are
representations that the lambda reads: such a lambda can be applied where it is written, and is not
a function value that the discipline allows elsewhere.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono

section
variable (E : Bool → Id → Bool) (D : Rules) (O : Oracle) (P : Program)
  (Rep : Id → List Ty → Value → Prop) (Te : List TypeBinding → List TypeBinding → Prop)

/-- The value of the function type `T` obeys the discipline. -/
def Disciplined (T : Ty) (v : Value) : Prop := ∃ ts u, erase T = .FunctionType ts u ∧
  R D O P Rep Te (.fn (stA E ts) (stT E u)) v v

/-- The value `v` of the type `T` has the part `w`, of the type `U`, outside of the values that
closures capture and of those that the program compares, which hold no function. -/
inductive Part : ST → Value → ST → Value → Prop where
  | self {T v} : Part T v T v
  | tup {Ts xs} {i : Nat} {T x U w} : Ts[i]? = some T → xs[i]? = some x → Part T x U w →
      Part (.tup Ts) (.TupleV xs) U w
  | adt {s c θ Ts xs} {i : Nat} {T x U w} : D.FT c θ = some Ts → Ts[i]? = some T →
      xs[i]? = some x → Part T x U w → Part (.adt s θ) (.ADTV c θ xs) U w
  | get {K V t u xs d k U w} : HasS O P D.F Rep K k → Part V (mapGetB (eqB O P) k d xs) U w →
      Part (.map K V) (.MapV t u xs d) U w
  | default {K V t u xs d U w} : Part V d U w → Part (.map K V) (.MapV t u xs d) U w

end

section
variable {E : Bool → Id → Bool} {D : Rules} {O : Oracle} {P : Program}
  {Rep : Id → List Ty → Value → Prop} {Te : List TypeBinding → List TypeBinding → Prop}
  {A : Id → Option (List Ty)}

theorem disciplined_iff {T : Ty} {ts : List Ty} {u : Ty} {v : Value}
    (h : erase T = .FunctionType ts u) :
    Disciplined E D O P Rep Te T v ↔ R D O P Rep Te (.fn (stA E ts) (stT E u)) v v :=
  ⟨fun ⟨_, _, h1, h2⟩ => by rw [h] at h1; cases h1; exact h2, fun h' => ⟨_, _, h, h'⟩⟩

/-- An oracle that only admits closures that obey the discipline has it, but for those of literals,
which obey it. -/
theorem discipline_of_disciplined (hr : ∀ tys, Te tys tys)
    (h : HasQuotients P → ∀ T v, O.admits P T v = true → Disciplined E D O P Rep Te T v) :
    ReadDiscipline E D O P Rep Te :=
  discipline_of_admits hr fun hQ T v ts u hT _ ha => by
    refine (disciplined_iff ?_).1 (h hQ _ v ha)
    rw [← hT, erase_erase]

/-- The parts of a value related to itself are related to themselves. -/
theorem Part.self_rel {T U : ST} {v w : Value}
    (hl : ∀ {T a b}, R D O P Rep Te T a b → R D O P Rep Te T a a) (h : Part D O P Rep T v U w) :
    R D O P Rep Te T v v → R D O P Rep Te U w w := by
  induction h with
  | self => exact id
  | tup h1 h2 _ ih =>
    intro h
    obtain ⟨xs, ys, e1, e2, h⟩ := r_tup_inv h
    cases e1; cases e2
    exact ih (h.at _ _ _ _ h1 h2 h2)
  | adt h0 h1 h2 _ ih =>
    intro h
    cases h with
    | adt _ _ hF _ _ h _ _ => rw [h0] at hF; cases hF; exact ih (h _ _ _ _ h1 h2 h2)
  | get hk _ ih => intro h; exact ih ((r_map_left h).get _ ⟨hk, keyTyped_of_keysOk (keysOk_keyTy _) hk⟩)
  | default _ ih => intro h; obtain ⟨_, h⟩ := (r_map_left h).dl; exact ih (hl h)

section
variable (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A)

/-- A closure of checked code obeys the discipline. -/
theorem disciplined_lam {tys : List TypeBinding} {Γ : List (Id × ST)} {ps : List Param} {b : Expr}
    {T : Ty} {ts : List Ty} {u : Ty} {vs : List Binding} (hr : ∀ tys, Te tys tys)
    (hT : erase T = .FunctionType ts u)
    (hj : J D O P tys Γ (.Lambda ps b) (.fn (stA E ts) (stT E u)))
    (he : EnvR D O P Rep Te Γ vs vs) :
    Disciplined E D O P Rep Te T (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))) := by
  generalize hx : Expr.Lambda ps b = e at hj
  generalize hU : ST.fn (stA E ts) (stT E u) = V at hj
  cases hj <;> first
    | (cases hU; done)
    | (cases hx; done)
    | (cases hx; cases hU
       exact ⟨_, _, hT, r_clo ‹_› ‹_› (hr tys) .refl (he.capture _)⟩)
    | (subst hx; have := ‹Inst _ _ _ _ _ _ _›.not_lambda; simp_all)

include hO hL h

/-- The result of checked code is related to itself. -/
theorem self_eval {tys : List TypeBinding} {Γ : List (Id × ST)} {e : Expr} {T : ST}
    {vs : List Binding} {n : Int} {v : Value} (hj : J D O P tys Γ e T)
    (he : EnvR D O P Rep Te Γ vs vs) (hv : feval noGraph O P n (.Env tys vs) e = .Ok v) :
    R D O P Rep Te T v v := by
  obtain ⟨w, hw, r⟩ := (fundamental hO hL h.ok (calls_self hO hL h) n hj (h.refl tys) he).1 v hv
  cases hw.det (fun m hm => feval_mono_all hO hm _ _) hv
  exact r

/-- So is that of a call on arguments related to themselves. -/
theorem self_call {f : Id} {tps : List Ty} {tys : List TypeBinding} {Ts : List ST} {U : ST}
    {vs : List Value} {n : Int} {v : Value} (hs : SigAt D P tys f tps Ts U)
    (hr : RL D O P Rep Te Ts vs vs) (hv : fcall noGraph O P n f tps tys vs = .Ok v) :
    R D O P Rep Te U v v := by
  obtain ⟨w, hw, r⟩ := call_ok hO h.ok (calls_self hO hL h) (Asm.Le.refl _)
    (fun _ => fundamental hO hL h.ok (calls_self hO hL h) _) hs (h.refl tys) hr hv
  cases hw.det (fun m hm => fcall_mono_all hO hm _ _ _ _) hv
  exact r

/-- And that of an application of a function value that obeys the discipline. -/
theorem self_apply (hn : ¬ D.Opaque) {f : Value} {Ts : List ST} {U : ST} {vs : List Value} {n : Int} {v : Value}
    (hf : R D O P Rep Te (.fn Ts U) f f) (hr : RL D O P Rep Te Ts vs vs)
    (hv : fapply noGraph O P n f vs = .Ok v) : R D O P Rep Te U v v := by
  obtain ⟨w, hw, r⟩ := apply_ok hO (calls_self hO hL h) (Asm.Le.refl _)
    (fun _ => fundamental hO hL h.ok (calls_self hO hL h) _) hn hf hr hv
  cases hw.det (fun m hm => fapply_mono_allA hO (Asm.Le.refl _) hm _ _) hv
  exact r

/-- The function values in the results of checked code obey the discipline. -/
theorem disciplined_eval {tys : List TypeBinding} {Γ : List (Id × ST)} {e : Expr} {T : ST}
    {vs : List Binding} {n : Int} {v w : Value} {F : Ty} {ts : List Ty} {u : Ty}
    (hF : erase F = .FunctionType ts u) (hj : J D O P tys Γ e T)
    (he : EnvR D O P Rep Te Γ vs vs) (hv : feval noGraph O P n (.Env tys vs) e = .Ok v)
    (hw : Part D O P Rep T v (.fn (stA E ts) (stT E u)) w) : Disciplined E D O P Rep Te F w :=
  ⟨_, _, hF, hw.self_rel (r_left hO hL h.sort h.refl) (self_eval hO hL h hj he hv)⟩

end

end

end Inox.Quotient
