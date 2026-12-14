/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.LowersEval

namespace Inox.Lowered

open Inox.Semantics

/-!
# The intended model of the dispatchers

A function value of the input is lowered to its code, and an application of it to the call of
the dispatcher of its type on the code and the lowered arguments (`LSig.apps`). The intended model
interprets each dispatcher `g` by the semantics' application: at the code `j` and the arguments
`vs'`, its value is the lowering of the value of the application of a function value of the class
of `j` to arguments lowered to `vs'` (`dispG`). Where the codes are a congruence for application
(`AppCongr`) and the results of applications have lowerings of the kind of the dispatcher's result
(`AppTyped`), the hypothesis `hApp` of `lowers_eval` holds of that graph (`intended_hApp`): it is
proved once for every dispatcher, instead of for each field of a link.
-/

section Dispatchers

variable {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Id → Value → Prop}
  {Dm : Id → List Value → Prop}

/-- The applications through the dispatchers of `S` of function values of the code kinds of `Cd`,
to arguments of their kinds in the domain `Dm` of the dispatcher, give results of the kind of the
dispatcher's result, which have lowerings. -/
def AppTyped (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Id → Value → Prop)
    (Dm : Id → List Value → Prop) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ vs, Has S.kinds Cd (.tuple ks) (.TupleV vs) →
    Dm g vs → ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧ ∃ r', VK S.ctors C k r r'

/-- The codes are a congruence for the applications through the dispatchers of `S`: two function
values of one code, applied to arguments of one lowering in the domain `Dm`, give results of the
same lowerings. -/
def AppCongr (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Id → Value → Prop)
    (Dm : Id → List Value → Prop) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) → ∀ j B, C j = some B →
    ∀ w1 w2 vs1 vs2 vs' fuel1 fuel2 r1 r2, Cd g w1 → Cd g w2 → B w1 → B w2 →
      Has S.kinds Cd (.tuple ks) (.TupleV vs1) → Has S.kinds Cd (.tuple ks) (.TupleV vs2) →
      Dm g vs1 → Dm g vs2 → VKs S.ctors C ks vs1 vs' → VKs S.ctors C ks vs2 vs' →
      fapply noGraph O Ps fuel1 w1 vs1 = .Ok r1 → fapply noGraph O Ps fuel2 w2 vs2 = .Ok r2 →
      ∀ r', VK S.ctors C k r1 r' → VK S.ctors C k r2 r'

/-- The lowered value `r'` is the lowering of the value of an application of a function value of
the code `j` of the dispatcher `g` to arguments lowered to `vs'` in its domain `Dm`. -/
def DispRes (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Id → Value → Prop)
    (Dm : Id → List Value → Prop) (g : Id) (ks : List LK) (k : LK) (j : Int) (vs' : List Value) (r' : Value) : Prop :=
  ∃ B w vs fuel r, C j = some B ∧ B w ∧ Cd g w ∧ Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧
    Dm g vs ∧ VKs S.ctors C ks vs vs' ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧ VK S.ctors C k r r'

open Classical in
/-- The graph of the dispatcher `g` of arguments of the kinds `ks` and of results of the kind
`k`, in the intended model: at a code and arguments, a lowering of the value of the application of
a function value of the code to arguments lowered to them, where there is one. -/
noncomputable def dispG (O : Oracle) (Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (Dm : Id → List Value → Prop) (g : Id) (ks : List LK) (k : LK) :
    List Value → Result Value
  | .IntV j :: vs' =>
    if h : ∃ r', DispRes O Ps S C Cd Dm g ks k j vs' r' then .Ok h.choose else .Stuck
  | _ => .Stuck

/-- The graph of a dispatcher at a code gives the lowering of the value of any application of a
function value of that code to arguments lowered to the arguments. -/
theorem dispG_app (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm) {g : Id} {ks : List LK}
    {k : LK} (hg : S.apps g = some (ks, k)) {w : Value} (hw : Cd g w) {j : Int}
    {B : Value → Prop} (hj : C j = some B) (hB : B w) {vs vs' : List Value}
    (hvs : Has S.kinds Cd (.tuple ks) (.TupleV vs)) (hd : Dm g vs) (hvk : VKs S.ctors C ks vs vs')
    {fuel : Int} {r : Value} (hr : fapply noGraph O Ps fuel w vs = .Ok r) :
    Has S.kinds Cd k r ∧ ∃ r', VK S.ctors C k r r' ∧
      dispG O Ps S C Cd Dm g ks k (.IntV j :: vs') = .Ok r' := by
  obtain ⟨hk, r0, hr0⟩ := hT g ks k hg w hw vs hvs hd fuel r hr
  have hex : ∃ r', DispRes O Ps S C Cd Dm g ks k j vs' r' :=
    ⟨r0, B, w, vs, fuel, r, hj, hB, hw, hvs, hd, hvk, hr, hr0⟩
  refine ⟨hk, hex.choose, ?_, by simp [dispG, hex]⟩
  obtain ⟨B1, w1, vs1, fuel1, r1, hj1, hB1, hw1, hvs1, hd1, hvk1, hr1, hrr1⟩ := hex.choose_spec
  rw [hj] at hj1
  cases hj1
  exact hQ g ks k hg j B hj w1 w vs1 vs vs' fuel1 fuel r1 r hw1 hw hB1 hB hvs1 hvs hd1 hd hvk1 hvk
    hr1 hr _ hrr1

/-- A graph that interprets the dispatchers of `S` by `dispG`. -/
def DispGraph (G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (Dm : Id → List Value → Prop) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) → G g = some (dispG O Ps S C Cd Dm g ks k)

/-- The hypothesis `hApp` of `lowers_eval`, for the arguments in the domains `Dm`, holds of a
graph that interprets the dispatchers by `dispG`. -/
theorem intended_hAppD {G : Graph} (hG : DispGraph G O Ps S C Cd Dm)
    (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → Dm g vs → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' := by
  intro g ks k hg w hw j B hj hB vs vs' hvs hdm hvk fuel r hr
  obtain ⟨hk, r', hr', hd⟩ := dispG_app hT hQ hg hw hj hB hvs hdm hvk hr
  exact ⟨hk, r', hr', _, hG g ks k hg, hd⟩

/-- The domains of all arguments. -/
def anyDom : Id → List Value → Prop := fun _ _ => True

/-- The hypothesis `hApp` of `lowers_eval` holds of a graph that interprets the dispatchers by
`dispG`, where the applications are typed on all arguments of their kinds. -/
theorem intended_hApp {G : Graph} (hG : DispGraph G O Ps S C Cd anyDom)
    (hT : AppTyped O Ps S C Cd anyDom) (hQ : AppCongr O Ps S C Cd anyDom) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' :=
  fun g ks k hg w hw j B hj hB vs vs' hvs hvk =>
    intended_hAppD hG hT hQ g ks k hg w hw j B hj hB vs vs' hvs trivial hvk

/-- The domain of the dispatcher `g`, of the function type `Tg g`: the arguments of the types of
its parameters. -/
def typedDom (O : Oracle) (Ps : Program) (env : Env) (Tg : Id → Option Ty) :
    Id → List Value → Prop :=
  fun g vs => ∃ As B, Tg g = some (.FunctionType As B) ∧ O.have_types Ps env vs As = true

/-- The hypothesis `hApp` of `lowers_eval` for the arguments of the types of the parameters of
the dispatchers, whose domains may be refined: the domain typing comes from the guards of the
query, not from the kinds. -/
theorem intended_hApp_dom {G : Graph} {env : Env} {Tg : Id → Option Ty}
    (hG : DispGraph G O Ps S C Cd (typedDom O Ps env Tg))
    (hT : AppTyped O Ps S C Cd (typedDom O Ps env Tg))
    (hQ : AppCongr O Ps S C Cd (typedDom O Ps env Tg)) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) →
        (∃ As U, Tg g = some (.FunctionType As U) ∧ O.have_types Ps env vs As = true) →
        VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' :=
  intended_hAppD hG hT hQ

/-! ## The applications of the closures of lambdas

The rules of the script that speak of lambdas (`LambdaEquality`, `SameLambda`, `Dispatched`) say
that the dispatcher agrees with the body of the lambda at the code of its closures: it is
`dispG_app` at a closure, whose application is the evaluation of the body where the parameters
are the arguments (`intended_lam_apply`). -/

/-- The graph of a dispatcher at the code of a closure gives the lowering of the value of its
body, where its parameters are the arguments. -/
theorem intended_lam_apply (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm) {g : Id}
    {ks : List LK} {k : LK} (hg : S.apps g = some (ks, k)) {ps : List Param} {b : Expr}
    {tys : List TypeBinding} {vars : List Binding} (hw : Cd g (.ClosureV ps b (.Env tys vars)))
    {j : Int} {B : Value → Prop} (hj : C j = some B) (hB : B (.ClosureV ps b (.Env tys vars)))
    {vs vs' : List Value} (hvs : Has S.kinds Cd (.tuple ks) (.TupleV vs)) (hd : Dm g vs)
    (hvk : VKs S.ctors C ks vs vs') {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs)
    {fuel : Int} (hpos : 0 < fuel) {r : Value}
    (hr : feval noGraph O Ps (fuel - 1) (.Env tys (append_env bs vars)) b = .Ok r) :
    Has S.kinds Cd k r ∧ ∃ r', VK S.ctors C k r r' ∧
      dispG O Ps S C Cd Dm g ks k (.IntV j :: vs') = .Ok r' := by
  refine dispG_app hT hQ hg hw hj hB hvs hd hvk (fuel := fuel) ?_
  rw [fapplyA]
  simp only [dite_eq_ite, show ¬ fuel ≤ 0 by omega, ite_false, hbs]
  exact hr

/-! ## The codes of the closures of lambdas

A constant of the lowered program that names the closures of a lambda gives, at the values of the
variables that they capture, the code of the class of the closure: `lamG`, where `E vs w` says
that `w` is a closure of the lambda at the arguments `vs`. -/

open Classical in
/-- The graph of a constant that names the closures `E` of a lambda: at the arguments `vs`, the
code of the class of a closure of the lambda at `vs`. -/
noncomputable def lamG (C : Codes) (E : List Value → Value → Prop) : List Value → Result Value :=
  fun vs => if h : ∃ j B w, E vs w ∧ C j = some B ∧ B w then .Ok (.IntV h.choose) else .Stuck

/-- The closures of a lambda at the same arguments are of one class. -/
def LamCongr (C : Codes) (E : List Value → Value → Prop) : Prop :=
  ∀ vs w w' j B, E vs w → E vs w' → C j = some B → B w' → B w

/-- Each closure of a lambda is of a class. -/
def LamClass (C : Codes) (E : List Value → Value → Prop) : Prop :=
  ∀ vs w, E vs w → ∃ j B, C j = some B ∧ B w

/-- At the arguments of a closure of the lambda, the constant gives the code of the class of the
closure: the conclusion of `hLam` of `lowers_eval` where lambdas are lowered to their codes. -/
theorem lamG_code {C : Codes} {E : List Value → Value → Prop} (hQ : LamCongr C E)
    (hK : LamClass C E) {vs : List Value} {w : Value} (hw : E vs w) :
    ∃ j B, C j = some B ∧ B w ∧ lamG C E vs = .Ok (.IntV j) := by
  obtain ⟨j0, B0, hj0, hB0⟩ := hK vs w hw
  have hex : ∃ j B w, E vs w ∧ C j = some B ∧ B w := ⟨j0, B0, w, hw, hj0, hB0⟩
  obtain ⟨B, w', hw', hj, hB'⟩ := hex.choose_spec
  exact ⟨hex.choose, B, hj, hQ vs w w' _ B hw hw' hj hB', by simp [lamG, hex]⟩

/-- The closures of the lambda `ps`, `b` at the arguments `vs`: those of an environment of no
types that is its own capture for the lambda, as the evaluation of a lambda makes them, and that
gives the free variables of the lambda the values `σ vs` (as `hLam` reads the captured variables
of the lambda at its arguments). -/
def lamE (ps : List Param) (b : Expr) (σ : List Value → Id → Result Value) :
    List Value → Value → Prop :=
  fun vs w => ∃ env, w = .ClosureV ps b env ∧ env_types env = [] ∧
    capture env (.Lambda ps b) = env ∧
    ∀ z, occurs_free z (.Lambda ps b) = true → lookup_var (env_vars env) z = σ vs z

/-- A lambda has one closure at each of its arguments: what it captures is determined by the
values of its free variables (`Inox.Local.Agree.capture_eq`). -/
theorem lamE_unique {ps : List Param} {b : Expr} {σ : List Value → Id → Result Value}
    {vs : List Value} {w w' : Value} (hw : lamE ps b σ vs w) (hw' : lamE ps b σ vs w') :
    w = w' := by
  obtain ⟨⟨tys, vars⟩, rfl, ht, hc, hv⟩ := hw
  obtain ⟨⟨tys', vars'⟩, rfl, ht', hc', hv'⟩ := hw'
  simp only [env_types] at ht ht'
  subst ht ht'
  have hA : Inox.Local.Agree (.Lambda ps b) vars vars' := fun z hz => by
    simpa [env_vars] using (hv z hz).trans (hv' z hz).symm
  rw [← hc, ← hc', hA.capture_eq]

/-- The closures of a lambda at the same arguments are of one class, whatever the codes. -/
theorem lamCongr_lamE {C : Codes} {ps : List Param} {b : Expr}
    {σ : List Value → Id → Result Value} : LamCongr C (lamE ps b σ) := by
  intro vs w w' j B hw hw' _ hB
  rw [lamE_unique hw hw']
  exact hB

/-- Where every closure has a code, so has each closure of a lambda. -/
theorem lamClass_of_codes {C : Codes} (hA : ∀ ps b e, ∃ j B, C j = some B ∧ B (.ClosureV ps b e))
    {ps : List Param} {b : Expr} {σ : List Value → Id → Result Value} :
    LamClass C (lamE ps b σ) := by
  intro vs w ⟨env, hw, _⟩
  subst hw
  exact hA ps b env

/-- The constant of a lambda gives the code of the class of its closure at its arguments, with no
hypothesis on the codes but that every closure has one. -/
theorem lamG_lamE {C : Codes} (hA : ∀ ps b e, ∃ j B, C j = some B ∧ B (.ClosureV ps b e))
    {ps : List Param} {b : Expr} {σ : List Value → Id → Result Value} {vs : List Value}
    {w : Value} (hw : lamE ps b σ vs w) :
    ∃ j B, C j = some B ∧ B w ∧ lamG C (lamE ps b σ) vs = .Ok (.IntV j) :=
  lamG_code lamCongr_lamE (lamClass_of_codes hA) hw

/-! ## The codes of the interpretations of uninterpreted functions -/

/-- The integer `j` is the code of a function value of the code kind of `g` whose applications
agree with the calls of the uninterpreted function `f`. -/
def UnCode (O : Oracle) (Ps : Program) (C : Codes) (Cd : Id → Value → Prop) (f g : Id)
    (j : Int) : Prop :=
  ∃ w B, Cd g w ∧ C j = some B ∧ B w ∧
    ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r → fapply noGraph O Ps fuel w vs = .Ok r

/-- `UnCode` where the calls have the type arguments `θ`. -/
def UnCodeAt (O : Oracle) (Ps : Program) (C : Codes) (Cd : Id → Value → Prop) (f : Id)
    (θ : List Ty) (g : Id) (j : Int) : Prop :=
  ∃ w B, Cd g w ∧ C j = some B ∧ B w ∧
    ∀ fuel vs r, unintEvalAt O Ps fuel f θ vs = .Ok r → fapply noGraph O Ps fuel w vs = .Ok r

open Classical in
/-- The graph of the constant that gives the code of the interpretation of `f`. -/
noncomputable def unG (O : Oracle) (Ps : Program) (C : Codes) (Cd : Id → Value → Prop)
    (f g : Id) : List Value → Result Value :=
  fun _ => if h : ∃ j, UnCode O Ps C Cd f g j then .Ok (.IntV h.choose) else .Stuck

open Classical in
/-- `unG` where the calls have the type arguments `θ`. -/
noncomputable def unGAt (O : Oracle) (Ps : Program) (C : Codes) (Cd : Id → Value → Prop)
    (f : Id) (θ : List Ty) (g : Id) : List Value → Result Value :=
  fun _ => if h : ∃ j, UnCodeAt O Ps C Cd f θ g j then .Ok (.IntV h.choose) else .Stuck

/-- The interpretation of each uninterpreted function of `S` is of a code kind of its
dispatcher, has a code, and is applied as it is called. -/
def UnCodes (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Id → Value → Prop) : Prop :=
  (∀ f c g, S.unints f = some (c, g) → ∃ j, UnCode O Ps C Cd f g j) ∧
    ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∃ j, UnCodeAt O Ps C Cd f θ g j

/-- A graph that interprets the constants of the codes of the uninterpreted functions of `S` by
`unG` and `unGAt`. -/
def UnGraph (G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) : Prop :=
  (∀ f c g, S.unints f = some (c, g) → G c = some (unG O Ps C Cd f g)) ∧
    ∀ f θ c g, S.unintsT f = some (θ, c, g) → G c = some (unGAt O Ps C Cd f θ g)

/-- The hypothesis `hUn` of `lowers_eval` holds of a graph that interprets the constants of the
codes of uninterpreted functions by `unG`. -/
theorem intended_hUn {G : Graph} (hG : UnGraph G O Ps S C Cd) (hU : UnCodes O Ps S C Cd) :
    ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) := by
  intro f c g hf fuel vs r hr
  have hex := hU.1 f c g hf
  obtain ⟨w, B, hw, hj, hB, hap⟩ := hex.choose_spec
  exact ⟨w, hex.choose, B, hw, hj, hB, hap fuel vs r hr, _, hG.1 f c g hf, by simp [unG, hex]⟩

/-- The hypothesis `hUnT` of `lowers_eval` holds of a graph that interprets the constants of the
codes of uninterpreted functions by `unGAt`. -/
theorem intended_hUnT {G : Graph} (hG : UnGraph G O Ps S C Cd) (hU : UnCodes O Ps S C Cd) :
    ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) := by
  intro f θ c g hf fuel vs r hr
  have hex := hU.2 f θ c g hf
  obtain ⟨w, B, hw, hj, hB, hap⟩ := hex.choose_spec
  exact ⟨w, hex.choose, B, hw, hj, hB, hap fuel vs r hr, _, hG.2 f θ c g hf, by simp [unGAt, hex]⟩

/-- The interpretation of the uninterpreted function `f` at the type arguments `θ` in `Ps` has the
parameters `params` and the body `body`. -/
def InterpOf (Ps : Program) (f : Id) (θ : List Ty) (params : List Id) (body : Expr) : Prop :=
  match Ps with
  | .Program _ _ _ is _ _ => ∃ n tps,
    lookup_interpretation is f θ = .Ok (.Interpretation n tps params body)

theorem append_env_nil' : ∀ bs : List Binding, append_env bs [] = bs
  | [] => by simp [append_env]
  | _ :: bs => by simp [append_env, append_env_nil' bs]

/-- A closure of the parameters and the body of the interpretation of `f` is applied as `f` is
called. -/
theorem unintEvalAt_closure {f : Id} {θ : List Ty} {qs : List Param} {body : Expr}
    (hi : InterpOf Ps f θ (param_ids qs) body) :
    ∀ fuel vs r, unintEvalAt O Ps fuel f θ vs = .Ok r →
      fapply noGraph O Ps fuel (.ClosureV qs body (.Env [] [])) vs = .Ok r := by
  intro fuel vs r hr
  obtain ⟨_, _, _, is, _, _⟩ := Ps
  obtain ⟨n, tps, hl⟩ := hi
  unfold unintEvalAt at hr
  rw [fapplyA]
  by_cases hf : fuel ≤ 0
  · simp [hf] at hr
  simp only [hf, ite_false, dite_false] at hr ⊢
  rw [hl] at hr
  simp only at hr
  cases hb : bind_all (param_ids qs) vs with
  | Ok bs => rw [hb] at hr; simpa [append_env_nil'] using hr
  | Stuck => rw [hb] at hr; cases hr
  | OutOfFuel => rw [hb] at hr; cases hr

/-- Where the closures of the interpretations of the uninterpreted functions of `S` are of the
code kinds of their dispatchers and every closure has a code, their codes are those of `UnCodes`. -/
theorem unCodes_interp (hA : ∀ ps b e, ∃ j B, C j = some B ∧ B (.ClosureV ps b e))
    (hU : ∀ f c g, S.unints f = some (c, g) → ∃ qs body,
      InterpOf Ps f [] (param_ids qs) body ∧ Cd g (.ClosureV qs body (.Env [] [])))
    (hUT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∃ qs body,
      InterpOf Ps f θ (param_ids qs) body ∧ Cd g (.ClosureV qs body (.Env [] []))) :
    UnCodes O Ps S C Cd := by
  refine ⟨fun f c g hf => ?_, fun f θ c g hf => ?_⟩
  · obtain ⟨qs, body, hi, hw⟩ := hU f c g hf
    obtain ⟨j, B, hj, hB⟩ := hA qs body (.Env [] [])
    exact ⟨j, _, B, hw, hj, hB, fun fuel vs r hr =>
      unintEvalAt_closure hi fuel vs r (by rw [unintEval_at]; exact hr)⟩
  · obtain ⟨qs, body, hi, hw⟩ := hUT f θ c g hf
    obtain ⟨j, B, hj, hB⟩ := hA qs body (.Env [] [])
    exact ⟨j, _, B, hw, hj, hB, unintEvalAt_closure hi⟩

end Dispatchers

end Inox.Lowered
