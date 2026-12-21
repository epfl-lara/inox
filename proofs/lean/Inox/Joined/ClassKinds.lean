/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.PropCodes
import Inox.Joined.ClassExt

/-!
# The kinds of function values compared by their classes

The link lowers the function values whose extensional equalities it compares to the values of
their codes in the query: the codes of their classes at the erasure of the type of their
dispatcher (`chainCodeT`). Where the program compares functions by their values, function values
of such kinds are extensionally equal exactly when their codes are (`relK_eq`, `relK_code_eq`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (mkClo fnParams LK)

variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}

/-- How the link relates the function values of the variables whose extensional equalities it
lowers to their values in the query: the value of the kind of their code, the code of their class
at the erasure of the type `Tk k` of the kind, a type of functions from integers and Booleans to
integers or Booleans, at which they are of `IbFun`. -/
def RelK (O : Oracle) (P : Program) (Tk : LK → Ty) (k : LK) (v v' : Value) : Prop :=
  v' = kindVal k (chainCodeT O P (erase (Tk k)) v) ∧ ∃ As U, erase (Tk k) = .FunctionType As U ∧
    (∀ A ∈ As, intOrBool A = true) ∧ intOrBool U = true ∧ IbFun O P As U v

section
variable (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P)
include hO hEC hE

theorem relK_eq {Tk : LK → Ty} {k : LK} {v w v' w' : Value}
    (hv : RelK O P Tk k v v') (hw : RelK O P Tk k w w') (h : O.ext_equal P v w = true) :
    v' = w' := by
  obtain ⟨rfl, As, U, hT, hAs, hU, hiv⟩ := hv
  obtain ⟨rfl, As', U', hT', -, -, hiw⟩ := hw
  rw [hT] at hT'
  simp only [Ty.FunctionType.injEq] at hT'
  obtain ⟨rfl, rfl⟩ := hT'
  rw [chainCodeT_eq (hT ▸ (ext_iff_csame hO hEC hE hAs hU hiv hiw).1 h)]

/-- Function values related by `RelK` at kinds of one type with the same codes are
extensionally equal. -/
theorem relK_ext_of_code {Tk : LK → Ty} {k k' : LK} {v w v' w' : Value}
    (hv : RelK O P Tk k v v') (hw : RelK O P Tk k' w w') (hk : Tk k = Tk k')
    (h : chainCodeT O P (erase (Tk k)) v = chainCodeT O P (erase (Tk k')) w) :
    O.ext_equal P v w = true := by
  obtain ⟨-, As, U, hT, hAs, hU, hiv⟩ := hv
  obtain ⟨-, As', U', hT', -, -, hiw⟩ := hw
  rw [← hk, hT] at hT'
  simp only [Ty.FunctionType.injEq] at hT'
  obtain ⟨rfl, rfl⟩ := hT'
  rw [← hk, hT] at h
  refine (ext_iff_csame hO hEC hE hAs hU hiv hiw).2 ?_
  rcases (chainCodeT_inv h).2 with rfl | hc
  · exact (csame_ib_iff hO hAs hU hiv hiv).2 fun _ _ _ => Iff.rfl
  · exact hc

/-- Function values related by `RelK` at a common code kind are extensionally equal exactly when
their lowered integer codes are equal. -/
theorem relK_code_eq {Tk : LK → Ty} {g : Id} {v w : Value} {i j : Int}
    (hv : RelK O P Tk (.code g) v (.IntV i)) (hw : RelK O P Tk (.code g) w (.IntV j)) :
    O.ext_equal P v w = true ↔ i = j := by
  refine ⟨fun h => ?_, fun h => relK_ext_of_code hO hEC hE hv hw rfl ?_⟩
  · have := relK_eq hO hEC hE hv hw h
    simpa using this
  · have hi := hv.1
    have hj := hw.1
    simp only [kindVal, Value.IntV.injEq] at hi hj
    rw [← hi, ← hj, h]

end

/-- A function value related by `RelK` at a code kind is a closure whose lowered value is an
integer code. -/
theorem relK_code_val {Tk : LK → Ty} {g : Id} {v v' : Value}
    (hv : RelK O P Tk (.code g) v v') :
    has_closure v = true ∧ ∃ j : Int, v' = .IntV j := by
  obtain ⟨rfl, -, -, -, -, -, ⟨ps, b, e, rfl⟩, -⟩ := hv
  exact ⟨rfl, _, rfl⟩

/-- A function value related by `RelK` at a code kind is a closure whose lowered value is an
integer code. -/
theorem relK_code_closure {Tk : LK → Ty} {g : Id} {v v' : Value}
    (hv : RelK O P Tk (.code g) v v') :
    (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ j : Int, v' = .IntV j := by
  obtain ⟨rfl, -, -, -, -, -, ⟨ps, b, e, rfl⟩, -⟩ := hv
  exact ⟨⟨ps, b, e, rfl⟩, _, rfl⟩

/-- A closure of a type of function values from integers and Booleans to integers or Booleans,
as `FunPlain` types it, is of `IbFun` at that type. -/
theorem ibFun_of_funPlain (hO : O.Sound) {R : Inox.Joined.InputRead} (hTW : O.TypingWF R.program)
    {Ts : List Ty} {U : Ty} {v : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hU : intOrBool U = true) (h : FunPlain O R (.FunctionType Ts U) v) :
    IbFun O R.program Ts U v := by
  have hA := abase_of_funPlain hO hTW hTs hU h
  refine ⟨?_, hA.2.1, fun xs hxs a ha => ?_⟩
  · obtain ⟨-, ⟨ps, b, e, rfl, -⟩, -⟩ := h
    exact ⟨_, _, _, rfl⟩
  · rcases rt_of_funPlain hO hTW hTs hU h xs (have_types_of_ibv hO noEnv hxs) a ha with
      ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> trivial

theorem erase_ib {U : Ty} (hU : intOrBool U = true) : erase U = U := by
  revert hU; cases U <;> simp [intOrBool, erase]

theorem erase_all_ib : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [erase_all_cons, erase_ib (h T (.head _)),
      erase_all_ib fun T hT => h T (.tail _ hT)]

/-- A closure of `FunPlain` at the type of the dispatcher of a kind, a type of functions from
integers and Booleans to integers or Booleans, is related by `RelK` to the value of the kind of
its code. -/
theorem relK_of_funPlain (hO : O.Sound) {R : Inox.Joined.InputRead} {L : Link}
    (hTW : O.TypingWF R.program) {k : LK} {Ts : List Ty} {U : Ty} {v : Value}
    (hk : kindTy R L k = .FunctionType Ts U) (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hU : intOrBool U = true) (h : FunPlain O R (.FunctionType Ts U) v) :
    RelK O R.program (kindTy R L) k v
      (kindVal k (chainCodeT O R.program (erase (kindTy R L k)) v)) :=
  ⟨rfl, Ts, U, by rw [hk, erase, erase_all_ib hTs, erase_ib hU], hTs, hU,
    ibFun_of_funPlain hO hTW hTs hU h⟩

section Kinds

variable {G : Graph} {Pq : Program} {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)}
  {env' : Env} {R : Inox.Joined.InputRead} {L : Inox.Joined.Link}

/-- `hEqP` of `plow_sound` for the kinds of `fkL`. -/
theorem extP_fkL (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {k : LK} {v w v' w' : Value} {a _b a' b' : Expr}
    {m : Int} (hf : fkL R L D Sq Γq a a' k = true)
    (hv : RelK O P (kindTy R L) k v v') (hw : RelK O P (kindTy R L) k w w')
    (h : O.ext_equal P v w = true) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : PH O G Pq D Sq Γq env' m (.Equals a' b') := by
  have he := relK_eq hO hEC hE hv hw h
  subst he
  obtain ⟨x, y, Ts, U, rfl, rfl, -, -, -, -, -, hk⟩ := fkL_spec hf
  rcases hk with ⟨h, n, rfl, hT⟩ | ⟨g, rfl⟩
  · refine ⟨.fnEq hT ha hb rfl, fun h1 _ => ?_⟩
    simp only [hasFnEq] at h1
    rw [hT] at h1; cases h1
  · obtain ⟨rfl, -⟩ := hv
    have := feval_equals_int hO ha hb
    simp only [decide_true] at this
    exact ⟨.bool this, fun _ _ => this⟩

/-- `hEqN` of `plow_sound` for the kinds of `fkL`. -/
theorem extN_fkL (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {k k' : LK} {v w v' w' : Value}
    {a b a' b' : Expr} {m : Int} (hf : fkL R L D Sq Γq a a' k = true)
    (hf' : fkL R L D Sq Γq b b' k' = true) (hc : extCompat k k' = true)
    (hv : RelK O P (kindTy R L) k v v') (hw : RelK O P (kindTy R L) k' w w')
    (h : O.ext_equal P v w = false) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : NF O G Pq D Sq Γq env' m (.Equals a' b') := by
  obtain ⟨x, y, Ts, U, rfl, rfl, -, -, -, -, -, hk⟩ := fkL_spec hf
  obtain ⟨x', y', Ts', U', rfl, rfl, -, -, -, -, -, hk'⟩ := fkL_spec hf'
  have hv0 := hv
  have hw0 := hw
  obtain ⟨rfl, -⟩ := hv0
  obtain ⟨rfl, -⟩ := hw0
  rcases hk with ⟨h1, n, rfl, hT⟩ | ⟨g, rfl⟩ <;> rcases hk' with ⟨h2, n', rfl, hT'⟩ | ⟨g', rfl⟩
  · refine ⟨.fnEq hT ha hb (trV_mkClo_ne ?_), fun h1 _ => ?_⟩
    · rintro ⟨rfl, hj⟩
      rw [relK_ext_of_code hO hEC hE hv hw rfl hj] at h
      cases h
    · simp only [hasFnEq] at h1
      rw [hT] at h1; cases h1
  · simp [extCompat, LK.eqB] at hc
  · simp [extCompat, LK.eqB] at hc
  · have hg : g = g' := by simpa [extCompat, LK.eqB] using hc
    subst hg
    have := feval_equals_int hO ha hb
    have hne : ¬ chainCodeT O P (erase (kindTy R L (.code g))) v =
        chainCodeT O P (erase (kindTy R L (.code g))) w := fun hj => by
      rw [relK_ext_of_code hO hEC hE hv hw rfl hj] at h
      cases h
    simp only [hne, decide_false] at this
    exact ⟨.bool this, fun _ _ => this⟩

/-- The operands of `fkA`: variables of `fkL`, or lambdas of `fkLam` and `fkLamC`, at a kind
`.fn` of a type of function values of the query, or at a kind `.code`. -/
theorem fkA_kind {k : LK} {a a' : Expr} (hf : fkA R L D Sq Γq a a' k = true) :
    (∃ h n, k = .fn h n ∧ arrowTyB (tyE D Sq Γq a') = true) ∨ ∃ g, k = .code g := by
  simp only [fkA, Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with (⟨hf, -⟩ | hf) | hf
  · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hk⟩ := fkL_spec hf
    exact hk
  · obtain ⟨_, _, _, h, -, -, rfl, -, -, -, harr, -⟩ := fkLam_spec hf
    exact .inl ⟨_, _, rfl, harr⟩
  · obtain ⟨_, _, _, h, -, -, rfl, -⟩ := fkLamC_spec hf
    exact .inr ⟨_, rfl⟩

/-- `hEqP` of `plow_sound` for the kinds of `fkA`. -/
theorem extP_fkA (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {k : LK} {v w v' w' : Value} {a _b a' b' : Expr}
    {m : Int} (hf : fkA R L D Sq Γq a a' k = true)
    (hv : RelK O P (kindTy R L) k v v') (hw : RelK O P (kindTy R L) k w w')
    (h : O.ext_equal P v w = true) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : PH O G Pq D Sq Γq env' m (.Equals a' b') := by
  have he := relK_eq hO hEC hE hv hw h
  subst he
  rcases fkA_kind hf with ⟨h, n, rfl, hT⟩ | ⟨g, rfl⟩
  · refine ⟨.fnEq hT ha hb rfl, fun h1 _ => ?_⟩
    simp only [hasFnEq] at h1
    rw [hT] at h1; cases h1
  · obtain ⟨rfl, -⟩ := hv
    have := feval_equals_int hO ha hb
    simp only [decide_true] at this
    exact ⟨.bool this, fun _ _ => this⟩

/-- `hEqN` of `plow_sound` for the kinds of `fkA`. -/
theorem extN_fkA (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {k k' : LK} {v w v' w' : Value}
    {a b a' b' : Expr} {m : Int} (hf : fkA R L D Sq Γq a a' k = true)
    (hf' : fkA R L D Sq Γq b b' k' = true) (hc : extCompat k k' = true)
    (hv : RelK O P (kindTy R L) k v v') (hw : RelK O P (kindTy R L) k' w w')
    (h : O.ext_equal P v w = false) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : NF O G Pq D Sq Γq env' m (.Equals a' b') := by
  have hv0 := hv
  have hw0 := hw
  obtain ⟨rfl, -⟩ := hv0
  obtain ⟨rfl, -⟩ := hw0
  rcases fkA_kind hf with ⟨h1, n, rfl, hT⟩ | ⟨g, rfl⟩ <;>
    rcases fkA_kind hf' with ⟨h2, n', rfl, hT'⟩ | ⟨g', rfl⟩
  · refine ⟨.fnEq hT ha hb (trV_mkClo_ne ?_), fun h1 _ => ?_⟩
    · rintro ⟨rfl, hj⟩
      rw [relK_ext_of_code hO hEC hE hv hw rfl hj] at h
      cases h
    · simp only [hasFnEq] at h1
      rw [hT] at h1; cases h1
  · simp [extCompat, LK.eqB] at hc
  · simp [extCompat, LK.eqB] at hc
  · have hg : g = g' := by simpa [extCompat, LK.eqB] using hc
    subst hg
    have := feval_equals_int hO ha hb
    have hne : ¬ chainCodeT O P (erase (kindTy R L (.code g))) v =
        chainCodeT O P (erase (kindTy R L (.code g))) w := fun hj => by
      rw [relK_ext_of_code hO hEC hE hv hw rfl hj] at h
      cases h
    simp only [hne, decide_false] at this
    exact ⟨.bool this, fun _ _ => this⟩
end Kinds

end Inox.Joined
