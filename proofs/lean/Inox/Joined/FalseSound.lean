/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FalseProps
public import Inox.Joined.ClassKinds
public import Inox.Joined.LamAlpha
public import Inox.Joined.PathTy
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
# Soundness of the lowering of negated quantifiers over propositions

`falseQ_sound`: where a quantifier of the input fails and `falseQ` lowers it, the expression of
the query it is lowered to doesn't hold in the reading `QF`, given the soundness of the lowering
of Boolean expressions (`hLow`), of the reading of the constants of lambdas as calls (`hσ`) and of
the operands of extensional equalities (`hOp`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered

variable {Gs : Graph}

section Kinds

variable {O : Oracle} {P : Program} {br : ByResults} {G : Graph} {Pq : Program} {D : List Data} {Sq : List Sig}
  {Γq : List (Id × Ty)} {env' : Env} {R : InputRead} {L : Link}

/-- How the link relates the operands of extensional equalities to their values in the query: by
their codes at the kinds of function values (`RelK`), and by `X` at the others. -/
def RelO [ByResults] (O : Oracle) (P : Program) (Tk : LK → Ty) (X : LK → Value → Value → Prop) (k : LK)
    (v v' : Value) : Prop :=
  fnKind k = true ∧ RelK O P Tk k v v' ∨ fnKind k = false ∧ X k v v'

theorem relO_fn {Tk : LK → Ty} {X : LK → Value → Value → Prop} {k : LK} {v v' : Value}
    (h : RelO O P Tk X k v v') (hk : fnKind k = true) : RelK O P Tk k v v' :=
  h.elim (·.2) fun h => by rw [hk] at h; cases h.1

theorem relO_x {Tk : LK → Ty} {X : LK → Value → Value → Prop} {k : LK} {v v' : Value}
    (h : RelO O P Tk X k v v') (hk : fnKind k = false) : X k v v' :=
  h.elim (fun h => by rw [hk] at h; cases h.1) (·.2)

/-- `X` relates values to values of the query that compare as the values do extensionally. -/
def ExtX (O : Oracle) (P Pq : Program) (X : LK → Value → Value → Prop) : Prop :=
  ∀ k v w v' w' (m : Int), X k v v' → X k w w' →
    O.value_eq Pq m v' w' = .Ok (O.ext_equal P v w)

/-- The query finds what values are lowered to in what sets of them are lowered to where they are
extensionally equal to an element, and the inclusions of these sets alike. -/
structure ExtS (O : Oracle) (P Pq : Program) (Rel : LK → Value → Value → Prop) : Prop where
  mem : ∀ k v v' A xs s' m, Rel k v v' → Rel (.mset none k) (.SetV A xs) s' →
    ∃ A' xs', s' = .SetV A' xs' ∧ O.set_contains Pq m xs' v' = .Ok (ext_member O P xs v)
  sub : ∀ k A xs s' B ys t' m, Rel (.mset none k) (.SetV A xs) s' →
    Rel (.mset none k) (.SetV B ys) t' → ∃ A' xs' B' ys', s' = .SetV A' xs' ∧ t' = .SetV B' ys' ∧
      O.subset Pq m xs' ys' = .Ok (ext_subset O P xs ys)

/-- `hEqP` of `plow_sound` for the operands of `fkR`. -/
theorem extP_kind (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    (hEC : O.ExtCoherent) (hE : IsExt P) {X : LK → Value → Value → Prop} (hX : ExtX O P Pq X)
    {k : LK} {v w v' w' : Value} {a' b' : Expr}
    {m : Int} (hk : OpKind D Sq Γq a' k)
    (hv : RelO O P (kindTy R L) X k v v') (hw : RelO O P (kindTy R L) X k w w')
    (h : O.ext_equal P v w = true) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : PH O G Pq D Sq Γq env' m (.Equals a' b') := by
  rcases hk with ⟨g, n, rfl, hT⟩ | ⟨g, rfl⟩ | ⟨hk, hT⟩
  · have hv := relO_fn hv rfl
    have hw := relO_fn hw rfl
    have he := relK_eq hO hTW hEC hE hv hw h
    subst he
    refine ⟨.fnEq hT ha hb rfl, fun h1 _ => ?_⟩
    simp only [hasFnEq] at h1
    rw [hT] at h1; cases h1
  · have hv := relO_fn hv rfl
    have hw := relO_fn hw rfl
    have he := relK_eq hO hTW hEC hE hv hw h
    subst he
    obtain ⟨rfl, -⟩ := hv
    have := feval_equals_int hO ha hb
    simp only [decide_true] at this
    exact ⟨.bool this, fun _ _ => this⟩
  · have := feval_equals_ok ha hb
    rw [hX k v w v' w' m (relO_x hv hk) (relO_x hw hk), h] at this
    exact ⟨.bool this, fun _ _ => this⟩

/-- `hEqN` of `plow_sound` for the operands of `fkR`. -/
theorem extN_kind (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    (hEC : O.ExtCoherent) (hE : IsExt P) {X : LK → Value → Value → Prop} (hX : ExtX O P Pq X)
    {k k' : LK} {v w v' w' : Value}
    {a' b' : Expr} {m : Int} (hk : OpKind D Sq Γq a' k) (hk' : OpKind D Sq Γq b' k')
    (hc : extCompat k k' = true)
    (hv : RelO O P (kindTy R L) X k v v') (hw : RelO O P (kindTy R L) X k' w w')
    (h : O.ext_equal P v w = false) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : NF O G Pq D Sq Γq env' m (.Equals a' b') := by
  by_cases hkf : fnKind k = false
  · obtain rfl : k = k' := by
      cases k <;> first | (simp [fnKind] at hkf; done) | exact LK.eqB_eq _ _ hc
    have := feval_equals_ok ha hb
    rw [hX k v w v' w' m (relO_x hv hkf) (relO_x hw hkf), h] at this
    exact ⟨.bool this, fun _ _ => this⟩
  have hkf : fnKind k = true := by simpa using hkf
  have hkf' : fnKind k' = true := by
    cases k <;> cases k' <;> first | rfl | simp [extCompat, LK.eqB, fnKind] at hc hkf
  have hv := relO_fn hv hkf
  have hw := relO_fn hw hkf'
  replace hk := hk.imp id fun h => h.resolve_right fun h => by rw [hkf] at h; cases h.1
  replace hk' := hk'.imp id fun h => h.resolve_right fun h => by rw [hkf'] at h; cases h.1
  have hv0 := hv
  have hw0 := hw
  obtain ⟨rfl, -⟩ := hv0
  obtain ⟨rfl, -⟩ := hw0
  rcases hk with ⟨h1, n, rfl, hT⟩ | ⟨g, rfl⟩ <;>
    rcases hk' with ⟨h2, n', rfl, hT'⟩ | ⟨g', rfl⟩
  · refine ⟨.fnEq hT ha hb (trV_mkClo_ne ?_), fun h1 _ => ?_⟩
    · rintro ⟨rfl, hj⟩
      rw [relK_ext_of_code hO hTW hEC hE hv hw rfl hj] at h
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
      rw [relK_ext_of_code hO hTW hEC hE hv hw rfl hj] at h
      cases h
    simp only [hne, decide_false] at this
    exact ⟨.bool this, fun _ _ => this⟩

end Kinds

/-- The operands of `fkR` have the values that `RelO` relates, where those of `fkE` have: the
closures of a lambda and of its renaming have one code, as the expressions of `opTyped` have
type-checked values (`hTy`). -/
theorem fkR_relK [ByResults] {Gs : Graph} {O : Oracle} {P : Program} {S : LSig} {R : InputRead} {L : Link} {all : Bool}
    {D : List Data} {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty}
    {A : Asm} {f : Int} {vars : List Binding} {a' : Expr} {k : LK}
    {X : LK → Value → Value → Prop} {Ev : Value → Prop} (hO : O.Sound) {P' : Program}
    (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P)
    (hTy : ∀ a v, opTyped R L Γ Δ a (kindTy R L k) = true →
      fevalA A Gs O P f (.Env [] vars) a = .Ok v → CVal O P (erase (kindTy R L k)) v)
    (hOp : ∀ a v, fkE S R L all D Sq Γt Γ Δ a a' k = true →
      fevalA A Gs O P f (.Env [] vars) a = .Ok v → ∃ v', RelO O P (kindTy R L) X k v v' ∧ Ev v')
    {a : Expr} {v : Value} (hk : fkR S R L all D Sq Γt Γ Δ a a' k = true)
    (hv : fevalA A Gs O P f (.Env [] vars) a = .Ok v) : ∃ v', RelO O P (kindTy R L) X k v v' ∧ Ev v' := by
  rcases fkR_spec hk with h | ⟨ps, b, ps', b', rfl, hkf, hren, hty, h⟩
  · exact hOp a v h hv
  · have hf := hTy _ v hty (by simpa only [fevalA] using hv)
    simp only [fevalA] at hv
    cases hv
    obtain ⟨v', hr, he⟩ := hOp (.Lambda ps' b')
      (.ClosureV ps' b' (capture (.Env [] vars) (.Lambda ps' b'))) h (by simp only [fevalA])
    exact ⟨v', .inl ⟨hkf, relK_lamRen hO hTW hEC hE hren hf (relO_fn hr hkf)⟩, he⟩

theorem forall₂_of_map {α β : Type} {P : α → β → Prop} (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, P a (f a)) → List.Forall₂ P l (l.map f)
  | [], _ => .nil
  | a :: l, h => .cons (h a (.head _)) (forall₂_of_map f l fun b hb => h b (.tail _ hb))

theorem nf_of_false {O : Oracle} {G : Graph} {Pq : Program} {D : List Data} {Sq : List Sig}
    {Γq : List (Id × Ty)} {env' : Env} {m : Int} {e : Expr}
    (h : feval G O Pq m env' e = .Ok (.BoolV false)) : NF O G Pq D Sq Γq env' m e :=
  ⟨.bool h, fun _ _ => h⟩

theorem ftruth_propNot_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {a : Expr} (h : ftruthA A G O P n env (.PropNot a) = .Ok false) :
    ftruthA A G O P n env a = .Ok true := by
  rw [ftruthA] at h
  cases hb : ftruthA A G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

/-- A negated Boolean expression that fails is the negation of the expression, which fails. -/
theorem ftruth_not_of_propNot {O : Oracle} {P : Program} {n : Int} {env : Env} {a : Expr}
    (hb : Inox.Simplified.boolShaped 1000 a = true)
    (h : ftruth Gs O P n env (.PropNot a) = .Ok false) :
    ftruth Gs O P n env (.Not a) = .Ok false := by
  have ha := Inox.FMono.ftruth_bool (ftruth_propNot_false h)
    fun _ hv => Inox.Simplified.boolShaped_bool n env 1000 a hb hv
  exact Inox.FMono.ftruth_of_bool (by simp only [fevalA, feval_boolA, ha]; rfl)

/-- The propositions of `wpath e` have witnesses among those of `e`. -/
theorem wits_wpath {O : Oracle} {P : Program} {cg : Wits} {ω : List (Id × Id)} {env : Env} (e e' : Expr)
    (h : e' ∈ wpath e) : ∀ p ∈ wits Gs O P cg ω env e', p ∈ wits Gs O P cg ω env e := by
  revert h
  fun_induction wpath e
  next l r ih =>
    intro h p hp
    simp only [List.mem_cons] at h
    rw [wits]
    rcases h with rfl | h
    · exact hp
    · exact ih h p hp
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [wits, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [wits, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next => intro h; simp at h

theorem witKeys_wpath {cg : Wits} {ω : List (Id × Id)} (e e' : Expr)
    (h : e' ∈ wpath e) : ∀ k ∈ witKeys cg ω e', k ∈ witKeys cg ω e := by
  revert h
  fun_induction wpath e
  next l r ih =>
    intro h p hp
    simp only [List.mem_cons] at h
    rw [witKeys]
    rcases h with rfl | h
    · exact hp
    · exact ih h p hp
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next => intro h; simp at h

section Local
open Inox.Bridge (QH QF)
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
  {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding}

mutual
/-- The reading `QH` of an expression depends only on the values of its free variables. -/
theorem qh_local : ∀ {e : Expr}, QH G O P D S n Γ (.Env tys v1) e → Inox.Local.Agree e v1 v2 →
    QH G O P D S n Γ (.Env tys v2) e
  | _, .fnEq hT ha hb h, hag => .fnEq hT
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact ha)
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hb) h
  | _, .not h, hag => .not (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .and h, hag => .and fun e he => qh_local (h e he) (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz)
  | _, .or he h, hag => .or he (qh_local h (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz))
  | _, .impL h, hag => .impL (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .impR h, hag => .impR (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .assume hp h, hag => .assume
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hp)
      (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .assumeP hp h, hag => .assumeP
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp_all [occurs_free])]; exact hp)
      (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .iteT hc h, hag => .iteT (qh_local hc (hag.sub fun z hz => by simp [occurs_free, hz])) (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .iteF hc h, hag => .iteF (qf_local hc (hag.sub fun z hz => by simp [occurs_free, hz])) (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .eqT hT ha hb, hag => .eqT hT (qh_local ha (hag.sub fun z hz => by simp [occurs_free, hz])) (qh_local hb (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .eqF hT ha hb, hag => .eqF hT (qf_local ha (hag.sub fun z hz => by simp [occurs_free, hz])) (qf_local hb (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .fails hs hf ha h, hag => .fails hs hf (by
      rw [← Inox.FLocal.feval_list_congr _ fun a ha => Inox.FLocal.feval_local (hag.sub fun z hz => by
        rw [occurs_free]; exact Inox.Local.occurs_exprs_mem ha hz) _]; exact ha) h
  | _, .bool h, hag => .bool (by rw [← Inox.FLocal.feval_local hag]; exact h)
/-- The reading `QF` of an expression depends only on the values of its free variables. -/
theorem qf_local : ∀ {e : Expr}, QF G O P D S n Γ (.Env tys v1) e → Inox.Local.Agree e v1 v2 →
    QF G O P D S n Γ (.Env tys v2) e
  | _, .fnEq hT ha hb h, hag => .fnEq hT
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact ha)
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hb) h
  | _, .not h, hag => .not (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .and he h, hag => .and he (qf_local h (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz))
  | _, .or h, hag => .or fun e he => qf_local (h e he) (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz)
  | _, .imp ha hb, hag => .imp (qh_local ha (hag.sub fun z hz => by simp [occurs_free, hz]))
      (qf_local hb (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .assume hp h, hag => .assume
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hp)
      (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .assumeP hp h, hag => .assumeP
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp_all [occurs_free])]; exact hp)
      (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .iteT hc h, hag => .iteT (qh_local hc (hag.sub fun z hz => by simp [occurs_free, hz])) (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .iteF hc h, hag => .iteF (qf_local hc (hag.sub fun z hz => by simp [occurs_free, hz])) (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .neTF hT ha hb, hag => .neTF hT (qh_local ha (hag.sub fun z hz => by simp [occurs_free, hz])) (qf_local hb (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .neFT hT ha hb, hag => .neFT hT (qf_local ha (hag.sub fun z hz => by simp [occurs_free, hz])) (qh_local hb (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .called hs hf ha h, hag => .called hs hf (by
      rw [← Inox.FLocal.feval_list_congr _ fun a ha => Inox.FLocal.feval_local (hag.sub fun z hz => by
        rw [occurs_free]; exact Inox.Local.occurs_exprs_mem ha hz) _]; exact ha) h
  | _, .bool h, hag => .bool (by rw [← Inox.FLocal.feval_local hag]; exact h)
end

/-- `NF` depends only on the values of the free variables of the expression. -/
theorem nf_local {Pq : Program} {Sq : List Sig} {Γq : List (Id × Ty)} {m : Int} {e : Expr}
    (h : NF O G Pq D Sq Γq (.Env tys v1) m e) (hag : Inox.Local.Agree e v1 v2) :
    NF O G Pq D Sq Γq (.Env tys v2) m e :=
  ⟨qf_local h.1 hag, fun h1 h2 => by rw [← Inox.FLocal.feval_local hag]; exact h.2 h1 h2⟩

end Local

theorem lookup_app_stuck {bs l : List Binding} {z : Id} (h : lookup_var bs z = .Stuck) :
    lookup_var (bs ++ l) z = lookup_var l z := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨y, w⟩ := b
    rw [List.cons_append, lookup_var]
    rw [lookup_var] at h
    split
    · next hz => rw [dite_eq_left hz] at h; cases h
    · next hz => rw [dite_eq_right hz] at h; exact ih h

theorem lookup_stuck_of_bind {xs : List Id} {as : List Value} {bs : List Binding} {z : Id}
    (h : bind_all xs as = .Ok bs) (hz : z ∉ xs) : lookup_var bs z = .Stuck := by
  cases hl : lookup_var bs z with
  | Ok w => exact absurd (bind_all_lookup h hl).2.1 hz
  | Stuck => rfl
  | OutOfFuel => exact absurd hl (Inox.Equivalent.lookup_not_oof _ _)

/-- The free variable of what a variable of the input is lowered to. -/
theorem ctxVar_free {e : Expr} {y z : Id} (h : ctxVar e = some y) (hz : occurs_free z e = true) :
    z = y := by
  unfold ctxVar at h
  split at h
  · cases h; simpa [occurs_free] using hz
  · cases h; simpa [occurs_free] using hz
  · cases h

/-- What a variable of the input is lowered to evaluates where its variable has a value. -/
theorem ctxVar_bound {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {tys : List TypeBinding}
    {vs : List Binding} {e : Expr} {y : Id} {v : Value} (h : ctxVar e = some y)
    (he : fevalA A G O P n (.Env tys vs) e = .Ok v) : ∃ w, lookup_var vs y = .Ok w := by
  unfold ctxVar at h
  split at h
  · cases h; exact ⟨v, by simpa [fevalA, env_vars] using he⟩
  · cases h
    rw [fevalA] at he
    split at he
    · next a ha => exact ⟨a, by simpa [fevalA, env_vars] using ha⟩
    · cases he
    · cases he
  · cases h

/-- What `ctx` lowers a variable of the input to has a variable of the query. -/
theorem ctx_target {L : Link} {R : InputRead} {x : Id} {e : Expr} {k : LK}
    (h : L.ctx R x = some (e, k)) : ∃ y, ctxVar e = some y := by
  unfold Link.ctx at h
  split at h
  · next y T _ _ =>
    split at h
    · split at h
      · cases h; exact ⟨y, rfl⟩
      · obtain ⟨g, -, hg⟩ := Option.map_eq_some_iff.mp h
        cases hg
        exact ⟨y, rfl⟩
    · split at h
      · cases h; exact ⟨y, rfl⟩
      · split at h
        · cases h; exact ⟨y, rfl⟩
        · split at h
          · cases h; exact ⟨y, rfl⟩
          · have h' : L.ctxD R y T = (e, k) := Option.some.inj h
            refine ⟨y, ?_⟩
            have := ctxVar_ctxD L R y T
            rw [h'] at this
            exact this
  · cases h

/-- The value `w` of `v` where a binding binds `x` to it: the context of the binding
(`LetCtx.bind`) lowers the variables of its environment, where `v` is lowered soundly (`hVal`). -/
theorem envOk_bind {G : Graph} {O : Oracle} {P Pq : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {CT : DCodes} {B : Int} {vars : List Binding} {env' : Env}
    {c c' : LetCtx} {x : Id} {v : Expr} {w : Value}
    (hVal : ∀ e' k, lowersCheck S 1000 c.Γ v e' k = true → Has S.kinds Cd k w ∧
      ∃ v', VK S.cmap C k w v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m → feval G O Pq m env' e' = .Ok v')
    (hE : EnvOk G O Pq S.cmap C S.kinds Cd B c.Γ (.Env [] vars) env' CT)
    (hΔ : DeclV O P c.Δ vars) (hc : c.bind S x v = some c') :
    c'.top = false ∧ (∃ B', EnvOk G O Pq S.cmap C S.kinds Cd B' c'.Γ
      (env_bind (.Env [] vars) x w) env' CT) ∧ DeclV O P c'.Δ (.Binding x w :: vars) := by
  unfold LetCtx.bind at hc
  split at hc
  · next v' k _ =>
    split at hc
    · next hl =>
      cases hc
      obtain ⟨hh, u, hu, B', hB'⟩ := hVal v' k hl
      refine ⟨rfl, ⟨max B B', fun y e k' hy => ?_⟩, fun y T hy => ?_⟩
      · by_cases hyx : y = x
        · subst hyx
          simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨rfl, rfl⟩ := hy
          exact ⟨w, by simp [env_bind, env_vars, lookup_var], hh, u, hu,
            fun m hm => hB' m (le_trans (le_max_right _ _) hm)⟩
        · simp only [hyx, ite_false] at hy
          obtain ⟨a, h1, h2, u', h3, h4⟩ := hE y e k' hy
          exact ⟨a, by simpa [env_bind, env_vars, lookup_var, hyx] using h1, h2, u', h3,
            fun m hm => h4 m (le_trans (le_max_left _ _) hm)⟩
      · by_cases hyx : y = x
        · simp [hyx] at hy
        · simp only [hyx, ite_false] at hy
          obtain ⟨a, h1, h2⟩ := hΔ y T hy
          exact ⟨a, by simpa [lookup_var, hyx] using h1, h2⟩
    · cases hc
  · cases hc

theorem nestB_leaf : ∀ (k : Nat) (e : Expr), Inox.FMono.propForm (nestB k e) = Inox.FMono.propForm e
  | 0, e => by simp [nestB]
  | k + 1, e => by unfold nestB; split <;> rfl

section Nest
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

/-- A disjunction whose value is that of its operands after the first, as its last operand. -/
theorem orA_nest {a x : Expr} : ∀ {es : List Expr},
    fevalA A G O P n env x = feval_orA A G O P n env es →
    feval_orA A G O P n env [a, x] = feval_orA A G O P n env (a :: es) := by
  have hb : ∀ es : List Expr, ∀ v, feval_orA A G O P n env es = .Ok v → ∃ b, v = .BoolV b := by
    intro es
    induction es with
    | nil => intro v h; rw [feval_orA] at h; cases h; exact ⟨_, rfl⟩
    | cons e es ih =>
      intro v h
      rw [feval_orA] at h
      split at h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · exact ih v h
      · cases h
      · cases h
  intro es h
  have : feval_orA A G O P n env [x] = feval_orA A G O P n env es := by
    rw [feval_orA, feval_boolA, h, feval_orA]
    cases hr : feval_orA A G O P n env es with
    | Ok v => obtain ⟨b, rfl⟩ := hb es v hr; cases b <;> simp
    | Stuck => rfl
    | OutOfFuel => rfl
  conv => lhs; rw [feval_orA]
  conv => rhs; rw [feval_orA]
  rw [this]

/-- A conjunction whose value is that of its operands after the first, as its last operand. -/
theorem andA_nest {a x : Expr} : ∀ {es : List Expr},
    fevalA A G O P n env x = feval_andA A G O P n env es →
    feval_andA A G O P n env [a, x] = feval_andA A G O P n env (a :: es) := by
  have hb : ∀ es : List Expr, ∀ v, feval_andA A G O P n env es = .Ok v → ∃ b, v = .BoolV b := by
    intro es
    induction es with
    | nil => intro v h; rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
    | cons e es ih =>
      intro v h
      rw [feval_andA] at h
      split at h
      · split at h
        · exact ih v h
        · cases h; exact ⟨_, rfl⟩
      · cases h
      · cases h
  intro es h
  have : feval_andA A G O P n env [x] = feval_andA A G O P n env es := by
    rw [feval_andA, feval_boolA, h, feval_andA]
    cases hr : feval_andA A G O P n env es with
    | Ok v => obtain ⟨b, rfl⟩ := hb es v hr; cases b <;> simp
    | Stuck => rfl
    | OutOfFuel => rfl
  conv => lhs; rw [feval_andA]
  conv => rhs; rw [feval_andA]
  rw [this]

/-- Nesting the operands of the disjunctions and conjunctions of an expression keeps its value. -/
theorem nestB_eval : ∀ (k : Nat) (e : Expr),
    fevalA A G O P n env (nestB k e) = fevalA A G O P n env e
  | 0, e => by simp [nestB]
  | k + 1, e => by
    have ih := nestB_eval k
    unfold nestB
    split
    · next k' a b c es hk =>
      cases (Nat.succ.inj hk)
      have h := ih (.Or (b :: c :: es))
      rw [show fevalA A G O P n env (.Or (b :: c :: es)) = _ from by rw [fevalA]] at h
      rw [fevalA, fevalA, orA_nest h]
    · next k' a b c es hk =>
      cases (Nat.succ.inj hk)
      have h := ih (.And (b :: c :: es))
      rw [show fevalA A G O P n env (.And (b :: c :: es)) = _ from by rw [fevalA]] at h
      rw [fevalA, fevalA, andA_nest h]
    · next k' a hk =>
      cases (Nat.succ.inj hk)
      simp only [fevalA, feval_boolA, ih a]
    · rfl

end Nest

theorem nestB_truth {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} (k : Nat) (e : Expr) :
    ftruth G O P n env (nestB k e) = ftruth G O P n env e := by
  cases h : Inox.FMono.propForm e with
  | false => exact Inox.Subst.ftruth_leaf_eq ((nestB_leaf k e).trans h) h (nestB_eval k e)
  | true =>
    have : nestB k e = e := by
      cases k with
      | zero => simp [nestB]
      | succ k => unfold nestB; split <;> first | rfl | (simp [Inox.FMono.propForm] at h)
    rw [this]

section Sound

variable [ByResults] {G : Graph} {O : Oracle} {Ps Pq : Program} {S : LSig} {R : InputRead} {L : Link}
  {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)} {cg : Wits} {ω : List (Id × Id)} {C : Codes}
  {Cd : Vals} {B : Int} {env' : Env} {τok : TypGuards}
  {X : LK → Value → Value → Prop}
  (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF Ps)
  (hE : R.extEq = true → IsExt Ps)
  -- the codes of the function values that witness parameters are those of `cg`
  (hCg : WitsOk O Ps cg S.kinds Cd)
  -- the values of the sorts of `dsorts` are those of their datatypes
  (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
    O.has_type Ps E v (.ADTType s tps) = true → Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
  -- the typings of the parameters of quantifiers
  (hTk : TypGuardsOk G O Pq Ps S C Cd CT B env' τok)
  -- the lowering of Boolean expressions is sound
  (hLow : ∀ B Γ vars e e' fuel r, 0 ≤ fuel →
    EnvOk G O Pq S.cmap C S.kinds Cd B Γ (.Env [] vars) env' CT →
    lowersCheck S 1000 Γ e e' .prim = true → ftruth Gs O Ps fuel (.Env [] vars) e = .Ok r →
    ∃ B' : Int, ∀ m, B' ≤ m → feval G O Pq m env' e' = .Ok (.BoolV r))
  -- and so is that of the values of bindings
  (hVal : ∀ B Γ vars e e' k fuel w,
    EnvOk G O Pq S.cmap C S.kinds Cd B Γ (.Env [] vars) env' CT →
    lowersCheck S 1000 Γ e e' k = true → feval Gs O Ps fuel (.Env [] vars) e = .Ok w →
    Has S.kinds Cd k w ∧ ∃ v', VK S.cmap C k w v' CT ∧
      ∃ B' : Int, ∀ m, B' ≤ m → feval G O Pq m env' e' = .Ok v')
  -- the constants of lambdas read as calls have the values of the constants
  (hσ : ∀ e' m v, 1 ≤ m → feval G O Pq m env' (lamSubW L true e') = .Ok v →
    feval G O Pq m env' e' = .Ok v)
  -- the operands of extensional equalities
  (hOp : ∀ B Γ Δ vars a a' k f v, 0 ≤ f →
    EnvOk G O Pq S.cmap C S.kinds Cd B Γ (.Env [] vars) env' CT → DeclV O Ps Δ vars →
    fkE S R L true D Sq Γq Γ Δ a a' k = true → feval Gs O Ps f (.Env [] vars) a = .Ok v →
    ∃ v', RelO O Ps (kindTy R L) X k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' a' = .Ok v')
  -- the expressions that type check have type-checked values
  (hTy : ∀ B Γ Δ vars a U f v,
    EnvOk G O Pq S.cmap C S.kinds Cd B Γ (.Env [] vars) env' CT → DeclV O Ps Δ vars →
    opTyped R L Γ Δ a U = true → feval Gs O Ps f (.Env [] vars) a = .Ok v →
    CVal O Ps (erase U) v)
  (hX : R.extEq = true → ExtX O Ps Pq X)
  (hXS : R.extEq = true → ExtS O Ps Pq (RelO O Ps (kindTy R L) X))
  -- the declared types are those of the input
  (hP : R.program = Ps)
  -- the bodies of the functions that calls inline
  (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, Inox.Encoded.FunIn f tparams ps b Ps ∧
    ∀ ts, S.inlT f = some ts → ts = tparams)
  -- which the graph of the input doesn't answer
  (hGi : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none)
  -- where the functions of the query that say so, the applications of function values fail
  (hNf : ∀ f g, S.nf f = some g → Inox.Lowered.Evaluated.FailsOf G f g)
include hInl hGi hNf hP hO hEC hTW hE hCg hDK hTk hLow hVal hσ hOp hTy hX hXS

/-- The lowering of negated quantifiers over propositions is sound. -/
theorem falseQ_sound :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (vars : List Binding)
      (e b' : Expr) (fuel : Int), 0 ≤ fuel → EnvOk G O Pq S.cmap C S.kinds Cd B Γ (.Env [] vars) env' CT →
      DeclV O Ps Δ vars → falseQ S R L D Sq Γq τok cg ω n Γ Δ e b' = true →
      ftruth Gs O Ps fuel (.Env [] vars) e = .Ok false →
      (∀ p ∈ wits Gs O Ps cg ω (.Env [] vars) e, WitL S.cmap C env' p cg ω CT (witInst S cg.dk)) →
      KeysIn CT cg (witKeys cg ω e) →
      ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m b'
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, Γ, Δ, vars, e, b', fuel, h0, hEo, hΔ, h, he, hw, hK => by
    -- what the base check lowers
    have hFB : ∀ B Γ vars, EnvOk G O Pq S.cmap C S.kinds Cd B Γ (.Env [] vars) env' CT →
        ∀ a a', falseB S L Γ a a' = true →
        ftruthA (asmC Gs O Ps) Gs O Ps fuel (.Env [] vars) a = .Ok false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m a' := by
      intro B Γ vars hEo a a' ha hh
      simp only [falseB, Bool.or_eq_true] at ha
      have hlow : ∃ a0, lowersCheck S 1000 Γ a0 (lamSubW L true a') .prim = true ∧
          ftruth Gs O Ps fuel (.Env [] vars) a0 = .Ok false := by
        rcases ha with (ha | ha) | ha
        · exact ⟨a, ha, hh⟩
        · exact ⟨_, (Bool.and_eq_true_iff.mp ha).2, (nestB_truth 100 a).trans hh⟩
        · split at ha
          · next p =>
            simp only [Bool.and_eq_true] at ha
            exact ⟨.Not p, ha.2, ftruth_not_of_propNot ha.1 hh⟩
          · cases ha
      obtain ⟨a0, ha0, hh0⟩ := hlow
      obtain ⟨B', hB'⟩ := hLow _ Γ _ a0 (lamSubW L true a') fuel false h0 hEo ha0 hh0
      exact ⟨max B' 1, fun m hm =>
        nf_of_false (hσ _ _ _ (by omega) (hB' m (le_trans (le_max_left _ _) hm)))⟩
    unfold falseQ at h
    simp only [Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · -- a Boolean expression
      exact hFB _ _ _ hEo e b' h he
    · -- a quantifier, at the witnesses of its parameters
      split at h
      · next ps body =>
        obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
        obtain ⟨hb, tys, vars', bs, htv, hbs, hx⟩ := finst_ok hi
        simp only [Env.Env.injEq] at htv
        obtain ⟨rfl, rfl⟩ := htv
        simp only [wits, List.mem_append] at hw
        have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simp [capture, env_types]) hEo hp hbs (fun p hp' => hw p (.inl hp'))
          (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
        have hΔ' : DeclV O Ps (declTy R.program (declParams ps) Δ) (append_env bs vars) := by
          rw [hP]; exact declV_params hO hTW hΔ (by simp [capture, env_types]) hp hbs
        rw [hx] at hb hw
        exact falseQ_sound n _ _ _ body b' Nw hNw hE' hΔ' h hb
          (fun p hp' => hw p (.inr (.inr hp')))
          (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
      · cases h
    · -- an implication from `true`
      split at h
      · next b'' =>
        obtain ⟨N, hN⟩ := falseQ_sound n Γ Δ vars e b'' fuel h0 hEo hΔ h
          he hw (by simpa [witKeys] using hK)
        exact ⟨N, fun m hm => ⟨.imp (.bool (by rw [fevalA])) (hN m hm).1,
          fun hf hs => feval_implies_true ((hN m hm).2 (by simpa [hasFnEq] using hf)
            (evalShape_impliesN hs))⟩⟩
      · -- a disjunction with where the quantifier has no value
        next b'' ms =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨h, hf⟩, hs⟩, hm⟩ := h
        obtain ⟨N, hN⟩ := falseQ_sound n Γ Δ vars e b'' fuel h0 hEo hΔ h he hw hK
        have hb : Inox.Lowered.Evaluated.Evs (asmC G O Pq) G O Pq env' b'' (.BoolV false) :=
          ⟨N, fun m hm => (hN m hm).2 hf hs⟩
        obtain ⟨v, hev, -⟩ := Inox.Closures.ftruth_vt he
        have hA := heldAssumes_okT hInl hGi rfl hEo hev
        have hlowq : ∀ q, ((heldAssumes S Γ e).any fun (Γ', p) =>
            lowersCheck S 1000 Γ' p (lamSubW L true q) .prim) = true →
            Inox.Lowered.Evaluated.Evs (asmC G O Pq) G O Pq env' q (.BoolV true) := by
          intro q hq
          obtain ⟨⟨Γ', p⟩, hp, hl⟩ := List.any_eq_true.mp hq
          obtain ⟨⟨tys0, vars0⟩, f0, hty0, hE0, hf0⟩ := hA _ hp
          obtain rfl : tys0 = [] := hty0
          obtain ⟨B', hB'⟩ := hLow _ _ _ p (lamSubW L true q) (max f0 0) true (le_max_right _ _)
            hE0 hl (Inox.FMono.ftruth_of_bool
              ((Inox.FMono.feval_mono_all hO (le_max_left f0 0) _ _).ok hf0))
          exact ⟨max B' 1, fun m hm =>
            hσ _ _ _ (by omega) (hB' m (le_trans (le_max_left _ _) hm))⟩
        split at hm
        · next hor =>
          obtain ⟨N', hN'⟩ := noFailQ_false (D := D) (Sq := Sq) (Γ := Γq) hO hlowq hNf hb
            (fun _ h => absurd h List.not_mem_nil) hm
          refine ⟨max N N', fun m hm => ⟨.or fun a ha => ?_, fun hf' => ?_⟩⟩
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact (hN m (by omega)).1
            · cases hN' m (by omega) with
              | or h => exact h a ha
              | bool h => exact .bool (feval_or_mem (by simpa only [fevalA] using h) a ha)
          · exfalso
            simp only [hasFnEq] at hf' hor
            rw [List.any_eq_true] at hor
            rw [List.any_eq_false] at hf'
            obtain ⟨⟨a, _⟩, -, ha⟩ := hor
            exact hf' ⟨a, .tail _ ‹_›⟩ (List.mem_attach _ _) ha
        · obtain ⟨N', hN'⟩ := Inox.Lowered.Evaluated.noFail_false (P := Pq) (env := env') hO
            hlowq hNf hb (fun _ h => absurd h List.not_mem_nil) hm
          refine ⟨max N N', fun m hm => ?_⟩
          have h2 := hN' m (by omega)
          have : feval G O Pq m env' (.Or (b'' :: ms)) = .Ok (.BoolV false) := by
            simp only [fevalA] at h2 ⊢
            rw [feval_orA, Inox.Lowered.Evaluated.bool_ok.mpr ((hN m (by omega)).2 hf hs)]
            simpa using h2
          exact nf_of_false this
      · cases h
    · -- a quantifier whose guard is the typings of its parameters
      split at h
      · next ps body τ b'' =>
        obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
        obtain ⟨hb, tys, vars', bs, htv, hbs, hx⟩ := finst_ok hi
        simp only [Env.Env.injEq] at htv
        obtain ⟨rfl, rfl⟩ := htv
        simp only [wits, List.mem_append] at hw
        have hE0 : env_types (capture (.Env [] vars) (.Forall ps (.BooleanLiteral true))) = [] := by
          simp [capture, env_types]
        have hKo : KeysIn CT cg (keysOf cg ω ps) :=
          hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk
        obtain ⟨Γ', hΓ, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true] at h
        have hE' : EnvOk G O Pq S.cmap C S.kinds Cd B Γ' (.Env [] (append_env bs vars)) env' CT := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
          rcases hΓ with rfl | rfl
          · exact envOk_wctx hO hTW hCg hE0 hEo hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of hKo)
          · exact envOk_wctxD hO hTW hCg hDK hE0 hEo hp hbs (fun p hp' => hw p (.inl hp'))
              (fnKeys_of hKo)
        obtain ⟨B', hm⟩ := typedGuardsOk_true hO hTW hTk h.1 hE0 hp hbs hE'
        have hΔ' : DeclV O Ps (declTy R.program (declParams ps) Δ) (append_env bs vars) := by
          rw [hP]; exact declV_params hO hTW hΔ hE0 hp hbs
        rw [hx] at hb hw
        obtain ⟨N, hN⟩ := falseQ_sound n _ _ _ body b'' Nw hNw hE' hΔ' h.2 hb
          (fun p hp' => hw p (.inr (.inr hp')))
          (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
        refine ⟨max B' N, fun m hle => ?_⟩
        have hτ := Inox.Lowered.eval_bool_ok (hm m (by omega))
        have hb' := hN m (by omega)
        refine ⟨.imp (.bool hτ) hb'.1, fun hf hs => ?_⟩
        simp only [hasFnEq, Bool.or_eq_false_iff] at hf
        exact feval_implies_ok hτ (hb'.2 hf.2 (evalShape_impliesN hs))
      · cases h
    · -- a proposition
      -- a context and its environment: the lowering of its variables, their declared types, and
      -- outside bindings those of the proposition
      let Inv : LetCtx → Env → Prop := fun c E => ∃ vs, E = .Env [] vs ∧
        (∃ B', EnvOk G O Pq S.cmap C S.kinds Cd B' c.Γ (.Env [] vs) env' CT) ∧
        DeclV O Ps c.Δ vs ∧ (c.top = true → vs = vars)
      have hB : ∀ c E, Inv c E → ∀ fuel, 0 ≤ fuel → ∀ a a',
          lowersCheck S 1000 c.Γ a (lamSubW L true a') .prim = true →
          ftruthA (asmC Gs O Ps) Gs O Ps fuel E a = .Ok true →
          ∃ N, ∀ m, N ≤ m → feval G O Pq m env' a' = .Ok (.BoolV true) := by
        rintro c _ ⟨vs, rfl, ⟨B1, hE1⟩, -⟩ fuel h0 a a' ha hh
        obtain ⟨B', hB'⟩ := hLow _ _ _ a (lamSubW L true a') fuel true h0 hE1 ha hh
        exact ⟨max B' 1, fun m hm => hσ _ _ _ (by omega) (hB' m (le_trans (le_max_left _ _) hm))⟩
      exact (plow_sound (Rel := RelO O Ps (kindTy R L) X) (D := D) (Sq := Sq) (Γq := Γq)
        (X := letCtx S D Sq Γq) (Inv := Inv)
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ a a' k hk v hv => by
          subst hE1
          have hk := Bool.and_eq_true_iff.mp (hk.elim id id)
          exact fkR_relK hO hTW hEC (hE hk.1)
            (fun a v h hv => hTy B1 c.Γ c.Δ vs a _ fuel v hE2 hD h hv)
            (fun a v h hv => hOp B1 c.Γ c.Δ vs a a' k fuel v h0 hE2 hD h hv) hk.2 hv)
        (fun c E hI => hB c E hI fuel h0)
        (fun c E hI a a' ha hh => by
          obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
          exact hB c E hI (max m 0) (le_max_right _ _) a a' ha
            ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
        (fun _ k v w v' w' a b a' b' m hf _ hv hw h ha hb =>
          have hf := Bool.and_eq_true_iff.mp hf
          extP_kind (L := L) hO hTW hEC (hE hf.1) (hX hf.1) (fkR_kind hf.2) hv hw h ha hb)
        (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb =>
          have hf := Bool.and_eq_true_iff.mp hf
          extN_kind hO hTW hEC (hE hf.1) (hX hf.1) (fkR_kind hf.2)
            (fkR_kind (Bool.and_eq_true_iff.mp hf').2) hc hv hw h ha hb)
        (fun _ _ h => by cases h)
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _, ht⟩ a a' ha hh => by
          subst hE1
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at ha
          rcases ha with ha | ⟨⟨hct, a0, ha0, hae⟩, ha⟩
          · exact hFB _ _ _ hE2 a a' ha hh
          · obtain rfl := exprEq_eq _ _ _ hae
            obtain rfl := ht hct
            exact falseQ_sound n Γ Δ _ _ a' fuel h0 hEo hΔ ha hh
              (fun p hp => hw p (wits_wpath _ _ ha0 p hp))
              (hK.mono (witKeys_wpath _ _ ha0))) hO
        (fun _ _ _ _ _ _ _ _ _ _ hf hv hs =>
          (hXS (Bool.and_eq_true_iff.mp (hf.elim id id)).1).mem _ _ _ _ _ _ _ hv hs)
        (fun _ _ _ _ _ _ _ _ _ _ _ hf h1 h2 =>
          (hXS (Bool.and_eq_true_iff.mp (hf.elim id id)).1).sub _ _ _ _ _ _ _ _ h1 h2)
        Inox.FLocal.asmC_local (fun _ h => by cases h)
        (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ hc hw => by
          subst hE1
          obtain ⟨h1, h2, h3⟩ := envOk_bind
            (fun e' k hl => hVal B1 c.Γ vs v e' k fuel w hE2 hl hw) hE2 hD hc
          exact ⟨_, rfl, h2, h3, fun h => by rw [h1] at h; cases h⟩)
        (fun _ h => Inox.Bridge.boolTyE_iff.mp h) 1000 ⟨Γ, Δ, true⟩ _ ⟨vars, rfl, ⟨B, hEo⟩, hΔ, fun _ => rfl⟩).2.1 e b' h he

end Sound

end Inox.Joined
