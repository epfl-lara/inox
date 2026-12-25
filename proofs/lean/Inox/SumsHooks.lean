module

public import Inox.ValueChecksHooks
public import Inox.TypeParams
public import Inox.Sums
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Sums of the encodings of values

The hooks of `value_rel` (`QHooks`) for `SumsQ`: the encodings of the values of the types of
functions that return bags whose keys the encoding drops where their multiplicity is 0 (`dropsAt`)
give each key of these bags a positive multiplicity (`Sums`). The encodings of the closures of these
call the function that drops the keys on their bodies: `encLamBody` for a pure lambda, and what
`QLS` asks of the entries of the certificate for the others. `QHooks.and` and `QHooks.ofQL` put
these hooks together with others.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- Where `dropsAt` takes the erasure of `T`, `Sums` of the encoding `v'` at it, under every sound
oracle. -/
def SumsQ (P : Program) (N : Names) (S : Sig) (T : Ty) (v' : Value) : Prop :=
  dropsAt N S (erase T) = true → ∀ O' : Oracle, O'.Sound → Sums O' P N (erase T) v'

/-- What the encoded closures of the entries of lambdas give `SumsQ`: where the body of the entry is
of a type that `dropsAt` takes under instances that `instances_ok` accepts, the encoded body is a
call of the function that drops keys. -/
def QLS (O : Oracle) (Pi : Program) (N : Names) (S : Sig) (ps : List Param) (b : Expr)
    (ctx : List Param) (tys : List TypeBinding) (_ps' : List Param) (b' : Expr)
    (_tys' : List TypeBinding) : Prop :=
  ∀ gt0 ts U, instances_ok Pi gt0 gt0 = true →
    type_of Pi gt0 (env_subst O tys) (append_params (zip_params (param_ids ps)
      (erase_all (subst_types (env_subst O tys) (param_types ps)))) (entryCtx O tys ctx)) b = some U →
    dropsAt N S (.FunctionType ts U) = true →
    ∃ d A args, S.drop = some d ∧ U = .BagType A ∧ b' = .UninterpretedCall d [encTy N A] args

theorem dropsAt_fn {N : Names} {S : Sig} {ts : List Ty} {u : Ty}
    (h : dropsAt N S (.FunctionType ts u) = true) :
    ∃ A d, u = .BagType A ∧ S.drop = some d ∧ S.dropTys (encTy N A) = true := by
  cases u <;> simp only [dropsAt, Bool.false_eq_true] at h
  rename_i A
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨d, hd⟩, ht⟩, -⟩ := h
  exact ⟨A, d, rfl, hd, ht⟩

theorem dropsAt_noBag {N : Names} {S : Sig} {ts : List Ty} {A : Ty}
    (h : dropsAt N S (.FunctionType ts (.BagType A)) = true) : noBag N A = true := by
  simp only [dropsAt, Bool.and_eq_true] at h
  exact h.2

theorem dropsAt_fn_ts {N : Names} {S : Sig} {ts ts' : List Ty} {u : Ty} :
    dropsAt N S (.FunctionType ts u) = dropsAt N S (.FunctionType ts' u) := by
  cases u <;> rfl

/-- Whether `b'` calls the function that drops keys. -/
def isDropCall (S : Sig) : Expr → Bool
  | .UninterpretedCall d _ _ => S.drop == some d
  | _ => false

theorem isDropCall_sound {S : Sig} {b' : Expr} (h : isDropCall S b' = true) :
    ∃ d tps args, S.drop = some d ∧ b' = .UninterpretedCall d tps args := by
  cases b' <;> simp only [isDropCall, Bool.false_eq_true, beq_iff_eq] at h
  exact ⟨_, _, _, h, rfl⟩

/-- Whether `b'` calls the function that drops keys at the encoding of the type of the elements of the bags `U`. -/
def isDropCallAt (N : Names) (S : Sig) (U : Ty) : Expr → Bool
  | .UninterpretedCall d [T] _ => S.drop == some d && (match U with
    | .BagType A => Inox.Input.tyEq T (encTy N A)
    | _ => false)
  | _ => false

theorem isDropCallAt_sound {N : Names} {S : Sig} {A : Ty} {b' : Expr} (h : isDropCallAt N S (.BagType A) b' = true) :
    ∃ d args, S.drop = some d ∧ b' = .UninterpretedCall d [encTy N A] args := by
  unfold isDropCallAt at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [Inox.Input.tyEq_eq h.2]
    exact ⟨_, _, h.1, rfl⟩
  · cases h

/-- Whether the encoded body `b'` of a lambda whose body is of the type `U` calls the function that
drops keys, at the encoding of the type of the elements, where `dropsAt` takes the type of the lambda. -/
def dropBodyOk (N : Names) (S : Sig) (U : Ty) (b' : Expr) : Bool :=
  isDropCallAt N S U b' || !dropsAt N S (.FunctionType [] U)

theorem dropBodyOk_sound {N : Names} {S : Sig} {U : Ty} {b' : Expr} {ts : List Ty}
    (h : dropBodyOk N S U b' = true) (hd : dropsAt N S (.FunctionType ts U) = true) :
    ∃ d A args, S.drop = some d ∧ U = .BagType A ∧ b' = .UninterpretedCall d [encTy N A] args := by
  obtain ⟨A, -, rfl, -⟩ := dropsAt_fn hd
  simp only [dropBodyOk, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · obtain ⟨d, args, h1, h2⟩ := isDropCallAt_sound h
    exact ⟨d, A, args, h1, rfl, h2⟩
  · rw [dropsAt_fn_ts (ts' := [])] at hd
    rw [hd] at h; cases h

/-- Whether a lambda whose body is of the type `U0`, which may mention type parameters, has closures of
no type that `dropsAt` takes, at any substitution of its type parameters. -/
def noDropPoly (N : Names) (S : Sig) (U0 : Ty) : Bool :=
  S.drop.isNone || match U0 with
    | .BagType A => noTP A && !S.dropTys (encTy N (erase (subst_type [] A)))
    | .TypeParameter _ | .RefinementType _ _ _ => false
    | _ => true

theorem noDropPoly_subst {N : Names} {S : Sig} {U0 : Ty} (h : noDropPoly N S U0 = true)
    (σ : List Param) (ts : List Ty) : dropsAt N S (.FunctionType ts (erase (subst_type σ U0))) = false := by
  simp only [noDropPoly, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  rcases h with h | h
  · cases hU : erase (subst_type σ U0) <;> simp [dropsAt, h]
  · cases U0 <;> simp only [Bool.false_eq_true] at h <;>
      simp only [subst_type, erase, dropsAt]
    rename_i A
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [subst_type_noTP σ [] A h.1, h.2, Bool.and_false, Bool.false_and]

/-- Whether the encoded body `b'` of a lambda whose body has the type `U0` at the substitution `[]` calls the function that
drops keys at the encoding of the type of the elements of the bags `U0`, where these mention no type parameters. -/
def dropPolyOk (N : Names) (S : Sig) (U0 : Ty) (b' : Expr) : Bool :=
  match U0 with
  | .BagType A => noTP A && isDropCallAt N S (.BagType (erase (subst_type [] A))) b'
  | _ => false

theorem dropPolyOk_subst {N : Names} {S : Sig} {U0 : Ty} {b' : Expr} (h : dropPolyOk N S U0 b' = true)
    (σ : List Param) : isDropCallAt N S (erase (subst_type σ U0)) b' = true := by
  cases U0 <;> simp only [dropPolyOk, Bool.false_eq_true] at h
  rename_i A
  simp only [Bool.and_eq_true] at h
  simp only [subst_type, erase]
  rw [subst_type_noTP σ [] A h.1]
  exact h.2

/-- The encoding of the body of a lambda of a type of bags of elements of a type of `dropTys` is a
call of the function that drops keys. -/
theorem encLamBody_drop {N : Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub ctx : List Param}
    {b : Expr} {A : Ty} {d : Id} (ht : type_of P gt sub ctx b = some (.BagType A)) (hd : K.drop = some d)
    (hT : K.dropTys (encTy N (K.elemTy A)) = true) (hn : noBag N (K.elemTy A) = true) :
    ∃ args, encLamBody N K P gt sub ctx b = .UninterpretedCall d [encTy N (K.elemTy A)] args := by
  unfold encLamBody
  rw [ht]
  simp only [hd, hT, hn, Bool.and_self, ite_true]
  exact ⟨_, rfl⟩

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {K : EncCfg} {fs : List FunDef}
  {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality}
  {ft : FunctionTypes} {gt : List Inst} {L : List LambdaEntry}

/-- Hooks for two properties of the encodings, with the same property of the encoded entries, give
hooks for both. -/
theorem QHooks.and {Q1 Q2 : Ty → Value → Prop}
    {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (h1 : QHooks O P N R E T0 S K fs cs ss is' eqv ft gt L Q1 QL)
    (h2 : QHooks O P N R E T0 S K fs cs ss is' eqv ft gt L Q2 QL) :
    QHooks O P N R E T0 S K fs cs ss is' eqv ft gt L (fun t v => Q1 t v ∧ Q2 t v) QL where
  base t v v' hb hc hr := ⟨h1.base t v v' hb hc hr, h2.base t v v' hb hc hr⟩
  tuple ts xs xs' hc hr hq :=
    ⟨h1.tuple ts xs xs' hc hr fun p hp => (hq p hp).1, h2.tuple ts xs xs' hc hr fun p hp => (hq p hp).2⟩
  adt s tps c vtps xs fts tps' xs' hf hc hr hq :=
    ⟨h1.adt s tps c vtps xs fts tps' xs' hf hc hr fun p hp => (hq p hp).1,
      h2.adt s tps c vtps xs fts tps' xs' hf hc hr fun p hp => (hq p hp).2⟩
  set u t xs t' xs' hc hr hq :=
    ⟨h1.set u t xs t' xs' hc hr fun x hx => (hq x hx).1, h2.set u t xs t' xs' hc hr fun x hx => (hq x hx).2⟩
  bag u t xs ys hc he hr :=
    ⟨h1.bag u t xs ys hc (entriesRel_mono he fun _ _ _ h => h.1) hr,
      h2.bag u t xs ys hc (entriesRel_mono he fun _ _ _ h => h.2) hr⟩
  map k w kt vt xs d kt' vt' xs' d' hc hr hq hd :=
    ⟨h1.map k w kt vt xs d kt' vt' xs' d' hc hr (fun a b h => ⟨(hq a b h).1.1, (hq a b h).2.1⟩) hd.1,
      h2.map k w kt vt xs d kt' vt' xs' d' hc hr (fun a b h => ⟨(hq a b h).1.2, (hq a b h).2.2⟩) hd.2⟩
  refine x u p v' h := ⟨h1.refine x u p v' h.1, h2.refine x u p v' h.2⟩
  closure ts u ps b tys vars c ps' b' tys' vars' hc hb hct hty hr hq hf hcase :=
    ⟨h1.closure ts u ps b tys vars c ps' b' tys' vars' hc hb hct hty hr
        (fun x v t h1 h2 => (hq x v t h1 h2).imp fun _ h => ⟨h.1, h.2.1⟩) hf hcase,
      h2.closure ts u ps b tys vars c ps' b' tys' vars' hc hb hct hty hr
        (fun x v t h1 h2 => (hq x v t h1 h2).imp fun _ h => ⟨h.1, h.2.2⟩) hf hcase⟩

/-- Hooks for a property of the encoded entries give hooks for a stronger one. -/
theorem QHooks.ofQL {Q : Ty → Value → Prop}
    {QL1 QL2 : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (h : QHooks O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL1)
    (hm : ∀ ps b ctx tys ps' b' tys', QL2 ps b ctx tys ps' b' tys' → QL1 ps b ctx tys ps' b' tys') :
    QHooks O P N R E T0 S K fs cs ss is' eqv ft gt L Q QL2 where
  base := h.base
  tuple := h.tuple
  adt := h.adt
  set := h.set
  bag := h.bag
  map := h.map
  refine := h.refine
  closure ts u ps b tys vars c ps' b' tys' vars' hc hb hct hty hr hq hf hcase :=
    h.closure ts u ps b tys vars c ps' b' tys' vars' hc hb hct hty hr hq hf
      (hcase.imp id fun ⟨hd, ctx, hm', hd', hc', hq'⟩ => ⟨hd, ctx, hm', hd', hc', hm _ _ _ _ _ _ _ hq'⟩)

/-- **The hooks for `SumsQ`**, where the encoded program interprets the function that drops keys as
`DropOnly` asks, and the encoder calls it where the signature drops keys. -/
theorem qHooksS (hN : N.Distinct) (hD : ∀ d, S.drop = some d → ∃ w, DropOnly N w d S.dropTys P)
    (hres : ∀ d, S.drop = some d → ∀ T, S.dropTys T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ d, S.drop = some d → ∀ Y, S.dropTys (.ADTType N.wbag [Y]) = true → S.dropTys Y = true)
    (hKd : K.drop = S.drop)
    (hKt : ∀ d, S.drop = some d → ∀ T, K.dropTys T = S.dropTys T) (hKe : ∀ t, K.elemTy t = erase t)
    (hgt : instances_ok (Pin fs cs ss is' eqv ft) gt gt = true) :
    QHooks O P N R E T0 S K fs cs ss is' eqv ft gt L (SumsQ P N S)
      (QLS O (Pin fs cs ss is' eqv ft) N S) where
  base t v v' hb _ _ hd := by
    cases t <;> simp_all [base_value, dropsAt, erase]
  tuple _ _ _ _ _ _ hd := by simp [erase, dropsAt] at hd
  adt _ _ _ _ _ _ _ _ _ _ _ _ hd := by simp [erase, dropsAt] at hd
  set _ _ _ _ _ _ _ _ hd := by simp [erase, dropsAt] at hd
  bag _ _ _ _ _ _ _ hd := by simp [erase, dropsAt] at hd
  map _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd := by simp [erase, dropsAt] at hd
  refine _ _ _ _ h := h
  closure ts u ps b tys vars c ps' b' tys' vars' _ _ _ hty _ _ _ hcase := by
    intro hd O' hO'
    simp only [erase] at hd ⊢
    obtain ⟨A, d, hu, hdd, hdt⟩ := dropsAt_fn hd
    have htb : type_of (Pin fs cs ss is' eqv ft) gt (env_subst O tys) (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O tys) (param_types ps)))) c) b = some (erase u) := by
      simp only [is_type] at hty
      split at hty
      · rename_i t ht; rw [ht]; simp only [decide_eq_true_eq] at hty; rw [hty]
      · cases hty
    have hA : erase A = A := by
      have := Inox.Semantics.erase_erase u
      rw [hu] at this
      simpa [erase] using this
    obtain ⟨d', args, hd', rfl⟩ : ∃ d' args, S.drop = some d' ∧
        b' = .UninterpretedCall d' [encTy N A] args := by
      rcases hcase with ⟨-, -, -, -, -, -, -, rfl⟩ | ⟨-, ctx, -, -, rfl, hq⟩
      · rw [hu] at htb
        obtain ⟨args, he⟩ := encLamBody_drop (N := N) htb (hKd.trans hdd)
          (by rw [hKt d hdd, hKe, hA]; exact hdt) (by rw [hKe, hA]; exact dropsAt_noBag (hu ▸ hd))
        rw [hKe, hA] at he
        exact ⟨d, args, hdd, he⟩
      · obtain ⟨d', A', args, h1, h2, h3⟩ := hq gt (erase_all ts) (erase u) hgt htb hd
        rw [hu] at h2
        cases h2
        exact ⟨d', args, h1, h3⟩
    obtain ⟨w, hw⟩ := hD d' hd'
    rw [hu]
    exact sums_drop_closure hO' hN hw (hres d' hd') (hcl d' hd') hdt

end

end Inox.Encoded
