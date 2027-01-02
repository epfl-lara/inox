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

/-- The encoded bodies `b'` of lambdas whose bodies are of the type `U` that `dropsAt` takes: calls of the function that
drops keys, at the encoding of the type of the elements, for bags, and tuples whose components at the bags that the
encoder rebuilds are such calls (`DropComp`), for tuples. -/
def DropBody (N : Names) (S : Sig) (U : Ty) (b' : Expr) : Prop :=
  ∃ d, S.drop = some d ∧
    ((∃ A args, U = .BagType A ∧ b' = .UninterpretedCall d [encTy N A] args) ∨
      (∃ us cs, U = .TupleType us ∧ b' = .Tuple cs ∧ Pairs (DropComp d) cs (us.map (rebuildT N S.dropTys))))

/-- What the encoded closures of the entries of lambdas give `SumsQ`: where the body of the entry is
of a type that `dropsAt` takes under instances that `instances_ok` accepts, the encoded body is of `DropBody`. -/
def QLS (O : Oracle) (Pi : Program) (N : Names) (S : Sig) (ps : List Param) (b : Expr)
    (ctx : List Param) (tys : List TypeBinding) (_ps' : List Param) (b' : Expr)
    (_tys' : List TypeBinding) : Prop :=
  ∀ gt0 ts U, instances_ok Pi gt0 gt0 = true →
    type_of Pi gt0 (env_subst O tys) (append_params (zip_params (param_ids ps)
      (erase_all (subst_types (env_subst O tys) (param_types ps)))) (entryCtx O tys ctx)) b = some U →
    dropsAt N S (.FunctionType ts U) = true → DropBody N S U b'

/-- The results of the types of functions that `dropsAt` takes: bags of elements at whose encoding the signature drops
keys, or tuples that the encoder rebuilds. -/
theorem dropsAt_fn {N : Names} {S : Sig} {ts : List Ty} {u : Ty}
    (h : dropsAt N S (.FunctionType ts u) = true) :
    (∃ A d, u = .BagType A ∧ S.drop = some d ∧ S.dropTys (encTy N A) = true) ∨
      (∃ us d, u = .TupleType us ∧ S.drop = some d ∧ dropTuple N S.dropTys us = true) := by
  cases u <;> simp only [dropsAt, Bool.false_eq_true] at h
  · rename_i us
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨d, hd⟩, ht⟩ := h
    exact .inr ⟨us, d, rfl, hd, ht⟩
  · rename_i A
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨d, hd⟩, ht⟩, -⟩ := h
    exact .inl ⟨A, d, rfl, hd, ht⟩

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

/-- Whether the components `cs` of an encoded tuple call the function `d` that drops keys where `Ts` asks
(`DropComp`). -/
def dropCompsOk (d : Id) : List Expr → List (Option Ty) → Bool
  | [], [] => true
  | _ :: cs, none :: Ts => dropCompsOk d cs Ts
  | .UninterpretedCall d' [T] _ :: cs, some A :: Ts => d' == d && Inox.Input.tyEq T A && dropCompsOk d cs Ts
  | _, _ => false

theorem dropCompsOk_sound {d : Id} : ∀ {cs : List Expr} {Ts : List (Option Ty)}, dropCompsOk d cs Ts = true →
    Pairs (DropComp d) cs Ts
  | [], [], _ => .nil
  | _ :: _, none :: _, h => by
    simp only [dropCompsOk] at h
    exact .cons (fun _ h => by cases h) (dropCompsOk_sound h)
  | .UninterpretedCall d' [T] _ :: _, some A :: _, h => by
    simp only [dropCompsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hT⟩, h⟩ := h
    refine .cons ?_ (dropCompsOk_sound h)
    rintro _ ⟨⟩
    rw [Inox.Input.tyEq_eq hT]
    exact ⟨_, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [dropCompsOk] at h
  | .UninterpretedCall _ [] _ :: _, some _ :: _, h | .UninterpretedCall _ (_ :: _ :: _) _ :: _, some _ :: _, h => by
    simp [dropCompsOk] at h

theorem dropCompsOk_of_pairs {d : Id} : ∀ {cs : List Expr} {Ts : List (Option Ty)}, Pairs (DropComp d) cs Ts →
    dropCompsOk d cs Ts = true
  | [], [], .nil => rfl
  | _ :: _, none :: _, .cons _ t => by simp only [dropCompsOk]; exact dropCompsOk_of_pairs t
  | _ :: _, some A :: _, .cons h t => by
    obtain ⟨args, rfl⟩ := h A rfl
    simp only [dropCompsOk, beq_self_eq_true, Inox.Input.tyEq, tyBeq_refl, Bool.true_and]
    exact dropCompsOk_of_pairs t

/-- Whether `b'` is of `DropBody` at `U`, where `U` is of bags or of tuples. -/
def isDropCallAt (N : Names) (S : Sig) (U : Ty) (b' : Expr) : Bool :=
  match b', U with
  | .UninterpretedCall d [T] _, .BagType A => S.drop == some d && Inox.Input.tyEq T (encTy N A)
  | .Tuple cs, .TupleType us => match S.drop with
    | some d => dropCompsOk d cs (us.map (rebuildT N S.dropTys))
    | none => false
  | _, _ => false

theorem isDropCallAt_sound {N : Names} {S : Sig} {U : Ty} {b' : Expr} (h : isDropCallAt N S U b' = true) :
    DropBody N S U b' := by
  unfold isDropCallAt at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [Inox.Input.tyEq_eq h.2]
    exact ⟨_, h.1, .inl ⟨_, _, rfl, rfl⟩⟩
  · split at h
    · rename_i d hd
      exact ⟨d, hd, .inr ⟨_, _, rfl, rfl, dropCompsOk_sound h⟩⟩
    · cases h
  · cases h

/-- Whether the encoded body `b'` of a lambda whose body is of the type `U` is of `DropBody`, where `dropsAt` takes the
type of the lambda. -/
def dropBodyOk (N : Names) (S : Sig) (U : Ty) (b' : Expr) : Bool :=
  isDropCallAt N S U b' || !dropsAt N S (.FunctionType [] U)

theorem dropBodyOk_sound {N : Names} {S : Sig} {U : Ty} {b' : Expr} {ts : List Ty}
    (h : dropBodyOk N S U b' = true) (hd : dropsAt N S (.FunctionType ts U) = true) : DropBody N S U b' := by
  simp only [dropBodyOk, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact isDropCallAt_sound h
  · rw [dropsAt_fn_ts (ts' := [])] at hd
    rw [hd] at h; cases h

/-- Whether the component `u0` of a tuple, which may mention type parameters, is a bag that the encoder rebuilds at no
substitution of its type parameters. -/
def noDropComp (N : Names) (S : Sig) (u0 : Ty) : Bool :=
  match u0 with
  | .BagType A => noTP A && !S.dropTys (encTy N (erase (subst_type [] A)))
  | .TypeParameter _ | .RefinementType _ _ _ => false
  | _ => true

theorem noDropComp_subst {N : Names} {S : Sig} {u0 : Ty} (h : noDropComp N S u0 = true) (σ : List Param) :
    rebuildT N S.dropTys (erase (subst_type σ u0)) = none := by
  cases u0 <;> simp only [noDropComp, Bool.false_eq_true] at h <;>
    simp only [subst_type, erase, rebuildT]
  rename_i A
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [subst_type_noTP σ [] A h.1, h.2, Bool.false_and]
  rfl

/-- Whether a lambda whose body is of the type `U0`, which may mention type parameters, has closures of
no type that `dropsAt` takes, at any substitution of its type parameters. -/
def noDropPoly (N : Names) (S : Sig) (U0 : Ty) : Bool :=
  S.drop.isNone || match U0 with
    | .BagType A => noTP A && !S.dropTys (encTy N (erase (subst_type [] A)))
    | .TupleType us => us.all (noDropComp N S)
    | .TypeParameter _ | .RefinementType _ _ _ | .SigmaType _ _ => false
    | _ => true

theorem noDropPoly_subst {N : Names} {S : Sig} {U0 : Ty} (h : noDropPoly N S U0 = true)
    (σ : List Param) (ts : List Ty) : dropsAt N S (.FunctionType ts (erase (subst_type σ U0))) = false := by
  simp only [noDropPoly, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  rcases h with h | h
  · cases hU : erase (subst_type σ U0) <;> simp [dropsAt, h]
  · cases U0 <;> simp only [Bool.false_eq_true] at h <;>
      simp only [subst_type, erase, dropsAt]
    · rename_i us
      simp only [List.all_eq_true] at h
      have : (erase_all (subst_types σ us)).any (fun t => (rebuildT N S.dropTys t).isSome) = false := by
        induction us with
        | nil => rfl
        | cons u us ih =>
          simp only [subst_types, erase_all, List.any_cons,
            noDropComp_subst (h u List.mem_cons_self) σ, Option.isSome_none, Bool.false_or]
          exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [dropTuple, this, Bool.false_and, Bool.and_false]
    · rename_i A
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [subst_type_noTP σ [] A h.1, h.2, Bool.and_false, Bool.false_and]

/-- Whether the encoded body `b'` of a lambda whose body has the type `U0`, which mentions no type parameters, is of
`isDropCallAt` at it. -/
def dropPolyOk (N : Names) (S : Sig) (U0 : Ty) (b' : Expr) : Bool :=
  noTP U0 && isDropCallAt N S (erase (subst_type [] U0)) b'

theorem dropPolyOk_subst {N : Names} {S : Sig} {U0 : Ty} {b' : Expr} (h : dropPolyOk N S U0 b' = true)
    (σ : List Param) : isDropCallAt N S (erase (subst_type σ U0)) b' = true := by
  simp only [dropPolyOk, Bool.and_eq_true] at h
  rw [subst_type_noTP σ [] U0 h.1]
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

/-- **The encoding of the body of a lambda is of `isDropCallAt`** at its type where `dropsAt` takes the type of
the lambda, for an encoder that drops keys where the signature does. -/
theorem encLamBody_isDropCallAt {N : Names} {S : Sig} {K : EncCfg} {P : Program} {gt : List Inst}
    {sub ctx : List Param} {b : Expr} {U : Ty} {ts : List Ty} (ht : type_of P gt sub ctx b = some U)
    (hU : erase U = U) (hd : dropsAt N S (.FunctionType ts U) = true) (hKd : K.drop = S.drop)
    (hKt : ∀ d, S.drop = some d → ∀ T, K.dropTys T = S.dropTys T) (hKe : ∀ t, K.elemTy t = erase t) :
    isDropCallAt N S U (encLamBody N K P gt sub ctx b) = true := by
  rcases dropsAt_fn hd with ⟨A, d, rfl, hdd, hdt⟩ | ⟨us, d, rfl, hdd, hdt⟩
  · have hA : erase A = A := by simpa only [erase, Ty.BagType.injEq] using hU
    obtain ⟨args, he⟩ := encLamBody_drop (N := N) ht (hKd.trans hdd)
      (by rw [hKt d hdd, hKe, hA]; exact hdt) (by rw [hKe, hA]; exact dropsAt_noBag hd)
    rw [hKe, hA] at he
    rw [he]
    simp [isDropCallAt, hdd, Inox.Input.tyEq, tyBeq_refl]
  · have hus : us.map K.elemTy = us := by
      simp only [erase, Ty.TupleType.injEq] at hU
      rw [funext hKe]
      clear * - hU
      induction us with
      | nil => rfl
      | cons t us ih =>
        simp only [erase_all, List.cons.injEq] at hU
        simp only [List.map_cons, hU.1, ih hU.2]
    have hKD : K.dropTys = S.dropTys := funext (hKt d hdd)
    obtain ⟨cs, he, hp⟩ := encLamBody_tuple N K P gt sub ht (hKd.trans hdd) (by rw [hus, hKD]; exact hdt)
    rw [hus, hKD] at hp
    rw [he]
    simp only [isDropCallAt, hdd]
    exact dropCompsOk_of_pairs hp

/-- **A closure whose encoded body is of `DropBody` is of `Sums`** at a type that `dropsAt` takes, where the program
interprets the functions that walk and drop keys as `DropOnly` asks. -/
theorem sums_of_dropBody {O : Oracle} {P : Program} {N : Names} {S : Sig} (hO : O.Sound) (hN : N.Distinct)
    {w d : Id} (hw : DropOnly N w d S.dropTys P)
    (hres : ∀ T, S.dropTys T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, S.dropTys (.ADTType N.wbag [Y]) = true → S.dropTys Y = true) {ts : List Ty} {U : Ty} {b' : Expr}
    (hd : dropsAt N S (.FunctionType ts U) = true) (hdd : S.drop = some d) (hDB : DropBody N S U b')
    {ps : List Param} {env : Env} : Sums O P N (.FunctionType ts U) (.ClosureV ps b' env) := by
  obtain ⟨d', hdd', hDB⟩ := hDB
  rw [hdd] at hdd'; cases hdd'
  rcases hDB with ⟨A, args, rfl, rfl⟩ | ⟨us, cs, rfl, rfl, hp⟩
  · obtain ⟨A', d', hu', -, hdt⟩ | ⟨_, _, hu', -⟩ := dropsAt_fn hd
    · cases hu'
      exact sums_drop_closure hO hN hw hres hcl hdt
    · cases hu'
  · obtain ⟨_, _, hu', -⟩ | ⟨us', d', hu', -, hdt⟩ := dropsAt_fn hd
    · cases hu'
    · cases hu'
      simp only [dropTuple, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hdt
      exact sums_tuple_closure hO hN hw hres hcl (fun t ht => (hdt.2 t ht).imp id Inox.Input.tyEq_eq) hp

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
    have htb : type_of (Pin fs cs ss is' eqv ft) gt (env_subst O tys) (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O tys) (param_types ps)))) c) b = some (erase u) := by
      simp only [is_type] at hty
      split at hty
      · rename_i t ht; rw [ht]; simp only [decide_eq_true_eq] at hty; rw [hty]
      · cases hty
    have hDB : DropBody N S (erase u) b' := by
      rcases hcase with ⟨-, -, -, -, -, -, -, rfl⟩ | ⟨-, ctx, -, -, rfl, hq⟩
      · exact isDropCallAt_sound (encLamBody_isDropCallAt htb (Inox.Semantics.erase_erase u) hd hKd hKt hKe)
      · exact hq gt (erase_all ts) (erase u) hgt htb hd
    obtain ⟨d, hdd, -⟩ := id hDB
    obtain ⟨w, hw⟩ := hD d hdd
    exact sums_of_dropBody hO' hN hw (hres d hdd) (hcl d hdd) hd hdd hDB

end

end Inox.Encoded
