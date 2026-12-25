/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelExt
public import Inox.InputRelQuant
public import Inox.QEquiv
import all Inox.Semantics
import all Inox.FEval
import all Inox.Founded
import all Inox.QClass
import all Inox.QEquiv
import all Inox.InputNorm
import all Inox.InputNormOps
import all Inox.InputNormResp
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelResp
import all Inox.InputRelExt
import all Inox.InputRelQuant

@[expose] public section

/-!
# The types of parameters, where checking them runs no code

The check that values are of types runs code in a few places only: the refinements, whose
predicates are evaluated, the function types, whose closures are applied, and the invariants of
sorts, which are called. A type without these (`PlainTy`), in a program whose sorts have no
invariants and whose constructors have fields of such types (`PlainProg`), is checked by the data
of the value and the types that the environment binds alone: the values of its variables, and the
bodies of the functions of the program, don't matter. So every such question is determined, and
related programs answer it alike in environments of the same types (`typesR_of_plain`).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.Bridge

/-! ## Plain types -/

/-- A type whose check runs no code and whose values hold no expressions: no refinements,
functions, dependent functions or propositions. -/
inductive PlainTy : Ty → Prop
  | int : PlainTy .IntegerType
  | bool : PlainTy .BooleanType
  | unit : PlainTy .UnitType
  | char : PlainTy .CharType
  | real : PlainTy .RealType
  | string : PlainTy .StringType
  | bv {s : Bool} {w : Int} : PlainTy (.BVType s w)
  | fp {e s : Int} : PlainTy (.FPType e s)
  | rm : PlainTy .RoundingModeType
  | tparam {x : Id} : PlainTy (.TypeParameter x)
  | tuple {ts : List Ty} : (∀ t ∈ ts, PlainTy t) → PlainTy (.TupleType ts)
  | set {u : Ty} : PlainTy u → PlainTy (.SetType u)
  | bag {u : Ty} : PlainTy u → PlainTy (.BagType u)
  | map {u w : Ty} : PlainTy u → PlainTy w → PlainTy (.MapType u w)
  | adt {s : Id} {args : List Ty} : (∀ t ∈ args, PlainTy t) → PlainTy (.ADTType s args)
  | sigma {ps : List Param} {r : Ty} : (∀ x t, Param.Param x t ∈ ps → PlainTy t) → PlainTy r →
      PlainTy (.SigmaType ps r)

/-- Parameters of plain types. -/
def PlainPs (ps : List Param) : Prop := ∀ x t, Param.Param x t ∈ ps → PlainTy t

/-- Type bindings of plain types, in environments of plain types. -/
inductive PlainTys : List TypeBinding → Prop
  | nil : PlainTys []
  | cons {x : Id} {u : Ty} {uenv rest : List TypeBinding} : PlainTy u → PlainTys uenv →
      PlainTys rest → PlainTys (.TypeBinding x u uenv :: rest)

/-- The sorts of the program have no invariants, and its constructors fields of plain types. -/
def PlainProg : Program → Prop
  | .Program _ cs ss _ _ _ =>
    (∀ c s fs, Constructor.Constructor c s fs ∈ cs → PlainPs fs) ∧
      ∀ s tps inv eq, ADTSort.Sort s tps inv eq ∈ ss → inv = none

/-- A type whose check runs no code in the type bindings `tys`: a plain type, whose type parameters
are unbound or bound to such types in their own bindings. -/
inductive TyOk : List TypeBinding → Ty → Prop
  | int {tys} : TyOk tys .IntegerType
  | bool {tys} : TyOk tys .BooleanType
  | unit {tys} : TyOk tys .UnitType
  | char {tys} : TyOk tys .CharType
  | real {tys} : TyOk tys .RealType
  | string {tys} : TyOk tys .StringType
  | bv {tys} {s : Bool} {w : Int} : TyOk tys (.BVType s w)
  | fp {tys} {e s : Int} : TyOk tys (.FPType e s)
  | rm {tys} : TyOk tys .RoundingModeType
  | tpNone {tys} {x : Id} : lookup_type tys x = none → TyOk tys (.TypeParameter x)
  | tpSome {tys} {x y : Id} {u : Ty} {uenv : List TypeBinding} :
      lookup_type tys x = some (.TypeBinding y u uenv) → TyOk uenv u → TyOk tys (.TypeParameter x)
  | tuple {tys} {ts : List Ty} : (∀ t ∈ ts, TyOk tys t) → TyOk tys (.TupleType ts)
  | set {tys} {u : Ty} : TyOk tys u → TyOk tys (.SetType u)
  | bag {tys} {u : Ty} : TyOk tys u → TyOk tys (.BagType u)
  | map {tys} {u w : Ty} : TyOk tys u → TyOk tys w → TyOk tys (.MapType u w)
  | adt {tys} {s : Id} {args : List Ty} : (∀ t ∈ args, TyOk tys t) → TyOk tys (.ADTType s args)
  | sigma {tys} {ps : List Param} {r : Ty} : (∀ x t, Param.Param x t ∈ ps → TyOk tys t) →
      TyOk tys r → TyOk tys (.SigmaType ps r)

/-- A plain type without type parameters. -/
inductive GroundTy : Ty → Prop
  | int : GroundTy .IntegerType
  | bool : GroundTy .BooleanType
  | unit : GroundTy .UnitType
  | char : GroundTy .CharType
  | real : GroundTy .RealType
  | string : GroundTy .StringType
  | bv {s : Bool} {w : Int} : GroundTy (.BVType s w)
  | fp {e s : Int} : GroundTy (.FPType e s)
  | rm : GroundTy .RoundingModeType
  | tuple {ts : List Ty} : (∀ t ∈ ts, GroundTy t) → GroundTy (.TupleType ts)
  | set {u : Ty} : GroundTy u → GroundTy (.SetType u)
  | bag {u : Ty} : GroundTy u → GroundTy (.BagType u)
  | map {u w : Ty} : GroundTy u → GroundTy w → GroundTy (.MapType u w)
  | adt {s : Id} {args : List Ty} : (∀ t ∈ args, GroundTy t) → GroundTy (.ADTType s args)
  | sigma {ps : List Param} {r : Ty} : (∀ x t, Param.Param x t ∈ ps → GroundTy t) → GroundTy r →
      GroundTy (.SigmaType ps r)

/-- Parameters of ground types. -/
def GroundPs (ps : List Param) : Prop := ∀ x t, Param.Param x t ∈ ps → GroundTy t

/-- Parameters whose checks run no code in the type bindings `tys`. -/
def TyOkPs (tys : List TypeBinding) (ps : List Param) : Prop :=
  ∀ x t, Param.Param x t ∈ ps → TyOk tys t

theorem GroundTy.tyOk {t : Ty} (h : GroundTy t) (tys : List TypeBinding) : TyOk tys t := by
  induction h with
  | tuple _ ih => exact .tuple ih
  | set _ ih => exact .set ih
  | bag _ ih => exact .bag ih
  | map _ _ ih1 ih2 => exact .map ih1 ih2
  | adt _ ih => exact .adt ih
  | sigma _ _ ih1 ih2 => exact .sigma ih1 ih2
  | int => exact .int
  | bool => exact .bool
  | unit => exact .unit
  | char => exact .char
  | real => exact .real
  | string => exact .string
  | bv => exact .bv
  | fp => exact .fp
  | rm => exact .rm

theorem lookup_bind_types {tys : List TypeBinding} :
    ∀ {ids : List Id} {args : List Ty} {x : Id},
      lookup_type (bind_types ids args tys) x = none ∨
        ∃ y a, a ∈ args ∧ lookup_type (bind_types ids args tys) x = some (.TypeBinding y a tys)
  | [], _, _ => by simp [bind_types, lookup_type]
  | _ :: _, [], _ => by simp [bind_types, lookup_type]
  | z :: _, a :: _, x => by
    simp only [bind_types, lookup_type]
    split
    · exact .inr ⟨z, a, List.mem_cons_self, rfl⟩
    · rcases lookup_bind_types (tys := tys) with h | ⟨y, b, hb, h⟩
      · exact .inl h
      · exact .inr ⟨y, b, List.mem_cons_of_mem _ hb, h⟩

/-- The fields of plain types of a sort, with its type parameters bound to types whose checks run
no code, have checks that run no code. -/
theorem PlainTy.tyOk_bind {tys : List TypeBinding} {ids : List Id} {args : List Ty}
    (hargs : ∀ a ∈ args, TyOk tys a) {t : Ty} (h : PlainTy t) :
    TyOk (bind_types ids args tys) t := by
  induction h with
  | tparam =>
    rename_i x
    rcases lookup_bind_types (tys := tys) (ids := ids) (args := args) (x := x) with e | ⟨y, a, ha, e⟩
    · exact .tpNone e
    · exact .tpSome e (hargs a ha)
  | tuple _ ih => exact .tuple ih
  | set _ ih => exact .set ih
  | bag _ ih => exact .bag ih
  | map _ _ ih1 ih2 => exact .map ih1 ih2
  | adt _ ih => exact .adt ih
  | sigma _ _ ih1 ih2 => exact .sigma ih1 ih2
  | int => exact .int
  | bool => exact .bool
  | unit => exact .unit
  | char => exact .char
  | real => exact .real
  | string => exact .string
  | bv => exact .bv
  | fp => exact .fp
  | rm => exact .rm

theorem PlainTys.lookup : ∀ {tys : List TypeBinding} {x y : Id} {u : Ty} {uenv : List TypeBinding},
    PlainTys tys → lookup_type tys x = some (.TypeBinding y u uenv) → PlainTy u ∧ PlainTys uenv
  | [], _, _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: _, x, _, _, _, .cons hw hwenv hrest, h => by
    simp only [lookup_type] at h
    split at h
    · cases h; exact ⟨hw, hwenv⟩
    · exact hrest.lookup h

theorem PlainTys.bind {env : List TypeBinding} (henv : PlainTys env) : ∀ {ids : List Id} {args : List Ty},
    (∀ t ∈ args, PlainTy t) → PlainTys (bind_types ids args env)
  | [], _, _ => by simp only [bind_types]; exact .nil
  | _ :: _, [], _ => by simp only [bind_types]; exact .nil
  | _ :: _, t :: _, h => by
    simp only [bind_types]
    exact .cons (h t List.mem_cons_self) henv
      (PlainTys.bind henv fun t' ht => h t' (List.mem_cons_of_mem _ ht))

theorem PlainTys.tyOk {tys : List TypeBinding} (htys : PlainTys tys) :
    ∀ {t : Ty}, PlainTy t → TyOk tys t := by
  induction htys with
  | nil =>
    intro t h
    induction h with
    | tparam => exact .tpNone rfl
    | tuple _ ih => exact .tuple ih
    | set _ ih => exact .set ih
    | bag _ ih => exact .bag ih
    | map _ _ ih1 ih2 => exact .map ih1 ih2
    | adt _ ih => exact .adt ih
    | sigma _ _ ih1 ih2 => exact .sigma ih1 ih2
    | int => exact .int
    | bool => exact .bool
    | unit => exact .unit
    | char => exact .char
    | real => exact .real
    | string => exact .string
    | bv => exact .bv
    | fp => exact .fp
    | rm => exact .rm
  | @cons z u uenv rest hu _ _ ihu ihr =>
    intro t h
    induction h with
    | tparam =>
      rename_i y
      by_cases hy : y = z
      · exact .tpSome (y := z) (by simp only [lookup_type, hy, dite_true]) (ihu hu)
      · have e : lookup_type (.TypeBinding z u uenv :: rest) y = lookup_type rest y := by
          simp only [lookup_type, hy, dite_false]
        cases ihr (t := .TypeParameter y) .tparam with
        | tpNone h => exact .tpNone (e.trans h)
        | tpSome h h' => exact .tpSome (e.trans h) h'
    | tuple _ ih => exact .tuple ih
    | set _ ih => exact .set ih
    | bag _ ih => exact .bag ih
    | map _ _ ih1 ih2 => exact .map ih1 ih2
    | adt _ ih => exact .adt ih
    | sigma _ _ ih1 ih2 => exact .sigma ih1 ih2
    | int => exact .int
    | bool => exact .bool
    | unit => exact .unit
    | char => exact .char
    | real => exact .real
    | string => exact .string
    | bv => exact .bv
    | fp => exact .fp
    | rm => exact .rm

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d _ _ :: _, c, _, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

theorem lookup_sort_mem : ∀ {ss : List ADTSort} {s : Id} {k : ADTSort},
    lookup_sort ss s = .Ok k → k ∈ ss
  | [], _, _, h => by simp [lookup_sort] at h
  | .Sort t _ _ _ :: _, s, _, h => by
    simp only [lookup_sort] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_sort_mem h)

theorem env_types_bind (e : Env) (x : Id) (v : Value) : env_types (env_bind e x v) = env_types e := by
  cases e; rfl

variable {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program}

theorem plainProg_progR (hP : ProgR R P P') (h : PlainProg P) : PlainProg P' := by
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨-, h2, h3, -⟩ := hP
    subst h2 h3
    exact h

/-! ## The distinctness of the same values in related programs -/

theorem distinct_values_keeps (hO : O.SoundRest) (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hEq : ∀ c, sort_equality P c = none) {fuel : Int} :
    ∀ xs : List Value, Keeps (distinct_values O P fuel xs) (distinct_values O P' fuel xs)
  | [] => fun _ h => by simp only [distinct_values] at h ⊢; exact h
  | x :: rest => fun r h => by
    simp only [distinct_values] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceDIte]
      exact distinct_values_keeps hO hP hR hEq rest r h
    · rename_i hc
      simp only [hc]
      rcases e : O.set_contains P fuel (without_functions rest) x with s | _ | _ <;>
        simp only [e] at h <;> try cases h
      rw [(respR_of_noEq hO hP hEq).set_contains fuel _ _ _ _ s (rvs_refl hR _) (rv_refl hR x) e]
      dsimp only
      split at h
      · rename_i hs; simp only [hs]; exact h
      · rename_i hs; simp only [hs]; exact distinct_values_keeps hO hP hR hEq rest r h

theorem distinct_values_iff (hO : O.SoundRest) (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hEq : ∀ c, sort_equality P c = none) (fuel : Int) (xs : List Value) :
    distinct_values O P' fuel xs = .Ok true ↔ distinct_values O P fuel xs = .Ok true :=
  ⟨distinct_values_keeps hO hP.flip hR (fun c => (sort_equality_progR hP c).trans (hEq c)) xs
      true,
    distinct_values_keeps hO hP hR hEq xs true⟩

/-! ## The questions of the types of values, and their correspondence in related programs -/

/-- The questions of `P` and `P'` about the types of the same values, in environments that bind
the same types. -/
def Corr (P P' : Program) : Question → Question → Prop
  | .has_type Q e v t, .has_type Q' e' v' t' =>
    P = Q ∧ P' = Q' ∧ env_types e' = env_types e ∧ v = v' ∧ t = t'
  | .have_types Q e vs ts, .have_types Q' e' vs' ts' =>
    P = Q ∧ P' = Q' ∧ env_types e' = env_types e ∧ vs = vs' ∧ ts = ts'
  | .params_have_types Q e vs ps, .params_have_types Q' e' vs' ps' =>
    P = Q ∧ P' = Q' ∧ env_types e' = env_types e ∧ vs = vs' ∧ ps = ps'
  | .all_have_type Q e vs t, .all_have_type Q' e' vs' t' =>
    P = Q ∧ P' = Q' ∧ env_types e' = env_types e ∧ vs = vs' ∧ t = t'
  | .bag_has_type Q e xs t, .bag_has_type Q' e' xs' t' =>
    P = Q ∧ P' = Q' ∧ env_types e' = env_types e ∧ xs = xs' ∧ t = t'
  | .map_has_type Q e xs t u, .map_has_type Q' e' xs' t' u' =>
    P = Q ∧ P' = Q' ∧ env_types e' = env_types e ∧ xs = xs' ∧ t = t' ∧ u = u'
  | .sigma_has_type Q e vs ps r, .sigma_has_type Q' e' vs' ps' r' =>
    P = Q ∧ P' = Q' ∧ env_types e' = env_types e ∧ vs = vs' ∧ ps = ps' ∧ r = r'
  | _, _ => False

/-- The questions of types whose checks run no code in the type bindings of the environment. -/
def PQ : Question → Prop
  | .has_type _ e _ t => TyOk (env_types e) t
  | .have_types _ e _ ts => ∀ t ∈ ts, TyOk (env_types e) t
  | .params_have_types _ e _ ps => TyOkPs (env_types e) ps
  | .all_have_type _ e _ t => TyOk (env_types e) t
  | .bag_has_type _ e _ t => TyOk (env_types e) t
  | .map_has_type _ e _ t u => TyOk (env_types e) t ∧ TyOk (env_types e) u
  | .sigma_has_type _ e _ ps r => TyOkPs (env_types e) ps ∧ TyOk (env_types e) r
  | _ => False

/-- The size of the values that a question is about. -/
noncomputable def meas : Question → Nat
  | .has_type _ _ v _ => sizeOf v
  | .have_types _ _ vs _ => sizeOf vs
  | .params_have_types _ _ vs _ => sizeOf vs
  | .all_have_type _ _ vs _ => sizeOf vs
  | .bag_has_type _ _ xs _ => sizeOf xs
  | .map_has_type _ _ xs _ _ => sizeOf xs
  | .sigma_has_type _ _ vs _ _ => sizeOf vs
  | _ => 0

/-- `qa` and `qa'` answer the corresponding questions of plain types about values below `n`
alike. -/
def AgreeBelow (qa qa' : Question → Bool) (P P' : Program) (n : Nat) : Prop :=
  ∀ r r', Corr P P' r r' → PQ r → meas r < n → qa r = qa' r'

theorem agree_has_type (hO : O.SoundRest) (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) {qa qa' : Question → Bool} :
    ∀ (k : Nat) (tys : List TypeBinding) (vars vars' : List Binding) (v : Value) (t : Ty),
    sizeOf (Env.Env tys vars) + sizeOf t < k → TyOk tys t →
    AgreeBelow qa qa' P P' (sizeOf v) →
    O.rhsWith qa (.has_type P (.Env tys vars) v t) =
      O.rhsWith qa' (.has_type P' (.Env tys vars') v t)
  | 0, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, tys, vars, vars', v, t, hk, ht, hq => by
    have ih := agree_has_type hO hP hR hEq hPl (qa := qa) (qa' := qa') k
    cases ht with
    | tpNone hl =>
      simp only [Oracle.rhsWith, env_types]
      split
      · rename_i hl'
        rw [hl] at hl'
        cases hl'
      · rfl
    | @tpSome _ x y u uenv hl hu =>
      simp only [Oracle.rhsWith, env_types]
      split
      · rename_i hl'
        rw [hl] at hl'
        cases hl'
        rw [Oracle.rhs_has_type_eq, Oracle.rhs_has_type_eq]
        have hs := Oracle.tparam_sizeOf (env := Env.Env tys vars) hl
        exact ih uenv [] [] v u (by omega) hu hq
      · rename_i hl'
        rw [hl] at hl'
    | tuple hts =>
      rename_i ts
      simp only [Oracle.rhsWith]
      cases v <;> try rfl
      rename_i vs
      exact hq _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ hts (by simp only [meas, Value.TupleV.sizeOf_spec]; omega)
    | set hu =>
      rename_i u
      simp only [Oracle.rhsWith, env_types]
      cases v <;> try rfl
      rename_i base xs
      dsimp only
      rw [hq (.all_have_type P (.Env tys vars) xs u) (.all_have_type P' (.Env tys vars') xs u) ⟨rfl, rfl, rfl, rfl, rfl⟩ hu
        (by simp only [meas, Value.SetV.sizeOf_spec]; omega)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_values_iff hO hP hR hEq]
      exact iff_of_eq (by congr)
    | bag hu =>
      rename_i u
      simp only [Oracle.rhsWith, env_types]
      cases v <;> try rfl
      rename_i base xs
      dsimp only
      rw [hq (.bag_has_type P (.Env tys vars) xs u) (.bag_has_type P' (.Env tys vars') xs u) ⟨rfl, rfl, rfl, rfl, rfl⟩ hu
        (by simp only [meas, Value.BagV.sizeOf_spec]; omega)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_values_iff hO hP hR hEq]
      exact iff_of_eq (by congr)
    | map hu hw =>
      rename_i u w
      simp only [Oracle.rhsWith, env_types]
      cases v <;> try rfl
      rename_i kt vt xs d
      dsimp only
      rw [hq (.has_type P (.Env tys vars) d w) (.has_type P' (.Env tys vars') d w) ⟨rfl, rfl, rfl, rfl, rfl⟩ hw
          (by simp only [meas, Value.MapV.sizeOf_spec]; omega),
        hq (.map_has_type P (.Env tys vars) xs u w) (.map_has_type P' (.Env tys vars') xs u w) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          ⟨hu, hw⟩ (by simp only [meas, Value.MapV.sizeOf_spec]; omega)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_values_iff hO hP hR hEq]
      exact iff_of_eq (by congr)
    | sigma hps hr =>
      rename_i ps r
      simp only [Oracle.rhsWith]
      cases v <;> try rfl
      rename_i vs
      exact hq _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hps, hr⟩
        (by simp only [meas, Value.TupleV.sizeOf_spec]; omega)
    | adt hargs =>
      rename_i s0 args
      cases P with
      | Program fs cs ss is eq ft =>
      cases P' with
      | Program fs' cs' ss' is' eq' ft' =>
      obtain ⟨-, h2, h3, -⟩ := hP
      subst h2 h3
      simp only [Oracle.rhsWith, env_types]
      cases v <;> try rfl
      rename_i c tps vs
      dsimp only
      split
      · rename_i c0 s2 fields hc
        split
        · rename_i s1 tparams inv eqs hs
          have hinv := hPl.2 _ _ _ _ (lookup_sort_mem hs)
          subst hinv
          have hf := hPl.1 _ _ _ (lookup_ctor_mem hc)
          rw [hq (.params_have_types (.Program fs cs' ss' is eq ft)
              (.Env (bind_types tparams args tys) []) vs fields)
            (.params_have_types (.Program fs' cs' ss' is' eq' ft')
              (.Env (bind_types tparams args tys) []) vs fields) ⟨rfl, rfl, rfl, rfl, rfl⟩
            (fun x t h => (hf x t h).tyOk_bind hargs) (by simp only [meas, Value.ADTV.sizeOf_spec]; omega)]
          rfl
        · rfl
      · rfl
    | _ => rfl

theorem mem_lt {α : Type} [SizeOf α] {x : α} {xs : List α} (h : x ∈ xs) : sizeOf x < sizeOf xs :=
  List.sizeOf_lt_of_mem h

/-- The definitions of corresponding questions of plain types in related programs are the same,
where the questions about smaller values answer alike. -/
theorem agree_rhs (hO : O.SoundRest) (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) {qa qa' : Question → Bool} :
    ∀ q q', Corr P P' q q' → PQ q → AgreeBelow qa qa' P P' (meas q) →
    O.rhsWith qa q = O.rhsWith qa' q' := by
  intro q q' hc hq hb
  cases q <;> try exact False.elim hq
  case has_type Q e v t =>
    cases q' <;> try exact False.elim hc
    rename_i Q' e' v' t'
    obtain ⟨rfl, rfl, he, rfl, rfl⟩ := hc
    obtain ⟨tys, vars⟩ := e
    obtain ⟨tys', vars'⟩ := e'
    simp only [env_types] at he
    subst he
    exact agree_has_type hO hP hR hEq hPl _ tys' vars vars' v t (Nat.lt_succ_self _) hq hb
  case have_types Q e vs ts =>
    cases q' <;> try exact False.elim hc
    rename_i Q' e' vs' ts'
    obtain ⟨rfl, rfl, he, rfl, rfl⟩ := hc
    cases vs with
    | nil => cases ts <;> rfl
    | cons v rest =>
      cases ts with
      | nil => rfl
      | cons t more =>
        simp only [Oracle.rhsWith]
        rw [hb (.has_type P e v t) (.has_type P' e' v t) ⟨rfl, rfl, he, rfl, rfl⟩
            (hq t List.mem_cons_self) (by simp only [meas, List.cons.sizeOf_spec]; omega),
          hb (.have_types P e rest more) (.have_types P' e' rest more) ⟨rfl, rfl, he, rfl, rfl⟩
            (fun t' h => hq t' (List.mem_cons_of_mem _ h)) (by simp only [meas, List.cons.sizeOf_spec]; omega)]
  case params_have_types Q e vs ps =>
    cases q' <;> try exact False.elim hc
    rename_i Q' e' vs' ps'
    obtain ⟨rfl, rfl, he, rfl, rfl⟩ := hc
    cases vs with
    | nil => cases ps <;> rfl
    | cons v rest =>
      cases ps with
      | nil => rfl
      | cons p more =>
        obtain ⟨x, t⟩ := p
        simp only [Oracle.rhsWith]
        rw [hb (.has_type P e v t) (.has_type P' e' v t) ⟨rfl, rfl, he, rfl, rfl⟩
            (hq x t List.mem_cons_self) (by simp only [meas, List.cons.sizeOf_spec]; omega),
          hb (.params_have_types P (env_bind e x v) rest more)
            (.params_have_types P' (env_bind e' x v) rest more)
            ⟨rfl, rfl, by rw [env_types_bind, env_types_bind, he], rfl, rfl⟩
            (by simp only [PQ, env_types_bind]; exact fun y t' h => hq y t' (List.mem_cons_of_mem _ h))
            (by simp only [meas, List.cons.sizeOf_spec]; omega)]
  case all_have_type Q e vs t =>
    cases q' <;> try exact False.elim hc
    rename_i Q' e' vs' t'
    obtain ⟨rfl, rfl, he, rfl, rfl⟩ := hc
    cases vs with
    | nil => rfl
    | cons v rest =>
      simp only [Oracle.rhsWith]
      rw [hb (.has_type P e v t) (.has_type P' e' v t) ⟨rfl, rfl, he, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec]; omega),
        hb (.all_have_type P e rest t) (.all_have_type P' e' rest t) ⟨rfl, rfl, he, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec]; omega)]
  case bag_has_type Q e xs t =>
    cases q' <;> try exact False.elim hc
    rename_i Q' e' xs' t'
    obtain ⟨rfl, rfl, he, rfl, rfl⟩ := hc
    cases xs with
    | nil => rfl
    | cons x rest =>
      obtain ⟨x, n⟩ := x
      simp only [Oracle.rhsWith]
      rw [hb (.has_type P e x t) (.has_type P' e' x t) ⟨rfl, rfl, he, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec]; omega),
        hb (.bag_has_type P e rest t) (.bag_has_type P' e' rest t) ⟨rfl, rfl, he, rfl, rfl⟩ hq
          (by simp only [meas, List.cons.sizeOf_spec]; omega)]
  case map_has_type Q e xs t u =>
    cases q' <;> try exact False.elim hc
    rename_i Q' e' xs' t' u'
    obtain ⟨rfl, rfl, he, rfl, rfl, rfl⟩ := hc
    cases xs with
    | nil => rfl
    | cons x rest =>
      obtain ⟨k, w⟩ := x
      simp only [Oracle.rhsWith]
      rw [hb (.has_type P e k t) (.has_type P' e' k t) ⟨rfl, rfl, he, rfl, rfl⟩ hq.1
          (by simp only [meas, List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec]; omega),
        hb (.has_type P e w u) (.has_type P' e' w u) ⟨rfl, rfl, he, rfl, rfl⟩ hq.2
          (by simp only [meas, List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec]; omega),
        hb (.map_has_type P e rest t u) (.map_has_type P' e' rest t u)
          ⟨rfl, rfl, he, rfl, rfl, rfl⟩ hq (by simp only [meas, List.cons.sizeOf_spec]; omega)]
  case sigma_has_type Q e vs ps r =>
    cases q' <;> try exact False.elim hc
    rename_i Q' e' vs' ps' r'
    obtain ⟨rfl, rfl, he, rfl, rfl, rfl⟩ := hc
    cases ps with
    | nil =>
      cases vs with
      | nil => rfl
      | cons v rest =>
        cases rest with
        | cons => rfl
        | nil =>
          simp only [Oracle.rhsWith]
          rw [hb (.has_type P e v r) (.has_type P' e' v r) ⟨rfl, rfl, he, rfl, rfl⟩
            hq.2 (by simp only [meas, List.cons.sizeOf_spec]; omega)]
    | cons p more =>
      obtain ⟨x, t⟩ := p
      cases vs with
      | nil => rfl
      | cons v rest =>
        simp only [Oracle.rhsWith]
        rw [hb (.has_type P e v t) (.has_type P' e' v t) ⟨rfl, rfl, he, rfl, rfl⟩
            (hq.1 x t List.mem_cons_self) (by simp only [meas, List.cons.sizeOf_spec]; omega),
          hb (.sigma_has_type P (env_bind e x v) rest more r)
            (.sigma_has_type P' (env_bind e' x v) rest more r)
            ⟨rfl, rfl, by rw [env_types_bind, env_types_bind, he], rfl, rfl, rfl⟩
            (by simp only [PQ, env_types_bind]; exact ⟨fun y t' h => hq.1 y t' (List.mem_cons_of_mem _ h), hq.2⟩)
            (by simp only [meas, List.cons.sizeOf_spec]; omega)]

theorem corr_self {q q' : Question} (h : Corr P P' q q') : Corr P P q q ∧ Corr P' P' q' q' := by
  cases q <;> cases q' <;> (try exact False.elim h) <;> simp_all [Corr]

theorem corr_pq {q q' : Question} (h : Corr P P' q q') (hq : PQ q) : PQ q' ∧ meas q' = meas q := by
  cases q <;> cases q' <;> (try exact False.elim h) <;> simp_all [Corr, PQ, meas]

/-! ## Every question of plain types is determined, and related programs answer it alike -/

/-- What the induction on the size of the values proves at `N`: in a program of plain sorts
without equalities of sorts, the questions of plain types about values below `N` are determined,
by their definitions with the oracle's answers, and related programs answer them alike. -/
def TypesAt (O : Oracle) (N : Nat) : Prop :=
  (∀ Q : Program, PlainProg Q → (∀ c, sort_equality Q c = none) → ∀ q q', Corr Q Q q q' → PQ q →
    meas q < N → O.Det q (O.answer q) ∧ O.answer q = O.rhsWith O.answer q) ∧
  (∀ (R : Expr → Expr → Prop) (P P' : Program), ProgR R P P' → (∀ b, R b b) →
    (∀ c, sort_equality P c = none) → PlainProg P → ∀ q q', Corr P P' q q' → PQ q →
    meas q < N → O.answer q' = O.answer q)

theorem typesAt_all (hO : O.Sound) : ∀ N, TypesAt O N
  | 0 => ⟨fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨ihD, ihT⟩ := typesAt_all hO N
    have hD : ∀ Q : Program, PlainProg Q → (∀ c, sort_equality Q c = none) → ∀ q q',
        Corr Q Q q q' → PQ q → meas q < N + 1 →
        O.Det q (O.answer q) ∧ O.answer q = O.rhsWith O.answer q := by
      intro Q hPl hEq q q' hc hq hm
      have hd : O.Det q (O.rhsWith O.answer q) := Oracle.Det.step fun qa hqa =>
        agree_rhs (R := fun b b' => b' = b) hO.toSoundRest (progR_eq Q) (fun _ => rfl) hEq hPl
          q q (corr_self hc).1 hq fun r r' hr hpr hmr =>
            (hqa _ _ (ihD Q hPl hEq r r' hr hpr (by omega)).1).trans
              (ihT _ Q Q (progR_eq Q) (fun _ => rfl) hEq hPl r r' hr hpr (by omega)).symm
      have e : O.answer q = O.rhsWith O.answer q := hO.det hd
      exact ⟨e ▸ hd, e⟩
    refine ⟨hD, fun R P P' hP hR hEq hPl q q' hc hq hm => ?_⟩
    have hEq' : ∀ c, sort_equality P' c = none := fun c => (sort_equality_progR hP c).trans (hEq c)
    have hPl' := plainProg_progR hP hPl
    obtain ⟨hq', hm'⟩ := corr_pq hc hq
    rw [(hD P' hPl' hEq' q' q' (corr_self hc).2 hq' (by omega)).2,
      (hD P hPl hEq q q (corr_self hc).1 hq hm).2]
    exact (agree_rhs hO.toSoundRest hP hR hEq hPl q q' hc hq fun r r' hr hpr hmr =>
      (ihT R P P' hP hR hEq hPl r r' hr hpr (by omega)).symm).symm

/-! ## The types of parameters in related programs -/

section
variable (R) (O) (P P')

/-- `TypesR` on the parameters and the environments that `S` admits. -/
def TypesROn (S : Env → List Param → Prop) : Prop :=
  ∀ penv penv' vs ps, S penv ps → REnv R penv penv' →
    (O.WFC (.params_have_types P penv vs ps) ↔ O.WFC (.params_have_types P' penv' vs ps)) ∧
      O.params_have_types P' penv' vs ps = O.params_have_types P penv vs ps

/-- Parameters whose checks run no code in the type bindings of the environment. -/
def TyOkParams (penv : Env) (ps : List Param) : Prop := TyOkPs (env_types penv) ps

/-- Parameters of ground types, in any environment. -/
def GroundParams (_ : Env) (ps : List Param) : Prop := GroundPs ps

/-- Parameters of plain types in an environment that binds plain types. -/
def PlainParams (penv : Env) (ps : List Param) : Prop := PlainPs ps ∧ PlainTys (env_types penv)
end

theorem TypesROn.mono {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program}
    {S S' : Env → List Param → Prop} (h : TypesROn R O P P' S)
    (hS : ∀ penv ps, S' penv ps → S penv ps) : TypesROn R O P P' S' :=
  fun penv penv' vs ps hs he => h penv penv' vs ps (hS penv ps hs) he

/-- `TypesR` on the parameters that `S` admits gives it at the quantifiers of `Q`, where `S` admits
their parameters in every environment. -/
theorem TypesROn.typesQ {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program}
    {S : Env → List Param → Prop} (h : TypesROn R O P P' S) {Q : List Param → Expr → Expr → Prop}
    (hQ : ∀ ps b b', Q ps b b' → ∀ penv, S penv ps) : TypesQ R O P P' Q :=
  fun ps b b' hq penv penv' vs he => h penv penv' vs ps (hQ ps b b' hq penv) he

/-- A question of types whose checks run no code is determined in a program of plain sorts without
equalities of sorts. -/
theorem det_plain (hO : O.Sound) {Q : Program} (hPl : PlainProg Q)
    (hEq : ∀ c, sort_equality Q c = none) {q : Question} (hc : Corr Q Q q q) (hq : PQ q) :
    O.Det q (O.answer q) :=
  ((typesAt_all hO (meas q + 1)).1 Q hPl hEq q q hc hq (Nat.lt_succ_self _)).1

/-- A sound oracle that answers equivalent values alike answers the types of parameters whose
checks run no code alike in related environments of related programs, where the sorts of the
program are plain and have no equalities of their own: these questions are determined, and their
definitions don't look at the values of the variables or at the bodies of the functions. -/
theorem typesROn_tyOk (hO : O.Sound) (hRs : O.Respects) (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) :
    TypesROn R O P P' TyOkParams := by
  intro penv penv' vs ps hS he
  have hc : Corr P P' (.params_have_types P penv vs ps) (.params_have_types P' penv' vs ps) :=
    ⟨rfl, rfl, he.types, rfl, rfl⟩
  have hq : PQ (.params_have_types P penv vs ps) := hS
  have hEq' : ∀ c, sort_equality P' c = none := fun c => (sort_equality_progR hP c).trans (hEq c)
  have hPl' := plainProg_progR hP hPl
  have hwfc : ∀ {Q : Program} {q : Question}, PlainProg Q → (∀ c, sort_equality Q c = none) →
      Corr Q Q q q → PQ q → O.WFC q := fun hPlQ hEqQ hcq hqq =>
    ⟨_, (det_plain hO hPlQ hEqQ hcq hqq).detC QEquiv.sq_equivalence
      (QEquiv.rhs_sq hO.toSoundRest hRs)⟩
  refine ⟨⟨fun _ => hwfc hPl' hEq' (corr_self hc).2 (corr_pq hc hq).1,
    fun _ => hwfc hPl hEq (corr_self hc).1 hq⟩, ?_⟩
  exact (typesAt_all hO (meas (.params_have_types P penv vs ps) + 1)).2 R P P' hP hR hEq hPl _ _
    hc hq (Nat.lt_succ_self _)

/-- `typesROn_tyOk` for parameters of ground types, in every environment. -/
theorem typesROn_ground (hO : O.Sound) (hRs : O.Respects) (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) :
    TypesROn R O P P' GroundParams :=
  (typesROn_tyOk hO hRs hP hR hEq hPl).mono fun _ _ h x t ht => (h x t ht).tyOk _

/-- `typesROn_tyOk` for parameters of plain types, in environments that bind plain types. -/
theorem typesROn_plain (hO : O.Sound) (hRs : O.Respects) (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) :
    TypesROn R O P P' PlainParams :=
  (typesROn_tyOk hO hRs hP hR hEq hPl).mono fun _ _ h x t ht => h.2.tyOk (h.1 x t ht)

end Inox.InputNorm
