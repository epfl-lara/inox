/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GtOf
public import Inox.Joined.TcvOfTyped
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The custom equalities of the data types of a type

A value of a data type whose sort has an equality of its own is a value of `TCV` only with the
typing of this equality at its type arguments (`EqEv`): its fields are of types with an equality,
and the equality has an instance there, in instances whose bodies type check. The semantics doesn't
check it of the values that it types (`has_type`), so it is a property of the type.

`EqCov P T` says it of the data types of `T`, outside function types, and of the data types of the
fields of their constructors at their type arguments, at any depth (`eqCov_fields`). It is about the
instances of the sorts, which the type arguments decide, so it is asked of erased types, where the
type parameters of the environment are resolved.

`eqCovB` checks it: it lists the instances of the sorts that the type reaches, and checks, of each,
the instances of the equality that `tcInstIter` computes (`eqEvB`), like `gtOf` those that a lambda
calls. `eqFreeB` checks, without the functions of the program, that these instances have no
equality of their own.
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## The equality of a sort at its type arguments -/

/-- The instances of the custom equality of the sort `s` at `tps`, and those that its body calls,
whose bodies type check. -/
def eqGT (P : Program) (s : Id) (tps : List Ty) : List (Callee × List Ty × List Ty × Ty) :=
  match lookup_sort (pSs P) s with
  | .Ok (.Sort _ _ _ (some f)) =>
    let GT := tcInstIter (progFuns P) (pCs P) (pSs P) ((progFuns P).length * 4 + 8) [] [(f, tps)]
    tcGtKeep (progFuns P) (pCs P) (pSs P) (GT.length + 1) GT
  | _ => []

theorem eqGT_ok (P : Program) (s : Id) (tps : List Ty) : GTOk P (eqGT P s tps) := by
  unfold eqGT
  split
  · exact tcGtKeep_ok _ _
  · exact gtOk_nil

/-- `EqEv`, as a check. -/
def eqEvB (P : Program) (s : Id) (tps Fs : List Ty) : Bool :=
  eqTys (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase_all Fs) &&
    eqOk (pSs P) (eqGT P s tps) s tps Fs

theorem eqEvB_ok {P : Program} {s : Id} {tps Fs : List Ty} (h : eqEvB P s tps Fs = true) :
    EqEv P s tps Fs := by
  simp only [eqEvB, Bool.and_eq_true] at h
  exact ⟨h.1, _, eqGT_ok P s tps, h.2⟩

/-! ## The data types of a type -/

mutual
/-- The data types of `T`, with their type arguments, outside function types. -/
def adtsOf : Ty → List (Id × List Ty)
  | .TupleType Ts => adtsOfL Ts
  | .SetType T | .BagType T | .RefinementType _ T _ => adtsOf T
  | .MapType K V => adtsOf K ++ adtsOf V
  | .ADTType s tps => [(s, tps)]
  | .SigmaType ps U => adtsOfP ps ++ adtsOf U
  | _ => []
/-- `adtsOf` of each type. -/
def adtsOfL : List Ty → List (Id × List Ty)
  | [] => []
  | T :: Ts => adtsOf T ++ adtsOfL Ts
/-- `adtsOf` of the type of each parameter. -/
def adtsOfP : List Param → List (Id × List Ty)
  | [] => []
  | .Param _ T :: ps => adtsOf T ++ adtsOfP ps
end

theorem adtsOfL_mem : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → ∀ q ∈ adtsOf T, q ∈ adtsOfL Ts
  | _ :: _, _, .head _, q, hq => by simp only [adtsOfL]; exact List.mem_append_left _ hq
  | _ :: _, _, .tail _ h, q, hq => by
    simp only [adtsOfL]; exact List.mem_append_right _ (adtsOfL_mem h q hq)

theorem adtsOfP_mem : ∀ {ps : List Param} {T : Ty}, T ∈ param_types ps →
    ∀ q ∈ adtsOf T, q ∈ adtsOfP ps
  | [], _, h, _, _ => by simp [param_types] at h
  | .Param _ U :: ps, T, h, q, hq => by
    simp only [param_types, List.mem_cons] at h
    simp only [adtsOfP]
    rcases h with rfl | h
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (adtsOfP_mem (by simpa [param_types] using h) q hq)

/-! ## Closed sets of instances of sorts -/

/-- The instances `S` of sorts have the typing of their equalities, if any, and hold the data types
of the fields of their constructors. -/
def EqClosed (P : Program) (S : Id → List Ty → Prop) : Prop :=
  ∀ s tps, S s tps → ∀ c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs →
    (sortEq (pSs P) s = true → EqEv P s tps Fs) ∧ ∀ F ∈ erase_all Fs, ∀ q ∈ adtsOf F, S q.1 q.2

/-- The instance of the sort `s` at `tps` is in a closed set of instances. -/
def EqAt (P : Program) (s : Id) (tps : List Ty) : Prop := ∃ S, EqClosed P S ∧ S s tps

/-- The data types of `T`, and those of their fields at any depth, have the typing of their
equalities. -/
def EqCov (P : Program) (T : Ty) : Prop := ∀ q ∈ adtsOf T, EqAt P q.1 q.2

theorem eqAt_closed (P : Program) : EqClosed P (EqAt P) := by
  rintro s tps ⟨S, hS, hs⟩ c Fs hF
  obtain ⟨h1, h2⟩ := hS s tps hs c Fs hF
  exact ⟨h1, fun F hF q hq => ⟨S, hS, h2 F hF q hq⟩⟩

/-- The typing of the equality of the sort of a data type of a type of `EqCov`. -/
theorem EqCov.eqEv {P : Program} {s : Id} {tps : List Ty} (h : EqCov P (.ADTType s tps)) {c : Id}
    {Fs : List Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hs : sortEq (pSs P) s = true) : EqEv P s tps Fs :=
  (eqAt_closed P s tps (h (s, tps) (by simp [adtsOf])) c Fs hF).1 hs

/-- The fields of the constructors of a data type of `EqCov`, at its type arguments, are of
`EqCov`. -/
theorem EqCov.fields {P : Program} {s : Id} {tps : List Ty} (h : EqCov P (.ADTType s tps)) {c : Id}
    {Fs : List Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, EqCov P F :=
  (eqAt_closed P s tps (h (s, tps) (by simp [adtsOf])) c Fs hF).2

theorem EqCov.tuple {P : Program} {Ts : List Ty} (h : EqCov P (.TupleType Ts)) :
    ∀ T ∈ Ts, EqCov P T := fun _ hT q hq => h q (by simp only [adtsOf]; exact adtsOfL_mem hT q hq)

theorem EqCov.set {P : Program} {T : Ty} (h : EqCov P (.SetType T)) : EqCov P T :=
  fun q hq => h q (by simpa only [adtsOf] using hq)

theorem EqCov.bag {P : Program} {T : Ty} (h : EqCov P (.BagType T)) : EqCov P T :=
  fun q hq => h q (by simpa only [adtsOf] using hq)

theorem EqCov.ref {P : Program} {x : Id} {T : Ty} {p : Expr} (h : EqCov P (.RefinementType x T p)) :
    EqCov P T :=
  fun q hq => h q (by simpa only [adtsOf] using hq)

theorem EqCov.mapK {P : Program} {K V : Ty} (h : EqCov P (.MapType K V)) : EqCov P K :=
  fun q hq => h q (by simp only [adtsOf]; exact List.mem_append_left _ hq)

theorem EqCov.mapV {P : Program} {K V : Ty} (h : EqCov P (.MapType K V)) : EqCov P V :=
  fun q hq => h q (by simp only [adtsOf]; exact List.mem_append_right _ hq)

theorem EqCov.sigmaP {P : Program} {ps : List Param} {U : Ty} (h : EqCov P (.SigmaType ps U)) :
    ∀ T ∈ param_types ps, EqCov P T :=
  fun _ hT q hq => h q (by simp only [adtsOf]; exact List.mem_append_left _ (adtsOfP_mem hT q hq))

theorem EqCov.sigmaU {P : Program} {ps : List Param} {U : Ty} (h : EqCov P (.SigmaType ps U)) :
    EqCov P U :=
  fun q hq => h q (by simp only [adtsOf]; exact List.mem_append_right _ hq)

/-- A type without data types is of `EqCov`. -/
theorem eqCov_of_nil {P : Program} {T : Ty} (h : adtsOf T = []) : EqCov P T :=
  fun q hq => by rw [h] at hq; cases hq

theorem mem_erase_all_eqcov {T : Ty} : ∀ {Ts : List Ty}, T ∈ Ts → erase T ∈ erase_all Ts
  | _ :: _, .head _ => by simp only [erase_all]; exact .head _
  | _ :: _, .tail _ h => by simp only [erase_all]; exact .tail _ (mem_erase_all_eqcov h)

/-- The field types of a constructor of a data type with as many type arguments as parameters. -/
theorem ctorTys_of {cs : List Constructor} {ss : List ADTSort} {c c' s s' : Id} {fs : List Param}
    {tparams : List Id} {inv eqf : Option Id} {tps : List Ty}
    (hc : lookup_ctor cs c = .Ok (.Constructor c' s fs))
    (hs : lookup_sort ss s = .Ok (.Sort s' tparams inv eqf)) (h : tparams.length = tps.length) :
    ctorTys cs ss s tps c =
      some ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x)) := by
  unfold ctorTys
  rw [hc, hs]
  simp only [h, beq_self_eq_true, Bool.and_self, ite_true]

/-- The parts of values keep the types of `HasTyOk` whose data types have the typing of their
equalities. -/
theorem hasTy_parts {P : Program} (hF : HasTyFields P) :
    PartTypes P fun T => HasTyOk (pSs P) T = true ∧ EqCov P T where
  bv h := by simpa [HasTyOk] using h.1
  fp h := by simpa [HasTyOk, fp_format] using h.1
  prop h := by simp [HasTyOk] at h
  tuple h T hT := ⟨hasTysOk_mem (by simpa only [HasTyOk] using h.1) T hT, h.2.tuple T hT⟩
  set h := ⟨by simpa only [HasTyOk] using h.1, h.2.set⟩
  bag h := ⟨by have := h.1; simp only [HasTyOk, Bool.and_eq_true] at this; exact this.1, h.2.bag⟩
  bagEq h := by
    have := h.1
    simp only [HasTyOk, Bool.and_eq_true] at this; exact eqTy_of_bagTy_nil _ this.2
  map h := by
    have := h.1
    simp only [HasTyOk, Bool.and_eq_true] at this
    exact ⟨⟨this.1, h.2.mapK⟩, this.2, h.2.mapV⟩
  adt h hc hs := by
    obtain ⟨h, hq⟩ := h
    simp only [HasTyOk, sortArityEq, hs, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨h.1, fun T hm => ⟨hasTy_tsubst (fun x u hu => lookup_zip_hasTy h.2 hu) T
      (hasPsOk_mem (hF _ _ _ _ hc) T hm), ?_⟩⟩
    exact hq.fields (ctorTys_of hc hs h.1) _
      (mem_erase_all_eqcov (List.mem_map_of_mem hm))
  adtEq h hF hq := h.2.eqEv hF hq

/-! ## The check -/

/-- `q` is an instance of `L`. -/
def memQ (L : List (Id × List Ty)) (q : Id × List Ty) : Bool :=
  L.any fun p => p.1 == q.1 && Inox.Lowered.tysEqB p.2 q.2

theorem memQ_sound {L : List (Id × List Ty)} {q : Id × List Ty} (h : memQ L q = true) : q ∈ L := by
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  have : p = q := Prod.ext he.1 (Inox.Lowered.tysEqB_eq he.2)
  exact this ▸ hp

/-- The data types of the fields of the constructors of the sort `s` at `tps`. -/
def fieldAdts (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) :
    List (Id × List Ty) :=
  cs.flatMap fun | .Constructor c _ _ => match ctorTys cs ss s tps c with
    | some Fs => adtsOfL (erase_all Fs)
    | none => []

/-- `k` rounds of adding the data types of the fields of the instances of sorts `todo`. -/
def adtReach (cs : List Constructor) (ss : List ADTSort) :
    Nat → List (Id × List Ty) → List (Id × List Ty) → List (Id × List Ty)
  | 0, L, _ => L
  | k + 1, L, todo =>
    let new := todo.filter fun q => !memQ L q
    if new.isEmpty then L
    else adtReach cs ss k (L ++ new) (new.flatMap fun q => fieldAdts cs ss q.1 q.2)

/-- The constructors of the instance `q` of a sort satisfy `ok` at the types of their fields, whose
data types are in `L`. -/
def covStepB (cs : List Constructor) (ss : List ADTSort) (ok : Id → List Ty → List Ty → Bool)
    (L : List (Id × List Ty)) (q : Id × List Ty) : Bool :=
  cs.all fun | .Constructor c _ _ => match ctorTys cs ss q.1 q.2 c with
    | some Fs => ok q.1 q.2 Fs && (adtsOfL (erase_all Fs)).all (memQ L)
    | none => true

/-- The instances of sorts that `T` reaches, through the fields of their constructors, satisfy `ok`
at the types of these fields. -/
def covB (cs : List Constructor) (ss : List ADTSort) (ok : Id → List Ty → List Ty → Bool) (T : Ty) :
    Bool :=
  let L := adtReach cs ss (ss.length * 8 + 16) [] (adtsOf T)
  L.all (covStepB cs ss ok L) && (adtsOf T).all (memQ L)

/-- `covB` gives `EqCov` where `ok` gives the typing of the equalities. -/
theorem eqCov_of_covB {P : Program} {ok : Id → List Ty → List Ty → Bool}
    (hok : ∀ s tps Fs, ok s tps Fs = true → sortEq (pSs P) s = true → EqEv P s tps Fs) {T : Ty}
    (h : covB (pCs P) (pSs P) ok T = true) : EqCov P T := by
  unfold covB at h
  generalize adtReach _ _ _ [] (adtsOf T) = L at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hL, hT⟩ := h
  have hS : EqClosed P fun s tps => (s, tps) ∈ L := by
    intro s tps hs c Fs hF
    have hst := hL _ hs
    have hF0 := hF
    unfold ctorTys at hF
    split at hF
    · rename_i c0 s' fs s0 tparams inv eq hc hss
      obtain ⟨hm, s1, fs1, hk⟩ := Inox.Simplified.lookup_ctor_mem hc
      cases hk
      have := List.all_eq_true.mp hst _ hm
      simp only [hF0, Bool.and_eq_true, List.all_eq_true] at this
      exact ⟨hok s tps Fs this.1, fun F hF q hq => memQ_sound (this.2 q (adtsOfL_mem hF q hq))⟩
    · cases hF
  exact fun q hq => ⟨_, hS, memQ_sound (hT q hq)⟩

/-- `EqCov`, as a check: the instances of sorts that `T` reaches have the typing of their
equalities (`eqEvB`), if any. -/
def eqCovB (P : Program) (T : Ty) : Bool :=
  covB (pCs P) (pSs P) (fun s tps Fs => !sortEq (pSs P) s || eqEvB P s tps Fs) T

/-- `eqCovB` doesn't read the interpretations of the program. -/
theorem eqCovB_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} (T : Ty) :
    eqCovB (.Program fs cs ss is fe ft) T = eqCovB (.Program fs cs ss is' fe ft) T := rfl

theorem eqCovB_ok {P : Program} {T : Ty} (h : eqCovB P T = true) : EqCov P T :=
  eqCov_of_covB (fun s tps Fs h he => eqEvB_ok (by simpa [he] using h)) h

/-- `eqCovB` reads the functions, the constructors and the sorts of the program only. -/
theorem eqCovB_program (P : Program) (is : List Interpretation) (fe : FunctionEquality) (ft : FunctionTypes)
    (T : Ty) : eqCovB (.Program (progFuns P) (pCs P) (pSs P) is fe ft) T = eqCovB P T := by
  cases P; rfl

/-- `eqCovB` in the programs of the functions `fs`, the constructors `cs` and the sorts `ss`. -/
def eqCovFs (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  eqCovB (.Program fs cs ss [] .NoFunctionEquality .PartialFunctions) T

theorem eqCovFs_ok {P : Program} {T : Ty} (h : eqCovFs (progFuns P) (pCs P) (pSs P) T = true) :
    EqCov P T := eqCovB_ok (by rwa [eqCovFs, eqCovB_program] at h)

/-- The instances of sorts that `T` reaches have no equality of their own: `EqCov` in any program
of these constructors and sorts. -/
def eqFreeB (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  covB cs ss (fun s _ _ => !sortEq ss s) T

theorem eqCov_of_eqFree {P : Program} {T : Ty} (h : eqFreeB (pCs P) (pSs P) T = true) : EqCov P T :=
  eqCov_of_covB (fun s _ _ h he => by simp [he] at h) h

end Inox.Joined
