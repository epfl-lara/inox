/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltClauses
public import Inox.Joined.SetUnfold
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The clauses of the quotients inside of the variables of a query

A variable of a query may hold values of a quotient in its fields: an option of one, or a list of these.
What the values of the variables of the input are lowered to holds the classes that the class functions
give, so that a field of the datatype of a quotient is its own class, wherever it is in the value. The
solver states this of the terms that select such a field, where the value is of the constructors that
the selections are of. `partX` gives these clauses, for the terms of the steps:

- `(=> (is-c p) (= (sel p) (g (sel p))))`, where `sel` selects a field of the constructor `c` of the
  datatype of the variable `p`, and the field is of the datatype of the quotient whose class function is
  `g`; under the tests of each constructor on the way for deeper fields;
- `(=> (is-c p) (= (= (sel p) t) (f (rep (sel p)) (rep t))))`, where `t` is a class or another such field,
  and `f` the equivalence of the quotient.

A datatype of one constructor has no test. `partX_holds` proves that each holds in every intended model
of a solution of the query where the fields of the values of the variables are their own classes
(`PartOf`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined (PartOf)

/-- The type of the term `t`, one that `B` gives a type or a field or component of one, with the tests of the
constructors that its selections are of. -/
def rootTy (D : List Data) (B : SmtTerm → Option Ty) : SmtTerm → Option (List SmtTerm × Ty)
  | .Apply (.DtSel s dd i j) a => match rootTy D B a with
    | some (gs, .ADTType n []) => match D.find? (·.name == n) with
      | some d => match d.ctors[i]? with
        | some (_, fs) => match fs[j]? with
          | some f => if s = nm d.name ∧ dd = d.decl then
              some (if d.ctors.length = 1 then gs else .Apply (.DtTester s dd i) a :: gs, f.2) else none
          | none => none
        | none => none
      | none => none
    | some (gs, .TupleType Ts) => match findTuple D (trTs D Ts), Ts[j]? with
      | some d, some U => if s = nm d.name ∧ dd = d.decl ∧ i = 0 then some (gs, U) else none
      | _, _ => none
    | _ => none
  | t => (B t).map ([], ·)

/-- `rootTy`, where `B` is asked first of each selection too: a selection that `B` gives a type has no tests. -/
def rootTyB (D : List Data) (B : SmtTerm → Option Ty) : SmtTerm → Option (List SmtTerm × Ty)
  | .Apply (.DtSel s dd i j) a => match B (.Apply (.DtSel s dd i j) a) with
    | some T => some ([], T)
    | none => match rootTyB D B a with
      | some (gs, .ADTType n []) => match D.find? (·.name == n) with
        | some d => match d.ctors[i]? with
          | some (_, fs) => match fs[j]? with
            | some f => if s = nm d.name ∧ dd = d.decl then
                some (if d.ctors.length = 1 then gs else .Apply (.DtTester s dd i) a :: gs, f.2) else none
            | none => none
          | none => none
        | none => none
      | some (gs, .TupleType Ts) => match findTuple D (trTs D Ts), Ts[j]? with
        | some d, some U => if s = nm d.name ∧ dd = d.decl ∧ i = 0 then some (gs, U) else none
        | _, _ => none
      | _ => none
  | t => (B t).map ([], ·)

/-- The type of the term `t`, where it is one of the variables `ys`. -/
def varTy (D : List Data) (Γ : List (Id × Ty)) (ys : List Id) : SmtTerm → Option Ty
  | .UConst s A => ys.findSome? fun y => match Γ.lookup y with
    | some T => if s = nm y ∧ A = trT D T then some T else none
    | none => none
  | _ => none

/-- The type of the term `t`, one of the variables `ys` or a field or component of one, with the tests of the
constructors that its selections are of. -/
def partTy (D : List Data) (Γ : List (Id × Ty)) (ys : List Id) : SmtTerm → Option (List SmtTerm × Ty) :=
  rootTy D (varTy D Γ ys)

/-- The fields among the terms `ts` of the datatype of `q` of terms that `B` gives a type, with their tests, as
items of `quotClausesOf`. -/
def fieldItems (D : List Data) (q : ClassSig) (k : ClassShape) (B : SmtTerm → Option Ty)
    (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.filterMap fun t => match t with
    | .Apply (.DtSel _ _ _ _) _ => match rootTyB D B t with
      | some (gs, T) => if tyBeq T (.ADTType q.d []) then some (gs, t, k.sel t) else none
      | none => none
    | _ => none

/-- The type of the term `t`, one of the variables `ys`, or a term whose normal form by `nf` is a field or
component of one under no tests. -/
def normTy (D : List Data) (Γ : List (Id × Ty)) (ys : List Id) (nf : SmtTerm → SmtTerm) (t : SmtTerm) : Option Ty :=
  match varTy D Γ ys t with
  | some T => some T
  | none => match rootTy D (varTy D Γ ys) (nf t) with
    | some ([], T) => some T
    | _ => none

/-- The fields among the terms `ts` of the datatype of `q` of the variables `ys`, also through terms whose normal
forms by `nf` are parts of these (`fieldItems`). -/
def partItems (D : List Data) (q : ClassSig) (k : ClassShape) (Γ : List (Id × Ty)) (ys : List Id)
    (ts : List SmtTerm) (nf : SmtTerm → SmtTerm := id) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  fieldItems D q k (normTy D Γ ys nf) ts

/-- The constants among the terms `ts` whose normal forms by `nf` are classes of `q` (`classItems`), with the
selections of their fields. -/
def normItems (D : List Data) (q : ClassSig) (k : ClassShape) (nf : SmtTerm → SmtTerm) (ts : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  ts.filterMap fun t => match t with
    | .UConst _ _ => if (classItems D q k [nf t]).isEmpty then none else some (t, k.sel t)
    | _ => none

/-- The items of the quotient `q` among the terms `ts`, with their tests: the fields of the variables `ys`
(`partItems`), and without tests the calls of the class function and the constructions (`classItems`) and
the variables `Γ` (`varItems`). -/
def testedItems (D : List Data) (q : ClassSig) (k : ClassShape) (Γ : List (Id × Ty)) (ys : List Id)
    (ts : List SmtTerm) (nf : SmtTerm → SmtTerm := id) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  partItems D q k Γ ys ts nf ++ (classItems D q k ts ++ normItems D q k nf ts ++ varItems D q k Γ).map ([], ·)

/-- The clauses of the items `ps`, under their tests: each is its own class, and is equal to one of `all`
where their representations are equivalent. -/
def itemClauses (D : List Data) (k : ClassShape) (ps all : List (List SmtTerm × SmtTerm × SmtTerm)) :
    List SmtTerm :=
  let pair := fun (a b : List SmtTerm × SmtTerm × SmtTerm) =>
    impsOf (a.1 ++ b.1) (.eq (.eq a.2.1 b.2.1) (k.eqv D a.2.2 b.2.2))
  ps.map (fun p => impsOf p.1 (.eq p.2.1 (k.cls D p.2.1))) ++
    (k.paired ps).flatMap fun a => all.flatMap fun b => [pair a b, pair b a]

/-- The clauses of the fields of the variables `ys` among the terms `ts` for the quotient `q`. -/
def partClausesOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ys : List Id) (ts : List SmtTerm)
    (q : ClassSig) (nf : SmtTerm → SmtTerm := id) : List SmtTerm :=
  match classShape D S q with
  | none => []
  | some k => itemClauses D k (partItems D q k Γ ys ts nf) (testedItems D q k Γ ys ts nf)

/-- The clauses of the fields of the variables `ys` for the quotients `qs`, for the terms of the steps of
`r`. -/
def partX (r : TermSteps) (ys : List Id) (qs : List ClassSig) : List SmtTerm :=
  let ts := stepSubterms r
  let p := Inox.Rules.pathsI r
  qs.flatMap fun q => partClausesOf (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ys ts q p.normSel

section Sound

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
/-- A clause under tests is a Boolean, and holds where it does if the tests hold. -/
theorem impsOf_holds {M : SmtModel} {c : SmtTerm} (hb : ∃ b, __smtx_model_eval M c = .Boolean b) :
    ∀ {gs : List SmtTerm}, (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) →
      (∃ b, __smtx_model_eval M (impsOf gs c) = .Boolean b) ∧
      (((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → __smtx_model_eval M c = .Boolean true) →
        __smtx_model_eval M (impsOf gs c) = .Boolean true)
  | [], _ => ⟨hb, fun h => h fun _ h => by cases h⟩
  | g :: gs, hgs => by
    obtain ⟨b, hg⟩ := hgs g List.mem_cons_self
    obtain ⟨⟨b', hb'⟩, ih⟩ := impsOf_holds hb fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    show (∃ x, __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (impsOf gs c)) = _) ∧
      (_ → __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (impsOf gs c)) = _)
    refine ⟨by rw [hg, hb']; exact ⟨_, rfl⟩, fun h => ?_⟩
    cases b with
    | false => rw [hg, hb']; rfl
    | true => rw [hg, ih fun h' => h (List.forall_mem_cons.mpr ⟨hg, h'⟩)]; rfl

/-- The value `w`, of the type `U`, is a part of the value `v` of the type `T` (`PartOf`), or an element of a
set that is one. -/
def InPart (D : List Data) (v : Value) (T : Ty) (w : Value) (U : Ty) : Prop :=
  PartOf D v T w U ∨ ∃ B xs, PartOf D v T (.SetV B xs) (.SetType U) ∧ w ∈ xs

variable (D) in
/-- The value of the term is a field, of the type `T`, of the value of one of the variables `ys`. -/
def IsPart (Γ : List (Id × Ty)) (ys : List Id) (env : Env) (M : SmtModel) (t : SmtTerm) (T : Ty) : Prop :=
  ∃ y ∈ ys, ∃ T0 v w, Γ.lookup y = some T0 ∧ lookup_var (env_vars env) y = .Ok v ∧
    PartOf D v T0 w T ∧ HasV D w T ∧ __smtx_model_eval M t = trV D w

/-- A term that `rootTy` gives the type `T` has the value of a field, of the type `T`, of a value of one that `B`
gives a type, where `Good` holds of the values of these. -/
theorem rootTy_sound (hD : DataOk D) {B : SmtTerm → Option Ty} {Good : Value → Ty → Prop} {M : SmtModel}
    (hB : ∀ t T, B t = some T → ∃ v, HasV D v T ∧ Good v T ∧ __smtx_model_eval M t = trV D v) :
    ∀ (t : SmtTerm) {gs : List SmtTerm} {T : Ty},
      rootTy D B t = some (gs, T) → (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
        ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → ∃ T0 v w, Good v T0 ∧ PartOf D v T0 w T ∧
          HasV D w T ∧ __smtx_model_eval M t = trV D w) := by
  intro t
  fun_induction rootTy D B t with
  | case1 s dd i j a gs0 n ha d hd c fs hi f hj he ih =>
    intro gs T h
    obtain ⟨rfl, rfl⟩ := he
    cases h
    obtain ⟨ih1, ih2⟩ := ih ha
    have hdm := List.mem_of_find?_eq_some hd
    have hn : d.name = n := by simpa using List.find?_some hd
    subst hn
    have hb : ∃ b, __smtx_model_eval M (.Apply (.DtTester (nm d.name) d.decl i) a) = .Boolean b := by
      simp only [__smtx_model_eval, __smtx_model_eval_dt_tester]
      exact ⟨_, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · split
      · exact ih1
      · exact List.forall_mem_cons.mpr ⟨hb, ih1⟩
    obtain ⟨T0, v, w, h1, h3, h4, h5⟩ := ih2 fun g hg => h g (by split <;> simp [hg])
    obtain ⟨c', us, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data h4
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain rfl : d' = d := data_eq_of_name hD.nodup hd' hdm hname
    obtain rfl : i' = i := by
      split at h
      · next h1 =>
        have a1 := (List.getElem?_eq_some_iff.mp hi).1
        have a2 := (List.getElem?_eq_some_iff.mp hi').1
        omega
      · have := h _ List.mem_cons_self
        simp only [__smtx_model_eval, h5, __smtx_model_eval_dt_tester, trV, hc', trVs_eq, head_applyVs,
          __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq,
          SmtValue.DtCons.injEq, true_and] at this
        exact this
    rw [hi] at hi'
    cases hi'
    have hlen : us.length = fs.length := by simpa using hvs.length_eq
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨T0, v, us[j], h1, .field h3 hc' hw hj,
      Inox.Bridge.forall₂_getElem? hvs hw (by simp [hj]), eval_field hD hc' hlen hw h5⟩
  | case6 s dd i j a gs Ts ha d U hj hd he ih =>
    intro gs' T h
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases h
    obtain ⟨ih1, ih2⟩ := ih ha
    refine ⟨ih1, fun h => ?_⟩
    obtain ⟨T0, v, w, h1, h3, h4, h5⟩ := ih2 h
    obtain ⟨us, rfl, hvs⟩ := hasV_tuple h4
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hl := hvs.length_eq
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨T0, v, us[j], h1, .comp h3 hw hj, Inox.Bridge.forall₂_getElem? hvs hw hj,
      eval_sel (tupSorts_spec (findTuple_spec hd).2).2 (by simp [trTs_eq, hl]) hw
        (h5.trans (trV_tuple hD hd hvs))⟩
  | case10 t =>
    intro gs T h
    obtain ⟨T', hT, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    obtain ⟨v, h1, h2, h3⟩ := hB _ _ hT
    exact ⟨fun _ h => (by cases h), fun _ => ⟨_, v, v, h2, .self, h1, h3⟩⟩
  | _ => intro gs T h; cases h

/-- A term that `rootTyB` gives the type `T` has the value of a field, of the type `T`, of a value of one that `B`
gives a type, where `Good` holds of the values of these. -/
theorem rootTyB_sound (hD : DataOk D) {B : SmtTerm → Option Ty} {Good : Value → Ty → Prop} {M : SmtModel}
    (hB : ∀ t T, B t = some T → ∃ v, HasV D v T ∧ Good v T ∧ __smtx_model_eval M t = trV D v) :
    ∀ (t : SmtTerm) {gs : List SmtTerm} {T : Ty},
      rootTyB D B t = some (gs, T) → (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
        ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → ∃ T0 v w, Good v T0 ∧ PartOf D v T0 w T ∧
          HasV D w T ∧ __smtx_model_eval M t = trV D w) := by
  intro t
  fun_induction rootTyB D B t with
  | case1 s dd i j a T0 hT =>
    intro gs T h
    cases h
    obtain ⟨v, h1, h2, h3⟩ := hB _ _ hT
    exact ⟨fun _ h => (by cases h), fun _ => ⟨_, v, v, h2, .self, h1, h3⟩⟩
  | case2 s dd i j a hn gs0 n ha d hd c fs hi f hj he ih =>
    intro gs T h
    obtain ⟨rfl, rfl⟩ := he
    cases h
    obtain ⟨ih1, ih2⟩ := ih ha
    have hdm := List.mem_of_find?_eq_some hd
    have hn : d.name = n := by simpa using List.find?_some hd
    subst hn
    have hb : ∃ b, __smtx_model_eval M (.Apply (.DtTester (nm d.name) d.decl i) a) = .Boolean b := by
      simp only [__smtx_model_eval, __smtx_model_eval_dt_tester]
      exact ⟨_, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · split
      · exact ih1
      · exact List.forall_mem_cons.mpr ⟨hb, ih1⟩
    obtain ⟨T0, v, w, h1, h3, h4, h5⟩ := ih2 fun g hg => h g (by split <;> simp [hg])
    obtain ⟨c', us, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data h4
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain rfl : d' = d := data_eq_of_name hD.nodup hd' hdm hname
    obtain rfl : i' = i := by
      split at h
      · next h1 =>
        have a1 := (List.getElem?_eq_some_iff.mp hi).1
        have a2 := (List.getElem?_eq_some_iff.mp hi').1
        omega
      · have := h _ List.mem_cons_self
        simp only [__smtx_model_eval, h5, __smtx_model_eval_dt_tester, trV, hc', trVs_eq, head_applyVs,
          __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq,
          SmtValue.DtCons.injEq, true_and] at this
        exact this
    rw [hi] at hi'
    cases hi'
    have hlen : us.length = fs.length := by simpa using hvs.length_eq
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨T0, v, us[j], h1, .field h3 hc' hw hj,
      Inox.Bridge.forall₂_getElem? hvs hw (by simp [hj]), eval_field hD hc' hlen hw h5⟩
  | case7 s dd i j a hn gs Ts ha d U hj hd he ih =>
    intro gs' T h
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases h
    obtain ⟨ih1, ih2⟩ := ih ha
    refine ⟨ih1, fun h => ?_⟩
    obtain ⟨T0, v, w, h1, h3, h4, h5⟩ := ih2 h
    obtain ⟨us, rfl, hvs⟩ := hasV_tuple h4
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hl := hvs.length_eq
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨T0, v, us[j], h1, .comp h3 hw hj, Inox.Bridge.forall₂_getElem? hvs hw hj,
      eval_sel (tupSorts_spec (findTuple_spec hd).2).2 (by simp [trTs_eq, hl]) hw
        (h5.trans (trV_tuple hD hd hvs))⟩
  | case11 t =>
    intro gs T h
    obtain ⟨T', hT, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    obtain ⟨v, h1, h2, h3⟩ := hB _ _ hT
    exact ⟨fun _ h => (by cases h), fun _ => ⟨_, v, v, h2, .self, h1, h3⟩⟩
  | _ => intro gs T h; cases h

/-- The value `v` is that of one of the variables `ys`, of the type `T`. -/
def IsVar (Γ : List (Id × Ty)) (ys : List Id) (env : Env) (v : Value) (T : Ty) : Prop :=
  ∃ y ∈ ys, Γ.lookup y = some T ∧ lookup_var (env_vars env) y = .Ok v

theorem varTy_sound {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    {M : SmtModel} (hV : VarsOk D Γ env M) (t : SmtTerm) (T : Ty) (h : varTy D Γ ys t = some T) :
    ∃ v, HasV D v T ∧ IsVar Γ ys env v T ∧ __smtx_model_eval M t = trV D v := by
  unfold varTy at h
  split at h
  swap
  · cases h
  obtain ⟨y, hy, h1⟩ := List.exists_of_findSome?_eq_some h
  split at h1
  · next T0 hl =>
    split at h1
    · next he =>
      obtain ⟨rfl, rfl⟩ := he
      cases h1
      obtain ⟨v, hv, hT⟩ := hvars y _ hl
      exact ⟨v, hT, ⟨y, hy, hl, hv⟩, hV y _ hl v hv⟩
    · cases h1
  · cases h1

theorem partTy_sound (hD : DataOk D) {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    {M : SmtModel} (hV : VarsOk D Γ env M) (t : SmtTerm) {gs : List SmtTerm} {T : Ty}
    (h : partTy D Γ ys t = some (gs, T)) : (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
      ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → IsPart D Γ ys env M t T) := by
  obtain ⟨h1, h2⟩ := rootTy_sound hD (varTy_sound hvars hV) t h
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨T0, v, w, ⟨y, hy, a1, a2⟩, a3, a4, a5⟩ := h2 h
  exact ⟨y, hy, T0, v, w, a1, a2, a3, a4, a5⟩

omit [FunTyping] [FunCodes] in
theorem partOf_trans {u v w : Value} {U T W : Ty} (h1 : PartOf D u U v T) :
    PartOf D v T w W → PartOf D u U w W
  | .self => h1
  | .field h hc hw hf => .field (partOf_trans h1 h) hc hw hf
  | .comp h hw hU => .comp (partOf_trans h1 h) hw hU

/-- A term that `normTy` gives a type has the value of a part of the value of one of the variables `ys`, where the
normal forms by `nf` have the values of the terms. -/
theorem normTy_sound (hD : DataOk D) {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    {M : SmtModel} (hV : VarsOk D Γ env M) {nf : SmtTerm → SmtTerm}
    (hnf : ∀ t, __smtx_model_eval M (nf t) = __smtx_model_eval M t) (t : SmtTerm) (T : Ty)
    (h : normTy D Γ ys nf t = some T) :
    ∃ w, HasV D w T ∧ (∃ T0 v, IsVar Γ ys env v T0 ∧ PartOf D v T0 w T) ∧ __smtx_model_eval M t = trV D w := by
  unfold normTy at h
  split at h
  · next T' hT =>
    cases h
    obtain ⟨v, h1, h2, h3⟩ := varTy_sound hvars hV t _ hT
    exact ⟨v, h1, ⟨_, v, h2, .self⟩, h3⟩
  · split at h
    · next T' hT =>
      cases h
      obtain ⟨-, h2⟩ := rootTy_sound hD (varTy_sound hvars hV) (nf t) hT
      obtain ⟨T0, v, w, a1, a2, a3, a4⟩ := h2 fun _ h => by cases h
      exact ⟨w, a3, ⟨T0, v, a1, a2⟩, (hnf t).symm.trans a4⟩
    · cases h

variable (G O P D) in
/-- The tests of the item are Booleans, and it is one of the quotient `q` (`ItemOk`) where they hold. -/
def TestedOk (q : ClassSig) (M : SmtModel) (p : List SmtTerm × SmtTerm × SmtTerm) : Prop :=
  (∀ g ∈ p.1, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
    ((∀ g ∈ p.1, __smtx_model_eval M g = .Boolean true) → ItemOk G O P D q M p.2)

/-- The items `fieldItems` are ones where the fields of the values of the terms that `B` gives a type are their
own classes. -/
theorem fieldItems_ok (hD : DataOk D) {q : ClassSig} {k : ClassShape} {fx : Id}
    (hct : findCtor D q.c = some (k.d, k.i, [(fx, k.T)])) (hq : ClassOk G O P D q)
    {B : SmtTerm → Option Ty} {Good : Value → Ty → Prop} {M : SmtModel}
    (hB : ∀ t T, B t = some T → ∃ v, HasV D v T ∧ Good v T ∧ __smtx_model_eval M t = trV D v)
    (hG : ∀ v T w, Good v T → PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w) {ts : List SmtTerm} :
    ∀ p ∈ fieldItems D q k B ts, TestedOk G O P D q M p := by
  intro p hp
  obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hp
  split at ht
  swap
  · cases ht
  split at ht
  swap
  · cases ht
  next gs T hT =>
  split at ht
  swap
  · cases ht
  next he =>
  cases ht
  cases tyBeq_eq _ _ he
  obtain ⟨h1, h2⟩ := rootTyB_sound hD hB _ hT
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨T0, v, w, a1, a3, a4, a5⟩ := h2 h
  have hww := hG v T0 w a1 a3
  obtain ⟨x, rfl⟩ := hq.shape w a4
  exact ⟨x, _, a4, hww, a4, hww, a5, eval_sel1 hD hct a5⟩

/-- The items `testedItems` are ones in a model, where the normal forms by `nf` have the values of the terms, where the calls and the variables agree with a solution
whose variables `ys` have fields that are their own classes. -/
theorem testedItems_okN (hty : LogosTyping) {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    {q : ClassSig} {ts : List SmtTerm} (hq : ClassOk G O P D q)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hown : ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    (hparts : ∀ y ∈ ys, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hV : VarsOk D Γ env M) {k : ClassShape} (hk : classShape D S q = some k) {nf : SmtTerm → SmtTerm}
    (hnf : ∀ t, __smtx_model_eval M (nf t) = __smtx_model_eval M t) :
    ∀ p ∈ testedItems D q k Γ ys ts nf, TestedOk G O P D q M p := by
  obtain ⟨fx, hct, -, -, -, -, -, -, -, -, hDc, -⟩ := classShape_spec hk
  have hD := dataOk_of_check hDc
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact fieldItems_ok hD hct hq (normTy_sound hD hvars hV hnf)
      (fun v T w ⟨T0, v0, ⟨y, hy, h1, h2⟩, h3⟩ hw => hparts y hy T0 v0 w h1 h2 (partOf_trans h3 hw)) p hp
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
    refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
    rcases List.mem_append.mp hit with h | h
    rcases List.mem_append.mp h with h | h
    · exact classItems_ok hty hk hq hw hC _ h
    · obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp h
      split at ht
      · next s A =>
        split at ht
        · cases ht
        next hne =>
        cases ht
        obtain ⟨it, hit'⟩ := List.exists_mem_of_ne_nil _ (by simpa using hne)
        obtain ⟨x, w, -, -, hwT, hww, h1, -⟩ := classItems_ok hty hk hq hw hC it hit'
        have hfst : it.1 = nf (.UConst s A) := by
          simp only [classItems, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hit'
          split at hit'
          · split at hit'
            · rcases List.mem_append.mp hit' with h | h
              · split at h
                · rw [List.mem_singleton.mp h]
                · rcases List.mem_cons.mp h with h | h
                  · rw [h]
                  · rw [List.mem_singleton.mp h]
              · rw [List.mem_singleton.mp h]
            · simp at hit'
          · simp at hit'
        rw [hfst, hnf] at h1
        obtain ⟨y, rfl⟩ := hq.shape w hwT
        exact ⟨y, _, hwT, hww, hwT, hww, h1, eval_sel1 hD hct h1⟩
      · cases ht
    · exact varItems_ok hk hq (fun x hx => (hvars x _ hx).imp fun v h => ⟨h.1, h.2, hown x hx v h.1⟩) hV
        _ h

/-- The items `testedItems` are ones in a model where the calls and the variables agree with a solution
whose variables `ys` have fields that are their own classes. -/
theorem testedItems_ok (hty : LogosTyping) {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    {q : ClassSig} {ts : List SmtTerm} (hq : ClassOk G O P D q)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hown : ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    (hparts : ∀ y ∈ ys, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hV : VarsOk D Γ env M) {k : ClassShape} (hk : classShape D S q = some k) :
    ∀ p ∈ testedItems D q k Γ ys ts, TestedOk G O P D q M p :=
  testedItems_okN hty hq hvars hown hparts hw hC hV hk fun _ => rfl

/-- The clauses of items hold in a model where they are ones. -/
theorem itemClauses_hold {q : ClassSig} (hq : ClassOk G O P D q) {k : ClassShape}
    (hk : classShape D S q = some k) {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M)
    (hPC : ∀ m, PCallsOk G O P D S m M) {ps all : List (List SmtTerm × SmtTerm × SmtTerm)}
    (hps : ∀ p ∈ ps, TestedOk G O P D q M p) (hall : ∀ p ∈ all, TestedOk G O P D q M p) :
    ∀ c ∈ itemClauses D k ps all, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  have hbool : ∀ a b, ∃ β, __smtx_model_eval M (.eq a b) = .Boolean β := fun a b => by
    simp only [__smtx_model_eval]
    exact eval_eq_bool _ _
  have hpair : k.hasF = true → ∀ a b : List SmtTerm × SmtTerm × SmtTerm, TestedOk G O P D q M a →
      TestedOk G O P D q M b →
      __smtx_model_eval M (impsOf (a.1 ++ b.1) (.eq (.eq a.2.1 b.2.1) (k.eqv D a.2.2 b.2.2))) =
        .Boolean true := fun hkf a b ha hb =>
    (impsOf_holds (hbool _ _) fun g hg => (List.mem_append.mp hg).elim (ha.1 g) (hb.1 g)).2 fun h =>
      pair_holds hk hq hkf hC hPC (ha.2 fun g hg => h g (List.mem_append_left _ hg))
        (hb.2 fun g hg => h g (List.mem_append_right _ hg))
  simp only [itemClauses, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with ⟨p, hp, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact (impsOf_holds (hbool _ _) (hps p hp).1).2 fun h => (cls_holds hk hC ((hps p hp).2 h)).2
  · obtain ⟨hkf, ha⟩ := ClassShape.mem_paired ha
    exact hpair hkf a b (hps a ha) (hall b hb)
  · obtain ⟨hkf, ha⟩ := ClassShape.mem_paired ha
    exact hpair hkf b a (hall b hb) (hps a ha)

/-- The clauses of the fields hold in a model where the calls and the variables agree with a solution
whose variables `ys` have fields that are their own classes. -/
theorem partClausesOf_hold (hty : LogosTyping) {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    {q : ClassSig} {ts : List SmtTerm} (hq : ClassOk G O P D q)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hown : ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    (hparts : ∀ y ∈ ys, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hPC : ∀ m, PCallsOk G O P D S m M) (hV : VarsOk D Γ env M) {nf : SmtTerm → SmtTerm}
    (hnf : ∀ t, __smtx_model_eval M (nf t) = __smtx_model_eval M t) :
    ∀ c ∈ partClausesOf D S Γ ys ts q nf, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold partClausesOf at hc
  split at hc
  · cases hc
  next k hk =>
  have hall := testedItems_okN (ts := ts) hty hq hvars hown hparts hw hC hV hk hnf
  exact itemClauses_hold hq hk hC hPC (fun p hp => hall p (List.mem_append_left _ hp)) hall c hc

/-- The clauses `partX r ys qs` hold in the intended models of a solution of the query of `r` where the
graph and the program say of each quotient of `qs` what `ClassOk` says, and the fields of the values of
the variables `ys` of the datatypes of the quotients are their own classes. -/
theorem partX_holds (hty : LogosTyping) {r : TermSteps} {ys : List Id} {qs : List ClassSig} {env : Env}
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q)
    (hvars : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hown : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
      some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v → ClassOf G O P (dataOf r) q v v)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ys, ∀ T v w,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → PartOf (dataOf r) v T w (.ADTType q.d []) →
      ClassOf G O P (dataOf r) q w w) :
    ∀ M, Inox.Rules.Intended G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M →
      Satisfies M (extend r.base r.fresh) →
      (∀ t, __smtx_model_eval M ((Inox.Rules.pathsI r).normSel t) = __smtx_model_eval M t) →
      ∀ c ∈ partX r ys qs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro M hM hsat hnf c hc
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  exact partClausesOf_hold hty (hok q hq) hvars (hown q hq) (hparts q hq) hsat.1 hM.1.1 hM.1.2.2 hM.1.2.1 hnf c hc

end Sound

end Inox.Certify
