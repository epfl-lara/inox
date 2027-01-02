/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassEq
public import Inox.Joined.FirstOrder
public import Inox.Joined.LinkCodes
public import Inox.Joined.QuotFacts
public import Inox.Joined.RepTyped
public import Inox.Lowered.QuotientApps
public import Inox.Lowered.QuotientReps
public import Inox.Quotient.CongruentArgs
public import Inox.Quotient.ConstructedTypes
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
# The dispatchers of the query of an input with quotients

The graph of the query answers the dispatchers of the function values of an input with quotients
with the lowering of the results of the applications (`appsBy`). This is a function of the code and
of the lowerings of the arguments (`appsAgree_congruent`) where the source graph answers these
function values with their results, and they are congruent, as the solver assumes
(`QuotientAssumption`): function values of one code are of one class, and have the same results on
the same arguments, and a congruent function value has equal results on arguments of one lowering.

The dispatchers then answer with values of their types, and with the same one for the arguments that
are the same SMT value (`graphTy_apps`).

An argument may be a function value of a dispatcher, which has a code as well (`ArgKind`): the function
applied to it is congruent where such arguments are the same (`CongruentT`), and those of one code are of
one class.

Limit: the other arguments and the results are of types whose values the program compares, of the kinds of
`repKind`.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE Veq Shape Laws GLaws Alike CongruentT ArgRel ArgsRel GoodArg goodArg_data SortsCmp TypedRep CmpArgs cmpT cmpA shapeT
  shapeA fieldShapes classGraph inList allCtors allCtors_ok fieldTysB)

/-! ## Values of one class -/

mutual
/-- The type is one of scalars, of an instance of `W`, or of tuples of such types: its values hold no
function value nor collection where the fields of the instances are of such types (`plainInst`). -/
def plainTyB (W : List (Id × List Ty)) : Ty → Bool
  | .TupleType ts => plainTysB W ts
  | .ADTType s tps => inList W s tps
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | _ => false
def plainTysB (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => plainTyB W t && plainTysB W ts
end

theorem plainTysB_mem {W : List (Id × List Ty)} : ∀ {ts : List Ty}, plainTysB W ts = true →
    ∀ t ∈ ts, plainTyB W t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [plainTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact plainTysB_mem h.2 t ht

/-- The fields of the instance `p` are of the types of `plainTyB`. -/
def plainInst (P : Program) (W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c => match fieldTysB P c p.2 with
    | some ts => plainTysB W ts
    | none => true

theorem plains_of_zip : ∀ {vs : List Value} {ts : List Ty}, vs.length = ts.length →
    (∀ p ∈ vs.zip ts, Plain p.1) → Plains vs
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | v :: vs, t :: ts, h, hp => ⟨hp (v, t) (.head _), plains_of_zip (by simpa using h) fun p hm => hp p (.tail _ hm)⟩

/-- The values of the types of `plainTyB` hold no function value nor collection. -/
theorem plain_of_hasE {O : Oracle} {P : Program} {W : List (Id × List Ty)}
    (hW : ∀ p ∈ W, plainInst P W p = true) {T : Ty} {v : Value} (h : HasE O P T v) :
    plainTyB W T = true → Plain v := by
  induction h with
  | @prim T v h => intro hT; cases T <;> cases v <;> trivial
  | generic => exact fun _ => trivial
  | tuple hl _ ih =>
    exact fun hT => plains_of_zip hl fun p hp => ih p hp (plainTysB_mem hT _ (List.of_mem_zip hp).2)
  | set | bag | map | clo | prop => intro hT; cases hT
  | adt hc hf hl _ _ ih =>
    intro hT
    have h := allCtors_ok (hW _ (Inox.Quotient.inList_mem hT)) hc
    simp only [Inox.Quotient.fieldTysB_eq, hf] at h
    exact plains_of_zip hl fun p hp => ih p hp (plainTysB_mem h _ (List.of_mem_zip hp).2)

/-- The value `v` is of the erased type `t`, and its collections are stored, where the program compares the datatypes of `t`; where it
doesn't (`adtsCmpT`), so that the values may hold function values, or `t` is a type of functions or of tuples that hold them, `v` is of `t` as `TCV` says. -/
def ArgTyped (O : Oracle) (P : Program) (t : Ty) (v : Value) : Prop :=
  (Inox.Quotient.fnFreeT t = true → Inox.Quotient.adtsCmpT P t = true → HasE O P t v ∧ Inox.Quotient.Stored O P t v) ∧
    (Inox.Quotient.fnFreeT t = false ∨ Inox.Quotient.adtsCmpT P t = false → TCV O P t v)

/-- The results of the function value on values of the types `ts` are of the type `u`, and their collections
are stored, where the results hold no function values: `u` has no types of functions, and the program compares
its datatypes. -/
def FnTyped (O : Oracle) (P : Program) (ts : List Ty) (u : Ty) (w : Value) : Prop :=
  Inox.Quotient.fnFreeT u = true → Inox.Quotient.adtsCmpT P u = true → ∀ vs, vs.length = ts.length → (∀ p ∈ vs.zip ts, ArgTyped O P p.2 p.1) →
    ∀ n r, fapply noGraph O P n w vs = .Ok r → HasE O P u r ∧ Inox.Quotient.Stored O P u r

theorem fnFree_of_detB {W : Id → List Ty → Bool} : ∀ {t : Ty}, Inox.Quotient.detB W t = true → Inox.Quotient.fnFreeT t = true
  | .TupleType ts, h => by
    simp only [Inox.Quotient.detB] at h
    simp only [Inox.Quotient.fnFreeT]
    exact go h
  | .FunctionType _ _, h | .PiType _ _, h => by simp [Inox.Quotient.detB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .SetType _, _
  | .BagType _, _ | .MapType _ _, _ | .ADTType _ _, _ | .RefinementType _ _ _, _ | .SigmaType _ _, _
  | .PropType, _ => rfl
where go : ∀ {ts : List Ty}, Inox.Quotient.detBs W ts = true → Inox.Quotient.fnFreeA ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [Inox.Quotient.detBs, Bool.and_eq_true] at h
    simp only [Inox.Quotient.fnFreeA, fnFree_of_detB h.1, go h.2, Bool.and_self]

/-- The values of the types `ts` that no functions are of are typed at these, where these are types of data. -/
theorem argTyped_det {O : Oracle} {P P0 : Program} (hO : O.Sound) (hT : O.TypingWF P0)
    {W : Id → List Ty → Bool} (hW : Inox.Quotient.DetFields O P W) (hI : Inox.Quotient.InvDet O P W) {t : Ty}
    (ht : Inox.Quotient.detB W t = true) (hc : Inox.Quotient.adtsCmpT P t = true) {v : Value}
    (hv : ArgTyped O P t v) : O.has_type P (.Env [] []) v t = true :=
  have hd := fnFree_of_detB ht
  hT.detC _ _ (Inox.Quotient.hasE_closed hT hO hW hI (hv.1 hd hc).1 ht (hv.1 hd hc).2)

/-- The result of the application of a function value of a function type to values of the types of its
arguments is of the type of its results. -/
theorem app_typed {O : Oracle} {P P0 : Program} (hO : O.Sound) (hTW : O.TypingWF P) (hT : O.TypingWF P0)
    {ts : List Ty} {u : Ty} {w : Value} (hw : O.has_type P (.Env [] []) w (.FunctionType ts u) = true) {vs : List Value}
    (hl : vs.length = ts.length) (hvs : ∀ p ∈ vs.zip ts, O.has_type P (.Env [] []) p.1 p.2 = true) {n : Int} {r : Value}
    (hr : fapply noGraph O P n w vs = .Ok r) : O.has_type P (.Env [] []) r u = true := by
  have hA := hTW.toAnswered
  have ha : O.have_types P (.Env [] []) vs ts = true := hT.detC _ _ (Inox.Quotient.det_types hT hl
    fun p m => hTW.toAnswered.det hO (hvs p m))
  have h := Inox.Truth.fapply_sound_guarded hO hTW hr
  rw [(hTW.so hO).has_type _ _ _ _ (by twf)] at hw
  cases w <;> simp only [Bool.and_eq_true, reduceCtorEq] at hw
  have hw := hw.1.2
  rw [(hTW.so hO).function_has_type _ _ _ _ _ (by twf)] at hw
  simp only [decide_eq_true_eq] at hw
  have hw := hw vs n r
  simp only [h, decide_true, Bool.not_true, Bool.false_or, ha, Bool.and_eq_true] at hw
  exact hw.2

/-- A function value of a function type has results of its type on values of the erased types of the
arguments, where these are typed at them. -/
theorem fnTyped_of_type {O : Oracle} {P P0 : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    (hT : O.TypingWF P0) {ts : List Ty} {u : Ty}
    (hts : ∀ t ∈ ts, ∀ v, ArgTyped O P t v → O.has_type P (.Env [] []) v t = true)
    (hu : Inox.Quotient.simpleT u = true) {w : Value}
    (hw : O.has_type P (.Env [] []) w (.FunctionType ts u) = true) : FnTyped O P ts u w := by
  intro _ _ vs hl hvs n r hr
  have ht := app_typed hO hTW hT hw hl (fun p m => hts _ (List.of_mem_zip (a := p.1) m).2 _ (hvs p m)) hr
  have h := Inox.Quotient.hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) ht
  refine ⟨?_, Inox.Quotient.stored_of_closed hT hO hu ht⟩
  rwa [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil,
    Inox.Quotient.erase_simple _ hu] at h

/-! ## The applications of one code -/

section
variable {Gs : Graph} {O : Oracle} {Ps P PW : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {E E' E'' : Id → Bool} {D : Id → List Ty} {σ : Id → Id} {EC : Bool → Id → Bool}
  {cd : Ty → Value → Int} {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop}

/-- What is needed of the function values `w` that the dispatcher of the type `T` takes the code `j`
for: `j` is their code at `T`, the source graph answers their applications, as one of `F`, and they
are congruent functions with results of their type. -/
structure FnAt [ByResults] (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (cd : Ty → Value → Int)
    (F : Value → Prop) (T : Ty) (ts : List Ty) (u : Ty) (j : Int) (w : Value) : Prop where
  ty : erase T = .FunctionType ts u
  code : TypedCodeOf O P cd T w j
  ans : F w
  congr : CongruentT O P Rep ts u w
  typed : FnTyped O P ts u w

/-- `FnAt` of the function values that a dispatcher of a link takes a code for (`linkCT`), at the type of
the dispatcher. -/
theorem fnAt_link [ByResults] {R : InputRead} {L : Link} {Rep : Id → List Ty → Value → Prop} {g : Id} {ts : List Ty}
    {u : Ty} {j : Int} {w : Value} (hC : C.code = (codesT O R.program cd).code)
    (hj : TakesCode (linkCT O cd R L) C Cd g j w) (hT : erase (L.dTy R g) = .FunctionType ts u)
    (ht : CVal O R.program (.FunctionType ts u) w) (hF : F w)
    (hc : CongruentT O R.program Rep ts u w) (hr : FnTyped O R.program ts u w) :
    FnAt O R.program Rep cd F (L.dTy R g) ts u j w := by
  obtain ⟨-, B, hB, hb⟩ := hj
  refine ⟨hT, ⟨codeOf_codesAt (B := B) ?_ hb, hT ▸ ht⟩, hF, hc, hr⟩
  simpa only [codesAt, hC] using hB

mutual
/-- The type of a kind whose equality is kept is one that the program compares, if those of the
datatypes are. -/
theorem cmpT_kindTy (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true) (k : LK)
    (hk : repKind E k = true) : cmpT EC false (Inox.Lowered.kindTy σ D k) = true := by
  cases k with
  | mset A e => exact cmpT_kindTy hcmp e hk
  | mmap A B k w =>
    simp only [repKind, Bool.and_eq_true] at hk
    simp only [Inox.Lowered.kindTy, cmpT, Bool.and_eq_true]
    exact ⟨⟨cmpT_kindTy hcmp k hk.1.1, cmpT_kindTy hcmp w hk.1.2⟩,
      Quotient.keyT_of_infKey (infKey_kindTy hk.2.2)⟩
  | data s => exact hcmp _ hk
  | tuple ks => exact cmpA_kindTys hcmp ks hk
  | _ => simp [Inox.Lowered.kindTy, cmpT]
theorem cmpA_kindTys (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true) :
    ∀ ks : List LK, repKinds E ks = true → Inox.Quotient.cmpA EC false (Inox.Lowered.kindTys σ D ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Inox.Lowered.kindTys, Inox.Quotient.cmpA, Bool.and_eq_true] at h ⊢
    exact ⟨cmpT_kindTy hcmp k h.1, cmpA_kindTys hcmp ks h.2⟩
end

theorem shapeA_get : ∀ {ts : List Ty} {i : Nat} {S : Shape}, (shapeA ts)[i]? = some S →
    ∃ t, ts[i]? = some t ∧ S = shapeT t
  | [], _, _, h => by simp [shapeA] at h
  | t :: _, 0, _, h => by simp only [shapeA, List.getElem?_cons_zero, Option.some.injEq] at h
                          exact ⟨t, rfl, h.symm⟩
  | _ :: ts, i + 1, _, h => by
    simp only [shapeA, List.getElem?_cons_succ] at h ⊢; exact shapeA_get h

/-- The graph of the input doesn't get stuck on a function value whose applications it answers with
their results. -/
theorem classGraph_not_stuck {w : Value} (hF : F w) {X : Asm} {n : Int} {vs : List Value} :
    fapplyA X (classGraph O Ps ch A F) O Ps n w vs ≠ .Stuck := by
  rw [Inox.Quotient.fapplyA_app (Inox.Quotient.resultApps_some hF)]
  split
  · simp
  · split <;> simp

mutual
/-- The types of kinds hold no function values outside data. -/
theorem fnFree_kindTy {σ : Id → Id} {D : Id → List Ty} :
    ∀ k : LK, Inox.Quotient.fnFreeT (Inox.Lowered.kindTy σ D k) = true
  | .tuple ks => by
    simp only [Inox.Lowered.kindTy, Inox.Quotient.fnFreeT]; exact fnFree_kindTys ks
  | .int | .prim | .any | .data _ | .code _ | .wrap _ | .bool | .mset _ _ | .mmap _ _ _ _ | .bv _ _ | .char
  | .real | .unit | .sbv _ | .fn _ _ | .fp _ _ | .rm | .str | .tupd _ _ | .truth => by
    simp [Inox.Lowered.kindTy, Inox.Quotient.fnFreeT]
/-- `fnFree_kindTy` of each kind. -/
theorem fnFree_kindTys {σ : Id → Id} {D : Id → List Ty} :
    ∀ ks : List LK, Inox.Quotient.fnFreeA (Inox.Lowered.kindTys σ D ks) = true
  | [] => rfl
  | k :: ks => by
    simp only [Inox.Lowered.kindTys, Inox.Quotient.fnFreeA, fnFree_kindTy k, fnFree_kindTys ks, Bool.and_self]
end

mutual
/-- The type of the values of a kind of an argument, where `τc` gives that of the function values of a
dispatcher. -/
def dispArgTy (σ : Id → Id) (D : Id → List Ty) (τc : Id → Ty) : LK → Ty
  | .code g => τc g
  | .tuple ks => .TupleType (dispArgTys σ D τc ks)
  | k => Inox.Lowered.kindTy σ D k
/-- `dispArgTy` of each kind. -/
def dispArgTys (σ : Id → Id) (D : Id → List Ty) (τc : Id → Ty) : List LK → List Ty
  | [] => []
  | k :: ks => dispArgTy σ D τc k :: dispArgTys σ D τc ks
end

theorem dispArgTys_map {σ : Id → Id} {D : Id → List Ty} {τc : Id → Ty} : ∀ ks : List LK,
    dispArgTys σ D τc ks = ks.map (dispArgTy σ D τc)
  | [] => rfl
  | k :: ks => by rw [dispArgTys, dispArgTys_map ks, List.map_cons]

mutual
theorem dispArgTy_rep {σ : Id → Id} {D : Id → List Ty} {τc : Id → Ty} {E : Id → Bool} : ∀ {k : LK},
    repKind E k = true → dispArgTy σ D τc k = Inox.Lowered.kindTy σ D k
  | .tuple ks, h => by
    simp only [repKind] at h
    simp only [dispArgTy, Inox.Lowered.kindTy, dispArgTys_rep h]
  | .code _, h => by simp [repKind] at h
  | .int, _ | .bool, _ | .prim, _ | .any, _ | .wrap _, _ | .mset _ _, _ | .mmap _ _ _ _, _
  | .bv _ _, _ | .char, _ | .real, _ | .unit, _ | .sbv _, _ | .fn _ _, _ | .data _, _
  | .fp _ _, _ | .rm, _ | .str, _ | .tupd _ _, _ | .truth, _ => rfl
theorem dispArgTys_rep {σ : Id → Id} {D : Id → List Ty} {τc : Id → Ty} {E : Id → Bool} : ∀ {ks : List LK},
    repKinds E ks = true → dispArgTys σ D τc ks = Inox.Lowered.kindTys σ D ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Bool.and_eq_true] at h
    simp only [dispArgTys, Inox.Lowered.kindTys, dispArgTy_rep h.1, dispArgTys_rep h.2]
end

/-- What is needed of the kind `i` of an argument of a dispatcher: it is one over the datatypes of `Eb`
whose equality is kept, or one of the function values of a dispatcher, which are congruent functions of
its type `τc`, and of one class where they have one code, or one of datatypes that the program doesn't compare, as
those that hold both function values and values of quotients (`Inox/Joined/HoldArgs.lean`): their values are good arguments,
and those of one lowering are related by way of another one. -/
inductive ArgKind [ByResults] (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (Rep : Id → List Ty → Value → Prop) (Eb E' : Id → Bool) (D : Id → List Ty) (σ : Id → Id) (N : Ty → Prop)
    (τc : Id → Ty) : LK → Prop where
  | data {i : LK} : repKind Eb i = true → keysIn E' i = true → setTags σ D i = true →
      N (Inox.Lowered.kindTy σ D i) → ArgKind O Ps S C Cd CT Rep Eb E' D σ N τc i
  | fn {g : Id} {ts : List Ty} {u : Ty} : τc g = .FunctionType ts u →
      (∀ v, Cd.code g v → HasE O Ps (τc g) v ∧ TCV O Ps (τc g) v ∧ CongruentT O Ps Rep ts u v) →
      (∀ v w v', Cd.code g v → Cd.code g w → VK S.cmap C (.code g) v v' CT → VK S.cmap C (.code g) w v' CT →
        CSame O Ps (τc g) v w) → ArgKind O Ps S C Cd CT Rep Eb E' D σ N τc (.code g)
  | hold {i : LK} :
      (Inox.Quotient.fnFreeT (dispArgTy σ D τc i) && Inox.Quotient.adtsCmpT Ps (dispArgTy σ D τc i)) = false →
      (∀ v, Has S.kinds Cd i v → TCV O Ps (dispArgTy σ D τc i) v ∧ GoodArg O Ps Rep (dispArgTy σ D τc i) v) →
      (∀ a b v', Has S.kinds Cd i a → Has S.kinds Cd i b → VK S.cmap C i a v' CT → VK S.cmap C i b v' CT →
        ∃ c, ArgRel O Ps Rep (dispArgTy σ D τc i) a c ∧ CSame O Ps (dispArgTy σ D τc i) c b) →
      ArgKind O Ps S C Cd CT Rep Eb E' D σ N τc i

/-- The kinds of the arguments of a dispatcher of a link that are of the function values of a dispatcher: these
are of its type, and congruent, and those of one code are of one class. -/
theorem argKind_fn [ByResults] {R : InputRead} {L : Link} {Rep : Id → List Ty → Value → Prop} {K : LSig} [EvalAdmits (.admitted O R.program) R.program]
    {E E' : Id → Bool} {D : Id → List Ty} {σ : Id → Id} {N : Ty → Prop} {g : Id} {ts : List Ty} {u : Ty}
    (hN : O.NoOpaque R.program) (hC : C.code = (codesT O R.program cd).code) (hCC : ClassCodes O R.program cd)
    (hT : erase (L.dTy R g) = .FunctionType ts u)
    (hv : ∀ v, Cd.code g v → CVal O R.program (.FunctionType ts u) v ∧ CongruentT O R.program Rep ts u v) :
    ArgKind O R.program K C Cd (linkCT O cd R L) Rep E E' D σ N (fun g => erase (L.dTy R g)) (.code g) := by
  have hcode : ∀ v v', Cd.code g v → VK K.cmap C (.code g) v v' (linkCT O cd R L) → ∃ j, v' = .IntV j ∧
      TypedCodeOf O R.program cd (L.dTy R g) v j := fun v v' hc h => by
    obtain ⟨ps, b, e, j, B, rfl, rfl, hj, hb⟩ := vk_code_clo h
    exact ⟨j, rfl, codeOf_codesAt (B := B) (by simpa only [codesAt, hC] using hj) hb, hT ▸ (hv _ hc).1⟩
  refine .fn hT (fun v h => ?_) fun v w v' h1 h2 h3 h4 => ?_
  · obtain ⟨h1, h2⟩ := hv v h
    show HasE _ _ (erase _) v ∧ TCV _ _ (erase _) v ∧ _
    rw [hT]
    have ha : admitted O R.program (erase (L.dTy R g)) v = true :=
      admitted_of_tcv hN (T := erase (L.dTy R g)) (by rw [erase_erase, hT]) h1.1
    obtain ⟨ps, b, e, rfl⟩ := Inox.Quotient.closure_of_admitted ha
    exact ⟨.clo (by rw [erase_erase, hT]) ha, h1.1, h2⟩
  · obtain ⟨j, rfl, c1⟩ := hcode v v' h1 h3
    obtain ⟨j', e, c2⟩ := hcode w _ h2 h4
    cases e
    exact c1.csame hCC c2

theorem forall_zip_cons {α β : Type} {P : α × β → Prop} {a : α} {b : β} {as : List α} {bs : List β}
    (h : P (a, b)) (hs : ∀ p ∈ as.zip bs, P p) : ∀ p ∈ (a :: as).zip (b :: bs), P p := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact hs p hp

/-- Arguments of the kinds of a dispatcher are of the types of these kinds, and good at them. -/
theorem goodArgs [ByResults] {P0 : Program} (hO : O.Sound) (hTW : O.TypingWF P0) (hQ : QuotKinds Ps S.kinds E D σ)
    (hKT : KindTys Ps S.kinds E D σ) (hd : ∀ v, Cd.data v ↔ TypedData O Ps S.kinds E v) (hcl : ∀ xs, Cd.coll xs ↔ Inox.Lowered.Dist O Ps xs)
    (hSC : SortsCmp EC Ps) (hEC : EC = Inox.Quotient.cmpSorts Ps)
    (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true)
    {Eb : Id → Bool}
    (hB : BoolKinds O Ps S.kinds Cd E E'' Eb D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps))
    {N : Ty → Prop} {τc : Id → Ty} : ∀ {ks : List LK}
    (_ : ∀ i ∈ ks, ArgKind O Ps S C Cd CT (TypedRep (CmpArgs EC) O Ps) Eb E' D σ N τc i) {xs : List Value}
    (_ : Has S.kinds Cd (.tuple ks) (.TupleV xs)),
    xs.length = (ks.map (dispArgTy σ D τc)).length ∧
      (∀ p ∈ xs.zip (ks.map (dispArgTy σ D τc)), ArgTyped O Ps p.2 p.1) ∧
      ∀ (i : Nat) t a, (ks.map (dispArgTy σ D τc))[i]? = some t → xs[i]? = some a →
        GoodArg O Ps (TypedRep (CmpArgs EC) O Ps) t a
  | [], _, _, h => by cases h; simp
  | k :: ks, hk, _, h => by
    cases h with | @tupleCons _ _ x xs hx hxs =>
    obtain ⟨h1, h2, h3⟩ := goodArgs hO hTW hQ hKT hd hcl hSC hEC hcmp hB (fun i hi => hk i (.tail _ hi)) hxs
    have hh : ArgTyped O Ps (dispArgTy σ D τc k) x ∧ GoodArg O Ps (TypedRep (CmpArgs EC) O Ps) (dispArgTy σ D τc k) x := by
      cases hk k (.head _) with
      | data k1 k2 k3 k4 =>
        have k1' := repKind_le hB.sub k1
        rw [dispArgTy_rep k1]
        have z := hasE_of_has hQ hKT (fun v => (hd v).1) k1' k3 hx
        have hac := Inox.Quotient.adtCmp_of_cmpT (hEC ▸ cmpT_kindTy hcmp _ k1')
        refine ⟨⟨fun _ _ => ⟨z, stored_of_has (fun xs => (hcl xs).1) k1' k3 hx⟩, fun h => by
          rcases h with h | h
          · rw [fnFree_kindTy] at h; cases h
          · exact absurd hac (by simp [Inox.Quotient.AdtCmp, h])⟩, (goodArg_data (fnFree_kindTy k) hac).2 ⟨?_,
          Inox.Quotient.pos_of_hasE hTW hO hSC z (cmpT_kindTy hcmp _ k1')
            (stored_of_has (fun xs => (hcl xs).1) k1' k3 hx)⟩⟩
        rw [Inox.Lowered.shapeT_kindTy k1']
        exact Inox.Quotient.hasS_of_boolRep (hB.shape k1 hx)
      | @fn g ts u e hv _ =>
        cases hx with | code hx =>
        obtain ⟨a1, a2, a3⟩ := hv x hx
        refine ⟨⟨fun h => (by rw [show dispArgTy σ D τc (.code g) = τc g from rfl, e] at h; cases h), fun _ => a2⟩, ?_⟩
        show GoodArg O Ps _ (τc g) x
        rw [e]; exact a3
      | hold hnc hv _ =>
        exact ⟨⟨fun h1 h => (by rw [h1, h] at hnc; cases hnc), fun _ => (hv x hx).1⟩, (hv x hx).2⟩
    refine ⟨by simpa using h1, forall_zip_cons hh.1 h2, fun i t a e1 e2 => ?_⟩
    cases i with
    | zero => cases e1; cases e2; exact hh.2
    | succ i => exact h3 i t a e1 e2

/-- The arguments of the kinds of a dispatcher are the same as themselves. -/
theorem selfTs_args [ByResults] (off : ¬ByResults.on) [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps)
    {N : Ty → Prop} (hN : FlatTys Ps N) {Rep : Id → List Ty → Value → Prop} {Eb E' : Id → Bool} {τc : Id → Ty}
    {ks : List LK} (hk : ∀ i ∈ ks, ArgKind O Ps S C Cd CT Rep Eb E' D σ N τc i) {us : List Value}
    (hl : us.length = (ks.map (dispArgTy σ D τc)).length)
    (hz : ∀ p ∈ us.zip (ks.map (dispArgTy σ D τc)), ArgTyped O Ps p.2 p.1) :
    SelfTs O Ps (ks.map (dispArgTy σ D τc)) us := by
  refine ⟨tcvl_of_zip hl fun p hp => ?_, fun on => absurd on off⟩
  obtain ⟨i, hi, e⟩ := List.mem_map.mp (List.of_mem_zip (a := p.1) hp).2
  cases hk i hi with
  | data k1 k2 k3 k4 =>
    cases hc : Inox.Quotient.adtsCmpT Ps p.2 with
    | false => exact (hz p hp).2 (.inr hc)
    | true =>
      obtain ⟨z1, z2⟩ := (hz p hp).1 (by rw [← e, dispArgTy_rep k1]; exact fnFree_kindTy i) hc
      exact tcv_of_hasE hO hTW hN z1 z2 (e ▸ dispArgTy_rep k1 ▸ k4)
  | fn e' _ _ => exact (hz p hp).2 (.inl (by rw [← e]; show Inox.Quotient.fnFreeT (τc _) = _; rw [e']; rfl))
  | hold hnc _ _ => exact (hz p hp).2 (by rw [← e]; exact Bool.and_eq_false_iff.mp hnc)

/-- Arguments of the kinds of a dispatcher that are of one lowering are related by way of others, which
are equal to the first ones, and are the same where these are functions, and of one class with the
second ones. -/
theorem argsRel_mid [ByResults] {Rep : Id → List Ty → Value → Prop} {τ : LK → Ty} {K : CMap} : ∀ {ks : List LK}
    (_ : ∀ i ∈ ks, ∀ a b v', Has K.kinds Cd i a → Has K.kinds Cd i b → VK K C i a v' CT → VK K C i b v' CT →
      ∃ c, ArgRel O Ps Rep (τ i) a c ∧ CSame O Ps (τ i) c b) {vs us vs' : List Value}
    (_ : Has K.kinds Cd (.tuple ks) (.TupleV vs)) (_ : Has K.kinds Cd (.tuple ks) (.TupleV us))
    (_ : VKs K C ks vs vs' CT) (_ : VKs K C ks us vs' CT),
    ∃ cs, ArgsRel O Ps Rep (ks.map τ) vs cs ∧ RelTs (CSame O Ps) (ks.map τ) cs us
  | [], _, _, _, _, h1, h2, _, _ => by cases h1; cases h2; exact ⟨[], trivial, trivial⟩
  | k :: ks, H, _, _, vs', .tupleCons h1 h1', .tupleCons h2 h2', h3, h4 => by
    match vs', h3, h4 with
    | _ :: _, h3, h4 =>
      obtain ⟨c, c1, c2⟩ := H k (.head _) _ _ _ h1 h2 h3.1 h4.1
      obtain ⟨cs, d1, d2⟩ := argsRel_mid (fun i hi => H i (.tail _ hi)) h1' h2' h3.2 h4.2
      exact ⟨c :: cs, ⟨c1, d1⟩, ⟨c2, d2⟩⟩

/-- **Function values of one code have results on the same arguments**: where one of them has a result
on arguments of the kinds of the dispatcher, so has the other, and the arguments are good at their types. -/
theorem app_same_code [ByResults] (off : ¬ByResults.on) [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hD : ∀ {n w vs r}, apply O Ps true n w vs = .Ok r → ∃ m, fapply noGraph O Ps m w vs = .Ok r)
    (hQ : QuotKinds Ps S.kinds E D σ)
    (hKT : KindTys Ps S.kinds E D σ) (hd : ∀ v, Cd.data v ↔ TypedData O Ps S.kinds E v) (hcl : ∀ xs, Cd.coll xs ↔ Inox.Lowered.Dist O Ps xs)
    (hSC : SortsCmp EC Ps) (hEC : EC = Inox.Quotient.cmpSorts Ps)
    (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true)
    {Eb : Id → Bool}
    (hB : BoolKinds O Ps S.kinds Cd E E'' Eb D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps))
    {N : Ty → Prop} (hN : FlatTys Ps N) {τc : Id → Ty} {ks : List LK}
    (hk : ∀ i ∈ ks, ArgKind O Ps S C Cd CT (TypedRep (CmpArgs EC) O Ps) Eb E' D σ N τc i)
    (hCC : ClassCodes O Ps cd) {T u : Ty} {j : Int} {w w' : Value}
    (hf : FnAt O Ps (TypedRep (CmpArgs EC) O Ps) cd F T (ks.map (dispArgTy σ D τc)) u j w)
    (hf' : FnAt O Ps (TypedRep (CmpArgs EC) O Ps) cd F T (ks.map (dispArgTy σ D τc)) u j w')
    {us : List Value} (hus : Has S.kinds Cd (.tuple ks) (.TupleV us)) {n : Int} {r : Value}
    (hr : fapply (classGraph O Ps ch A F) O Ps n w us = .Ok r) :
    (∀ (i : Nat) t a, (ks.map (dispArgTy σ D τc))[i]? = some t → us[i]? = some a →
        GoodArg O Ps (TypedRep (CmpArgs EC) O Ps) t a) ∧
      us.length = (ks.map (dispArgTy σ D τc)).length ∧
      ∃ m v, fapply noGraph O Ps m w' us = .Ok v := by
  obtain ⟨l, z, gd⟩ := goodArgs hO hTW hQ hKT hd hcl hSC hEC hcmp hB hk hus
  refine ⟨gd, l, ?_⟩
  obtain ⟨-, m, hm⟩ := (Inox.Quotient.classGraph_applied hO hf.ans).1 hr
  have hc := hf.code.csame hCC hf'.code
  rw [hf.ty] at hc
  obtain ⟨m3, u1, h3, -⟩ := (csame_apply_fun hO hTW (selfTs_args off hO hTW hN hk l z) hc).1 m r
    (Inox.Truth.fapply_sound_guarded hO hTW hm)
  obtain ⟨m4, h4⟩ := hD h3
  exact ⟨m4, u1, h4⟩

/-! ## Dispatchers whose applications agree by classes -/

mutual
/-- The erased type of the values of a kind of `clsLK`, where `τc` gives that of the function values of a
dispatcher and `δ` that of the values of a datatype. -/
def clsTy (τc : Id → Ty) (δ : Id → Ty) : LK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .code g => τc g
  | .data s => δ s
  | .tuple ks => .TupleType (clsTys τc δ ks)
  | .mset _ e => .SetType (clsTy τc δ e)
  | .mmap _ _ k w => .MapType (clsTy τc δ k) (clsTy τc δ w)
  | k => Inox.Lowered.kindTy id (fun _ => []) k
/-- `clsTy` of each kind. -/
def clsTys (τc : Id → Ty) (δ : Id → Ty) : List LK → List Ty
  | [] => []
  | k :: ks => clsTy τc δ k :: clsTys τc δ ks
end

mutual
/-- The type of a kind without function values is that of its values. -/
theorem clsTy_rep {σ : Id → Id} {D : Id → List Ty} {τc : Id → Ty} {E : Id → Bool} : ∀ {k : LK}, repKind E k = true →
    clsTy τc (fun s => .ADTType (σ s) (D s)) k = Inox.Lowered.kindTy σ D k
  | .tuple ks, h => by
    simp only [repKind] at h
    simp only [clsTy, Inox.Lowered.kindTy, clsTys_rep h]
  | .mset _ e, h => by
    simp only [repKind] at h
    simp only [clsTy, Inox.Lowered.kindTy, clsTy_rep h]
  | .mmap _ _ k w, h => by
    simp only [repKind, Bool.and_eq_true] at h
    simp only [clsTy, Inox.Lowered.kindTy, clsTy_rep h.1.1, clsTy_rep h.1.2]
  | .code _, h => by simp [repKind] at h
  | .int, _ | .bool, _ | .prim, _ | .any, _ | .wrap _, _ | .bv _ _, _ | .char, _ | .real, _ | .unit, _ | .sbv _, _
  | .fn _ _, _ | .data _, _ | .fp _ _, _ | .rm, _ | .str, _ | .tupd _ _, _ | .truth, _ => rfl
theorem clsTys_rep {σ : Id → Id} {D : Id → List Ty} {τc : Id → Ty} {E : Id → Bool} : ∀ {ks : List LK}, repKinds E ks = true →
    clsTys τc (fun s => .ADTType (σ s) (D s)) ks = Inox.Lowered.kindTys σ D ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Bool.and_eq_true] at h
    simp only [clsTys, Inox.Lowered.kindTys, clsTy_rep h.1, clsTys_rep h.2]
end

theorem clsTys_map {τc δ : Id → Ty} : ∀ ks : List LK, clsTys τc δ ks = ks.map (clsTy τc δ)
  | [] => rfl
  | k :: ks => by rw [clsTys, clsTys_map ks]; rfl

/-- A function type of arguments and a result that the program compares. -/
def foFnB (Ps : Program) : Ty → Bool
  | .FunctionType ts u => Inox.Quotient.cmpA (Inox.Quotient.cmpSorts Ps) false ts &&
      cmpT (Inox.Quotient.cmpSorts Ps) false u
  | _ => false

/-- A kind of the fields of datatypes that dispatchers of classes take: scalars, codes of function values of
first-order function types (`foFnB`), and datatypes of `Dc`. -/
def clsFieldB (Ps : Program) (τc : Id → Ty) (Dc : Id → Bool) : LK → Bool
  | .int | .bool => true
  | .code g => foFnB Ps (τc g)
  | .data s => Dc s
  | _ => false

/-- A kind of the arguments of dispatchers of classes whose results hold no codes: scalars, codes of function
values of function types, and datatypes of `Dc`. -/
def clsArgB (τc : Id → Ty) (Dc : Id → Bool) : LK → Bool
  | .int | .bool => true
  | .code g => (τc g matches .FunctionType _ _)
  | .data s => Dc s
  | _ => false

theorem clsArgB_spec {τc : Id → Ty} {Dc : Id → Bool} {k : LK} (h : clsArgB τc Dc k = true) :
    (k = .int ∨ k = .bool ∨ ∃ g ts u, k = .code g ∧ τc g = .FunctionType ts u) ∨
      ∃ s, k = .data s ∧ Dc s = true := by
  cases k with
  | int => exact .inl (.inl rfl)
  | bool => exact .inl (.inr (.inl rfl))
  | code g =>
    simp only [clsArgB] at h
    split at h
    · next ts u he => exact .inl (.inr (.inr ⟨g, ts, u, rfl, he⟩))
    · cases h
  | data s => exact .inr ⟨s, rfl, h⟩
  | _ => simp [clsArgB] at h

/-- The datatypes `Dc` of the kinds of `clsLK` are of the types `δ`: datatypes of the program that it doesn't
compare and that have no equality of their own, whose constructors are those that the kinds `T` give, with
fields of the types of the kinds of `T`. -/
structure ClsTys (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Dc : Id → Bool)
    (τc δ : Id → Ty) : Prop where
  adt : ∀ s, Dc s = true → ∃ s' tps, δ s = .ADTType s' tps ∧
    cmpT (Inox.Quotient.cmpSorts Ps) false (.ADTType s' tps) = false
  ty : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → ∃ s' Fs, δ s = .ADTType s' tps ∧
    ctorTys (pCs Ps) (pSs Ps) s' tps c = some Fs ∧ erase_all Fs = clsTys τc δ ks ∧
    Inox.Quotient.fieldTys Ps c tps = some (clsTys τc δ ks) ∧ sortEq (pSs Ps) s' = false
  ctors : ∀ s s' tps c Fs, Dc s = true → δ s = .ADTType s' tps →
    ctorTys (pCs Ps) (pSs Ps) s' tps c = some Fs → ∃ ks, T c tps = some (s, ks)
  kinds : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → clsLKs Dc ks = true
  /-- their constructors are of their sorts and have no equality of their own -/
  sorts : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → ∃ s' tps', δ s = .ADTType s' tps' ∧
    Inox.Quotient.ctorSort Ps c = some s' ∧ sort_equality Ps c = none
  /-- their fields are scalars, function values of first-order function types, or such datatypes -/
  fields : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → ks.all (clsFieldB Ps τc Dc) = true

/-- No datatypes. -/
theorem clsTys_none (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (τc δ : Id → Ty) :
    ClsTys Ps T (fun _ => false) τc δ where
  adt _ h := by cases h
  ty _ _ _ _ _ h := by cases h
  ctors _ _ _ _ _ h := by cases h
  kinds _ _ _ _ _ h := by cases h
  sorts _ _ _ _ _ h := by cases h
  fields _ _ _ _ _ h := by cases h

section
variable [ByResults] {O : Oracle} {Ps : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {K : CMap} {C : Codes} {CT : DCodes} {τc δ : Id → Ty} {Dc : Id → Bool} {dc : List Id}

theorem selfT_int (off : ¬ByResults.on) (n : Int) : SelfT O Ps .IntegerType (.IntV n) :=
  selfT_of_tcv (.base rfl) fun on => absurd on off

theorem selfT_bool (off : ¬ByResults.on) (b : Bool) : SelfT O Ps .BooleanType (.BoolV b) :=
  selfT_of_tcv (.base rfl) fun on => absurd on off

omit [ByResults] in
/-- The constructions of a datatype of `Dc` that are lowered at its kind: of one constructor, of the
fields of its kinds. -/
theorem vk_cls_data (hCD : ClsData K C Dc dc) {s c : Id} {tps : List Ty} {ks : List LK} {xs : List Value}
    (hk0 : K.kinds c tps = some (s, ks)) (hk : Dc s = true) {v' : Value}
    (h : VK K C (.data s) (.ADTV c tps xs) v' CT) :
    ∃ c' t' xs', v' = .ADTV c' t' xs' ∧ K c tps = some c' ∧ VKs K C ks xs xs' CT := by
  obtain ⟨_, _, _, c1, t1, tps0, ks0, xs', e1, rfl, hc1, hk1, hx⟩ := vk_data_inv h
  cases e1
  obtain rfl := hCD.targs _ _ _ _ _ _ hk0 hk1 hk
  rw [hk0] at hk1
  cases hk1
  rw [hCD.rep _ _ _ _ hk0 hk] at hx
  exact ⟨c1, t1, xs', rfl, hc1, hx⟩

/-- **Values of a kind of `clsLK` that are lowered to one value are of one class**, where function values
of a dispatcher are, and position by position. -/
theorem csame_of_cls_all [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on) (hCD : ClsData K C Dc dc) (hTy : ClsTys Ps K.kinds Dc τc δ)
    (hc : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → VK K C (.code g) a v' CT →
      VK K C (.code g) b v' CT → CSame O Ps (τc g) a b) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (clsLK Dc k = true → ∀ {b v' : Value}, Has K.kinds Cd k b → VK K C k a v' CT → VK K C k b v' CT →
      CSame O Ps (clsTy τc δ k) a b) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → clsLKs Dc ks = true → ∀ {bs vs' : List Value},
      Has K.kinds Cd (.tuple ks) (.TupleV bs) → VKs K C ks as vs' CT → VKs K C ks bs vs' CT →
      RelTs (CSame O Ps) (clsTys τc δ ks) as bs := by
  induction ha with
  | int n =>
    refine ⟨fun _ b v' hb h1 h2 => ?_, fun _ _ h => by cases h⟩
    cases hb with
    | int m =>
      simp only [VK] at h1 h2
      rw [← h1.2, h2.2]
      exact .step (cstep_self (selfT_int off m))
  | bool x =>
    refine ⟨fun _ b v' hb h1 h2 => ?_, fun _ _ h => by cases h⟩
    cases hb with
    | bool y =>
      simp only [VK] at h1 h2
      rw [← h1.2, h2.2]
      exact .step (cstep_self (selfT_bool off y))
  | code hv => exact ⟨fun _ b v' hb h1 h2 => hc _ _ _ _ (.code hv) hb h1 h2, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun _ b v' hb _ _ => ?_, fun ks as e1 e2 _ bs vs' hb _ _ => ?_⟩
    · obtain ⟨bs, rfl⟩ := has_tuple_inv hb
      cases hb
      exact csame_tuple trivial
    · cases e1; cases e2; cases hb; trivial
  | @tupleCons k ks v vs _ _ ih ihr =>
    have H2 : ∀ ks' as, LK.tuple (k :: ks) = .tuple ks' → Value.TupleV (v :: vs) = .TupleV as →
        clsLKs Dc ks' = true → ∀ {bs vs' : List Value}, Has K.kinds Cd (.tuple ks') (.TupleV bs) →
        VKs K C ks' as vs' CT → VKs K C ks' bs vs' CT → RelTs (CSame O Ps) (clsTys τc δ ks') as bs := by
      intro ks' as e1 e2 hk bs vs' hb h1 h2
      cases e1; cases e2
      simp only [clsLKs, Bool.and_eq_true] at hk
      cases hb with
      | tupleCons hb hbs =>
        match vs', h1, h2 with
        | _ :: _, h1, h2 =>
          simp only [VKs] at h1 h2
          exact ⟨ih.1 hk.1 hb h1.1 h2.1, ihr.2 _ _ rfl rfl hk.2 hbs h1.2 h2.2⟩
        | [], h1, _ => simp [VKs] at h1
    refine ⟨fun hk b v' hb h1 h2 => ?_, H2⟩
    obtain ⟨bs, rfl⟩ := has_tuple_inv hb
    obtain ⟨vs', rfl, h1⟩ := vk_tuple_inv h1
    obtain ⟨vs'', e, h2⟩ := vk_tuple_inv h2
    cases e
    exact csame_tuple (H2 _ _ rfl rfl (by simpa only [clsLK] using hk) hb h1 h2)
  | @data s c tps ks xs hk0 _ _ ih =>
    refine ⟨fun hk b v' hb h1 h2 => ?_, fun _ _ h => by cases h⟩
    simp only [clsLK] at hk
    cases hb with
    | @data _ d tps2 ks2 ys hk2 hys _ =>
      obtain ⟨c1, t1, xs', rfl, hc1, hx⟩ := vk_cls_data hCD hk0 hk h1
      obtain ⟨c2, t2, ys', e, hc2, hy⟩ := vk_cls_data hCD hk2 hk h2
      cases e
      obtain rfl := hCD.inj _ _ _ _ _ hc1 hc2
      obtain rfl := hCD.targs _ _ _ _ _ _ hk0 hk2 hk
      rw [hk0] at hk2
      cases hk2
      have hr := ih.2 ks xs rfl rfl (hCD.kinds _ _ _ _ hk0 hk) hys hx hy
      obtain ⟨s', Fs, hδ, hF, hFs, -, heq⟩ := hTy.ty _ _ _ _ hk0 hk
      show CSame O Ps (δ s) _ _
      rw [hδ]
      exact csame_adt hF heq (fun on => absurd on off) (hFs ▸ hr)
  | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => by simp [clsLK] at hk, fun _ _ h => by cases h⟩

theorem csame_of_cls [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on) (hCD : ClsData K C Dc dc) (hTy : ClsTys Ps K.kinds Dc τc δ)
    (hc : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → VK K C (.code g) a v' CT →
      VK K C (.code g) b v' CT → CSame O Ps (τc g) a b) {k : LK} (hk : clsLK Dc k = true) {a b v' : Value}
    (ha : Has K.kinds Cd k a) (hb : Has K.kinds Cd k b) (h1 : VK K C k a v' CT) (h2 : VK K C k b v' CT) :
    CSame O Ps (clsTy τc δ k) a b :=
  (csame_of_cls_all off hCD hTy hc ha).1 hk hb h1 h2

theorem csames_of_cls [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on) (hCD : ClsData K C Dc dc) (hTy : ClsTys Ps K.kinds Dc τc δ)
    (hc : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → VK K C (.code g) a v' CT →
      VK K C (.code g) b v' CT → CSame O Ps (τc g) a b) {ks : List LK} (hk : clsLKs Dc ks = true)
    {as bs vs' : List Value} (ha : Has K.kinds Cd (.tuple ks) (.TupleV as))
    (hb : Has K.kinds Cd (.tuple ks) (.TupleV bs)) (h1 : VKs K C ks as vs' CT) (h2 : VKs K C ks bs vs' CT) :
    RelTs (CSame O Ps) (clsTys τc δ ks) as bs :=
  (csame_of_cls_all off hCD hTy hc ha).2 ks as rfl rfl hk hb h1 h2

/-- **Values of a kind of `clsLK` of one class are lowered alike**, where function values of a dispatcher are,
and position by position. -/
theorem vk_of_cls_all (hCD : ClsData K C Dc dc) (hTy : ClsTys Ps K.kinds Dc τc δ)
    (hc : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → CSame O Ps (τc g) a b →
      VK K C (.code g) a v' CT → VK K C (.code g) b v' CT) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (clsLK Dc k = true → ∀ {b v' : Value}, Has K.kinds Cd k b → CSame O Ps (clsTy τc δ k) a b →
      VK K C k a v' CT → VK K C k b v' CT) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → clsLKs Dc ks = true → ∀ {bs vs' : List Value},
      Has K.kinds Cd (.tuple ks) (.TupleV bs) → RelTs (CSame O Ps) (clsTys τc δ ks) as bs →
      VKs K C ks as vs' CT → VKs K C ks bs vs' CT := by
  induction ha with
  | int n =>
    refine ⟨fun _ b v' _ h h1 => ?_, fun _ _ h => by cases h⟩
    cases csame_plain h (.inl trivial); exact h1
  | bool x =>
    refine ⟨fun _ b v' _ h h1 => ?_, fun _ _ h => by cases h⟩
    cases csame_plain h (.inl trivial); exact h1
  | code hv => exact ⟨fun _ b v' hb h h1 => hc _ _ _ _ (.code hv) hb h h1, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun _ b v' hb h h1 => ?_, fun ks as e1 e2 _ bs vs' hb _ h1 => ?_⟩
    · obtain ⟨bs, rfl⟩ := has_tuple_inv hb
      cases hb
      exact h1
    · cases e1; cases e2; cases hb
      cases vs' with
      | nil => trivial
      | cons => simp [VKs] at h1
  | @tupleCons k ks v vs _ _ ih ihr =>
    have H2 : ∀ ks' as, LK.tuple (k :: ks) = .tuple ks' → Value.TupleV (v :: vs) = .TupleV as →
        clsLKs Dc ks' = true → ∀ {bs vs' : List Value}, Has K.kinds Cd (.tuple ks') (.TupleV bs) →
        RelTs (CSame O Ps) (clsTys τc δ ks') as bs → VKs K C ks' as vs' CT → VKs K C ks' bs vs' CT := by
      intro ks' as e1 e2 hk bs vs' hb hr h1
      cases e1; cases e2
      simp only [clsLKs, Bool.and_eq_true] at hk
      cases hb with
      | tupleCons hb hbs =>
        match vs', h1 with
        | _ :: _, h1 =>
          simp only [VKs] at h1 ⊢
          simp only [clsTys, RelTs] at hr
          exact ⟨ih.1 hk.1 hb hr.1 h1.1, ihr.2 _ _ rfl rfl hk.2 hbs hr.2 h1.2⟩
        | [], h1 => simp [VKs] at h1
    refine ⟨fun hk b v' hb h h1 => ?_, H2⟩
    obtain ⟨xs, ys, e1, rfl, hr⟩ := csame_tuple_inv h
    cases e1
    obtain ⟨vs', rfl, h1⟩ := vk_tuple_inv h1
    simp only [VK]
    exact H2 _ _ rfl rfl (by simpa only [clsLK] using hk) hb hr h1
  | @data s c tps ks xs hk0 _ _ ih =>
    refine ⟨fun hk b v' hb h h1 => ?_, fun _ _ h => by cases h⟩
    simp only [clsLK] at hk
    obtain ⟨s', Fs, hδ, hF, hFs, -, -⟩ := hTy.ty _ _ _ _ hk0 hk
    have h' : CSame O Ps (.ADTType s' tps) (.ADTV c tps xs) b := hδ ▸ h
    obtain ⟨c0, xs0, ys, Fs0, e1, rfl, hF0, hr⟩ := csame_adt_inv h'
    cases e1
    rw [hF] at hF0
    cases hF0
    cases hb with
    | @data _ _ _ ks2 _ hk2 hys _ =>
      rw [hk0] at hk2
      cases hk2
      obtain ⟨c1, t1, xs', rfl, hc1, hx⟩ := vk_cls_data hCD hk0 hk h1
      have hy := ih.2 ks xs rfl rfl (hCD.kinds _ _ _ _ hk0 hk) hys (hFs ▸ hr) hx
      exact vk_data.mpr (.mk hc1 hk0 (vks_rels.mp (by rw [hCD.rep _ _ _ _ hk0 hk]; exact hy)))
  | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => by simp [clsLK] at hk, fun _ _ h => by cases h⟩

theorem vk_of_cls (hCD : ClsData K C Dc dc) (hTy : ClsTys Ps K.kinds Dc τc δ)
    (hc : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → CSame O Ps (τc g) a b →
      VK K C (.code g) a v' CT → VK K C (.code g) b v' CT) {k : LK} (hk : clsLK Dc k = true) {a b v' : Value}
    (ha : Has K.kinds Cd k a) (hb : Has K.kinds Cd k b) (h : CSame O Ps (clsTy τc δ k) a b)
    (h1 : VK K C k a v' CT) : VK K C k b v' CT :=
  (vk_of_cls_all hCD hTy hc ha).1 hk hb h h1

end

/-- `x` is a part of `r`: `r`, or a component of a tuple or a field of a construction that is a part. -/
inductive ValPart (r : Value) : Value → Prop where
  | refl : ValPart r r
  | comp {vs : List Value} {y : Value} : ValPart r (.TupleV vs) → y ∈ vs → ValPart r y
  | field {c : Id} {tps : List Ty} {vs : List Value} {y : Value} : ValPart r (.ADTV c tps vs) → y ∈ vs →
      ValPart r y

mutual
/-- The types of kinds of `clsLK` without codes hold no function values. -/
theorem fnFree_clsTy {τc δ : Id → Ty} {Dc : Id → Bool} : ∀ {k : LK}, clsLK Dc k = true →
    codeIn Dc k = false → Inox.Quotient.fnFreeT (clsTy τc δ k) = true
  | .int, _, _ | .bool, _, _ => by simp [clsTy, Inox.Quotient.fnFreeT]
  | .code _, _, h => by simp [codeIn] at h
  | .data _, hk, h => by simp only [clsLK] at hk; simp [codeIn, hk] at h
  | .tuple ks, hk, h => by
    simp only [clsLK] at hk
    simp only [codeIn] at h
    simp only [clsTy, Inox.Quotient.fnFreeT]
    exact fnFree_clsTys hk h
  | .prim, hk, _ | .any, hk, _ | .wrap _, hk, _ | .mset _ _, hk, _ | .mmap _ _ _ _, hk, _
  | .bv _ _, hk, _ | .char, hk, _ | .real, hk, _ | .unit, hk, _ | .sbv _, hk, _ | .fn _ _, hk, _
  | .fp _ _, hk, _ | .rm, hk, _ | .str, hk, _ | .tupd _ _, hk, _ | .truth, hk, _ => by simp [clsLK] at hk
/-- `fnFree_clsTy` of each kind. -/
theorem fnFree_clsTys {τc δ : Id → Ty} {Dc : Id → Bool} : ∀ {ks : List LK}, clsLKs Dc ks = true →
    codeIns Dc ks = false → Inox.Quotient.fnFreeA (clsTys τc δ ks) = true
  | [], _, _ => rfl
  | k :: ks, hk, h => by
    simp only [clsLKs, Bool.and_eq_true] at hk
    simp only [codeIns, Bool.or_eq_false_iff] at h
    simp only [clsTys, Inox.Quotient.fnFreeA, fnFree_clsTy hk.1 h.1, fnFree_clsTys hk.2 h.2, Bool.and_self]
end

mutual
/-- The types of kinds of `clsLK` without codes have no datatypes. -/
theorem adtCmp_clsTy {Ps : Program} {τc δ : Id → Ty} {Dc : Id → Bool} : ∀ {k : LK}, clsLK Dc k = true →
    codeIn Dc k = false → Inox.Quotient.AdtCmp Ps (clsTy τc δ k)
  | .int, _, _ | .bool, _, _ => rfl
  | .code _, _, h => by simp [codeIn] at h
  | .data _, hk, h => by simp only [clsLK] at hk; simp [codeIn, hk] at h
  | .tuple ks, hk, h => by
    simp only [clsLK] at hk
    simp only [codeIn] at h
    show Inox.Quotient.adtsCmpA Ps (clsTys τc δ ks) = true
    exact adtCmp_clsTys hk h
  | .prim, hk, _ | .any, hk, _ | .wrap _, hk, _ | .mset _ _, hk, _ | .mmap _ _ _ _, hk, _
  | .bv _ _, hk, _ | .char, hk, _ | .real, hk, _ | .unit, hk, _ | .sbv _, hk, _ | .fn _ _, hk, _
  | .fp _ _, hk, _ | .rm, hk, _ | .str, hk, _ | .tupd _ _, hk, _ | .truth, hk, _ => by simp [clsLK] at hk
/-- `adtCmp_clsTy` of each kind. -/
theorem adtCmp_clsTys {Ps : Program} {τc δ : Id → Ty} {Dc : Id → Bool} : ∀ {ks : List LK},
    clsLKs Dc ks = true → codeIns Dc ks = false → Inox.Quotient.adtsCmpA Ps (clsTys τc δ ks) = true
  | [], _, _ => rfl
  | k :: ks, hk, h => by
    simp only [clsLKs, Bool.and_eq_true] at hk
    simp only [codeIns, Bool.or_eq_false_iff] at h
    simp only [clsTys, Inox.Quotient.adtsCmpA,
      show Inox.Quotient.adtsCmpT Ps (clsTy τc δ k) = true from adtCmp_clsTy hk.1 h.1, adtCmp_clsTys hk.2 h.2,
      Bool.and_self]
end

section
variable {O : Oracle} {Ps : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {τc δ : Id → Ty} {Dc : Id → Bool} {dc : List Id}

/-- **Values of the kinds of `clsLK` are of the types of the kinds**, where the function values of dispatchers
are, and position by position. -/
theorem tcv_cls_all (hTy : ClsTys Ps T Dc τc δ) (hc : ∀ g v, Cd.code g v → TCV O Ps (τc g) v) {k : LK}
    {v : Value} (h : Has T Cd k v) :
    (clsLK Dc k = true → TCV O Ps (clsTy τc δ k) v) ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → clsLKs Dc ks = true → TCVL O Ps (clsTys τc δ ks) vs := by
  induction h with
  | int _ => exact ⟨fun _ => .base (by simp [clsTy, baseV]), fun _ _ h => by cases h⟩
  | bool _ => exact ⟨fun _ => .base (by simp [clsTy, baseV]), fun _ _ h => by cases h⟩
  | code h => exact ⟨fun _ => hc _ _ h, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun _ => .tuple .nil, fun ks vs e1 e2 _ => ?_⟩
    cases e1; cases e2; exact .nil
  | @tupleCons k ks v vs _ _ ih ihr =>
    have H2 : ∀ ks' vs', LK.tuple (k :: ks) = .tuple ks' → Value.TupleV (v :: vs) = .TupleV vs' →
        clsLKs Dc ks' = true → TCVL O Ps (clsTys τc δ ks') vs' := by
      intro ks' vs' e1 e2 hk
      cases e1; cases e2
      simp only [clsLKs, Bool.and_eq_true] at hk
      exact .cons (ih.1 hk.1) (ihr.2 _ _ rfl rfl hk.2)
    exact ⟨fun hk => .tuple (H2 _ _ rfl rfl (by simpa only [clsLK] using hk)), H2⟩
  | @data s c tps ks xs hk0 _ _ ih =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    simp only [clsLK] at hk
    obtain ⟨s', Fs, hδ, hF, hFs, -, heq⟩ := hTy.ty _ _ _ _ hk0 hk
    show TCV O Ps (δ s) _
    rw [hδ]
    exact .adt hF (hFs ▸ ih.2 ks xs rfl rfl (hTy.kinds _ _ _ _ hk0 hk)) (by simp [heq]) rfl
  | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => by simp [clsLK] at hk, fun _ _ h => by cases h⟩

theorem tcv_cls (hTy : ClsTys Ps T Dc τc δ) (hc : ∀ g v, Cd.code g v → TCV O Ps (τc g) v) {k : LK}
    (hk : clsLK Dc k = true) {v : Value} (h : Has T Cd k v) : TCV O Ps (clsTy τc δ k) v :=
  (tcv_cls_all hTy hc h).1 hk

theorem tcvs_cls (hTy : ClsTys Ps T Dc τc δ) (hc : ∀ g v, Cd.code g v → TCV O Ps (τc g) v) {ks : List LK}
    (hk : clsLKs Dc ks = true) {vs : List Value} (h : Has T Cd (.tuple ks) (.TupleV vs)) :
    TCVL O Ps (clsTys τc δ ks) vs :=
  (tcv_cls_all hTy hc h).2 ks vs rfl rfl hk

/-- A result of the erased type `t` that holds no function value nor datatype that the program doesn't
compare, or one that `ResRel` relates to itself. -/
def ClsResOk (O : Oracle) (Ps : Program) (Rep : Id → List Ty → Value → Prop) (t : Ty) (x : Value) : Prop :=
  (Inox.Quotient.fnFreeT t = true ∧ Inox.Quotient.AdtCmp Ps t) ∨ Inox.Quotient.ResRel O Ps Rep t x x

mutual
/-- Values related field by field are related as results. -/
theorem resRel_of_field {Rep : Id → List Ty → Value → Prop} : ∀ {t : Ty} {x y : Value},
    Inox.Quotient.FieldRel O Ps Rep (Inox.Quotient.ResFn O Ps Rep) t x y → Inox.Quotient.ResRel O Ps Rep t x y
  | _, _, _, .cmp hc h =>
    (Inox.Quotient.resRel_data (Inox.Quotient.fnFree_of_cmpT hc) (Inox.Quotient.adtCmp_of_cmpT hc)).2 h
  | _, _, _, .fn hts hu hf => by
    have c0 := (Inox.Quotient.cmpArgs_of_cmpA hts).2
    have e := fun f : Value => Inox.Quotient.congruentT_iff (O := O) (Rep := Rep) (f := f)
      (fun t ht => ⟨(c0 t ht).1, Inox.Quotient.adtCmp_of_cmpT (c0 t ht).2⟩)
      (Inox.Quotient.fnFree_of_cmpT hu) (Inox.Quotient.adtCmp_of_cmpT hu)
    exact Inox.Quotient.resRel_fn.2 ⟨(e _).2 hf.1, (e _).2 hf.2⟩
  | _, _, _, .data hnc hcs hse hft hfr => by
    simp only [Inox.Quotient.ResRel, hnc, Bool.false_eq_true, ite_false]
    exact .data hnc hcs hse hft hfr
  | _, _, _, .tuple hnc h => by
    simp only [Inox.Quotient.ResRel, hnc, Bool.false_eq_true, ite_false]
    exact resRels_of_fields h
/-- `resRel_of_field` position by position. -/
theorem resRels_of_fields {Rep : Id → List Ty → Value → Prop} : ∀ {ts : List Ty} {xs ys : List Value},
    Inox.Quotient.FieldRels O Ps Rep (Inox.Quotient.ResFn O Ps Rep) ts xs ys → Inox.Quotient.ResRels O Ps Rep ts xs ys
  | _, _, _, .nil => trivial
  | _, _, _, .cons h hs => ⟨resRel_of_field h, resRels_of_fields hs⟩
end

/-- The fields of a result related to itself field by field are results of their types. -/
theorem resOk_of_field {Rep : Id → List Ty → Value → Prop} {t : Ty} {x : Value}
    (h : Inox.Quotient.FieldRel O Ps Rep (Inox.Quotient.ResFn O Ps Rep) t x x) : ClsResOk O Ps Rep t x :=
  .inr (resRel_of_field h)

theorem resOks_of_fields {Rep : Id → List Ty → Value → Prop} : ∀ {ts : List Ty} {xs : List Value},
    Inox.Quotient.FieldRels O Ps Rep (Inox.Quotient.ResFn O Ps Rep) ts xs xs →
      List.Forall₂ (fun t x => ClsResOk O Ps Rep t x) ts xs
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (resOk_of_field h) (resOks_of_fields hs)

theorem forall₂_resOk_of_free {Rep : Id → List Ty → Value → Prop} : ∀ {ts : List Ty} {xs : List Value},
    Inox.Quotient.fnFreeA ts = true → Inox.Quotient.adtsCmpA Ps ts = true → TCVL O Ps ts xs →
      List.Forall₂ (fun t x => ClsResOk O Ps Rep t x) ts xs
  | [], [], _, _, _ => .nil
  | _ :: _, _ :: _, h1, h2, .cons _ h => by
    simp only [Inox.Quotient.fnFreeA, Inox.Quotient.adtsCmpA, Bool.and_eq_true] at h1 h2
    exact .cons (.inl ⟨h1.1, h2.1⟩) (forall₂_resOk_of_free h1.2 h2.2 h)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h

theorem forall₂_resOk_of_rels {Rep : Id → List Ty → Value → Prop} : ∀ {ts : List Ty} {xs : List Value},
    Inox.Quotient.ResRels O Ps Rep ts xs xs → List.Forall₂ (fun t x => ClsResOk O Ps Rep t x) ts xs
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    simp only [Inox.Quotient.ResRels] at h
    exact .cons (.inr h.1) (forall₂_resOk_of_rels h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [Inox.Quotient.ResRels] at h

/-- **Values of the types of kinds of `clsLK` are of the kinds**, where the function values in them of the
types of dispatchers, which are congruent where these are of functions, are function values of the
dispatchers, and the datatypes are related to themselves field by field. -/
theorem has_of_clsN {Rep : Id → List Ty → Value → Prop} {Q : Value → Prop} {G : Id → Prop}
    (hTy : ClsTys Ps T Dc τc δ)
    (hCo : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → ∀ g ∈ codesIns dc ks, g ∈ dc)
    (hCd : ∀ c tps s ks vs, T c tps = some (s, ks) → Dc s = true → Cd.data (.ADTV c tps vs))
    (hc : ∀ g x, G g → Q x → TCV O Ps (τc g) x →
      (∀ ts u, τc g = .FunctionType ts u → Inox.Quotient.CongruentT O Ps Rep ts u x) → Cd.code g x)
    (hQ : ∀ vs y, Q (.TupleV vs) → y ∈ vs → Q y) (hQa : ∀ c tps vs y, Q (.ADTV c tps vs) → y ∈ vs → Q y) :
    ∀ (n : Nat) (x : Value) {k : LK}, sizeOf x < n → clsLK Dc k = true → (∀ g ∈ codesIn dc k, G g) → Q x →
      TCV O Ps (clsTy τc δ k) x → ClsResOk O Ps Rep (clsTy τc δ k) x → Has T Cd k x
  | 0, _, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, k, hn, hk, hG, hq, ht, hw => by
    have hfs : ∀ {ks : List LK} {xs : List Value}, (∀ y ∈ xs, sizeOf y < n) → clsLKs Dc ks = true →
        (∀ g ∈ codesIns dc ks, G g) → (∀ y ∈ xs, Q y) → TCVL O Ps (clsTys τc δ ks) xs →
        List.Forall₂ (fun t x => ClsResOk O Ps Rep t x) (clsTys τc δ ks) xs → Has T Cd (.tuple ks) (.TupleV xs) := by
      intro ks xs
      induction xs generalizing ks with
      | nil =>
        intro _ _ _ _ ht _
        cases ks with
        | nil => exact .tupleNil
        | cons => simp only [clsTys] at ht; cases ht
      | cons y ys ih =>
        intro hs hk hG hq ht hw
        cases ks with
        | nil => simp only [clsTys] at ht; cases ht
        | cons k ks =>
          simp only [clsLKs, Bool.and_eq_true] at hk
          simp only [codesIns, List.mem_append] at hG
          simp only [clsTys] at ht hw
          cases ht with
          | cons h1 h2 =>
          cases hw with
          | cons w1 w2 =>
          exact .tupleCons (has_of_clsN hTy hCo hCd hc hQ hQa n y (hs y (.head _)) hk.1
              (fun g hg => hG g (.inl hg)) (hq y (.head _)) h1 w1)
            (ih (fun z hz => hs z (.tail _ hz)) hk.2 (fun g hg => hG g (.inr hg)) (fun z hz => hq z (.tail _ hz))
              h2 w2)
    match k, hk, hG, ht, hw with
    | .int, _, _, ht, _ =>
      cases ht with
      | base h => cases x <;> simp [clsTy, baseV] at h; exact .int _
    | .bool, _, _, ht, _ =>
      cases ht with
      | base h => cases x <;> simp [clsTy, baseV] at h; exact .bool _
    | .code g, _, hG, ht, hw =>
      exact .code (hc g x (hG g (by simp [codesIn])) hq ht fun ts u he => by
        simp only [clsTy] at hw
        rcases hw with h | h
        · rw [he] at h; simp [Inox.Quotient.fnFreeT] at h
        · rw [he] at h; exact (Inox.Quotient.resRel_fn.1 h).1)
    | .tuple ks, hk, hG, ht, hw =>
      simp only [clsLK] at hk
      simp only [codesIn] at hG
      simp only [clsTy] at ht hw
      cases ht with
      | base h => simp [baseV] at h
      | @tuple _ xs h =>
        have hs : ∀ y ∈ xs, sizeOf y < n := fun y hy => by
          have := List.sizeOf_lt_of_mem hy
          simp only [Value.TupleV.sizeOf_spec] at hn
          omega
        refine hfs hs hk hG (fun y hy => hQ xs y hq hy) h ?_
        by_cases hf : (Inox.Quotient.fnFreeA (clsTys τc δ ks) && Inox.Quotient.adtsCmpA Ps (clsTys τc δ ks)) = true
        · simp only [Bool.and_eq_true] at hf
          exact forall₂_resOk_of_free hf.1 hf.2 h
        · rcases hw with ⟨h1, h2⟩ | h'
          · exact absurd (by simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩) hf
          · simp only [Inox.Quotient.ResRel, hf, Bool.false_eq_true, ite_false] at h'
            exact forall₂_resOk_of_rels h'
    | .data s, hk, hG, ht, hw =>
      simp only [clsLK] at hk
      simp only [codesIn] at hG
      obtain ⟨s', tps, hδ, hnc⟩ := hTy.adt s hk
      simp only [clsTy] at ht hw
      rw [hδ] at ht hw
      cases ht with
      | base h => simp [baseV] at h
      | @adt _ _ c t xs Fs hF hxs _ hta _ =>
        subst t
        obtain ⟨ks, hk0⟩ := hTy.ctors s s' tps c Fs hk hδ hF
        obtain ⟨s'', Fs', hδ', hF', hFs, hft, -⟩ := hTy.ty _ _ _ _ hk0 hk
        rw [hδ] at hδ'
        cases hδ'
        rw [hF] at hF'
        cases hF'
        have hs : ∀ y ∈ xs, sizeOf y < n := fun y hy => by
          have := List.sizeOf_lt_of_mem hy
          simp only [Value.ADTV.sizeOf_spec] at hn
          omega
        refine .data hk0 (hfs hs (hTy.kinds _ _ _ _ hk0 hk) (fun g hg => hG g (hCo _ _ _ _ hk0 hk g hg))
          (fun y hy => hQa c tps xs y hq hy) (hFs ▸ hxs) ?_) (hCd _ _ _ _ _ hk0 hk)
        rcases hw with ⟨-, h2⟩ | h'
        · exact absurd (show cmpT (Inox.Quotient.cmpSorts Ps) false (.ADTType s' tps) = true from h2)
            (by simp [hnc])
        · simp only [Inox.Quotient.ResRel, hnc, Bool.false_eq_true, ite_false] at h'
          cases h' with
          | cmp h _ => simp [hnc] at h
          | data _ _ _ hft' hfr =>
            rw [hft] at hft'
            cases hft'
            exact resOks_of_fields hfr
    | .prim, hk, _, _, _ | .any, hk, _, _, _ | .wrap _, hk, _, _, _ | .mset _ _, hk, _, _, _
    | .mmap _ _ _ _, hk, _, _, _ | .bv _ _, hk, _, _, _ | .char, hk, _, _, _ | .real, hk, _, _, _
    | .unit, hk, _, _, _ | .sbv _, hk, _, _, _ | .fn _ _, hk, _, _, _ | .fp _ _, hk, _, _, _
    | .rm, hk, _, _, _ | .str, hk, _, _, _ | .tupd _ _, hk, _, _, _
    | .truth, hk, _, _, _ => simp [clsLK] at hk

theorem has_of_cls {Rep : Id → List Ty → Value → Prop} {Q : Value → Prop} {G : Id → Prop}
    (hTy : ClsTys Ps T Dc τc δ)
    (hCo : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → ∀ g ∈ codesIns dc ks, g ∈ dc)
    (hCd : ∀ c tps s ks vs, T c tps = some (s, ks) → Dc s = true → Cd.data (.ADTV c tps vs))
    (hc : ∀ g x, G g → Q x → TCV O Ps (τc g) x →
      (∀ ts u, τc g = .FunctionType ts u → Inox.Quotient.CongruentT O Ps Rep ts u x) → Cd.code g x)
    (hQ : ∀ vs y, Q (.TupleV vs) → y ∈ vs → Q y) (hQa : ∀ c tps vs y, Q (.ADTV c tps vs) → y ∈ vs → Q y)
    {k : LK} (hk : clsLK Dc k = true) (hG : ∀ g ∈ codesIn dc k, G g) {x : Value} (hq : Q x)
    (ht : TCV O Ps (clsTy τc δ k) x) (hw : ClsResOk O Ps Rep (clsTy τc δ k) x) : Has T Cd k x :=
  has_of_clsN hTy hCo hCd hc hQ hQa (sizeOf x + 1) x (Nat.lt_succ_self _) hk hG hq ht hw

end

/-- A scalar is related to itself as an argument of its type. -/
theorem argRel_scalar {O : Oracle} {Ps : Program} {Rep : Id → List Ty → Value → Prop} (hO : O.Sound) {t : Ty}
    {v : Value} (h : (t = .IntegerType ∧ ∃ n, v = .IntV n) ∨ (t = .BooleanType ∧ ∃ b, v = .BoolV b)) :
    Inox.Quotient.ArgRel O Ps Rep t v v := by
  have hv : Inox.Quotient.Veq O Ps v v true := ⟨0, fun m _ => by
    show O.value_eq Ps m v v = _
    rw [hO.value_eq]
    rcases h with ⟨-, n, rfl⟩ | ⟨-, b, rfl⟩ <;> simp⟩
  rcases h with ⟨rfl, n, rfl⟩ | ⟨rfl, b, rfl⟩
  · exact (Inox.Quotient.argRel_data rfl Inox.Quotient.adtCmp_int).2
      ⟨⟨.base rfl rfl, .base rfl⟩, ⟨.base rfl rfl, .base rfl⟩, hv⟩
  · exact (Inox.Quotient.argRel_data rfl Inox.Quotient.adtCmp_bool).2
      ⟨⟨.base rfl rfl, .base rfl⟩, ⟨.base rfl rfl, .base rfl⟩, hv⟩

/-- Arguments of scalar kinds and of codes of function values of function types, where these are congruent,
are related to themselves. -/
theorem argsRel_scalars {O : Oracle} {Ps : Program} {Rep : Id → List Ty → Value → Prop}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τc δ : Id → Ty} (hO : O.Sound)
    (hc : ∀ g v, Cd.code g v → ∀ ts u, τc g = .FunctionType ts u → Inox.Quotient.CongruentT O Ps Rep ts u v) :
    ∀ {ks : List LK}, (∀ i ∈ ks, i = .int ∨ i = .bool ∨ ∃ g ts u, i = .code g ∧ τc g = .FunctionType ts u) →
      ∀ {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → Inox.Quotient.ArgsRel O Ps Rep (clsTys τc δ ks) vs vs
  | [], _, _, .tupleNil => trivial
  | k :: ks, hk, _, .tupleCons h hs => by
    refine ⟨?_, argsRel_scalars (δ := δ) hO hc (fun i hi => hk i (.tail _ hi)) hs⟩
    rcases hk k (.head _) with rfl | rfl | ⟨g, ts, u, rfl, he⟩
    · cases h; exact argRel_scalar hO (.inl ⟨rfl, _, rfl⟩)
    · cases h; exact argRel_scalar hO (.inr ⟨rfl, _, rfl⟩)
    · cases h with | code h =>
      show Inox.Quotient.ArgRel O Ps Rep (τc g) _ _
      rw [he]
      exact Inox.Quotient.argRel_fn.2 ⟨rfl, hc g _ h ts u he⟩

/-- Arguments of scalar kinds and of codes of function values of function types, where these are congruent,
are good arguments of their types. -/
theorem goodArgs_scalars {O : Oracle} {Ps : Program} {Rep : Id → List Ty → Value → Prop}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τc δ : Id → Ty}
    (hc : ∀ g v, Cd.code g v → ∀ ts u, τc g = .FunctionType ts u → Inox.Quotient.CongruentT O Ps Rep ts u v) :
    ∀ {ks : List LK}, (∀ i ∈ ks, i = .int ∨ i = .bool ∨ ∃ g ts u, i = .code g ∧ τc g = .FunctionType ts u) →
      ∀ {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → vs.length = (clsTys τc δ ks).length ∧
        ∀ (i : Nat) t a, (clsTys τc δ ks)[i]? = some t → vs[i]? = some a → GoodArg O Ps Rep t a
  | [], _, _, .tupleNil => ⟨rfl, fun i _ _ h _ => by simp [clsTys] at h⟩
  | k :: ks, hk, _ :: _, .tupleCons h hs => by
    obtain ⟨hl, hg⟩ := goodArgs_scalars (δ := δ) hc (fun i hi => hk i (.tail _ hi)) hs
    refine ⟨by simp [clsTys, hl], fun i t a e1 e2 => ?_⟩
    cases i with
    | succ i => exact hg i t a (by simpa [clsTys] using e1) (by simpa using e2)
    | zero =>
      simp only [clsTys, List.getElem?_cons_zero, Option.some.injEq] at e1 e2
      subst e1 e2
      rcases hk k (.head _) with rfl | rfl | ⟨g, ts, u, rfl, he⟩
      · cases h; exact ⟨.base rfl rfl, .base rfl⟩
      · cases h; exact ⟨.base rfl rfl, .base rfl⟩
      · cases h with | code h =>
        show GoodArg O Ps Rep (τc g) _
        rw [he]
        exact hc g _ h ts u he

/-- **Values of the kinds of the fields of datatypes of `Dc` are related to themselves field by field**,
with the same congruent function values in them, where those of the codes are congruent. -/
theorem fieldRel_cls_all {O : Oracle} {Ps : Program} {Rep : Id → List Ty → Value → Prop}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τc δ : Id → Ty} {Dc : Id → Bool} (hO : O.Sound)
    (hTy : ClsTys Ps T Dc τc δ)
    (hc : ∀ g v, Cd.code g v → ∀ ts u, τc g = .FunctionType ts u → Inox.Quotient.CongruentT O Ps Rep ts u v)
    {k : LK} {v : Value} (h : Has T Cd k v) :
    (clsFieldB Ps τc Dc k = true →
      Inox.Quotient.FieldRel O Ps Rep (Inox.Quotient.ArgFn O Ps Rep) (clsTy τc δ k) v v) ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (clsFieldB Ps τc Dc) = true →
      Inox.Quotient.FieldRels O Ps Rep (Inox.Quotient.ArgFn O Ps Rep) (clsTys τc δ ks) vs vs := by
  induction h with
  | int n => exact ⟨fun _ => .cmp rfl (argRel_scalar hO (.inl ⟨rfl, n, rfl⟩)), fun _ _ h => by cases h⟩
  | bool b => exact ⟨fun _ => .cmp rfl (argRel_scalar hO (.inr ⟨rfl, b, rfl⟩)), fun _ _ h => by cases h⟩
  | @code g w h =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    simp only [clsFieldB] at hk
    show Inox.Quotient.FieldRel O Ps Rep _ (τc g) w w
    cases he : τc g with
    | FunctionType ts u =>
      rw [he] at hk
      simp only [foFnB, Bool.and_eq_true] at hk
      have c0 := (Inox.Quotient.cmpArgs_of_cmpA hk.1).2
      have e := Inox.Quotient.congruentT_iff (O := O) (Rep := Rep) (f := w)
        (fun t ht => ⟨(c0 t ht).1, Inox.Quotient.adtCmp_of_cmpT (c0 t ht).2⟩)
        (Inox.Quotient.fnFree_of_cmpT hk.2) (Inox.Quotient.adtCmp_of_cmpT hk.2)
      exact .fn hk.1 hk.2 ⟨rfl, e.1 (hc g w h ts u he)⟩
    | _ => rw [he] at hk; simp [foFnB] at hk
  | tupleNil => exact ⟨fun hk => by simp [clsFieldB] at hk, fun ks vs e1 e2 _ => by cases e1; cases e2; exact .nil⟩
  | @tupleCons k ks v vs _ _ ih ihr =>
    refine ⟨fun hk => by simp [clsFieldB] at hk, fun ks' vs' e1 e2 hk => ?_⟩
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact .cons (ih.1 hk.1) (ihr.2 _ _ rfl rfl hk.2)
  | @data s c tps ks xs hk0 _ _ ih =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    simp only [clsFieldB] at hk
    obtain ⟨s', Fs, hδ, -, -, hft, -⟩ := hTy.ty _ _ _ _ hk0 hk
    obtain ⟨s'', tps', hδ', hcs, hse⟩ := hTy.sorts _ _ _ _ hk0 hk
    rw [hδ] at hδ'
    obtain ⟨rfl, -⟩ := Ty.ADTType.inj hδ'
    obtain ⟨s0, tps0, hδ0, hnc⟩ := hTy.adt s hk
    rw [hδ] at hδ0
    obtain ⟨rfl, rfl⟩ := Ty.ADTType.inj hδ0
    show Inox.Quotient.FieldRel O Ps Rep _ (δ s) _ _
    rw [hδ]
    exact .data hnc hcs hse hft (ih.2 ks xs rfl rfl (hTy.fields _ _ _ _ hk0 hk))
  | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => by simp [clsFieldB] at hk, fun _ _ h => by cases h⟩

/-- Arguments of scalar kinds, of codes of function values of function types, where these are congruent,
and of datatypes of `Dc`, are good arguments of their types. -/
theorem goodArgs_cls {O : Oracle} {Ps : Program} {Rep : Id → List Ty → Value → Prop}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τc δ : Id → Ty} {Dc : Id → Bool} (hO : O.Sound)
    (hTy : ClsTys Ps T Dc τc δ)
    (hc : ∀ g v, Cd.code g v → ∀ ts u, τc g = .FunctionType ts u → Inox.Quotient.CongruentT O Ps Rep ts u v) :
    ∀ {ks : List LK}, (∀ i ∈ ks, (i = .int ∨ i = .bool ∨ ∃ g ts u, i = .code g ∧ τc g = .FunctionType ts u) ∨
        ∃ s, i = .data s ∧ Dc s = true) →
      ∀ {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → vs.length = (clsTys τc δ ks).length ∧
        ∀ (i : Nat) t a, (clsTys τc δ ks)[i]? = some t → vs[i]? = some a → GoodArg O Ps Rep t a
  | [], _, _, .tupleNil => ⟨rfl, fun i _ _ h _ => by simp [clsTys] at h⟩
  | k :: ks, hk, _ :: _, .tupleCons h hs => by
    obtain ⟨hl, hg⟩ := goodArgs_cls (δ := δ) hO hTy hc (fun i hi => hk i (.tail _ hi)) hs
    refine ⟨by simp [clsTys, hl], fun i t a e1 e2 => ?_⟩
    cases i with
    | succ i => exact hg i t a (by simpa [clsTys] using e1) (by simpa using e2)
    | zero =>
      simp only [clsTys, List.getElem?_cons_zero, Option.some.injEq] at e1 e2
      subst e1 e2
      rcases hk k (.head _) with (rfl | rfl | ⟨g, ts, u, rfl, he⟩) | ⟨s, rfl, hs⟩
      · cases h; exact ⟨.base rfl rfl, .base rfl⟩
      · cases h; exact ⟨.base rfl rfl, .base rfl⟩
      · cases h with | code h =>
        show GoodArg O Ps Rep (τc g) _
        rw [he]
        exact hc g _ h ts u he
      · have H := (fieldRel_cls_all hO hTy hc h).1 (by simpa only [clsFieldB] using hs)
        obtain ⟨s0, tps0, hδ0, hnc⟩ := hTy.adt s hs
        simp only [clsTy] at H
        show GoodArg O Ps Rep (δ s) _
        rw [hδ0] at H ⊢
        simp only [GoodArg, hnc, Bool.false_eq_true, ite_false]
        exact H

/-- **The applications of one code have results of one lowering**, where the codes are by classes,
and each function value of a code is a congruent one that the graph of the input answers with its
results. -/
theorem appsAgree_congruent [ByResults] (off : ¬ByResults.on) [KeepsAdmitted O Ps] (hO : O.Sound) (hRs : O.Respects) (hTW : O.TypingWF Ps) (hQ : QuotKinds Ps S.kinds E D σ)
    (hKT : KindTys Ps S.kinds E D σ) (hd : ∀ v, Cd.data v ↔ TypedData O Ps S.kinds E v) (hcl : ∀ xs, Cd.coll xs ↔ Inox.Lowered.Dist O Ps xs)
    (hSC : SortsCmp EC Ps) (hEC : EC = Inox.Quotient.cmpSorts Ps)
    (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true)
    (hL : GLaws O Ps (TypedRep (CmpArgs EC) O Ps))
    (hS : RepKinds O Ps S.kinds Cd E D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps)) {Eb : Id → Bool}
    (hB : BoolKinds O Ps S.kinds Cd E E'' Eb D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps))
    (hT : KindsFn S.kinds)
    (hK : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true → ∃ c', S.ctors c tps = some c')
    (hI : ∀ c tps d tps' c', S.ctors c tps = some c' → S.ctors d tps' = some c' → c = d)
    {M : LK → Value → Prop} {H : LK → Prop} (hM : LowersTo S.cmap Cd C CT E M H)
    (hH : ∀ g ks k, S.apps g = some (ks, k) → H k)
    (hrep : C.rep = chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps))
    (hR : Inox.Lowered.RepsOk O Ps P S.kinds Cd C.rep)
    (hq : KeepsEq O Ps P S.kinds Cd S.cmap C CT E' E'')
    {Dead : Id → Prop} (hDead : ∀ g j w, Dead g → ¬ TakesCode CT C Cd g j w)
    {Cls : Id → Prop}
    (hk : ∀ g ks k, S.apps g = some (ks, k) → ¬ Cls g →
      repKind Eb k = true ∧ keysIn E' k = true ∧ setTags σ D k = true)
    {N : Ty → Prop} (hN : FlatTys Ps N) {τc : Id → Ty}
    (hks : ∀ g ks k, S.apps g = some (ks, k) → ¬ Dead g → ¬ Cls g → ∀ i ∈ ks,
      ArgKind O Ps S C Cd CT (TypedRep (CmpArgs EC) O Ps) Eb E' D σ N τc i)
    (hPl : ∀ g ks k, S.apps g = some (ks, k) → ¬ Cls g → (∀ v, HasE O Ps (Inox.Lowered.kindTy σ D k) v → Plain v) ∨
      (∀ v, HasE O Ps (Inox.Lowered.kindTy σ D k) v → contains_function v = false) ∧
        N (Inox.Lowered.kindTy σ D k))
    (hCC : ClassCodes O Ps cd) {T : Id → Ty}
    (hw : ∀ g ks k, S.apps g = some (ks, k) → ¬ Cls g → ∀ j w, TakesCode CT C Cd g j w →
      FnAt O Ps (TypedRep (CmpArgs EC) O Ps) cd F (T g) (ks.map (dispArgTy σ D τc))
        (Inox.Lowered.kindTy σ D k) j w)
    {Dc : Id → Bool} {dc : List Id} {δ : Id → Ty} (hCD : ClsData S.cmap C Dc dc) (hTy : ClsTys Ps S.kinds Dc τc δ)
    (hcls : ∀ g ks k, S.apps g = some (ks, k) → Cls g → clsLKs Dc ks = true)
    (hvr : ∀ g ks k, S.apps g = some (ks, k) → Cls g → ∀ a b v', Has S.kinds Cd k a → Has S.kinds Cd k b →
      CSame O Ps (clsTy τc δ k) a b → VK S.cmap C k a v' CT → VK S.cmap C k b v' CT)
    (hwc : ∀ g ks k, S.apps g = some (ks, k) → Cls g → ∀ j w, TakesCode CT C Cd g j w →
      TypedCodeOf O Ps cd (T g) w j ∧ erase (T g) = .FunctionType (clsTys τc δ ks) (clsTy τc δ k) ∧ F w)
    (hcodeS : ∀ g a b v', Has S.kinds Cd (.code g) a → Has S.kinds Cd (.code g) b →
      VK S.cmap C (.code g) a v' CT → VK S.cmap C (.code g) b v' CT → CSame O Ps (τc g) a b)
    (hres : ∀ g ks k, S.apps g = some (ks, k) → Cls g → ∀ j w, TakesCode CT C Cd g j w →
      ∀ vs m r, Has S.kinds Cd (.tuple ks) (.TupleV vs) → fapply noGraph O Ps m w vs = .Ok r →
        Has S.kinds Cd k r)
    (hlow : ∀ g ks k, S.apps g = some (ks, k) → Cls g → ∀ r, Has S.kinds Cd k r →
      ∃ r', M k r' ∧ TVK S.cmap C CT k r r') :
    AppsAgree (classGraph O Ps ch A F) O Ps S C Cd CT M := by
  classical
  -- the dispatchers that take no codes agree trivially: the others are those of a signature without them
  intro g0 ks0 k0 hg0 j0 w0 w0' hw0
  by_cases hd0 : Dead g0
  · exact (hDead g0 j0 w0 hd0 hw0).elim
  by_cases hc0 : Cls g0
  · -- the applications of a dispatcher of classes agree by the classes of the arguments and the results
    intro hw1 vs us vs' hvs hus hv hu n r hr
    have cks := hcls g0 ks0 k0 hg0 hc0
    obtain ⟨hc1, ht1, hF1⟩ := hwc g0 ks0 k0 hg0 hc0 j0 w0 hw0
    obtain ⟨hc2, -, hF2⟩ := hwc g0 ks0 k0 hg0 hc0 j0 w0' hw1
    obtain ⟨-, m, hm⟩ := (Inox.Quotient.classGraph_applied hO hF1).1 hr
    have tr := hres g0 ks0 k0 hg0 hc0 j0 w0 hw0 vs m r hvs hm
    refine ⟨tr, hlow g0 ks0 k0 hg0 hc0 r tr,
      fun m' => ⟨classGraph_not_stuck hF2, fun u hu0 r' hr' => ?_⟩⟩
    obtain ⟨-, m1, hu'⟩ := (Inox.Quotient.classGraph_applied hO hF2).1 hu0
    have tu := hres g0 ks0 k0 hg0 hc0 j0 w0' hw1 us m1 u hus hu'
    have hcs := hc1.csame hCC hc2
    rw [ht1] at hcs
    obtain ⟨m3, u1, h3, h4⟩ := csame_apply hO hTW hcs (csames_of_cls off hCD hTy hcodeS cks hvs hus hv hu)
      (Inox.Truth.fapply_sound_guarded hO hTW hm)
    cases Inox.Bridge.apply_ok_unique hO h3 (Inox.Truth.fapply_sound_guarded hO hTW hu')
    exact hvr g0 ks0 k0 hg0 hc0 _ _ _ tr tu h4 hr'
  let S' : LSig := { S with apps := fun g => if Dead g ∨ Cls g then none else S.apps g }
  have hS' : ∀ {g ks k}, S'.apps g = some (ks, k) → S.apps g = some (ks, k) ∧ ¬ Dead g ∧ ¬ Cls g :=
    fun {g ks k} h => by
    by_cases hd : Dead g ∨ Cls g
    · simp [S', hd] at h
    · simp only [S', hd, ite_false] at h
      exact ⟨h, fun h' => hd (.inl h'), fun h' => hd (.inr h')⟩
  have hg0' : S'.apps g0 = some (ks0, k0) := by
    simp only [S', show ¬ (Dead g0 ∨ Cls g0) from fun h => h.elim hd0 hc0, ite_false]; exact hg0
  refine appsAgree_of_equal (S := S') hO hQ hS hL hB hT hK hI hM (fun g ks k hg => hH g ks k (hS' hg).1) hrep hR hq
    (fun g ks k hg => (hk g ks k (hS' hg).1 (hS' hg).2.2).1)
    (fun g ks k hg => (hk g ks k (hS' hg).1 (hS' hg).2.2).2.1)
    (fun {g ks k} hg {j w w'} hj hj' {vs us vs'} hvs hus hv hu {n r} hr => ?_) hg0' hw0
  obtain ⟨hg, hdg, hcg⟩ := hS' hg
  obtain ⟨k2b, -, g2⟩ := hk g ks k hg hcg
  have k2 := repKind_le hB.sub k2b
  have hf := hw g ks k hg hcg j w hj
  have hf' := hw g ks k hg hcg j w' hj'
  have hka := hks g ks k hg hdg hcg
  have hhas : ∀ {u}, HasE O Ps (Inox.Lowered.kindTy σ D k) u ∧ Inox.Quotient.Stored O Ps (Inox.Lowered.kindTy σ D k) u →
      Has S.kinds Cd k u := fun h =>
    has_of_hasE hTW hO hQ hKT (fun v => (hd v).2) (fun xs => (hcl xs).2) h.1 h.2 rfl k2 g2
  obtain ⟨l1, z1, -⟩ := goodArgs hO hTW hQ hKT hd hcl hSC hEC hcmp hB hka hvs
  obtain ⟨l2, z2, -⟩ := goodArgs hO hTW hQ hKT hd hcl hSC hEC hcmp hB hka hus
  obtain ⟨-, m, hm⟩ := (Inox.Quotient.classGraph_applied hO hf.ans).1 hr
  have hkf := fnFree_kindTy (σ := σ) (D := D) k
  have hkc : Inox.Quotient.adtsCmpT Ps (Inox.Lowered.kindTy σ D k) = true :=
    Inox.Quotient.adtCmp_of_cmpT (hEC ▸ cmpT_kindTy hcmp _ k2)
  have tr := hf.typed hkf hkc vs l1 z1 m r hm
  refine ⟨hhas tr, fun m' => ⟨classGraph_not_stuck hf'.ans, fun u hu0 => ?_⟩⟩
  obtain ⟨-, m1, hu'⟩ := (Inox.Quotient.classGraph_applied hO hf'.ans).1 hu0
  have tu0 := hf'.typed hkf hkc us l2 z2 m1 u hu'
  have tu := hhas tu0
  -- the arguments are related by way of others, where those that are functions are the same
  obtain ⟨cs, hc1, hc2⟩ := argsRel_mid (O := O) (Ps := Ps) (Rep := TypedRep (CmpArgs EC) O Ps) (K := S.cmap)
    (τ := dispArgTy σ D τc) (fun i hi a b v' ha hb h1 h2 => by
      cases hka i hi with
      | data k1 k2 k3 k4 =>
        have g1 := fun {xs : List Value} => goodArgs hO hTW hQ hKT hd hcl hSC hEC hcmp hB (xs := xs) (ks := [i]) (N := N) (τc := τc) (E' := E') (C := C) (CT := CT)
          (fun i' hi' => by rw [List.mem_singleton.mp hi']; exact .data k1 k2 k3 k4)
        have hac : Inox.Quotient.AdtCmp Ps (dispArgTy σ D τc i) := Inox.Quotient.adtCmp_of_cmpT
          (by rw [dispArgTy_rep k1, ← hEC]; exact cmpT_kindTy hcmp _ (repKind_le hB.sub k1))
        have ga := (goodArg_data (by rw [dispArgTy_rep k1]; exact fnFree_kindTy i) hac).1
          ((g1 (.tupleCons ha .tupleNil)).2.2 0 _ a rfl rfl)
        obtain ⟨-, b1, b2⟩ := g1 (.tupleCons hb .tupleNil)
        have gb := (goodArg_data (by rw [dispArgTy_rep k1]; exact fnFree_kindTy i) hac).1 (b2 0 _ b rfl rfl)
        obtain ⟨z1, z2⟩ := (b1 (b, _) (.head _)).1
          (by show Inox.Quotient.fnFreeT (dispArgTy σ D τc i) = true; rw [dispArgTy_rep k1]; exact fnFree_kindTy i) hac
        have tb := tcv_of_hasE hO hTW hN z1 z2 (dispArgTy_rep k1 ▸ k4)
        exact ⟨b, (Inox.Quotient.argRel_data (by rw [dispArgTy_rep k1]; exact fnFree_kindTy i) hac).2 ⟨ga, gb,
          (veq_low (K := S.cmap) hO hQ hS hL hB hT hK hI hrep hR hq k2 k1 ha hb h1).2 h2⟩,
          .step (cstep_self ⟨tb, fun on => absurd on off⟩)⟩
      | @fn g ts u e hv hc =>
        cases ha with | code ha =>
        cases hb with | code hb =>
        refine ⟨a, ?_, hc a b v' ha hb h1 h2⟩
        show ArgRel O Ps _ (τc g) a a
        rw [e]
        exact Inox.Quotient.argRel_fn.2 ⟨rfl, (hv a ha).2.2⟩
      | hold _ _ hm => exact hm a b v' ha hb h1 h2) hvs hus hv hu
  -- the function value has equal results on these
  obtain ⟨m2, u0, h1, h2⟩ := hf.congr vs cs hc1 m r hm
  replace h2 := (Inox.Quotient.resRel_data (fnFree_kindTy k)
    (Inox.Quotient.adtCmp_of_cmpT (hEC ▸ cmpT_kindTy hcmp _ k2))).1 h2
  -- the function values of one code have the same results
  have hc := hf.code.csame hCC hf'.code
  rw [hf.ty] at hc
  obtain ⟨m3, u1, h3, h4⟩ := csame_apply hO hTW hc hc2 (Inox.Truth.fapply_sound_guarded hO hTW h1)
  cases Inox.Bridge.apply_ok_unique hO h3 (Inox.Truth.fapply_sound_guarded hO hTW hu')
  refine ⟨tu, ?_⟩
  rcases hPl g ks k hg hcg with hp | hfo
  · cases csame_plain h4 (.inr (hp u tu0.1))
    exact h2.2.2
  · -- results of one class that hold no function value are equal to the same values
    obtain ⟨m4, h5⟩ := h2.2.2
    obtain ⟨m5, h6⟩ := (value_eq_csame off hO hRs hTW h4 (tcv_of_hasE hO hTW hN tr.1 tr.2 hfo.2) ((csame_noFn h4).trans (hfo.1 u tu0.1))
      (hfo.1 r tr.1)).1 ⟨m4, h5 m4 (Int.le_refl _)⟩
    exact ⟨m5, fun m hm => (Inox.Bridge.value_eq_mono_all hO hm _ _).ok h6⟩

/-- A graph that answers the dispatchers with the results of the applications (`appBy`) answers them as
the input and the semantics apply the function values, where the applications of one code agree and
the source graph answers the function values with their results. The evaluator has the results that
the semantics has (`hD`, `fapply_of_apply`). -/
theorem appsOk_by {G : Graph} (hO : O.Sound)
    (hD : ∀ {n w vs r}, apply O Ps true n w vs = .Ok r → ∃ m, fapply noGraph O Ps m w vs = .Ok r)
    {M : LK → Value → Prop} (hA : AppsAgree (classGraph O Ps ch A F) O Ps S C Cd CT M)
    (hG : ∀ g ks k, S.apps g = some (ks, k) →
      G g = some (appBy (classGraph O Ps ch A F) O Ps S C Cd CT M g ks k))
    (hF : ∀ g w, Cd g w → F w) : AppsOk (classGraph O Ps ch A F) G O Ps S C Cd CT where
  ok := appsBy_apps hA hG
  stuck := appsBy_stuck hG
  sem g ks k hg w hw j B hj hB vs vs' hvs hv _ r hr :=
    appsBy_apps hA hG g ks k hg w hw j B hj hB vs vs' hvs hv 1 r
      ((Inox.Quotient.classGraph_applied hO (hF g w hw)).2 ⟨by decide, hD hr⟩)

/-- The graph of the input answers the applications of closures only, and unfolds the lambdas that the
lowering reduces, where `F` holds of closures and of none of these lambdas. -/
theorem applies_classGraph (hF : ∀ v, F v → ∃ ps b e, v = .ClosureV ps b e)
    (hB : ∀ ps b e, S.betas (.Lambda ps b) = true → ¬ F (.ClosureV ps b e)) :
    S.Applies (classGraph O Ps ch A F) where
  clo v h := hF v (by
    by_contra hv
    exact h (by simp [classGraph, Inox.Quotient.resultApps, hv]))
  beta ps b e h := by simp [classGraph, Inox.Quotient.resultApps, hB ps b e h]

end

/-! ## The types of the answers -/

section
variable [FunTyping] {D : List Data} {Gs : Graph} {O : Oracle} {Ps P : Program} {L : LSig} {K : CMap}
  {C : Codes} {CT : DCodes} {Cd : Vals} {E E' E'' : Id → Bool} {σ nm : Id → Id} {T : Id → List Ty}
  {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop} {S : List Id}

/-- **The lowerings of values of the kinds of `clsLK`, of one type, that are the same SMT values are the
same**, and position by position. -/
theorem vk_cls_inj_all {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes} {Dc : Id → Bool} {dc : List Id}
    {D : List Data} (hD : DataOk D) (hCD : ClsData K C Dc dc) {k : LK} {x : Value} (ha : Has K.kinds Cd k x) :
    (clsLK Dc k = true → ∀ {y x' y' : Value} {U : Ty}, Has K.kinds Cd k y → VK K C k x x' CT →
      VK K C k y y' CT → HasV D x' U → HasV D y' U → trV D x' = trV D y' → x' = y') ∧
    ∀ ks xs, k = .tuple ks → x = .TupleV xs → clsLKs Dc ks = true → ∀ {ys xs' ys' : List Value} {Us : List Ty},
      Has K.kinds Cd (.tuple ks) (.TupleV ys) → VKs K C ks xs xs' CT → VKs K C ks ys ys' CT →
      List.Forall₂ (HasV D) xs' Us → List.Forall₂ (HasV D) ys' Us → xs'.map (trV D) = ys'.map (trV D) →
      xs' = ys' := by
  induction ha with
  | int _ =>
    refine ⟨fun _ y x' y' U _ hx hy _ _ h => ?_, fun _ _ h => by cases h⟩
    obtain ⟨-, rfl⟩ := hx
    obtain ⟨⟨b, rfl⟩, rfl⟩ := hy
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at h
    rw [h]
  | bool _ =>
    refine ⟨fun _ y x' y' U _ hx hy _ _ h => ?_, fun _ _ h => by cases h⟩
    obtain ⟨-, rfl⟩ := hx
    obtain ⟨⟨b, rfl⟩, rfl⟩ := hy
    simp only [trV, Smtm.SmtValue.Boolean.injEq] at h
    rw [h]
  | code _ =>
    refine ⟨fun _ y x' y' U _ hx hy _ _ h => ?_, fun _ _ h => by cases h⟩
    obtain ⟨_, _, _, _, _, -, rfl, -⟩ := vk_code_clo hx
    obtain ⟨_, _, _, _, _, -, rfl, -⟩ := vk_code_clo hy
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at h
    rw [h]
  | tupleNil =>
    refine ⟨fun _ y x' y' U hb hx hy _ _ _ => ?_, fun ks xs e1 e2 _ ys xs' ys' Us hb hx hy _ _ _ => ?_⟩
    · obtain ⟨ys, rfl⟩ := has_tuple_inv hb
      cases hb
      obtain ⟨xs', rfl, hx'⟩ := vk_tuple_inv hx
      obtain ⟨ys', rfl, hy'⟩ := vk_tuple_inv hy
      cases xs' <;> cases ys' <;> simp [VKs] at hx' hy' ⊢
    · cases e1; cases e2; cases hb
      cases xs' <;> cases ys' <;> simp [VKs] at hx hy ⊢
  | @tupleCons k ks v vs _ _ ih ihr =>
    have H2 : ∀ ks' xs, LK.tuple (k :: ks) = .tuple ks' → Value.TupleV (v :: vs) = .TupleV xs →
        clsLKs Dc ks' = true → ∀ {ys xs' ys' : List Value} {Us : List Ty},
        Has K.kinds Cd (.tuple ks') (.TupleV ys) → VKs K C ks' xs xs' CT → VKs K C ks' ys ys' CT →
        List.Forall₂ (HasV D) xs' Us → List.Forall₂ (HasV D) ys' Us → xs'.map (trV D) = ys'.map (trV D) →
        xs' = ys' := by
      intro ks' xs e1 e2 hk ys xs' ys' Us hb hx hy t1 t2 h
      cases e1; cases e2
      simp only [clsLKs, Bool.and_eq_true] at hk
      cases hb with
      | tupleCons hb hbs =>
        match xs', ys', hx, hy, t1, t2, h with
        | x' :: xs', y' :: ys', hx, hy, .cons t1 ts1, .cons t2 ts2, h =>
          simp only [VKs] at hx hy
          simp only [List.map_cons, List.cons.injEq] at h
          rw [ih.1 hk.1 hb hx.1 hy.1 t1 t2 h.1, ihr.2 _ _ rfl rfl hk.2 hbs hx.2 hy.2 ts1 ts2 h.2]
        | [], _, hx, _, _, _, _ => simp [VKs] at hx
        | _ :: _, [], _, hy, _, _, _ => simp [VKs] at hy
    refine ⟨fun hk y x' y' U hb hx hy h1 h2 h => ?_, H2⟩
    obtain ⟨ys, rfl⟩ := has_tuple_inv hb
    obtain ⟨xs', rfl, hx⟩ := vk_tuple_inv hx
    obtain ⟨ys', rfl, hy⟩ := vk_tuple_inv hy
    cases U <;> simp only [HasV] at h1 h2
    rename_i Ts
    have f1 := hasVs_iff.mp h1.2
    have f2 := hasVs_iff.mp h2.2
    rw [H2 _ _ rfl rfl (by simpa only [clsLK] using hk) hb hx hy f1 f2 ((trV_tuple_eq hD h1.1 f1 f2).1 h)]
  | @data s c tps ks xs hk0 _ _ ih =>
    refine ⟨fun hk y x' y' U hb hx hy h1 h2 h => ?_, fun _ _ h => by cases h⟩
    simp only [clsLK] at hk
    cases hb with
    | @data _ d tps2 ks2 ys hk2 hys _ =>
      obtain ⟨c1, t1, xs', rfl, hc1, hxk⟩ := vk_cls_data hCD hk0 hk hx
      obtain ⟨c2, t2, ys', rfl, hc2, hyk⟩ := vk_cls_data hCD hk2 hk hy
      cases U <;> try simp only [HasV] at h1 h2
      rename_i n us
      cases us with
      | cons => simp only [HasV] at h1
      | nil =>
      simp only [HasV] at h1 h2
      obtain ⟨rfl, d1, i1, fs1, hf1, -, hv1⟩ := h1
      obtain ⟨rfl, d2, i2, fs2, hf2, -, hv2⟩ := h2
      have l1 := (hasVs_iff.mp hv1).length_eq
      have l2 := (hasVs_iff.mp hv2).length_eq
      simp only [List.length_map] at l1 l2
      obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hf1 hf2 l1 l2).1 h
      obtain rfl := hCD.inj _ _ _ _ _ hc1 hc2
      obtain rfl := hCD.targs _ _ _ _ _ _ hk0 hk2 hk
      rw [hk0] at hk2
      cases hk2
      rw [hf1] at hf2
      cases hf2
      rw [ih.2 ks xs rfl rfl (hCD.kinds _ _ _ _ hk0 hk) hys hxk hyk (hasVs_iff.mp hv1) (hasVs_iff.mp hv2) hm]
  | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => by simp [clsLK] at hk, fun _ _ h => by cases h⟩

theorem vk_cls_inj {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes} {Dc : Id → Bool} {dc : List Id}
    {D : List Data} (hD : DataOk D) (hCD : ClsData K C Dc dc) {k : LK} (hk : clsLK Dc k = true)
    {x y x' y' : Value} {U : Ty} (ha : Has K.kinds Cd k x) (hb : Has K.kinds Cd k y) (hx : VK K C k x x' CT)
    (hy : VK K C k y y' CT) (h1 : HasV D x' U) (h2 : HasV D y' U) (h : trV D x' = trV D y') : x' = y' :=
  (vk_cls_inj_all hD hCD ha).1 hk hb hx hy h1 h2 h

/-- **A value of a kind of `clsLK` has one lowering of a type**, where each function value has one code,
and position by position. -/
theorem vk_cls_unique_all {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes} {Dc : Id → Bool} {dc : List Id}
    {D : List Data} (hCD : ClsData K C Dc dc)
    (hu : ∀ g v v' w', VK K C (.code g) v v' CT → VK K C (.code g) v w' CT → v' = w') {k : LK} {v : Value}
    (hv : Has K.kinds Cd k v) :
    (clsLK Dc k = true → ∀ {v' w' : Value} {U : Ty}, VK K C k v v' CT → VK K C k v w' CT → HasV D v' U →
      HasV D w' U → v' = w') ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → clsLKs Dc ks = true → ∀ {vs' ws' : List Value} {Us : List Ty},
      VKs K C ks vs vs' CT → VKs K C ks vs ws' CT → List.Forall₂ (HasV D) vs' Us →
      List.Forall₂ (HasV D) ws' Us → vs' = ws' := by
  induction hv with
  | int _ =>
    refine ⟨fun _ v' w' U h1 h2 _ _ => ?_, fun _ _ h => by cases h⟩
    simp only [VK] at h1 h2; rw [h1.2, h2.2]
  | bool _ =>
    refine ⟨fun _ v' w' U h1 h2 _ _ => ?_, fun _ _ h => by cases h⟩
    simp only [VK] at h1 h2; rw [h1.2, h2.2]
  | code _ => exact ⟨fun _ v' w' U h1 h2 _ _ => hu _ _ _ _ h1 h2, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun _ v' w' U h1 h2 _ _ => ?_, fun ks vs e1 e2 _ vs' ws' Us h1 h2 _ _ => ?_⟩
    · obtain ⟨xs', rfl, h1'⟩ := vk_tuple_inv h1
      obtain ⟨ys', rfl, h2'⟩ := vk_tuple_inv h2
      cases xs' <;> cases ys' <;> simp [VKs] at h1' h2' ⊢
    · cases e1; cases e2
      cases vs' <;> cases ws' <;> simp [VKs] at h1 h2 ⊢
  | @tupleCons k ks v vs _ _ ih ihr =>
    have H2 : ∀ ks' xs, LK.tuple (k :: ks) = .tuple ks' → Value.TupleV (v :: vs) = .TupleV xs →
        clsLKs Dc ks' = true → ∀ {vs' ws' : List Value} {Us : List Ty}, VKs K C ks' xs vs' CT →
        VKs K C ks' xs ws' CT → List.Forall₂ (HasV D) vs' Us → List.Forall₂ (HasV D) ws' Us → vs' = ws' := by
      intro ks' xs e1 e2 hk vs' ws' Us h1 h2 t1 t2
      cases e1; cases e2
      simp only [clsLKs, Bool.and_eq_true] at hk
      match vs', ws', h1, h2, t1, t2 with
      | x' :: xs', y' :: ys', h1, h2, .cons t1 ts1, .cons t2 ts2 =>
        simp only [VKs] at h1 h2
        rw [ih.1 hk.1 h1.1 h2.1 t1 t2, ihr.2 _ _ rfl rfl hk.2 h1.2 h2.2 ts1 ts2]
      | [], _, h1, _, _, _ => simp [VKs] at h1
      | _ :: _, [], _, h2, _, _ => simp [VKs] at h2
    refine ⟨fun hk v' w' U h1 h2 t1 t2 => ?_, H2⟩
    obtain ⟨xs', rfl, h1⟩ := vk_tuple_inv h1
    obtain ⟨ys', rfl, h2⟩ := vk_tuple_inv h2
    cases U <;> simp only [HasV] at t1 t2
    rw [H2 _ _ rfl rfl (by simpa only [clsLK] using hk) h1 h2 (hasVs_iff.mp t1.2) (hasVs_iff.mp t2.2)]
  | @data s c tps ks xs hk0 _ _ ih =>
    refine ⟨fun hk v' w' U h1 h2 t1 t2 => ?_, fun _ _ h => by cases h⟩
    simp only [clsLK] at hk
    obtain ⟨c1, t1', xs', rfl, hc1, hx⟩ := vk_cls_data hCD hk0 hk h1
    obtain ⟨c2, t2', ys', rfl, hc2, hy⟩ := vk_cls_data hCD hk0 hk h2
    rw [hc1] at hc2
    cases hc2
    cases U <;> try simp only [HasV] at t1 t2
    rename_i n us
    cases us with
    | cons => simp only [HasV] at t1
    | nil =>
    simp only [HasV] at t1 t2
    obtain ⟨rfl, d1, i1, fs1, hf1, -, hv1⟩ := t1
    obtain ⟨rfl, d2, i2, fs2, hf2, -, hv2⟩ := t2
    rw [hf1] at hf2
    cases hf2
    rw [ih.2 ks xs rfl rfl (hCD.kinds _ _ _ _ hk0 hk) hx hy (hasVs_iff.mp hv1) (hasVs_iff.mp hv2)]
  | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => by simp [clsLK] at hk, fun _ _ h => by cases h⟩

theorem vk_cls_unique {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes} {Dc : Id → Bool} {dc : List Id}
    {D : List Data} (hCD : ClsData K C Dc dc)
    (hu : ∀ g v v' w', VK K C (.code g) v v' CT → VK K C (.code g) v w' CT → v' = w') {k : LK}
    (hk : clsLK Dc k = true) {v v' w' : Value} {U : Ty} (hv : Has K.kinds Cd k v) (h1 : VK K C k v v' CT)
    (h2 : VK K C k v w' CT) (t1 : HasV D v' U) (t2 : HasV D w' U) : v' = w' :=
  (vk_cls_unique_all hCD hu hv).1 hk h1 h2 t1 t2

/-- The values of the kind `k` that are lowered to `y'` are lowered to `x'`, where both are of one type that the query
compares (`qArgF`) and the same SMT value, and each is what some value is lowered to. -/
def LowMove (K : CMap) (C : Codes) (Cd : Vals) (CT : DCodes) (D : List Data) (S : List Id) (k : LK) : Prop :=
  ∀ {a b c x' y' : Value} {U : Ty}, Has K.kinds Cd k a → Has K.kinds Cd k b → Has K.kinds Cd k c →
    VK K C k a x' CT → VK K C k b y' CT → HasV D x' U → HasV D y' U → qArgF D S U = true →
      trV D x' = trV D y' → VK K C k c y' CT → VK K C k c x' CT

theorem ClassHyps.lowMove (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S) {k : LK}
    (m1 : keysIn E' k = true) (k1 : repKind (comparedSorts E E'') k = true) : LowMove K C Cd CT D S k := by
  intro x y z x' y' U a b c hx hy t1 t2 hU he hz
  have h1 := (H.veq_iff m1 k1 a b hx hy (qArgF_spec hU).1 (qArgF_spec hU).2 t1 t2).2 he
  have h2 := (H.veq_low m1 k1 b c hy).2 hz
  have hs := fun {v} (h : Has K.kinds Cd k v) => H.bools k1 h
  exact (H.veq_low m1 k1 a c hx).1
    (Inox.Quotient.veq_trans H.sound H.laws.bool (hs a) (hs b) (hs c) h1 h2)

/-- The lists that are lowered to `ys'` are lowered to `xs'`, where both are of types without function
values, or codes, and the same SMT values, and each is what some list is lowered to. -/
theorem ClassHyps.vks_move (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S) {Dc : Id → Bool}
    {dc : List Id} (hCD : ClsData K C Dc dc) :
    ∀ {ks : List LK} {xs ys zs xs' ys' : List Value} {Us : List Ty},
      (∀ i ∈ ks, LowMove K C Cd CT D S i ∨ clsLK Dc i = true) →
        Has K.kinds Cd (.tuple ks) (.TupleV xs) →
        Has K.kinds Cd (.tuple ks) (.TupleV ys) →
        Has K.kinds Cd (.tuple ks) (.TupleV zs) → VKs K C ks xs xs' CT → VKs K C ks ys ys' CT →
          List.Forall₂ (HasV D) xs' Us → List.Forall₂ (HasV D) ys' Us → (∀ U ∈ Us, qArgF D S U = true) →
            xs'.map (trV D) = ys'.map (trV D) → VKs K C ks zs ys' CT → VKs K C ks zs xs' CT
  | [], _, _, _, xs', ys', _, _, .tupleNil, .tupleNil, .tupleNil, hx, hy, _, _, _, _, _ => by
    cases xs' with
    | nil => trivial
    | cons => exact hx.elim
  | k :: ks, _, _, _, xs', ys', _, hk, .tupleCons a as, .tupleCons b bs, .tupleCons c cs, hx, hy, tx,
      ty, hU, he, hz => by
    match xs', ys', hx, hy, tx, ty, he, hz with
    | x' :: xs', y' :: ys', hx, hy, .cons t1 ts1, .cons t2 ts2, he, hz =>
      simp only [List.map_cons, List.cons.injEq] at he
      refine ⟨?_, H.vks_move hCD (fun i h => hk i (.tail _ h)) as bs cs hx.2 hy.2 ts1 ts2
        (fun U h => hU U (.tail _ h)) he.2 hz.2⟩
      rcases hk k (.head _) with hm | hc
      · exact hm a b c hx.1 hy.1 t1 t2 (hU _ (.head _)) he.1 hz.1
      · rw [vk_cls_inj H.dataOk hCD hc a b hx.1 hy.1 t1 t2 he.1]
        exact hz.1

/-- A dispatcher that takes no codes answers nothing, so with values of its type. -/
theorem graphTy_dead {G : Graph} {g : Sig} {ks : List LK} {k : LK} {N : LK → Value → Prop}
    (hd : ∀ j w, ¬ TakesCode CT C Cd g.name j w)
    (hG : G g.name = some (appBy Gs O Ps L C Cd CT N g.name ks k)) : GraphTy G D g := by
  refine ⟨_, hG, fun vs v _ h => ?_⟩
  obtain ⟨-, j, -, -, -, ⟨w, -, -, hw, -⟩, -⟩ := appBy_some h
  exact (hd j w hw).elim

/-- A dispatcher of arguments of types without function values, and of codes, answers with values of its type, and with
the same one for arguments that are the same SMT value. -/
theorem graphTy_apps {G : Graph}
    (H : ClassHyps O Ps P Cd L.cmap C CT E E' E'' T σ nm F Rep D S) {g : Sig} {ks : List LK} {k : LK}
    {Dc : Id → Bool} {dc : List Id} (hCD : ClsData L.cmap C Dc dc)
    (hks : ∀ i ∈ ks, LowMove L.cmap C Cd CT D S i ∨ clsLK Dc i = true)
    (hG : G g.name = some (appBy Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k))
    (hret : g.ret = kindLowTy nm k) (hp : ∀ p ∈ g.params, qArgF D S p.2 = true) : GraphTy G D g := by
  refine ⟨_, hG, fun vs v hvs h => ?_⟩
  obtain ⟨hn, j, vs', r, rfl, ⟨w, us, n, hw, hus, hu, hr⟩, hv⟩ := appBy_some h
  refine ⟨hret ▸ hn, fun ws v' hws ht h' => ?_⟩
  obtain ⟨-, j', ws', r', rfl, ⟨w', us', n', hw', hus', hu', hr'⟩, -⟩ := appBy_some h'
  generalize g.params = ps at hp hvs hws
  obtain ⟨⟨y, U⟩, ps, rfl⟩ : ∃ p ps', ps = p :: ps' := by
    cases ps with
    | nil => cases hvs
    | cons p ps => exact ⟨p, ps, rfl⟩
  cases hvs with
  | cons _ ts1 => cases hws with
    | cons _ ts2 =>
  simp only [List.map_cons, List.cons.injEq] at ht
  obtain rfl : j = j' := by
    have := ht.1
    simp only [trV] at this
    injection this
  have hq : ∀ U ∈ ps.map Prod.snd, qArgF D S U = true := fun U h => by
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp h
    exact hp p (.tail _ hm)
  have e : AppAt Gs O Ps L C Cd CT g.name ks j vs' = AppAt Gs O Ps L C Cd CT g.name ks j ws' :=
    funext fun r => propext ⟨fun ⟨w, zs, n, h1, h2, h3, h4⟩ =>
        ⟨w, zs, n, h1, h2, H.vks_move hCD hks hus' hus h2 hu' hu ts2 ts1 hq ht.2.symm h3, h4⟩,
      fun ⟨w, zs, n, h1, h2, h3, h4⟩ =>
        ⟨w, zs, n, h1, h2, H.vks_move hCD hks hus hus' h2 hu hu' ts1 ts2 hq ht.2 h3, h4⟩⟩
  have e' : AppStuck Gs O Ps L C Cd CT g.name ks j vs' = AppStuck Gs O Ps L C Cd CT g.name ks j ws' :=
    propext ⟨fun ⟨w, zs, n, h1, h2, h3, h4⟩ =>
        ⟨w, zs, n, h1, h2, H.vks_move hCD hks hus' hus h2 hu' hu ts2 ts1 hq ht.2.symm h3, h4⟩,
      fun ⟨w, zs, n, h1, h2, h3, h4⟩ =>
        ⟨w, zs, n, h1, h2, H.vks_move hCD hks hus hus' h2 hu hu' ts1 ts2 hq ht.2 h3, h4⟩⟩
  have e2 : appBy Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k (.IntV j :: vs') =
      appBy Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k (.IntV j :: ws') := by
    have e3 : AppTo Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k j vs' =
        AppTo Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k j ws' := by
      funext u; simp only [AppTo, e]
    simp only [appBy, e3]
    by_cases hs : AppStuck Gs O Ps L C Cd CT g.name ks j vs'
    · rw [ite_eq_left hs, ite_eq_left (e' ▸ hs)]
    · rw [ite_eq_right hs, ite_eq_right (e' ▸ hs)]
  rw [h, h'] at e2
  cases e2
  rfl

end

end Inox.Joined
