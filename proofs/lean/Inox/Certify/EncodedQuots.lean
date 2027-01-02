/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.SelfsLaws
public import Inox.Quotient.BagTyped
public import Inox.Quotient.ScalarClaws
public import Inox.Quotient.CongruentArgs
public import Inox.BagInput.CongruentVars
public import Inox.Joined.QuotLamsOk
public import Inox.Joined.CodedLamCheck
public import Inox.Joined.BuiltsBody
import all Inox.Semantics
import all Inox.FEval
import all Inox.Quotient.Invariants

@[expose] public section

/-!
# The solver's assumption on the quotients of an encoded input

The input that the encoder of bags makes of one with bags has the bags as a quotient, of trees under `equals`
(`Inox.Quotient.Bag.Theory`). What the solver assumes of its quotients (`InputRead.QuotientsOk`) is not an
assumption there: it follows from the laws of the encoder's functions, at the typed representations of the
bags (`Inox.Quotient.Bag.sigs_law_of`, `node_claw`, `leaf_claw` with `node_typed`, `leaf_typed`), through the
check of the program and of the constraints (`Decls.check`) at the declarations `encodedDecls`, which give
`treeGet` and the invariant of the trees their laws at each type of elements of the bags of the input, and the
nodes and empty trees theirs (`quotients_of_encoded`). Function values are congruent where the input has variables
of functions, and where it has none, the values of its variables hold no function (`detB`). The lambdas that the
query names by codes are those that the check of the program accepts at these declarations (`encodedLams`), and
the input has no equivalence read as a proposition.
-/

namespace Inox.Certify

open Inox Inox.Joined Inox.Semantics
open Inox.Quotient

/-! ## The declarations of an encoded input -/

mutual
/-- The types of the elements of the bags of the encoder (`N.bag`, `N.wbag`) in a type. -/
def bagElemsT (N : Inox.Bags.Names) : Ty → List Ty
  | .TupleType ts => bagElemsL N ts
  | .SetType t | .BagType t | .RefinementType _ t _ => bagElemsT N t
  | .MapType k v => bagElemsT N k ++ bagElemsT N v
  | .FunctionType ts u => bagElemsL N ts ++ bagElemsT N u
  | .ADTType s ts => (if (s == N.bag || s == N.wbag) && ts.length == 1 then ts else []) ++ bagElemsL N ts
  | .PiType ps u | .SigmaType ps u => bagElemsP N ps ++ bagElemsT N u
  | _ => []
def bagElemsL (N : Inox.Bags.Names) : List Ty → List Ty
  | [] => []
  | t :: ts => bagElemsT N t ++ bagElemsL N ts
def bagElemsP (N : Inox.Bags.Names) : List Param → List Ty
  | [] => []
  | .Param _ t :: ps => bagElemsT N t ++ bagElemsP N ps
end

/-- The types of the elements of the bags in the types of the variables and of the expressions of the
constraints of an input, without refinements, once each. -/
def bagElems (N : Inox.Bags.Names) (R : InputRead) : List Ty :=
  let tys := R.final.flatMap Inox.Encoded.tysE
  let ts := bagElemsL N (R.vars.map (·.2) ++ tys ++ tys.map fun t => .ADTType N.bag [t])
  (ts.filter fun t => tyBeq (erase t) t).foldl (fun acc t => if acc.any (tyBeq t) then acc else acc ++ [t]) []

/-- The declarations of an encoded input: the sorts that are compared (`cmpDecls`), the laws of `treeGet` and of
the invariant `inv` of the trees, and those of the constructors of nodes and of empty trees, at each type of
elements of its bags (`bagElems`), and those of the trees of one element where the type of the elements is flat
(`Inox.BagInput.flatArgB`: its values of its shape are of it) and each equality belongs to one constructor, and
those of the constructors of the scalar records of the quotients of the input (`scalarClaws`). Quantifiers range
over the sorts that are compared (`detq`), as the bags, whose invariants the checks of the invariants determine.
The uninterpreted functions of `InputRead.uintSig` are of their types. The closures that the solver answers for,
where the input has no variables of functions, are those of its own lambdas (`InputRead.Answers`), and not of those
that are equivalent to these (`eqv`). -/
def encodedDecls0 (N : Inox.Bags.Names) (inv eq : Id) (R : InputRead) : Decls :=
  let ts := bagElems N R
  { cmpDecls R.program with
    sigs := ts.flatMap fun t => Bag.sigs N eq inv t (shapeT t)
    claws := (ts.flatMap fun t => (Bag.claws N eq t (shapeT t)).filter fun p =>
      p.1 != N.elem || Inox.BagInput.flatArgB R.program t && Inox.BagInput.eqCtorsB R.program) ++
      scalarClaws (cmpSorts R.program) R.program
    uint := fun f θ => (R.uintSig f θ).map fun p =>
      (Inox.Quotient.stA (cmpSorts R.program) p.1, Inox.Quotient.stT (cmpSorts R.program) p.2)
    qfn := false
    detq := true
    eqv := R.takesFns }

/-- `encodedDecls0`, with the types of the bodies of the functions of the input that check, at the types of
the elements of its bags (`Decls.bodySigs`): the functions that the input defines on bags are typed by their
bodies, as the fundamental theorem relates their results on related arguments. -/
def encodedDecls (N : Inox.Bags.Names) (inv eq : Id) (R : InputRead) : Decls :=
  let d := encodedDecls0 N inv eq R
  let cs := bodyCands d.E (bagElems N R) (funs R.program)
  { d with sigs := d.sigs ++ d.bodySigs R.program (cs.length + 1) cs }

/-- The check of a lambda of an encoded input that the query names by a code: that of the program accepts it at
the declarations `encodedDecls` (`Inox.Joined.codedLamB`). -/
def encodedLams (L : Inox.BagInput.BagLink) : LamCheck := fun R =>
  codedLamB (encodedDecls L.N L.inv L.eq R) R.program

/-- The functions `fs` and those that their bodies call, within `n` rounds: the invariants of sorts are checked
with the functions that they call. -/
def invReach (P : Program) : Nat → List Id → List Id
  | 0, fs => fs
  | n + 1, fs =>
    let gs := fs.flatMap fun f => match lookup_fun (funs P) f with
      | .Ok (.FunDef _ _ _ _ _ b) => (Inox.Joined.calleesIn 1000 b).filter fun g =>
          !fs.contains g && (funs P).any fun | .FunDef h _ _ _ _ _ => h == g
      | _ => []
    if gs.isEmpty then fs else invReach P n (fs ++ gs.eraseDups)

/-- The functions of `fs` whose bodies give Booleans (`boolE`) with the functions that remain, as far as `n` rounds
of removing the others find them. -/
def boolsIn (P : Program) : Nat → List Id → List Id
  | 0, fs => fs
  | n + 1, fs =>
    let gs := fs.filter fun f => match lookup_fun (funs P) f with
      | .Ok (.FunDef _ _ _ _ _ b) => boolE fs.contains b
      | _ => true
    if gs.length == fs.length then fs else boolsIn P n gs

/-- What the checks of the types of constructed values take of the invariants of an encoded input: the
invariant of the trees, and those of the sorts of data of the input (`cmpSorts`), such as those of the elements of
its bags, give Booleans, as do the functions that they reach in tail position. The functions that they reach
elsewhere, such as `treeGet`, which an invariant of a sort holding bags compares, needn't. -/
def encodedInvs (inv : Id) (R : InputRead) : InvDecls :=
  let invs := inv :: invReach R.program (funs R.program).length (inv :: (sorts R.program).filterMap fun
    | .Sort s _ i _ => if cmpSorts R.program true s then i else none)
  { fo := invs, ho := invs, un := (funs R.program).map (fun | .FunDef f _ _ _ _ _ => f),
    bools := inv :: boolsIn R.program invs.length invs }

/-- The check of the laws of the quotients of an encoded input. -/
def encodedLawsB (L : Inox.BagInput.BagLink) (R : InputRead) : Bool :=
  let dc := encodedDecls L.N L.inv L.eq R
  let I := encodedInvs L.inv R
  dc.check R.program (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final &&
    checkInvs R.program dc I && checkData dc.E R.program I &&
    Inox.Quotient.quotLawsB L.N L.inv L.bi L.eq L.b1 L.b2 R.program &&
    (bagElems L.N R).all (fun t => simpleA [t] && cmpA dc.E true [t] && dataSort dc.E L.N.bag [t] &&
      dataSort dc.E L.N.wbag [t]) &&
    (R.takesFns || R.vars.all fun p => Inox.Quotient.detB (dataSort dc.E) (erase (R.tyOf p.1 p.2))) &&
    R.props.isEmpty

/-- The check of an encoded input whose quotients meet what the solver assumes (`quotients_of_encoded`): its laws hold
(`encodedLawsB`), and the invariants of its sorts and the refinements of the results of its uninterpreted functions
read no representation. The functions that its variables hold are of values that the program compares. -/
def encodedQuotsB (L : Inox.BagInput.BagLink) (R : InputRead) : Bool :=
  encodedLawsB L R && (Inox.Joined.invsHeldB R.funs R.ctors R.sorts && (Inox.Joined.refsHeldB R &&
    (!R.takesFns || R.cmpVars (cmpSorts R.program))))

/-! ## What the checks give -/

theorem bagElems_erase {N : Inox.Bags.Names} {R : InputRead} {t : Ty} (h : t ∈ bagElems N R) :
    erase t = t := by
  have key : ∀ (l : List Ty) (acc : List Ty), (∀ t ∈ acc, erase t = t) → (∀ t ∈ l, tyBeq (erase t) t = true) →
      ∀ t ∈ l.foldl (fun acc t => if acc.any (tyBeq t) then acc else acc ++ [t]) acc, erase t = t := by
    intro l
    induction l with
    | nil => exact fun acc h _ => h
    | cons x l ih =>
      intro acc ha hl
      refine ih _ (fun t ht => ?_) fun t ht => hl t (List.mem_cons_of_mem _ ht)
      dsimp only at ht
      split at ht
      · exact ha t ht
      · rcases List.mem_append.1 ht with ht | ht
        · exact ha t ht
        · rw [List.mem_singleton.1 ht]; exact tyBeq_eq _ _ (hl x List.mem_cons_self)
  exact key _ [] (by simp) (fun t ht => (List.mem_filter.1 ht).2) t h

/-- The check of an expression doesn't read the interpretations of the program. -/
theorem has_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {dc : Decls} :
    dc.has (.Program fs cs ss is fe ft) = dc.has (.Program fs cs ss is' fe ft) := by
  have a1 : partialFns (.Program fs cs ss is fe ft) = partialFns (.Program fs cs ss is' fe ft) := by
    cases ft <;> simp [partialFns]
  have t1 : ∀ σ, Decls.plainTable (.Program fs cs ss is fe ft) dc σ =
      Decls.plainTable (.Program fs cs ss is' fe ft) dc σ := fun σ => by
    simp only [Decls.plainTable, a1]; rfl
  have t2 : ∀ σ n, Decls.tableN (.Program fs cs ss is fe ft) dc σ n =
      Decls.tableN (.Program fs cs ss is' fe ft) dc σ n := fun σ n => by
    induction n with
    | zero => exact t1 σ
    | succ n ih => simp only [Decls.tableN, ih, t1]; rfl
  funext σ Γ e U
  simp only [Decls.has, Decls.table, t2]

/-- The check of the declarations doesn't read the interpretations of the program, where it declares none. -/
theorem check_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {dc : Decls}
    (h : dc.ints = []) (vars : List (Id × Ty)) (qs : List Expr) :
    dc.check (.Program fs cs ss is fe ft) vars qs = dc.check (.Program fs cs ss is' fe ft) vars qs := by
  have a1 : partialFns (.Program fs cs ss is fe ft) = partialFns (.Program fs cs ss is' fe ft) := by
    cases ft <;> simp [partialFns]
  have t1 : ∀ σ, Decls.plainTable (.Program fs cs ss is fe ft) dc σ =
      Decls.plainTable (.Program fs cs ss is' fe ft) dc σ := fun σ => by
    simp only [Decls.plainTable, a1]; rfl
  have t2 : ∀ σ n, Decls.tableN (.Program fs cs ss is fe ft) dc σ n =
      Decls.tableN (.Program fs cs ss is' fe ft) dc σ n := fun σ n => by
    induction n with
    | zero => exact t1 σ
    | succ n ih => simp only [Decls.tableN, ih, t1]; rfl
  have t3 : Decls.sigOk (.Program fs cs ss is fe ft) dc = Decls.sigOk (.Program fs cs ss is' fe ft) dc := by
    funext s; simp only [Decls.sigOk, Decls.has, Decls.table, t2]; rfl
  simp only [Decls.check, h, List.all_nil, Bool.and_true, Decls.table, t2, t3]
  rfl

/-- Which types of bodies check doesn't depend on the interpretations of the program. -/
theorem bodySigs_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} (dc : Decls) (n : Nat)
    (ks : List Sig) :
    dc.bodySigs (.Program fs cs ss is fe ft) n ks = dc.bodySigs (.Program fs cs ss is' fe ft) n ks := by
  have t : ∀ d : Decls, Decls.sigOk (.Program fs cs ss is fe ft) d = Decls.sigOk (.Program fs cs ss is' fe ft) d :=
    fun d => by
      funext s
      simp only [Decls.sigOk, has_interps (dc := d) (is := is) (is' := is')]
      rfl
  induction n generalizing ks with
  | zero => rfl
  | succ n ih => simp only [Decls.bodySigs, t, ih]

theorem checkInvs_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {dc : Decls} (I : InvDecls) :
    checkInvs (.Program fs cs ss is fe ft) dc I = checkInvs (.Program fs cs ss is' fe ft) dc I := by
  have e1 : invIn (.Program fs cs ss is fe ft) = invIn (.Program fs cs ss is' fe ft) := rfl
  have e2 : sortB (.Program fs cs ss is fe ft) dc I = sortB (.Program fs cs ss is' fe ft) dc I := rfl
  have e3 : ∀ S B ls, levelsB (.Program fs cs ss is fe ft) S B ls = levelsB (.Program fs cs ss is' fe ft) S B ls := by
    intro S B ls
    induction ls with
    | nil => rfl
    | cons p ls ih => obtain ⟨V, l⟩ := p; simp only [levelsB, ih]; rfl
  have e5 : Decls.ft (.Program fs cs ss is fe ft) dc = Decls.ft (.Program fs cs ss is' fe ft) dc := rfl
  simp only [checkInvs, e1, e2, e3, e5]
  rfl

theorem checkData_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} (E : Bool → Id → Bool)
    (I : InvDecls) :
    checkData E (.Program fs cs ss is fe ft) I = checkData E (.Program fs cs ss is' fe ft) I := rfl

/-- Laws hold of fewer representations. -/
theorem laws_restrict {O : Oracle} {P : Program} {Rep Rep' : Id → List Ty → Value → Prop}
    (h : ∀ f θ x, Rep f θ x → Rep' f θ x) (hL : Laws O P Rep') : Laws O P Rep where
  total c f tps x y hc hx hy := hL.total c f tps x y hc (h _ _ _ hx) (h _ _ _ hy)
  refl c f tps x hc hx := hL.refl c f tps x hc (h _ _ _ hx)
  symm c f tps x y n hc hx hy := hL.symm c f tps x y n hc (h _ _ _ hx) (h _ _ _ hy)
  trans c f tps x y z n n' hc hx hy hz := hL.trans c f tps x y z n n' hc (h _ _ _ hx) (h _ _ _ hy) (h _ _ _ hz)

/-- The assumption where no equivalence is classified as a proposition gives it where some may be. -/
theorem _root_.Inox.Quotient.QuotientAssumption.anyPr {Rep : Id → List Ty → Value → Prop} {O : Oracle} {P : Program}
    {F : Id → List Ty → Option (List Shape)} {A : Id → Option (List Ty)} {vars : List (Id × Ty)}
    {qs : List Expr} {Ans I : Value → Prop} {ch : Value → Value} (Pr : Id → Prop)
    (h : QuotientAssumption Rep O P F A vars qs Ans I (ch := ch)) :
    QuotientAssumption Rep O P F A vars qs Ans I Pr ch where
  laws := h.laws
  bools c f tps x y hc _ hx hy := h.bools c f tps x y hc id hx hy
  equal := h.equal
  bodies := h.bodies
  reads := h.reads

/-- A value that holds no function holds no function value. -/
theorem noFn_holds {v f : Value} (h : Holds v f) (hn : NoFn v) : False := by
  induction h with
  | fn => cases hn with | scalar h => simp [Equivalent.scalar] at h
  | tuple hm _ ih =>
    cases hn with
    | scalar h => simp [Equivalent.scalar] at h
    | tup h => exact ih (h _ hm)
  | adt hm _ ih =>
    cases hn with
    | scalar h => simp [Equivalent.scalar] at h
    | adt h => exact ih (h _ hm)
  | entry hm _ ih =>
    cases hn with
    | scalar h => simp [Equivalent.scalar] at h
    | map _ hv _ => exact ih (hv _ _ hm)
  | default _ ih =>
    cases hn with
    | scalar h => simp [Equivalent.scalar] at h
    | map _ _ hd => exact ih hd

/-- Where no function is answered by its body and the values of the variables hold no function, the
assumption holds whatever the function values of the input are. -/
theorem _root_.Inox.Quotient.QuotientAssumption.ofNoFn {Rep : Id → List Ty → Value → Prop} {O : Oracle}
    {P : Program} {F : Id → List Ty → Option (List Shape)} {vars : List (Id × Ty)} {qs : List Expr}
    {Ans I I' : Value → Prop} {Pr : Id → Prop} {ch : Value → Value}
    (h : QuotientAssumption Rep O P F (fun _ => none) vars qs Ans I Pr ch)
    (hv : ∀ vs bs, bind_all (vars.map Prod.fst) vs = .Ok bs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs (vars.map Prod.snd) → ∀ v ∈ vs, NoFn v) :
    QuotientAssumption Rep O P F (fun _ => none) vars qs Ans I' Pr ch where
  laws := h.laws
  bools := h.bools
  equal := h.equal
  bodies := bodiesChosen_none _ _ _ _ _
  reads vs bs hb ht _ := h.reads vs bs hb ht fun v hm _ hf => (noFn_holds hf (hv vs bs hb ht v hm)).elim

theorem forall₂_right {α β : Type} {r : α → β → Prop} {p : β → Prop} {q : α → Prop}
    (hr : ∀ a b, r a b → p b → q a) : ∀ {as : List α} {bs : List β}, List.Forall₂ r as bs →
      (∀ b ∈ bs, p b) → ∀ a ∈ as, q a
  | _, _, .nil, _, _, ha => by cases ha
  | _, _, .cons h t, hp, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hr _ _ h (hp _ List.mem_cons_self)
    · exact forall₂_right hr t (fun b hb => hp b (List.mem_cons_of_mem _ hb)) a ha

/-- The declarations don't read the interpretations of the input. -/
theorem encodedDecls0_interps (N : Inox.Bags.Names) (inv eq : Id) (R : InputRead) (is : List Interpretation) :
    encodedDecls0 N inv eq { R with interps := is } = encodedDecls0 N inv eq R := by
  have h1 : cmpSorts ({ R with interps := is } : InputRead).program = cmpSorts R.program := cmpSorts_congr rfl rfl
  have h2 : cmpDecls ({ R with interps := is } : InputRead).program = cmpDecls R.program := cmpDecls_interps _ _
  have h3 : ∀ t, Inox.BagInput.flatArgB ({ R with interps := is } : InputRead).program t =
      Inox.BagInput.flatArgB R.program t := fun t => by
    cases t <;> simp only [Inox.BagInput.flatArgB, h1]
    rfl
  simp only [encodedDecls0, h1, h2, h3, InputRead.uintSig_interps]
  rfl

/-- The declarations don't read the interpretations of the input. -/
theorem encodedDecls_interps (N : Inox.Bags.Names) (inv eq : Id) (R : InputRead) (is : List Interpretation) :
    encodedDecls N inv eq { R with interps := is } = encodedDecls N inv eq R := by
  simp only [encodedDecls, encodedDecls0_interps]
  simp only [InputRead.program, bodySigs_interps (is := is) (is' := R.interps)]
  rfl

/-- The check of the lambdas doesn't read the interpretations of the input. -/
theorem encodedLams_interps (L : Inox.BagInput.BagLink) : LamCheck.Interps (some (encodedLams L)) := by
  intro k hk R is
  obtain rfl := Option.some.inj hk
  have h1 : cmpSorts ({ R with interps := is } : InputRead).program = cmpSorts R.program := cmpSorts_congr rfl rfl
  have h2 : ∀ dc : Decls, dc.has ({ R with interps := is } : InputRead).program = dc.has R.program := fun _ => has_interps
  funext Γ ps b ts u
  simp only [encodedLams, encodedDecls_interps, codedLamB, h1, h2]

/-- The check of the lambdas doesn't read which functions the input says have refined results. -/
theorem encodedLams_refined (L : Inox.BagInput.BagLink) :
    ∀ k, some (encodedLams L) = some k → ∀ (R : InputRead) l a, k { R with refined := l, admLams := a } = k R := by
  intro k hk R l a
  obtain rfl := Option.some.inj hk
  rfl

/-- Where the arguments of the functions hold no function, `BuiltWith` holds whatever the function values of the
input are. -/
theorem builtWith_ofNoFn {E : Value → Value → Prop} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
    {ch : Value → Value} {A : Id → Option (List Ty)} {Bs : List Built} {F I I' : Value → Prop}
    (h : BuiltWith E O P Rep ch A Bs F I)
    (hn : ∀ B ∈ Bs, ∀ vs, TypedArgs O P B.fn B.targs B.tenv vs → ∀ v ∈ vs, NoFn v) :
    BuiltWith E O P Rep ch A Bs F I' := by
  intro B hB
  obtain ⟨g, tparams, params, ptypes, r, body, hf, hl, hw⟩ := h B hB
  exact ⟨g, tparams, params, ptypes, r, body, hf, hl, fun vs bs ht _ =>
    hw vs bs ht fun v hm _ hf => (noFn_holds hf (hn B hB vs ht v hm)).elim⟩

open Inox.Semantics.Intended (resolveA) in
/-- The arguments of a function, of types that hold no function at the instance of its type parameters,
hold none. -/
theorem noFn_args {O : Oracle} {P : Program} (hO : O.Sound) (hT : O.TypingWF P) {W : Id → List Ty → Bool}
    (hW : DetFields O P W) {f g : Id} {tparams params : List Id} {ptypes : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body))
    {tps : List Ty} {tenv : List TypeBinding}
    (hd : (erase_all (subst_types (zip_params tparams (O.resolve_all tenv tps)) ptypes)).all (detB W) = true)
    {vs : List Value} (hTA : TypedArgs O P f tps tenv vs) : ∀ v ∈ vs, NoFn v := by
  cases P with
  | Program fs cs ss is eqm ft =>
  obtain ⟨g', tp', ps', pts', r', body', bs', e1, -, e3⟩ := hTA
  simp only [funs] at hl
  rw [hl] at e1
  cases e1
  obtain ⟨h1, h4⟩ := erased_types (H := HasE O _) hT hO rfl
    (fun w _ env T he h => he ▸ hasE_of_type hT hO _ w (Nat.lt_succ_self _) _ env T (Nat.lt_succ_self _) h) e3
  simp only [env_types] at h1 h4
  have hs : SameTys O (bind_types tparams (O.resolve_all tenv tps) []) (bind_types tparams tps tenv) :=
    sameTys_bind hO (by rw [resolveAll_nil hO.toSoundRest])
  generalize O.resolve_all tenv tps = θ at hs hd ⊢
  have e : erase_all (resolveA (bind_types tparams tps tenv) ptypes) =
      erase_all (subst_types (zip_params tparams θ) ptypes) := by
    have e1 : resolveA (bind_types tparams tps tenv) ptypes =
        resolveA (bind_types tparams θ []) ptypes := by
      have := hs.all hO ptypes
      rw [Inox.Semantics.Intended.soundRest_resolve_all_eq hO.toSoundRest] at this
      exact this.symm
    rw [e1, ← QEquiv.erase_subst_resolveA _ hO.toSoundRest, env_subst_closed hO.toSoundRest]
  rw [e] at h1 h4
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hi' : i < (erase_all (subst_types (zip_params tparams θ) ptypes)).length := h1 ▸ hi
  have hp : (vs[i], (erase_all (subst_types (zip_params tparams θ) ptypes))[i]) ∈
      vs.zip (erase_all (subst_types (zip_params tparams θ) ptypes)) :=
    List.mem_iff_getElem.2 ⟨i, by simp [hi, hi'], by simp⟩
  exact noFn_hasE (fun s θ c k fs h h' => (hW s θ c k fs h h').2) (h4 _ hp)
    (List.all_eq_true.1 hd _ (List.getElem_mem hi'))

theorem encodedDecls_A (N : Inox.Bags.Names) (inv eq : Id) (R : InputRead) :
    (encodedDecls N inv eq R).A = fun _ => none := by
  funext f; simp [Decls.A, encodedDecls, encodedDecls0, cmpDecls]

mutual
/-- The type is one of functions, or one of tuples, sets, bags, maps or datatypes with a component of such a type: its
values aren't compared, whatever its type parameters stand for. -/
def holdsFn : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ | .PropType => true
  | .TupleType Ts | .ADTType _ Ts => holdsFns Ts
  | .SetType u | .BagType u | .RefinementType _ u _ | .SigmaType _ u => holdsFn u
  | .MapType u w => holdsFn u || holdsFn w
  | _ => false
/-- `holdsFn` of one of the types. -/
def holdsFns : List Ty → Bool
  | [] => false
  | T :: Ts => holdsFn T || holdsFns Ts
end

section
open Inox.Semantics.Intended (resolveT resolveA)
mutual
/-- Values of a type of `holdsFn` aren't compared, at any types for its type parameters. -/
theorem cmpT_holdsFn {E : Bool → Semantics.Id → Bool} {tys : List TypeBinding} : ∀ {T : Ty} (b : Bool), holdsFn T = true →
    cmpT E b (resolveT tys T) = false
  | .FunctionType _ _, _, _ | .PiType _ _, _, _ | .PropType, _, _ => by simp only [resolveT, cmpT]
  | .TupleType _, b, h => by
    simp only [resolveT, cmpT]; exact cmpA_holdsFn b (by simpa only [holdsFn] using h)
  | .ADTType _ _, _, h => by
    simp only [resolveT, cmpT, cmpA_holdsFn true (by simpa only [holdsFn] using h), Bool.and_false]
  | .SetType _, b, h => by simp only [resolveT, cmpT]; exact cmpT_holdsFn b (by simpa only [holdsFn] using h)
  | .BagType _, _, h => by simp only [resolveT, cmpT]; exact cmpT_holdsFn true (by simpa only [holdsFn] using h)
  | .RefinementType _ _ _, b, h => by
    simp only [resolveT, cmpT]; exact cmpT_holdsFn b (by simpa only [holdsFn] using h)
  | .SigmaType _ _, b, h => by
    simp only [resolveT, cmpT, cmpT_holdsFn b (by simpa only [holdsFn] using h), Bool.and_false]
  | .MapType _ _, b, h => by
    simp only [holdsFn, Bool.or_eq_true] at h
    simp only [resolveT, cmpT]
    rcases h with h | h
    · simp only [cmpT_holdsFn b h, Bool.false_and]
    · simp only [cmpT_holdsFn b h, Bool.and_false, Bool.false_and]
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h | .StringType, _, h
  | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h | .TypeParameter _, _, h => by
    simp only [holdsFn, Bool.false_eq_true] at h
theorem cmpA_holdsFn {E : Bool → Semantics.Id → Bool} {tys : List TypeBinding} : ∀ {Ts : List Ty} (b : Bool),
    holdsFns Ts = true → cmpA E b (resolveA tys Ts) = false
  | [], _, h => by simp only [holdsFns, Bool.false_eq_true] at h
  | _ :: _, b, h => by
    simp only [holdsFns, Bool.or_eq_true] at h
    simp only [resolveA, cmpA]
    rcases h with h | h
    · simp only [cmpT_holdsFn b h, Bool.false_and]
    · simp only [cmpA_holdsFn b h, Bool.and_false]
end
end

section
variable [ByResults] {O : Oracle} (hO : O.Sound) (hT : ∀ Q, O.TypingWF Q) {L : Inox.BagInput.BagLink}
  {R : InputRead} (h : encodedQuotsB L R = true) (is : List Interpretation)
include hO hT h

omit [ByResults] in
/-- The representations of the quotients of an encoded input make values of their sorts, where each equality
belongs to one constructor (`Inox.BagInput.eqCtorsB`). -/
theorem repsClosed_of_encoded (hU : Inox.BagInput.eqCtorsB R.program = true) :
    Inox.BagInput.RepsClosed O ({ R with interps := is } : InputRead).program := by
  let R' : InputRead := { R with interps := is }
  replace hU : Inox.BagInput.eqCtorsB R'.program = true := by
    have hc : ctors R'.program = ctors R.program := rfl
    have he : sort_equality R'.program = sort_equality R.program := rfl
    unfold Inox.BagInput.eqCtorsB
    rw [hc, he]
    exact hU
  let dc := encodedDecls L.N L.inv L.eq R
  let I := encodedInvs L.inv R
  have hP : R'.program = .Program R.funs R.ctors R.sorts is
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions) := rfl
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold encodedLawsB at h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hints : dc.ints = [] := rfl
  have hc : dc.check R'.program (R'.vars.map fun p => (p.1, R'.tyOf p.1 p.2)) R'.final = true := by
    rw [hP, ← check_interps (is := R.interps) hints]; exact h1
  have hI : checkInvs R'.program dc I = true := by
    rw [hP, ← checkInvs_interps (is := R.interps)]; exact h2
  have hD : checkData dc.E R'.program I = true := by
    rw [hP, ← checkData_interps (is := R.interps)]; exact h3
  have hE : dc.E = cmpSorts R'.program := show cmpSorts R.program = _ from cmpSorts_congr rfl rfl
  have hS : SortsCmp dc.E R'.program := by
    have := hc
    simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := this
    exact sortsCmp_ok c1 c2
  have hDP := checkData_ok hI hO.toSoundRest hD
  have hW := hDP.sorts hS
  have hdet : InvDet O R'.program (dataSort dc.E) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact checkInvs_det hI hO.toSoundRest (hT R'.program) hW (checkData_bools hD)
  rw [hE] at hDP hS hdet
  exact Inox.BagInput.repsClosed_of hO (hT _) hDP hS hdet hU

omit [ByResults] in
/-- `repsClosed_of_encoded`, with the laws of the equalities on the representations. -/
theorem repsOk_of_encoded (hU : Inox.BagInput.eqCtorsB R.program = true) :
    Inox.BagInput.RepsOk O ({ R with interps := is } : InputRead).program := by
  refine ⟨repsClosed_of_encoded hO hT h is hU, ?_⟩
  let R' : InputRead := { R with interps := is }
  have hP : R'.program = .Program R.funs R.ctors R.sorts is
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions) := rfl
  let dc := encodedDecls L.N L.inv L.eq R
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold encodedLawsB at h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, -⟩ := Bool.and_eq_true_iff.mp h
  have hc : dc.check R'.program (R'.vars.map fun p => (p.1, R'.tyOf p.1 p.2)) R'.final = true := by
    rw [hP, ← check_interps (is := R.interps) (show dc.ints = [] from rfl)]; exact h1
  have hQ : Inox.Quotient.quotLawsB L.N L.inv L.bi L.eq L.b1 L.b2 R'.program = true := by
    rw [hP, quotLawsB_congr (is' := R.interps)]; exact h4
  have hE : dc.E = cmpSorts R'.program := show cmpSorts R.program = _ from cmpSorts_congr rfl rfl
  have hS : SortsCmp dc.E R'.program := by
    have := hc
    simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := this
    exact sortsCmp_ok c1 c2
  obtain ⟨R2, hL2, hT2, -⟩ := quotLawsB_equal hQ hO (hT R'.program) hS
  exact laws_restrict (fun f θ x h => hT2 f θ x (by rw [hE]; exact h)) hL2

omit hO hT [ByResults] in
/-- The encoded input reads no equivalence as a proposition. -/
theorem props_of_encoded : ({ R with interps := is } : InputRead).props = [] := by
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold encodedLawsB at h
  exact List.isEmpty_iff.1 (Bool.and_eq_true_iff.mp h).2

/-- What the check of an encoded input gives at the declarations `dc`, of its program with other interpretations:
the check of this program, the laws of its equalities on the typed representations, those of the declarations, and
what the checks of its data give. -/
structure EncodedFacts (O : Oracle) (R : InputRead) (dc : Decls) : Prop where
  check : dc.check R.program (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final = true
  sorts : SortsCmp (cmpSorts R.program) R.program
  laws : Laws O R.program (R.reps O)
  equal : ∀ c f tps x y, sort_equality R.program c = some f → R.reps O f tps x → R.reps O f tps y →
    Veq O R.program x y true → ∃ n, call O R.program false n f tps [] [x, y] = .Ok (.BoolV true)
  decls : ∀ F, (dc.congruent O R.program (R.reps O) F).Laws R.program O (R.reps O)
  fields : Inox.Quotient.DetFields O R.program (dataSort (cmpSorts R.program))

omit [ByResults] in
theorem facts_of_encoded :
    EncodedFacts O { R with interps := is } (encodedDecls L.N L.inv L.eq R) := by
  let R' : InputRead := { R with interps := is }
  have h0 := h
  let dc := encodedDecls L.N L.inv L.eq R
  let I := encodedInvs L.inv R
  have hP : R'.program = .Program R.funs R.ctors R.sorts is
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions) := rfl
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold encodedLawsB at h
  obtain ⟨h, h9⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hints : dc.ints = [] := rfl
  have hc : dc.check R'.program (R'.vars.map fun p => (p.1, R'.tyOf p.1 p.2)) R'.final = true := by
    rw [hP, ← check_interps (is := R.interps) hints]; exact h1
  have hI : checkInvs R'.program dc I = true := by
    rw [hP, ← checkInvs_interps (is := R.interps)]; exact h2
  have hD : checkData dc.E R'.program I = true := by
    rw [hP, ← checkData_interps (is := R.interps)]; exact h3
  have hQ : Inox.Quotient.quotLawsB L.N L.inv L.bi L.eq L.b1 L.b2 R'.program = true := by
    rw [hP, quotLawsB_congr (is' := R.interps)]; exact h4
  have hE : dc.E = cmpSorts R'.program := show cmpSorts R.program = _ from cmpSorts_congr rfl rfl
  have hS : SortsCmp dc.E R'.program := by
    have := hc
    simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := this
    exact sortsCmp_ok c1 c2
  have T := quotLawsB_theory hQ
  obtain ⟨R2, hL2, hT2, hEq2⟩ := quotLawsB_equal hQ hO (hT R'.program) hS
  let Rep := LinkRep (cmpSorts R'.program) O R'.program
  have hRe : ∀ f θ x, TypedRep (CmpArgs dc.E) O R'.program f θ x ↔ Rep f θ x := by
    rw [hE]; exact fun _ _ _ => Iff.rfl
  have hL : Laws O R'.program Rep := laws_restrict (fun f θ x h => hT2 f θ x ((hRe f θ x).2 h)) hL2
  have hR : ∀ θ x, Rep L.eq θ x → Bag.Trees O R'.program L.N Rep θ x := fun θ x hx =>
    Bag.typed_step T hO hS hL (hT R'.program) (fun f θ y h _ => (hRe f θ y).1 h) ((hRe _ _ _).2 hx)
  have hb : (encodedInvs L.inv R).bools.contains L.inv = true := by simp [encodedInvs]
  have helem : ∀ t ∈ bagElems L.N R, simpleA [t] = true ∧ CmpArgs dc.E [t] ∧
      dataSort dc.E L.N.bag [t] = true ∧ dataSort dc.E L.N.wbag [t] = true := fun t ht => by
    have := List.all_eq_true.1 h5 t ht
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hDl : ∀ F, (dc.congruent O R'.program Rep F).Laws R'.program O Rep := fun F => by
    refine laws_of_entries hO (fun s hs hl => ?_) (fun p hp => ?_)
      (fun hm _ => by simp [dc, encodedDecls, encodedDecls0, cmpDecls] at hm) (fun {f θ v} hv => ?_) (fun _ _ _ hv => typed_mayRep (hT R'.program) hO hv)
      (fun p hp => by simp [dc, encodedDecls, encodedDecls0, cmpDecls] at hp)
      (hq := fun _ => by
        have hW := (checkData_ok hI hO.toSoundRest hD).sorts hS
        exact ⟨hW, fun {_ _ _ _ _ _ _ _ _ _ _ _} => checkInvs_det hI hO.toSoundRest (hT R'.program) hW (checkData_bools hD)⟩)
    · rcases List.mem_append.1 hs with hs | hs
      swap
      · rw [(Decls.mem_bodySigs _ _ hs).2] at hl; cases hl
      obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
      exact Bag.sigs_law_of T hO hL (bagElems_erase ht) hR s hs
    · rcases List.mem_append.1 hp with hp | hp
      swap
      · have hp' : p ∈ scalarClaws dc.E R'.program := hp
        intro xs ys
        exact scalarClaws_law (D := dc.congruent O R'.program Rep F) (hT R'.program) hO hc hI hD
          (fun f θ x h => (hRe f θ x).1 h) hp'
      obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨hp, hne⟩ := List.mem_filter.1 hp
      obtain ⟨hθ, hcm, hd, hd'⟩ := helem t ht
      have het := bagElems_erase ht
      simp only [Bag.claws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · intro xs ys
        exact Bag.node_claw (dc := dc.congruent O R'.program Rep F) T hO hL hR fun hl hr hi => (hRe _ _ _).1 (Bag.node_typed T (hT R'.program) hO hc hI hD
          het hθ hcm hd' hb hd ((hRe _ _ _).2 hl) ((hRe _ _ _).2 hr) hi)
      · dsimp only at hne
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hne
        obtain ⟨hfl, hU⟩ := hne
        have hRC := repsClosed_of_encoded hO hT h0 is hU
        have hfl' : Inox.BagInput.flatArgB R'.program t = true := by
          have e : cmpSorts R'.program = cmpSorts R.program := cmpSorts_congr rfl rfl
          cases t <;> simp only [Inox.BagInput.flatArgB] at hfl ⊢ <;> first | exact hfl | (rw [e]; exact hfl)
        intro xs ys
        exact Bag.elem_claw (dc := dc.congruent O R'.program Rep F) T hO hL het hR fun hk _ hi =>
          (hRe _ _ _).1 (Bag.elem_typed T (hT R'.program) hO hc hI hD het hθ hcm hd' hb hd
            (Inox.BagInput.flat_typed hO (hT R'.program).toAnswered hRC hfl' hk) hi)
      · intro xs ys
        exact Bag.leaf_claw (dc := dc.congruent O R'.program Rep F) T hO hL hR fun hi => (hRe _ _ _).1 (Bag.leaf_typed T (hT R'.program) hO hc hI hD
          het hθ hcm hd' hb hd hi)
    · obtain ⟨-, c, -, -, -, h1, -⟩ := hv; exact ⟨c, h1⟩
  rw [hE] at hS
  exact ⟨hc, hS, hL, fun c f tps x y hc hx hy e => hEq2 c f tps x y hc (hT2 _ _ _ ((hRe _ _ _).2 hx))
    (hT2 _ _ _ ((hRe _ _ _).2 hy)) e, hDl, by rw [← hE]; exact (checkData_ok hI hO.toSoundRest hD).sorts (hE ▸ hS)⟩

omit hO hT [ByResults] in
/-- Where an encoded input has no variables of functions, the values of its variables hold no function. -/
theorem noFns_of_encoded (hf : R.takesFns = false) :
    ∀ p ∈ R.vars, Inox.Quotient.detB (dataSort (cmpSorts R.program)) (erase (R.tyOf p.1 p.2)) = true := by
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold encodedLawsB at h
  obtain ⟨h, -⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
  simp only [hf, Bool.false_or] at h
  exact List.all_eq_true.mp h

/-- What the check asks of the function values that the solver answers for in an encoded input: where the input
has variables of functions they are closed under equivalence, and otherwise the check doesn't ask it. -/
structure EncodedFns (O : Oracle) (R : InputRead) (dc : Decls) : Prop where
  cls : (dc.rules R.program O).Coded O R.program (R.reps O) → ∀ {v w}, equiv_value v w = true → R.Answers O v →
    R.Answers O w
  clo : ∀ v, R.Answers O v → ∃ ps b e, v = .ClosureV ps b e
  unint : HasQuotients R.program → ∀ f θ Ts U i, dc.uint f θ = some (Ts, U) →
    lookup_interpretation (interps R.program) f θ = .Ok i →
      dc.opq = false ∧ CongruentIn O R.program (R.reps O) (R.Answers O) Ts U (Inox.Joined.interpClo i)

omit hO hT h [ByResults] in
theorem fns_of_encoded
    (hU : ∀ f θ ts u i, ({ R with interps := is } : InputRead).uintSig f θ = some (ts, u) →
      lookup_interpretation is f θ = .Ok i →
        CongruentFn O ({ R with interps := is } : InputRead).program
          (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
          (shapeA ts) (shapeT u) (interpClo i)) :
    EncodedFns O { R with interps := is } (encodedDecls L.N L.inv L.eq R) where
  cls := by
    rintro ⟨h6, -⟩ v w hvw ⟨-, hQ, ⟨ps, b, e, rfl⟩, u, hu, hc⟩
    replace h6 : R.takesFns = true := h6
    refine ⟨.inl h6, hQ, ?_, u, .trans (.symm (.step hvw)) hu, hc⟩
    obtain ⟨tys, vars⟩ := e
    unfold equiv_value at hvw
    cases w <;> simp only [Bool.false_eq_true] at hvw
    exact ⟨_, _, _, rfl⟩
  clo _ h := h.2.2.1
  unint hQ f θ Ts U i hs hi := by
    refine ⟨rfl, ?_⟩
    obtain ⟨⟨ts, u⟩, hsu, he⟩ := Option.map_eq_some_iff.1 hs
    cases he
    obtain ⟨h6, -, -, -, -, c1, c2⟩ := InputRead.uintSig_spec hsu
    have hcg := hU f θ ts u i (by rw [InputRead.uintSig_interps]; exact hsu) hi
    refine ⟨⟨.inl h6, hQ, ?_, _, .refl _, .inl ⟨_, _, hcg⟩⟩, _, _, ?_, ?_, hcg⟩
    · obtain ⟨_, _, _, _, _, _⟩ := i; exact ⟨_, _, _, rfl⟩
    · exact stA_map (dc := cmpDecls R.program) c1
    · exact stT_cmp (E := cmpSorts R.program) c2

omit [ByResults] in
/-- `assumption_of_encoded`, and `QuotientsOk.builts` at the functions that the constraints reach and that
pass `Inox.Joined.bodyVeqAt` at their instances, at parameters that hold no function where the input has no variables of functions: the
bodies of these read any members of the classes alike (`builtVeq_of_check_congruent`), and the solver reads the
least ones (`linkCh_least`). -/
theorem assumption_builts_of_encoded
    (hU : ∀ f θ ts u i, ({ R with interps := is } : InputRead).uintSig f θ = some (ts, u) →
      lookup_interpretation is f θ = .Ok i →
        CongruentFn O ({ R with interps := is } : InputRead).program
          (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
          (shapeA ts) (shapeT u) (interpClo i)) :
    let R' : InputRead := { R with interps := is }
    QuotientAssumption (LinkRep (cmpSorts R'.program) O R'.program) O R'.program (fieldShapes R'.program)
      (fun _ => none) (R'.vars.map fun p => (p.1, R'.tyOf p.1 p.2)) R'.final (R'.Answers O)
      (linkI (cmpSorts R'.program) O R')
      (fun f => R'.props.contains f = true) ∧
    (HasQuotients R'.program →
      ∀ B, R'.BuiltForm O true B →
      Inox.Joined.bodyVeqAt R'.program (encodedDecls L.N L.inv L.eq R) B.fn (O.resolve_all B.tenv B.targs) = true →
      (R.takesFns ||
        Inox.Joined.paramsNoFnAt R'.program (encodedDecls L.N L.inv L.eq R) B.fn (O.resolve_all B.tenv B.targs)) =
          true →
        BuiltWith (fun v w => Veq O R'.program v w true) O R'.program
          (LinkRep (cmpSorts R'.program) O R'.program) (linkCh (cmpSorts R'.program) O R' (R'.Answers O))
          (fun _ => none) [B] (R'.Answers O)
          (linkI (cmpSorts R'.program) O R')) := by
  intro R'
  let dc := encodedDecls L.N L.inv L.eq R
  have hE : dc.E = cmpSorts R'.program := show cmpSorts R.program = _ from cmpSorts_congr rfl rfl
  have H : EncodedFacts O R' dc := facts_of_encoded hO hT h is
  have K : EncodedFns O R' dc := fns_of_encoded is hU
  have hRe : ∀ f θ x, TypedRep (CmpArgs dc.E) O R'.program f θ x → R'.reps O f θ x := by
    rw [hE]; exact fun _ _ _ => id
  have hN : ¬ HasQuotients R'.program → R'.Answers O = fun _ => False := fun hQ => by
    funext v; exact propext ⟨fun h => hQ h.2.1, False.elim⟩
  let Rep := R'.reps O
  have hL : Laws O R'.program Rep := H.laws
  have hch : Choice O R'.program (fieldShapes R'.program) Rep (leastX O R'.program (fieldShapes R'.program) Rep) := by
    rw [leastX_eq_least hO hL]; exact choice_least hO hL
  have hdata : ∀ B, R'.BuiltForm O true B →
      Inox.Joined.bodyVeqAt R'.program dc B.fn (O.resolve_all B.tenv B.targs) = true → ∀ B' ∈ [B],
      ∃ g tparams params ptypes r body θ Os S,
        lookup_fun (funs R'.program) B'.fn = .Ok (.FunDef g tparams params ptypes r body) ∧
          tparams.length = B'.targs.length ∧ O.resolve_all B'.tenv B'.targs = θ ∧
          (erase_all (subst_types (zip_params tparams θ) ptypes)).all (okB dc.E dc.data) = true ∧
          List.Forall₂ (fun rd o => ∀ T, o = some T →
            ReadTyped ((dc.congruent O R'.program Rep (R'.Answers O)).rules R'.program O) O R'.program
              (bind_types tparams θ [])
              (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes)))) rd T) B'.reads Os ∧
          J ((dc.congruent O R'.program Rep (R'.Answers O)).rules R'.program O) O R'.program
            (bind_types tparams θ []) (readCtx B'.reads Os
            (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes))))) B'.body (.sh S) :=
    fun B hB hbb B' hm => by
      rw [List.mem_singleton.1 hm]
      exact Inox.Joined.bodyData_of_form (dc := dc.congruent O R'.program Rep (R'.Answers O)) hO
        (by rw [Inox.Joined.bodyVeqB_fn]; exact hbb) hB
  cases hfv : R.takesFns with
  | true =>
    replace h6 : R'.takesFns = true := hfv
    have hfns : R'.hasFns = true := by
      simp only [InputRead.hasFns, Bool.or_eq_true]
      exact .inl h6
    have hcv : R'.cmpVars (cmpSorts R'.program) = true := by
      have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2
      rw [hfv, Bool.not_true, Bool.false_or] at h
      rw [show cmpSorts R'.program = cmpSorts R.program from cmpSorts_congr rfl rfl]
      exact h
    have hIa : HasQuotients R'.program → ∀ T v ts u, erase T = .FunctionType ts u →
        admitted O R'.program T v = true →
        linkI (cmpSorts R'.program) O R' v →
        (cmpA dc.E false ts = true ∧ cmpT dc.E false u = true ∧
          ∃ w, Classes.Same v w ∧ (w = v ∨ (dc.rules R'.program O).Coded O R'.program Rep) ∧ R'.Answers O w ∧
            CongruentFn O R'.program Rep (shapeA ts) (shapeT u) w) ∨
        NearV ((dc.rules R'.program O).Coded O R'.program Rep)
          ((dc.congruent O R'.program Rep (R'.Answers O)).rules R'.program O)
          O R'.program Rep (SameTys O) (.fn (stA dc.E ts) (stT dc.E u)) v := by
      intro hQ T' v ts u hT' ha hv
      obtain ⟨c1, c2, c3⟩ := (hv hfns).2 hcv T' ts u hT' ha
      rw [hE]
      exact .inl ⟨c1, c2, v, .refl v, .inl rfl,
        ⟨.inl h6, hQ, closure_of_admitted ha, v, .refl v, .inl ⟨_, _, c3⟩⟩, c3⟩
    have QA := assumption_of_check_congruent (dc := dc) (Rep := Rep) (F := R'.Answers O)
      (I := linkI (cmpSorts R'.program) O R')
      H.check rfl hO (hT R'.program) H.laws hRe H.equal (H.decls _) K.cls rfl K.clo K.unint hN hIa
    rw [encodedDecls_A] at QA
    refine ⟨QA.anyPr _, fun hQ B hB hbb _ => ?_⟩
    have BV := builtVeq_of_check_congruent (dc := dc) (Rep := Rep) (F := R'.Answers O)
      (I := linkI (cmpSorts R'.program) O R') (Bs := [B])
      H.check rfl hO (hT R'.program) H.laws hRe (H.decls _) K.cls rfl K.clo K.unint hIa hQ hch (hdata B hB hbb)
    rw [encodedDecls_A] at BV
    rw [linkCh_least QA.reads]
    exact BV
  | false =>
    -- without variables of functions, the values of the variables hold none
    have QA := assumption_of_check_congruent (dc := dc) (Rep := R'.reps O) (F := R'.Answers O)
      (I := fun _ => False)
      H.check rfl hO (hT R'.program) H.laws hRe H.equal (H.decls _) K.cls rfl K.clo K.unint hN
      (fun _ _ _ _ _ _ _ hv => hv.elim)
    rw [encodedDecls_A] at QA
    have QA' := QA.ofNoFn (I' := linkI (cmpSorts R'.program) O R')
      fun vs bs _ ht => ?_
    · refine ⟨QA'.anyPr _, fun hQ B hB hbb hnf => ?_⟩
      have BV := builtVeq_of_check_congruent (dc := dc) (Rep := Rep) (F := R'.Answers O)
        (I := fun _ => False) (Bs := [B])
        H.check rfl hO (hT R'.program) H.laws hRe (H.decls _) K.cls rfl K.clo K.unint
        (fun _ _ _ _ _ _ _ hv => hv.elim) hQ hch (hdata B hB hbb)
      rw [encodedDecls_A] at BV
      rw [linkCh_least QA'.reads]
      refine builtWith_ofNoFn BV fun B' hm vs hTA => ?_
      rw [List.mem_singleton.1 hm] at hTA
      obtain ⟨g, tparams, params, ptypes, r, body, -, -, -, hl, -⟩ := hdata B hB hbb B (List.mem_singleton_self _)
      rw [Bool.false_or] at hnf
      unfold Inox.Joined.paramsNoFnAt at hnf
      simp only [hl] at hnf
      exact noFn_args hO (hT R'.program) (hE ▸ H.fields) hl hnf hTA
    refine forall₂_right (p := fun T => Inox.Quotient.detB (dataSort (cmpSorts R'.program)) (erase T) = true)
      (fun v T hv hd => Inox.Quotient.noFn_typed (hT R'.program) hO.toSoundRest H.fields hv ?_) ht ?_
    · simpa only [env_types, Inox.QEquiv.resolveT_nil] using hd
    · intro T hT'
      simp only [List.map_map, List.mem_map, Function.comp_def] at hT'
      obtain ⟨p, hp, rfl⟩ := hT'
      rw [← hE]
      exact noFns_of_encoded h hfv p hp

omit [ByResults] in
/-- The check of an encoded input with quotients relates the values of its functions and constructors to
themselves, where the function values that the solver answers for are related to themselves. -/
theorem checked_of_encoded (hQ : HasQuotients R.program)
    (hU : ∀ f θ ts u i, ({ R with interps := is } : InputRead).uintSig f θ = some (ts, u) →
      lookup_interpretation is f θ = .Ok i →
        CongruentFn O ({ R with interps := is } : InputRead).program
          (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
          (shapeA ts) (shapeT u) (interpClo i)) :
    let R' : InputRead := { R with interps := is }
    Inox.Quotient.Checked ((R'.fnDecls O (encodedDecls L.N L.inv L.eq R)).rules R'.program O) O R'.program (R'.reps O) (SameTys O)
      (fun _ => none) (R'.Answers O) := by
  intro R'
  let dc := encodedDecls L.N L.inv L.eq R
  have hE : dc.E = cmpSorts R'.program := show cmpSorts R.program = _ from cmpSorts_congr rfl rfl
  have H : EncodedFacts O R' dc := facts_of_encoded hO hT h is
  have K : EncodedFns O R' dc := fns_of_encoded is hU
  have C := checked_prog_classes (dc := R'.fnDecls O dc) (F := R'.Answers O) (P0 := R'.program)
    (by rw [Decls.check_fn]; exact H.check) hO (hT _) H.laws
    (by change ∀ f tps x, TypedRep (CmpArgs dc.E) O R'.program f tps x → _; rw [hE]; exact fun _ _ _ => id)
    (H.decls _) (.congruent K.cls rfl K.clo K.unint) (fun h => by cases h) hQ
  rw [show (R'.fnDecls O dc).A = fun _ => none from encodedDecls_A L.N L.inv L.eq R] at C
  exact C

omit [ByResults] in
/-- **What the solver assumes of the quotients of an encoded input holds of them**, at any interpretations of
its uninterpreted functions, where function values are congruent (`InputRead.Congruent`). -/
theorem assumption_of_encoded
    (hU : ∀ f θ ts u i, ({ R with interps := is } : InputRead).uintSig f θ = some (ts, u) →
      lookup_interpretation is f θ = .Ok i →
        CongruentFn O ({ R with interps := is } : InputRead).program
          (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
          (shapeA ts) (shapeT u) (interpClo i)) :
    let R' : InputRead := { R with interps := is }
    QuotientAssumption (LinkRep (cmpSorts R'.program) O R'.program) O R'.program (fieldShapes R'.program)
      (fun _ => none) (R'.vars.map fun p => (p.1, R'.tyOf p.1 p.2)) R'.final (R'.Answers O)
      (linkI (cmpSorts R'.program) O R')
      (fun f => R'.props.contains f = true) :=
  (assumption_builts_of_encoded hO hT h is hU).1

/-- The results of the function `f` of `R` aren't compared (`holdsFn`), as where it returns a lambda. -/
def retsFn (R : InputRead) (f : Semantics.Id) : Bool :=
  match lookup_fun (funs R.program) f with
  | .Ok (.FunDef _ _ _ _ ret _) => holdsFn ret
  | _ => false

/-- **The check of `QuotientsOk.builts`** of an encoded input: each function that its constraints reach reads no
representation and has results of primitive kinds at the functions that remain so (`Inox.Joined.trivSet`,
`Inox.Joined.builtsOkB`), or it has no type parameters and a body with results of shapes, whose reads of
representations are typed as such, at parameters that hold no function where the input has no variables of functions
(`Inox.Joined.bodyVeqB`, `Inox.Joined.paramsNoFnB`), or its results aren't compared (`retsFn`). -/
def builtsEncB (L : Inox.BagInput.BagLink) (R : InputRead) : Bool :=
  Inox.Joined.builtsOkB R.program (Inox.Joined.trivSet R.program R.reached) &&
    R.reached.all fun f => (Inox.Joined.trivSet R.program R.reached).contains f || retsFn R f ||
      R.instsReached.all fun q => q.1 != f ||
        Inox.Joined.bodyVeqAt R.program (encodedDecls L.N L.inv L.eq R) f q.2 &&
          (R.takesFns || Inox.Joined.paramsNoFnAt R.program (encodedDecls L.N L.inv L.eq R) f q.2)

omit hO hT h [ByResults] in
theorem table_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} (dc : Decls) (σ : List Param) :
    dc.table (.Program fs cs ss is fe ft) σ = dc.table (.Program fs cs ss is' fe ft) σ := by
  have a1 : partialFns (.Program fs cs ss is fe ft) = partialFns (.Program fs cs ss is' fe ft) := by
    cases ft <;> simp [partialFns]
  have t1 : ∀ σ, Decls.plainTable (.Program fs cs ss is fe ft) dc σ =
      Decls.plainTable (.Program fs cs ss is' fe ft) dc σ := fun σ => by
    simp only [Decls.plainTable, a1]; rfl
  have t2 : ∀ n, Decls.tableN (.Program fs cs ss is fe ft) dc σ n =
      Decls.tableN (.Program fs cs ss is' fe ft) dc σ n := fun n => by
    induction n with
    | zero => exact t1 σ
    | succ n ih => simp only [Decls.tableN, ih, t1]; rfl
  simp only [Decls.table, t2]

omit hO hT h [ByResults] in
theorem bodyVeqB_interps (R : InputRead) (is : List Interpretation) (dc : Decls) :
    Inox.Joined.bodyVeqAt ({ R with interps := is } : InputRead).program dc =
      Inox.Joined.bodyVeqAt R.program dc := by
  funext f θ
  simp only [InputRead.program]
  unfold Inox.Joined.bodyVeqAt Inox.Joined.noRepFields
  simp only [table_interps (is' := R.interps), Inox.Joined.isRepB_interps (is := is) (is' := R.interps)]
  rfl

omit [ByResults] in
/-- **The input meets `QuotientsOk.builts`** where it meets `builtsEncB`, at any interpretations. -/
theorem builts_of_encB
    (hU : ∀ f θ ts u i, ({ R with interps := is } : InputRead).uintSig f θ = some (ts, u) →
      lookup_interpretation is f θ = .Ok i →
        CongruentFn O ({ R with interps := is } : InputRead).program
          (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
          (shapeA ts) (shapeT u) (interpClo i))
    (hb : builtsEncB L R = true) (hQ : HasQuotients ({ R with interps := is } : InputRead).program) :
    ∀ B, ({ R with interps := is } : InputRead).BuiltForm O true B →
      BuiltWith (fun v w => Veq O ({ R with interps := is } : InputRead).program v w true) O
        ({ R with interps := is } : InputRead).program
        (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
        (linkCh (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead)
          (({ R with interps := is } : InputRead).Answers O))
        (fun _ => none) [B] (({ R with interps := is } : InputRead).Answers O)
        (linkI (cmpSorts ({ R with interps := is } : InputRead).program) O { R with interps := is }) := by
  unfold builtsEncB at hb
  obtain ⟨hT0, hall⟩ := Bool.and_eq_true_iff.mp hb
  intro B hB
  rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.1 hall B.fn hB.1 with hm | hm
  · rcases Bool.or_eq_true _ _ ▸ hm with hm | hm
    · exact Inox.Joined.builts_of_okB hT0 is hO hT B hB (List.contains_iff_mem.1 hm)
    exfalso
    obtain ⟨-, -, xs, ps, pts, ret, body, -, -, -, hl, -, hc, -⟩ := hB
    have hl' : lookup_fun (funs R.program) B.fn = .Ok (.FunDef B.fn xs ps pts ret body) := hl
    simp only [retsFn, hl'] at hm
    rw [Intended.soundRest_resolve_eq hO.toSoundRest, cmpT_holdsFn _ hm] at hc
    cases hc
  · have hi : (B.fn, O.resolve_all B.tenv B.targs) ∈ R.instsReached := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hi⟩ := hB
      exact hi
    have hq := List.all_eq_true.1 hm _ hi
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hq
    obtain ⟨h1, h2⟩ := hq
    refine (assumption_builts_of_encoded hO hT h is hU).2 hQ B hB (by rw [bodyVeqB_interps]; exact h1) ?_
    exact h2

omit [ByResults] in
/-- **The quotients of an encoded input meet what the solver assumes of them**, at any interpretations of its
uninterpreted functions, where the functions that the constraints reach read the members of the classes alike
(`hB`), and its lambdas those that the check accepts (`encodedLams`). -/
theorem quotients_of_encoded (hRsp : O.Respects) (hQ : HasQuotients R.program)
    (hU : ∀ f θ ts u i, ({ R with interps := is } : InputRead).uintSig f θ = some (ts, u) →
      lookup_interpretation is f θ = .Ok i →
        CongruentFn O ({ R with interps := is } : InputRead).program
          (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
          (shapeA ts) (shapeT u) (interpClo i))
    (hB : ∀ B, ({ R with interps := is } : InputRead).BuiltForm O true B →
      BuiltWith (fun v w => Veq O ({ R with interps := is } : InputRead).program v w true) O
        ({ R with interps := is } : InputRead).program
        (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
        (linkCh (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead)
          (({ R with interps := is } : InputRead).Answers O))
        (fun _ => none) [B] (({ R with interps := is } : InputRead).Answers O)
        (linkI (cmpSorts ({ R with interps := is } : InputRead).program) O { R with interps := is })) :
    ({ R with interps := is } : InputRead).QuotientsOk O
      (LamCheck.Holds (some (encodedLams L)) { R with interps := is }) true := by
  let R' : InputRead := { R with interps := is }
  let dc := encodedDecls L.N L.inv L.eq R
  have hA := assumption_of_encoded hO hT h is hU
  have H : EncodedFacts O R' dc := facts_of_encoded hO hT h is
  have C := checked_of_encoded hO hT h is hQ hU
  have hC : ∀ {Γ ps b ts u}, LamCheck.Holds (some (encodedLams L)) R' Γ ps b ts u →
      codedLamB dc R'.program Γ ps b ts u = true := fun hk => by
    have := hk _ rfl
    rwa [encodedLams, encodedDecls_interps] at this
  -- the solver reads the least members, which the constraints can't tell apart from the others
  have hch : Choice O R'.program (fieldShapes R'.program) (R'.reps O)
      (linkCh (cmpSorts R'.program) O R' (R'.Answers O)) := by
    have e : linkCh (cmpSorts R'.program) O R' (R'.Answers O) =
        leastX O R'.program (fieldShapes R'.program) (R'.reps O) := ite_eq_left hA.reads
    rw [e, leastX_eq_least hO H.laws]
    exact choice_least hO H.laws
  exact {
    quots := ⟨_, agreesX_leastX, hA⟩
    decided := fun c f tps x y _ hp => by
      change R.props.contains f = true at hp
      rw [show R.props = [] from props_of_encoded h is] at hp
      simp at hp
    lams := fun Γ ps b ts u tys ps1 b1 _ hi hk vs hv _ _ _ =>
      lams_of_checked hO (hT _) H.sorts H.laws hRsp rfl C hi (hC hk) hv
    lamCaps := fun Γ ps b ts u _ hk vs hv _ _ c hc _ us us' hus n v hf => by
      subst hc
      exact lamCaps_of_checked hO (hT _) H.sorts H.laws rfl C hch (fun _ h => h.2.2.1) (hC hk) hv hus hf
    lamReads := fun Γ ps b ts u _ hk vs hv _ _ c hc _ us hl hus n v hf => by
      subst hc
      exact lamReads_of_checked hO (hT _) H.sorts H.laws rfl C hch (fun _ h => h.2.2.1) (hC hk) hv hl hus hf
    builts := hB
    unints := fun f θ ts u i => hU f θ ts u i
    invs := Inox.Joined.invsRead_of_held (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
    refs := Inox.Joined.refsRead_of_held (R := { R with interps := is })
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1 }

end

end Inox.Certify
