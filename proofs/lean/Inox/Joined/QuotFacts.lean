/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassSet
public import Inox.Joined.ElemOnto
public import Inox.Joined.InputGraph
public import Inox.Joined.QuotAbs
public import Inox.Joined.QuotCall
public import Inox.Lowered.QuotientApps
public import Inox.Certify.ClassOk
public import Inox.Joined.InvCond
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
# What the graph of a link says of the quotients of the query

The values of the datatypes of the query that hold no quotient are the lowerings of the values of the
input of the same shape (`up_stored`), as each of their constructors is that of a constructor of the kinds
(`CtorsUp`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE ctorSort)

/-- Each constructor of the datatypes of `W` is that of a constructor of the kinds, at the type
arguments of the datatype. -/
def CtorsUp (D : List Data) (K : CMap) (W : Id → Bool) (T : Id → List Ty) (nm : Id → Id) : Prop :=
  ∀ s c' d i fs, W s = true → findCtor D c' = some (d, i, fs) → d.name = nm s →
    ∃ c ks, K c (T s) = some c' ∧ K.kinds c (T s) = some (s, ks)

/-- The numerator and the denominator of a rational number are those of a value of the reals. -/
theorem canon_of_rat (q : ℚ) :
    0 < (q.den : Int) ∧ Inox.Semantics.gcd (Inox.Semantics.abs q.num) q.den = 1 := by
  refine ⟨by exact_mod_cast q.den_pos, ?_⟩
  have h : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  rw [h, gcd_nat]
  exact_mod_cast q.reduced

section
variable [FunTyping] {O : Oracle} {Ps : Program} {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes}
  {D : List Data} {E W : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id}

omit [FunTyping] in
theorem repVs_of_mem {rep : Id → List Ty → List Value → List Value} : ∀ {vs : List Value},
    (∀ v ∈ vs, RepV rep v v) → RepVs rep vs vs
  | [], _ => .nil
  | v :: _, h => .cons (h v (.head _)) (repVs_of_mem fun w hw => h w (.tail _ hw))

end

mutual
/-- The SMT types of the kinds of the representations of quotients hold no map over Booleans or
bit-vectors: their maps are of infinite keys (`repKind`). -/
theorem finFree_kindLowTy {E : Id → Bool} {nm : Id → Id} : ∀ {k : LK}, repKind E k = true →
    finFree true (kindLowTy nm k) = true
  | .tuple ks, h => by
    simp only [repKind] at h; simp only [kindLowTy, finFree]; exact finFrees_kindLowTys h
  | .mset _ e, h => by
    simp only [repKind] at h; simp only [kindLowTy, finFree]; exact finFree_kindLowTy h
  | .mmap _ _ k w, h => by
    simp only [repKind, Bool.and_eq_true] at h
    simp only [kindLowTy, finFree, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    refine ⟨⟨?_, finFree_kindLowTy h.1.1⟩, finFree_kindLowTy h.1.2⟩
    have hk := h.2.2
    cases k <;> simp [keyKindInf] at hk <;> rfl
  | .int, _ | .bool, _ | .real, _ | .str, _ | .char, _ | .wrap _, _ | .bv _ _, _ | .sbv _, _
  | .data _, _ | .code _, _ | .prim, _ | .any, _ | .fn _ _, _ | .tupd _ _, _ | .unit, _
  | .fp _ _, _ | .rm, _ | .truth, _ => by simp [kindLowTy, finFree]
theorem finFrees_kindLowTys {E : Id → Bool} {nm : Id → Id} : ∀ {ks : List LK}, repKinds E ks = true →
    finFrees true (kindLowTys nm ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Bool.and_eq_true] at h
    simp only [kindLowTys, finFrees, Bool.and_eq_true]
    exact ⟨finFree_kindLowTy h.1, finFrees_kindLowTys h.2⟩
end

/-! ## The classes of the constructions -/

section
variable [FunTyping]

/-- Values of a type of the query without function values have the same normal form where they are the
same SMT value. -/
theorem canonD_iff_trV {D : List Data} (hDO : DataOk D) {S : List Id} (hS : S.all (foData D S) = true)
    {T : Ty} (hT : qArg S T = true) (hfT : finFreeD D T = true) {v w : Value} (hv : HasV D v T)
    (hw : HasV D w T) : canonD v = canonD w ↔ trV D v = trV D w :=
  (trV_canonD hDO hv hw (foV_qArg hDO hS _ _ hT hv) (foV_qArg hDO hS _ _ hT hw) (noFin_hasV hfT hv)
    (noFin_hasV hfT hw)).symm

/-- Values of a plain type of the query with the same normal form are the same. -/
theorem eq_of_canonD_plain {D : List Data} (hDO : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {T : Ty} (hT : plainQField S T = true) {v w : Value}
    (hv : HasV D v T) (hw : HasV D w T) (h : canonD v = canonD w) : v = w :=
  trV_inj_plain hDO hS _ _ _ hT hv hw
    (trV_eq_of_canonD hDO hv hw (foV_qArg hDO (foData_of_plain hS) _ _ (qArg_plain hT) hv)
      (foV_qArg hDO (foData_of_plain hS) _ _ (qArg_plain hT) hw) h)

end

section
open Inox.Quotient (Veq Shape GLaws EqvH BoolOn BoolRep HasS)
variable [FunTyping] {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {E E' E'' : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {D : List Data} {S : List Id}

/-- The datatypes of the quotients that the lowered program compares (`E''`): those whose equivalences
give Booleans. -/
def comparedSorts (E E'' : Id → Bool) : Id → Bool := fun s => E s && E'' s

omit [FunTyping] in
/-- An equivalence that gives a Boolean holds where the Boolean is true. -/
theorem eqvH_of_call (hO : O.Sound) {f : Id} {tps : List Ty} {x y : Value} {n : Int} {b : Bool}
    (h : call O Ps false n f tps [] [x, y] = .Ok (.BoolV b)) : EqvH O Ps f tps x y ↔ b = true := by
  constructor
  · rintro (⟨m, hm⟩ | ⟨m, t, env, hm, -⟩)
    · cases Inox.Quotient.call_ok_det hO h hm; rfl
    · cases Inox.Quotient.call_ok_det hO h hm
  · rintro rfl; exact .inl ⟨n, h⟩

/-- What `classOk_of` and `own_class` need of the lowering of the quotients: what `abs_chosen` does,
and that the datatypes of the kinds of `E` are ones of the query. The equivalences may be predicates;
the representations are of kinds over the datatypes of `comparedSorts E E''`, whose equivalences give
Booleans. -/
structure ClassHyps (O : Oracle) (Ps P : Program) (Cd : Vals) (K : CMap) (C : Codes) (CT : DCodes)
    (E E' E'' : Id → Bool) (T : Id → List Ty) (σ nm : Id → Id) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (D : List Data) (S : List Id) : Prop where
  sound : O.Sound
  kinds : QuotKinds Ps K.kinds E T σ
  reps : RepKinds O Ps K.kinds Cd E T σ F Rep
  laws : GLaws O Ps Rep
  ctors : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c'
  kindsFn : KindsFn K.kinds
  inj : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d
  /-- the keys of the maps in the representations of the quotients are of kinds of elements -/
  keys : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → keysIns E' ks = true
  /-- the representations of the quotients are of kinds over the datatypes that are compared -/
  repb : ∀ c f tps s k, sort_equality Ps c = some f → K.kinds c tps = some (s, [k]) → E s = true →
    repKind (comparedSorts E E'') k = true
  /-- the values of these kinds have shapes whose equivalences give Booleans -/
  bools : ∀ {k : LK} {v : Value}, repKind (comparedSorts E E'') k = true → Has K.kinds Cd k v →
    HasS O Ps F (BoolRep O Ps Rep) (kShape σ T k) v
  rep : C.rep = chosenRep O Ps F Rep
  ok : RepsOk O Ps P K.kinds Cd C.rep
  keeps : KeepsEq O Ps P K.kinds Cd K C CT E' E''
  congr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
    Veq O Ps x y true → EqvH O Ps f tps x y
  data : KindData D K E nm
  dataOk : DataOk D
  fo : S.all (foData D S) = true
  /-- No datatype of the query holds a map over Booleans or bit-vectors: until the lowering of the
  quotients speaks of `canonK`, their classes are known from the SMT values only without them. -/
  finFree : dataFinFree D = true

variable (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S)
include H

/-- The values of the lowering of the quotients have lowerings of the types of the kinds in the query. -/
theorem ClassHyps.low : LowersTo K Cd C CT E (LowTyped D nm) (PartsOk D nm) :=
  lowersTo_typed H.data H.dataOk H.kindsFn H.ctors H.inj

omit [FunTyping] in
/-- The kinds over the datatypes of `comparedSorts E E''` are of quotients that the lowered program
compares, and of shapes whose equivalences give Booleans. -/
theorem ClassHyps.boolKinds : BoolKinds O Ps K.kinds Cd E E'' (comparedSorts E E'') T σ F Rep :=
  ⟨fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.1,
    fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.2, H.bools⟩

/-- Two values of a kind whose equality is kept are equal where they are lowered to the same SMT value of
a type without function values, and only there. -/
theorem ClassHyps.veq_iff {k : LK} (hm : keysIn E' k = true) (hk : repKind (comparedSorts E E'') k = true)
    {v w v' w' : Value}
    (hv : Has K.kinds Cd k v) (hw : Has K.kinds Cd k w) (hv' : VK K C k v v' CT) (hw' : VK K C k w w' CT)
    {U : Ty} (hU : qArg S U = true) (hfU : finFreeD D U = true) (h1 : HasV D v' U) (h2 : HasV D w' U) :
    Veq O Ps v w true ↔ trV D v' = trV D w' := by
  rw [← canonD_iff_trV H.dataOk H.fo hU hfU h1 h2]
  have hel := fun {n r} (h : O.value_eq Ps n v w = .Ok r) =>
    (H.keeps.el (repKind_clK H.boolKinds.cmp hm hk)).eq ⟨hv, hv'⟩ ⟨hw, hw'⟩ h
  constructor
  · rintro ⟨M, hM⟩
    simpa using hel (hM M (Int.le_refl _))
  · intro h
    obtain ⟨b, M, hM⟩ := Inox.Quotient.veq_total H.sound H.laws.bool (H.bools hk hv) (H.bools hk hw)
    have e := hel (hM M (Int.le_refl _))
    rw [h] at e
    simp only [decide_true] at e
    exact e ▸ ⟨M, hM⟩

omit [FunTyping] in
/-- `veq_low` of what `ClassHyps` says. -/
theorem ClassHyps.veq_low {k : LK} (hm : keysIn E' k = true) (hk : repKind (comparedSorts E E'') k = true)
    {x y x' : Value} (hx : Has K.kinds Cd k x) (hy : Has K.kinds Cd k y) (h : VK K C k x x' CT) :
    Veq O Ps x y true ↔ VK K C k y x' CT :=
  Inox.Lowered.veq_low H.sound H.kinds H.reps H.laws H.boolKinds H.kindsFn H.ctors H.inj H.rep H.ok H.keeps
    hm hk hx hy h

omit [FunTyping] in
/-- The kind of the representation of a quotient has its keys of maps of kinds of elements. -/
theorem ClassHyps.keysOf {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) : keysIn E' k = true := by
  simpa [keysIns] using H.keys _ _ _ _ hc (H.kinds.quot hf hc)

omit [FunTyping] in
/-- The kind of the representation of a quotient is one that the lowered program compares. -/
theorem ClassHyps.clk {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) : clK E' E'' k = true :=
  repKind_clK H.boolKinds.cmp (H.keysOf hf hc) (H.repb _ _ _ _ _ hf hc (H.kinds.quot hf hc))

/-- `abs_chosen` of what `ClassHyps` says. -/
theorem ClassHyps.abs {st : Bool} {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {x x' : Value} (hx : Has K.kinds Cd k x)
    (hd : Cd.data (.ADTV c tps [x])) (h : VK K C k x x' CT) :
    ∃ w', (∀ c' tps', K c tps = some c' →
      absBy st K Cd C CT (LowTyped D nm) c tps s k [.ADTV c' tps' [x']] = .Ok w') ∧
        VK K C (.data s) (.ADTV c tps [x]) w' CT :=
  abs_chosen H.sound H.kinds H.reps H.laws H.low (fun _ _ => ⟨trivial, fun _ h => by simp [wrapsIn] at h⟩) H.rep H.ok H.keeps H.congr
    hf hc (H.clk hf hc) hx hd h

/-- **Two values of a quotient are lowered to the same SMT value exactly where its equivalence holds
of their representations**, which may be a predicate (`quot_low`). -/
theorem ClassHyps.quot_iff {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {x y v' w' : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (hy : Has K.kinds Cd (.data s) (.ADTV c tps [y]))
    (hv : VK K C (.data s) (.ADTV c tps [x]) v' CT) (hw : VK K C (.data s) (.ADTV c tps [y]) w' CT)
    {U : Ty} (hU : qArg S U = true) (hfU : finFreeD D U = true) (h1 : HasV D v' U) (h2 : HasV D w' U) :
    EqvH O Ps f tps x y ↔ trV D v' = trV D w' := by
  rw [← canonD_iff_trV H.dataOk H.fo hU hfU h1 h2]
  exact quot_low H.sound H.kinds H.reps H.laws H.rep H.keeps H.congr hf hc (H.clk hf hc) hx hy hv hw

omit [FunTyping] in
/-- The class function gives the same value for the representations of equivalent values: what it gives
is the same choice. -/
theorem ClassHyps.absBy_same {st : Bool} {c s f d : Id} {tps θ θ' : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {x y x' y' : Value} (hx : Has K.kinds Cd k x)
    (hdx : Cd.data (.ADTV c tps [x])) (hvx : VK K C k x x' CT) (hy : Has K.kinds Cd k y)
    (hdy : Cd.data (.ADTV c tps [y])) (hvy : VK K C k y y' CT)
    (h : EqvH O Ps f tps x y) {N : LK → Value → Prop} :
    absBy st K Cd C CT N c tps s k [.ADTV d θ [x']] = absBy st K Cd C CT N c tps s k [.ADTV d θ' [y']] := by
  have hs := H.kinds.quot hf hc
  have hk := H.repb _ _ _ _ _ hf hc hs
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have hr : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) → Rep f tps y :=
    fun h h' => H.reps.rep H.kinds hf hc (hdat h h')
  have half : ∀ {x y x' y' w' : Value}, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) →
      VK K C k x x' CT → Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) → VK K C k y y' CT →
        EqvH O Ps f tps x y → AbsTo K Cd C CT N c tps s k x' w' →
          AbsTo K Cd C CT N c tps s k y' w' := by
    rintro x y x' y' w' hx hdx hvx hy hdy hvy h ⟨h1, -, h2⟩
    refine ⟨h1, ⟨y, hy, hdy, hvy⟩, fun z hz hdz hvz => ?_⟩
    have e : EqvH O Ps f tps y z := H.congr _ _ _ _ _ hf (hr hy hdy) (hr hz hdz)
      ((H.veq_low (H.keysOf hf hc) hk hy hz hvy).2 hvz)
    exact vk_of_eqvH H.sound H.kinds H.reps H.laws H.rep hf hc (hdat hx hdx) (hdat hz hdz)
      (H.laws.trans _ _ _ _ _ _ hf (hr hx hdx) (hr hy hdy) (hr hz hdz) h e) (h2 x hx hdx hvx)
  have e : AbsTo K Cd C CT N c tps s k x' = AbsTo K Cd C CT N c tps s k y' := funext fun w' =>
    propext ⟨half hx hdx hvx hy hdy hvy h, half hy hdy hvy hx hdx hvx
      (H.laws.symm _ _ _ _ _ hf (hr hx hdx) (hr hy hdy) h)⟩
  simp only [absBy, e]

/-- What a value of the kind of a quotient is lowered to is its own class: the class function gives the
same SMT value for it. -/
theorem own_class {st : Bool} {c s f : Id} {tps : List Ty} {k : LK} {c' : Id} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some c')
    (hp : qArg S (.ADTType (nm s) []) = true) {x w' : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (h : VK K C (.data s) (.ADTV c tps [x]) w' CT)
    (hT : HasV D w' (.ADTType (nm s) [])) :
    ∃ w'', absBy st K Cd C CT (LowTyped D nm) c tps s k [w'] = .Ok w'' ∧
      HasV D w'' (.ADTType (nm s) []) ∧ trV D w'' = trV D w' := by
  have hs := H.kinds.quot hf hc
  have hB : BaseOk K.kinds E T := H.kinds.eqOk
  obtain ⟨y, e1, e2, e3, -⟩ := chosen_spec H.sound H.kinds H.reps H.laws hs hf hx
  obtain ⟨c1, tps1, vs, c2, tps2, tps0, ks, vs', e, rfl, k1, k2, hvs⟩ := vk_data_inv h
  cases e
  obtain rfl : tps0 = tps := (hB _ _ _ _ k2 hs).2.symm.trans (hB _ _ _ _ hc hs).2
  rw [hc] at k2; cases k2
  rw [hc'] at k1; cases k1
  rw [H.rep, e2] at hvs
  match vs', hvs with
  | [y'], hvs =>
  have hy := e3
  cases hy with
  | data h1 h2 h3 =>
  rw [hc] at h1; cases h1
  cases h2 with
  | tupleCons h2 _ =>
  obtain ⟨w'', a1, a2⟩ := H.abs hf hc h2 h3 hvs.1
  have a1 := a1 _ tps2 hc'
  have hT' : HasV D w'' (.ADTType (nm s) []) := (absBy_some a1).1
  refine ⟨w'', a1, hT', ((H.quot_iff hf hc hx e3 h a2 hp
    (by simp only [finFreeD, finFree, H.finFree]) hT hT').1 ?_).symm⟩
  have mx := ((Inox.Quotient.choiceX_least H.sound H.laws).mem _ _ _
    (Inox.Quotient.hasX_of_hasS_quot (H.reps.shape hs hx) hf)).2
  rw [e1] at mx
  exact xeq_quot_inv hf mx

/-- **The class functions of the graph are those of the equivalences** (`ClassOk`): the graph `G`
answers the class function `q.g` of the quotient of the constructor `c` at `tps` with the lowerings of
the classes, each value of the representation in the query is one that the input has (`hup`), and the
equivalence of the query gives what that of the input does: the Boolean that it gives where it gives
Booleans (`hB`, `hcall`), and the truth of a predicate otherwise (`hcallP`). -/
theorem classOk_of {st : Bool} {G : Graph} {q : Inox.Certify.ClassSig} {c s f : Id} {tps : List Ty} {k : LK}
    (hf : sort_equality Ps c = some f) (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some q.c)
    (hp : qArg S (.ADTType (nm s) []) = true)
    (hd : q.d = nm s) (hG : G q.g = some (absBy st K Cd C CT (LowTyped D nm) c tps s k))
    (hone : ∀ c' d i fs, findCtor D c' = some (d, i, fs) → d.name = nm s → c' = q.c)
    (hup : q.full = true → ∀ x', HasV D x' (kindLowTy nm k) →
      ∃ x, Has K.kinds Cd k x ∧ Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT)
    (hB : q.prop = false → ∀ x y, Rep f tps x → Rep f tps y → BoolOn O Ps f tps x y)
    (hcall : q.hasF = true → q.prop = false → ∀ x y x' y' b n, Has K.kinds Cd k x → Has K.kinds Cd k y →
      VK K C k x x' CT → VK K C k y y' CT → call O Ps false n f tps [] [x, y] = .Ok (.BoolV b) →
      ∃ n, fcall G O P n q.f [] [] [x', y'] = .Ok (.BoolV b))
    (hcallP : q.hasF = true → q.prop = true → ∀ x y x' y', Has K.kinds Cd k x → Has K.kinds Cd k y → Rep f tps x →
      Rep f tps y → VK K C k x x' CT → VK K C k y y' CT →
      ∃ n β, ptruth G O P n q.f [] [x', y'] = .Ok β ∧ (β = true ↔ EqvH O Ps f tps x y))
    (hupI : q.fullI = true → ∀ x', HasV D x' (kindLowTy nm k) →
      Inox.Certify.InvDeep D q.invs (.ADTV q.c [] [x']) (.ADTType q.d []) →
      ∃ x, Has K.kinds Cd k x ∧ Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT)
    (hsig : SigTys D q.invs)
    (hresI : ∀ y y', Has K.kinds Cd k y → VK K C k y y' CT → HasV D y' (kindLowTy nm k) →
      Inox.Certify.InvDeep D q.invs (.ADTV q.c [] [y']) (.ADTType q.d [])) :
    Inox.Certify.ClassOk G O P D q := by
  have hs := H.kinds.quot hf hc
  obtain ⟨-, ⟨d, i, fs, h1, h2, h3⟩, -⟩ := H.data _ _ _ _ _ hc hs hc'
  have hgo : ∀ {v w}, Inox.Certify.ClassOf G O P D q v w ↔
      ∃ w', absBy st K Cd C CT (LowTyped D nm) c tps s k [v] = .Ok w' ∧
        HasV D w' (.ADTType (nm s) []) ∧ trV D w' = trV D w := by
    intro v w
    rw [Inox.Certify.ClassOf, hd]
    constructor
    · rintro ⟨n, w', hn, h⟩
      by_cases h0 : n ≤ 0
      · rw [fcallA, dite_eq_left h0] at hn; cases hn
      · rw [fcall_graph hG h0] at hn; exact ⟨w', hn, h⟩
    · rintro ⟨w', hn, h⟩
      exact ⟨1, w', by rw [fcall_graph hG (by decide)]; exact hn, h⟩
  have hsh : ∀ v, HasV D v (.ADTType q.d []) → ∃ x', v = .ADTV q.c [] [x'] ∧
      HasV D x' (kindLowTy nm k) := by
    intro v hv
    cases v <;> simp only [HasV] at hv
    obtain ⟨rfl, d1, i1, fs1, g1, g2, g3⟩ := hv
    cases hone _ _ _ _ g1 (g2.trans hd)
    rw [h1] at g1; cases g1
    rw [h3] at g3
    revert g3
    rename_i vs
    intro g3
    match vs, g3 with
    | [x'], g3 => exact ⟨x', rfl, g3.1⟩
    | [], g3 => exact g3.elim
    | _ :: _ :: _, g3 => exact g3.2.elim
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have habs : ∀ {x x'}, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) → VK K C k x x' CT →
      ∃ w', absBy st K Cd C CT (LowTyped D nm) c tps s k [.ADTV q.c [] [x']] = .Ok w' ∧
        HasV D w' (.ADTType (nm s) []) ∧ VK K C (.data s) (.ADTV c tps [x]) w' CT := by
    intro x x' hx hdx hv
    obtain ⟨w', a1, a2⟩ := H.abs hf hc hx hdx hv
    exact ⟨w', a1 _ [] hc', (absBy_some (a1 _ [] hc')).1, a2⟩
  have htot : ∀ x', (∃ x, Has K.kinds Cd k x ∧ Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT) →
      ∃ w, Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [x']) w ∧ HasV D w (.ADTType q.d []) ∧
        Inox.Certify.ClassOf G O P D q w w := by
    rintro x' ⟨x, hx, hdx, hvx⟩
    obtain ⟨w', a1, a2, a3⟩ := habs hx hdx hvx
    exact ⟨w', hgo.mpr ⟨w', a1, a2, rfl⟩, hd ▸ a2, hgo.mpr (own_class H hf hc hc' hp (hdat hx hdx) a3 a2)⟩
  refine ⟨fun v hv => (hsh v hv).imp fun _ h => h.1, fun hfull v hv => ?_, fun hqf x' y' v w hx hy hv hw => ?_,
    fun hfull v hv hi => ?_, fun v w hcl hw => ?_⟩
  · obtain ⟨x', rfl, hx'⟩ := hsh v hv
    exact htot x' (hup hfull x' hx')
  · obtain ⟨_, e, hx'⟩ := hsh _ hx
    cases e
    obtain ⟨_, e, hy'⟩ := hsh _ hy
    cases e
    -- representations with a class are what ones of the input are lowered to
    have hsrc : ∀ {x' v}, Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [x']) v → ∃ x, Has K.kinds Cd k x ∧
        Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT := by
      intro x' v h
      obtain ⟨w', h, -⟩ := hgo.mp h
      obtain ⟨-, _, _, x, _, e, -, h1, h2, h3, -⟩ := absBy_some h
      cases e
      exact ⟨x, h1, h2, h3⟩
    obtain ⟨x, hx, hdx, hvx⟩ := hsrc hv
    obtain ⟨y, hy, hdy, hvy⟩ := hsrc hw
    obtain ⟨v', a1, a2, a3⟩ := habs hx hdx hvx
    obtain ⟨w', b1, b2, b3⟩ := habs hy hdy hvy
    obtain ⟨_, hv, -, hv'⟩ := hgo.mp hv
    obtain ⟨_, hw, -, hw'⟩ := hgo.mp hw
    rw [a1] at hv; cases hv
    rw [b1] at hw; cases hw
    have hiff : EqvH O Ps f tps x y ↔ trV D v = trV D w := by
      rw [← hv', ← hw']
      exact H.quot_iff hf hc (hdat hx hdx) (hdat hy hdy) a3 b3 hp
        (by simp only [finFreeD, finFree, H.finFree]) a2 b2
    have rx := H.reps.rep H.kinds hf hc (hdat hx hdx)
    have ry := H.reps.rep H.kinds hf hc (hdat hy hdy)
    cases hq : q.prop
    · obtain ⟨n, hn⟩ := H.laws.total c f tps x y hf rx ry
      have hb : ∃ b, call O Ps false n f tps [] [x, y] = .Ok (.BoolV b) := by
        rcases hn with hb | ⟨t, env, ht⟩
        · exact hb
        · obtain ⟨b, hb⟩ := hB hq x y rx ry n _ ht; cases hb
      obtain ⟨b, hb⟩ := hb
      obtain ⟨m, hm⟩ := hcall hqf hq x y x' y' b n hx hy hvx hvy hb
      exact ⟨m, b, .inl hm, ((eqvH_of_call H.sound hb).symm.trans hiff)⟩
    · obtain ⟨n, β, hn, hβ⟩ := hcallP hqf hq x y x' y' hx hy rx ry hvx hvy
      exact ⟨n, β, .inr ⟨rfl, hn⟩, hβ.trans hiff⟩
  · obtain ⟨x', rfl, hx'⟩ := hsh v hv
    exact htot x' (hupI hfull x' hx' hi)
  · -- the classes are lowerings of representations of the input, which satisfy the conditions
    obtain ⟨w', habs, hw', he⟩ := hgo.mp hcl
    obtain ⟨-, d0, tps', x, x', -, hK, hx, hdx, hvx, hvw⟩ := absBy_some habs
    obtain ⟨c1, tps1, vs, c2, tps2, tps0, ks, vs', e, rfl, k1, k2, hvs⟩ := vk_data_inv hvw
    cases e
    have hB : BaseOk K.kinds E T := H.kinds.eqOk
    have e0 : tps0 = tps := (hB _ _ _ _ k2 hs).2.symm.trans (hB _ _ _ _ hc hs).2
    subst tps0
    rw [hc] at k2
    cases k2
    rw [hc'] at k1
    cases k1
    have hr := H.ok.has (by rw [hf]; exact Option.some_ne_none _) hc (hdat hx hdx)
    obtain ⟨y, hy⟩ : ∃ y, C.rep c tps [x] = [y] := by
      have := has_tuple_length hr
      revert this
      cases C.rep c tps [x] with
      | nil => simp
      | cons y t => cases t with
        | nil => exact fun _ => ⟨y, rfl⟩
        | cons _ _ => simp
    rw [hy] at hr hvs
    match vs', hvs with
    | [y'], hvs =>
      simp only [VKs, and_true] at hvs
      have hHy : Has K.kinds Cd k y := by cases hr with | tupleCons h _ => exact h
      obtain ⟨d2, j2, fs2, e2, rfl, hc2, hvs2⟩ := hasV_adt_val hw'
      rw [h1] at hc2
      cases hc2
      have hy' : HasV D y' (kindLowTy nm k) := by
        rw [h3] at hvs2
        simpa [HasVs] using hvs2
      have hi := hresI y y' hHy hvs hy'
      have hw'' : HasV D (.ADTV q.c [] [y']) (.ADTType q.d []) := by rw [hd]; exact hw'
      exact hi.of_trV H.dataOk hsig hw'' hw he
    | [], hvs => simp [VKs] at hvs
    | _ :: _ :: _, hvs => simp [VKs] at hvs

/-- The class function of a quotient answers with values of the datatype of the quotient, and with the
same one for the arguments that are the same SMT value. -/
theorem graphTy_abs {st : Bool} {G : Graph} {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {g : Sig} {x : Id}
    (hG : G g.name = some (absBy st K Cd C CT (LowTyped D nm) c tps s k))
    (hret : g.ret = kindLowTy nm (.data s)) (hps : g.params = [(x, kindLowTy nm (.data s))])
    (hp : qArg S (kindLowTy nm (.data s)) = true) : GraphTy G D g := by
  have hs := H.kinds.quot hf hc
  have hk := H.repb _ _ _ _ _ hf hc hs
  refine ⟨_, hG, fun vs v hvs h => ?_⟩
  obtain ⟨hn, d, θ, y, y', rfl, hd, hy, hdy, hvy, hv⟩ := absBy_some h
  refine ⟨hret ▸ hn, fun vs' v' hvs' ht h' => ?_⟩
  obtain ⟨-, d', θ', z, z', rfl, hd', hz, hdz, hvz, -⟩ := absBy_some h'
  rw [hd] at hd'; cases hd'
  rw [hps] at hvs hvs'
  have hq : Veq O Ps y z true := by
    obtain ⟨-, ⟨d1, i1, fs, h1, hdn, h3⟩, -⟩ := H.data _ _ _ _ _ hc hs hd
    have h1' := h1
    cases hvs with
    | cons a1 _ => cases hvs' with
      | cons a2 _ =>
        simp only [kindLowTy, HasV, h1, Option.some.injEq, Prod.mk.injEq] at a1 a2
        obtain ⟨-, _, _, _, ⟨rfl, rfl, rfl⟩, -, a1⟩ := a1
        obtain ⟨-, _, _, _, ⟨rfl, rfl, rfl⟩, -, a2⟩ := a2
        rw [h3] at a1 a2
        refine (H.veq_iff (H.keysOf hf hc) hk hy hz hvy hvz (U := kindLowTy nm k) ?_
          (by rw [finFreeD, H.finFree]; exact finFree_kindLowTy hk) a1.1 a2.1).2 ?_
        · obtain ⟨hdm, hcm⟩ := findCtor_spec h1'
          simp only [kindLowTy, qArg, List.contains_iff_mem] at hp
          have hfo := List.all_eq_true.mp H.fo _ hp
          simp only [foData, ← hdn, findData_of_mem H.dataOk.nodup hdm, List.all_eq_true] at hfo
          have hfo := hfo _ (List.mem_of_getElem? hcm)
          obtain ⟨p, hp, e⟩ := List.mem_map.mp (h3 ▸ List.mem_singleton.mpr rfl :
            kindLowTy nm k ∈ fs.map Prod.snd)
          exact e ▸ hfo p hp
        · simp only [List.map_cons, List.map_nil, trV, h1', trVs, List.cons.injEq, and_true] at ht
          injection ht
  have e := H.absBy_same (st := st) (d := d) (θ := θ) (θ' := θ') (N := LowTyped D nm) hf hc hy hdy hvy hz hdz hvz
    (H.congr _ _ _ _ _ hf
      (H.reps.rep H.kinds hf hc (.data hc (.tupleCons hy .tupleNil) hdy))
      (H.reps.rep H.kinds hf hc (.data hc (.tupleCons hz .tupleNil) hdz)) hq)
  rw [h, h'] at e
  cases e
  rfl

/-- **The classes of the lowerings of equivalent representations are the same SMT value**, for the class
function of the graph `G` of the quotient of the constructor `c` at `tps`, whether or not the query has a
function for the equivalence. -/
theorem classOf_eqv {st : Bool} {G : Graph} {q : Inox.Certify.ClassSig} {c s f : Id} {tps : List Ty} {k : LK}
    (hf : sort_equality Ps c = some f) (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some q.c)
    (hp : qArg S (.ADTType (nm s) []) = true)
    (hd : q.d = nm s) (hG : G q.g = some (absBy st K Cd C CT (LowTyped D nm) c tps s k))
    {x y x' y' v w : Value} (hx : Has K.kinds Cd k x) (hdx : Cd.data (.ADTV c tps [x])) (hvx : VK K C k x x' CT)
    (hy : Has K.kinds Cd k y) (hdy : Cd.data (.ADTV c tps [y])) (hvy : VK K C k y y' CT)
    (hv : Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [x']) v)
    (hw : Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [y']) w) (h : EqvH O Ps f tps x y) :
    trV D v = trV D w := by
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have hcl : ∀ {x x' v : Value}, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) → VK K C k x x' CT →
      Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [x']) v → ∃ v', HasV D v' (.ADTType (nm s) []) ∧
        VK K C (.data s) (.ADTV c tps [x]) v' CT ∧ trV D v' = trV D v := by
    intro x x' v hx hdx hvx hv
    obtain ⟨v', a1, a2⟩ := H.abs hf hc hx hdx hvx
    obtain ⟨n, v'', hn, hT, he⟩ := hv
    by_cases h0 : n ≤ 0
    · rw [fcallA, dite_eq_left h0] at hn; cases hn
    rw [fcall_graph hG h0, a1 _ [] hc'] at hn
    cases hn
    exact ⟨v', hd ▸ hT, a2, he⟩
  obtain ⟨v', a1, a2, a3⟩ := hcl hx hdx hvx hv
  obtain ⟨w', b1, b2, b3⟩ := hcl hy hdy hvy hw
  rw [← a3, ← b3]
  exact (H.quot_iff hf hc (hdat hx hdx) (hdat hy hdy) a2 b2 hp
    (by simp only [finFreeD, finFree, H.finFree]) a1 b1).1 h

end

end Inox.Joined
