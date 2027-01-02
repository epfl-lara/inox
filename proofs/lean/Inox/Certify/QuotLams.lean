/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CapTerms
public import Inox.Certify.Lambdas
public import Inox.Joined.BuiltFacts
public import Inox.Joined.DivApps
public import Inox.Joined.QuotClasses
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
import all Inox.FEval

@[expose] public section

/-!
# The lambdas of the query next to quotients

The query of an input with quotients names lambdas of the input by constants (`Link.lc`), and those that
the bodies of functions create by calls of functions of what they capture (`Link.lf`). It states the
applications of each by an equation (`lamEqs`, `liftLams`). `quotLamTab` has those of these equations whose
body is the lowering of the body of the lambda, with results that SMT compares as the input does
(`quotBodyOk`). The captured variables of the latter have to be lowerings of values of the input
(`quotCapB`). The graph of the query answers the applications of a code as the input applies the function
value, and the body has an equal value where the chosen members of the classes are read
(`QuotBase.lamRuns`), so the applications of these codes run the bodies of the equations
(`quotCode_runs`, `quotLamTab_means`), and the rules about lambdas hold of them.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend Inox.Lowered
open Inox.Rules (LamCode LamTab LamHead)
open Inox.Quotient (mapBind mapCaps)

/-- The variables of `Γ` that the lambda of the parameters `ps` and the body `b` captures, where the query
has variables for them, but those of the names of `xs`. -/
def quotCapCtx (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) (xs : List Id) :
    Id → Option (Expr × LK) := fun z =>
  if occurs_free z (.Lambda ps b) then
    match Γ z with
    | some (.Variable y, k) => if y ∈ xs then none else some (.Variable y, k)
    | some (.BVUnsignedToSigned (.Variable y), k) =>
      if y ∈ xs then none else some (.BVUnsignedToSigned (.Variable y), k)
    | _ => none
  else none

/-- An entry of `quotCapCtx` is one of `Γ`, of a variable that the lambda reads, which stands for a
variable of the query other than `xs`, or for the signed view of one. -/
theorem quotCapCtx_spec {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {xs : List Id} {z : Id}
    {e : Expr} {k : LK} (h : quotCapCtx Γ ps b xs z = some (e, k)) :
    occurs_free z (.Lambda ps b) = true ∧ Γ z = some (e, k) ∧
      ∃ y, (e = .Variable y ∨ e = .BVUnsignedToSigned (.Variable y)) ∧ y ∉ xs := by
  unfold quotCapCtx at h
  split at h
  swap
  · cases h
  next hoc =>
  refine ⟨hoc, ?_⟩
  split at h
  · next y k' hc =>
    split at h
    · cases h
    · next hy => cases h; exact ⟨hc, y, .inl rfl, hy⟩
  · next y k' hc =>
    split at h
    · cases h
    · next hy => cases h; exact ⟨hc, y, .inr rfl, hy⟩
  · cases h

/-- `envOk_lamBody`, where the entries of `Γ` outside of the parameters may also be signed views of
variables. -/
theorem envOk_lamBodyS {G : Graph} {O : Oracle} {P : Program} {K : CMap} {C : Codes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {CT : DCodes} {B : Int}
    {Γ : Id → Option (Expr × LK)} {vars1 vars2 : List Binding} {tys tys' : List TypeBinding}
    (hE : EnvOk G O P K C T Cd B Γ (.Env tys vars1) (.Env tys' vars2) CT) {ps ys : List Id}
    (hΓ : ∀ z e k, z ∉ ps → Γ z = some (e, k) →
      ∃ y, (e = .Variable y ∨ e = .BVUnsignedToSigned (.Variable y)) ∧ y ∉ ys)
    {ks : List LK} (hn : ys.Nodup) {vs vs' : List Value}
    {bs1 bs2 : List Binding} (hH : Has T Cd (.tuple ks) (.TupleV vs)) (hVK : VKs K C ks vs vs' CT)
    (h1 : bind_all ps vs = .Ok bs1) (h2 : bind_all ys vs' = .Ok bs2) :
    EnvOk G O P K C T Cd B (lamBodyCtx Γ ps ys ks) (.Env tys (append_env bs1 vars1))
      (.Env tys' (append_env bs2 vars2)) CT := by
  intro z e k hz
  obtain ⟨hs, hno⟩ := lookup_params vars1 vars2 hn hH hVK h1 h2 z
  unfold lamBodyCtx at hz
  split at hz
  · next y k' hl =>
    cases hz
    obtain ⟨v, v', hv, hk, e1, e2⟩ := hs y k hl
    refine ⟨v, e1, hv, v', hk, fun f _ => ?_⟩
    rw [fevalA]
    exact e2
  · next hl =>
    obtain ⟨y, he, hy⟩ := hΓ z e k (hno hl) hz
    obtain ⟨v, e1, hv, v', hvk, e2⟩ := hE z _ k hz
    refine ⟨v, ?_, hv, v', hvk, fun f hf => ?_⟩
    · simp only [env_vars] at e1 ⊢
      rw [lookup_bind_not vars1 h1 (hno hl), e1]
    · have hl : ∀ A, fevalA A G O P f (.Env tys' (append_env bs2 vars2)) (.Variable y) =
          fevalA A G O P f (.Env tys' vars2) (.Variable y) := fun A => by
        rw [fevalA, fevalA]
        simp only [env_vars]
        rw [lookup_bind_not vars2 h2 hy]
      have := e2 f hf
      rcases he with rfl | rfl
      · rw [fevalA] at this ⊢
        simp only [env_vars] at this ⊢
        rw [lookup_bind_not vars2 h2 hy, this]
      · rw [fevalA] at this ⊢
        rw [hl]
        exact this

/-- The lambdas that the query lifts to functions (`Link.lf`) which divide their parameter by a variable of
the context `Γ` (`divLam?`), which they capture at its kind, and this variable, which is none of `xs`. -/
def quotDivLams (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (xs : List Id) :
    List ((List Param × Expr) × Id) :=
  (L.lf.map Prod.fst).filterMap fun c => match L.lf.lookup c with
    | some (qs, a, _) => match divLam? qs a, (L.la.lookup c).getD [] with
      | some (_, y), [p] => match Γ y with
        | some (_, k) =>
          if p.1 = y ∧ y ∉ xs ∧ ((L.sig R).lamKind c y).eqB k = true ∧ (L.ld.lookup c).isNone = true then
            some ((qs, a), y)
          else none
        | none => none
      | _, _ => none
    | none => none

/-- Whether the equation `e` states the applications of the codes of a lambda of the parameters `ps` and
the body `b`, whose dispatcher is `h`: its body is what `b` is lowered to where the captured variables are
those of `Γ`, with results of a kind whose equality is kept, for the instances `es`, of a type that SMT
compares, or, for a dispatcher of classes, of integers, Booleans, codes and tuples of these, or of datatypes and tuples of
`Link.mixRes`, which hold function values. The body may have applications of the lambdas that the query makes of its divisions in the places
of these (`quotDivLams`). -/
def quotBodyOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (e : Equation) (h : Id)
    (ps : List Param) (b : Expr) (Γ : Id → Option (Expr × LK)) : Bool :=
  match (sigOf e).params, (L.sig R).apps h with
  | (_, .IntegerType) :: xs, some (ks, k) =>
    let Γb := quotCapCtx Γ ps b (xs.map Prod.fst)
    let ds := quotDivLams R L Γb (param_ids ps)
    decide ((sigOf e).name = h) && decide (xs.map Prod.fst).Nodup &&
      eqTyCheck (dataOf r) (sigOf e).ret &&
      (L.clsDisp R h && L.codeRes R k && (clsLK (L.clsSorts R) k ||
          L.mixRes R k && ((k matches .data _) || qArgF (dataOf r) (foDatas (dataOf r)) (sigOf e).ret)) &&
          !resFnFree R.program (arrowRes (erase (L.dTy R h))) ||
        repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k &&
          (!L.clsDisp R h || ks.all (clsArgB (L.fnTys R) (L.clsSorts R)))) &&
      (b :: if ds.isEmpty then [] else [divApps (ds.map Prod.fst) (ds.map Prod.snd) b]).any fun b =>
        lamLowersB (L.sig R) (lamBodyCtx Γb (param_ids ps) (xs.map Prod.fst) ks) b (Inox.Bridge.bodyOf e) k
  | _, _ => false

/-- Whether the equation `e` is that of a lambda of `Link.lc` (`quotBodyOk`). -/
def quotLamOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, .IntegerType) :: _ => match L.lc.lookup c with
    | some (ps, b, h) => ((queryVars r).lookup c matches some .IntegerType) &&
        quotBodyOk R r L es e h ps b (L.ctx R)
    | none => false
  | _ => false

/-- The codes of the lambdas of `Link.lc` whose equations `quotLamOk` accepts. -/
def quotLamCodes (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List LamCode :=
  ((lamEqs r).filter (quotLamOk R r L es)).filterMap (lamCode? (dataOf r) (queryVars r) (.Boolean true))

/-- Whether the term `u` is a variable of the query whose value is a code that the function `g` applies:
that of a function value of the input, or of a lambda of `Link.lc`. -/
def quotCapCodeB (R : InputRead) (r : TermSteps) (L : Link) (g : Id) (u : SmtTerm) : Bool :=
  (queryVars r).any fun z => decide (u = .UConst (nm z.1) (trT (dataOf r) .IntegerType)) &&
    ((queryVars r).lookup z.1 matches some .IntegerType) &&
    ((match L.pre z.1 with
      | some x => match L.ctx R x with
        | some (.Variable y, .code g') => y == z.1 && g' == g
        | _ => false
      | none => false) ||
    match L.lc.lookup z.1 with
    | some (_, _, h) => h == g
    | none => false)

/-- The kinds of the input whose values are lowered to themselves, at the types of the query of these
values: integers, Booleans, reals, strings and unsigned bit-vectors. -/
def idElB : LK → Ty → Bool
  | .int, .IntegerType | .bool, .BooleanType | .real, .RealType | .str, .StringType => true
  | .bv false w, .BVType false w' => decide (w = w')
  | _, _ => false

/-- The kinds of the input of sets and maps of elements of `idElB`, at the types of the query of
these sets and maps. -/
def collIdB : LK → Ty → Bool
  | .mset (some A) e, .SetType E => tyBeq A E && idElB e E
  | .mmap (some A) (some B) k w, .MapType U V => tyBeq A U && tyBeq B V && idElB k U && idElB w V
  | _, _ => false

section
variable [FunTyping] {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}

theorem idEl_val {k : LK} {E : Ty} (h : idElB k E = true) {x : Value} (hx : HasV D x E) :
    Has K.kinds Cd k x ∧ (∀ y, VK K C k x y CT ↔ y = x) ∧ Inox.Encoded.IsPrim x = true ∧
      (∀ y, Own.VK K C k x y CT ↔ y = x) := by
  unfold idElB at h
  split at h <;> try cases h
  all_goals cases x <;> simp only [HasV] at hx
  · exact ⟨.int _, fun y => by simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩, rfl,
      fun y => by simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩⟩
  · exact ⟨.bool _, fun y => by simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩, rfl,
      fun y => by simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩⟩
  · obtain ⟨q, rfl, rfl⟩ := hx
    exact ⟨.real (rat_canon q), fun y => by
      simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, _, rfl, rat_canon q⟩, h⟩⟩, rfl, fun y => by
      simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, _, rfl, rat_canon q⟩, h⟩⟩⟩
  · exact ⟨.str hx, fun y => by simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl, hx⟩, h⟩⟩, rfl,
      fun y => by simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl, hx⟩, h⟩⟩⟩
  · obtain ⟨rfl, rfl, hb⟩ := hx
    simp only [decide_eq_true_eq] at h
    subst h
    exact ⟨.bv hb, fun y => by simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl, hb⟩, h⟩⟩, rfl,
      fun y => by simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl, hb⟩, h⟩⟩⟩

/-- The semantics finds values of the types of `idElB` different where they are. -/
theorem idEl_dist {O : Oracle} {P : Program} (hO : O.Sound) {k : LK} {E : Ty} (h : idElB k E = true) {xs : List Value}
    (hx : ∀ x ∈ xs, HasV D x E) (hd : prims_distinct xs = true) : Dist O P xs := by
  have hE : elemTy E = true ∧ ∀ x, HasV D x E → baseV E x = true := by
    unfold idElB at h
    split at h <;> try cases h
    all_goals
      refine ⟨rfl, fun x hx => ?_⟩
      cases x <;> simp only [HasV] at hx
      simp only [baseV]
    · obtain ⟨q, rfl, rfl⟩ := hx; simpa [value_in_range] using rat_canon q
    · exact (Inox.Bridge.valid_chars_iff _).mpr hx
    · obtain ⟨rfl, rfl, h1, h2, h3⟩ := hx
      simpa [value_in_range, pow2_toNat _ _ rfl h1.le] using ⟨h1, h2, h3⟩
  exact ⟨0, distinct_of_prims hO hE.1 P 0 (tcve_of_mem (O := O) (P := P) fun x hm => .base (hE.2 x (hx x hm))) hd⟩

/-- A set or a map of the query of a type of `collIdB` is what one of the input of the kind is lowered
to, without its repeated elements or keys. -/
theorem collId_val {O : Oracle} {P : Program} (hO : O.Sound) (hc : Cd.DistColl O P) {k : LK} {T : Ty} (h : collIdB k T = true) {v : Value}
    (hv : HasV D v T) : ∃ w, Has K.kinds Cd k w ∧ VK K C k w v CT := by
  unfold collIdB at h
  split at h <;> try cases h
  all_goals cases v <;> simp only [HasV] at hv
  · next A e E B xs =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hAE, he⟩ := h
    cases tyBeq_eq _ _ hAE
    obtain ⟨hB, -, hxs⟩ := hv
    have hx : ∀ x ∈ xs, HasV D x A := by
      intro x hx
      induction xs with
      | nil => cases hx
      | cons y ys ih =>
        simp only [HasVall] at hxs
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hxs.1
        · exact ih hxs.2 hx
    have hn : (dedupTr (fun x => x) xs).Nodup := by simpa using dedupTr_nodup (fun x : Value => x) xs
    refine ⟨.SetV B (dedupTr (fun x => x) xs), (.mset (fun x hm => (idEl_val (K := K) (C := C) (CT := CT) he (hx x (dedupTr_sub _ hm))).1)
      (fun _ h => by cases h; exact hB) (prims_distinct_of_nodup hn)
      (hc _ (idEl_dist hO he (fun x hm => hx x (dedupTr_sub _ hm)) (prims_distinct_of_nodup hn)))), ?_⟩
    simp only [VK]
    refine ⟨fun x hm => ⟨x, dedupTr_sub _ hm, ?_⟩, fun x hm => ?_⟩
    · exact ((idEl_val (K := K) (C := C) (CT := CT) (Cd := Cd) he (hx x (dedupTr_sub _ hm))).2.1 x).mpr rfl
    · obtain ⟨y, hy, rfl⟩ := dedupTr_cover (fun x : Value => x) hm
      exact ⟨y, hy, ((idEl_val (K := K) (C := C) (CT := CT) (Cd := Cd) he (hx y hm)).2.1 y).mpr rfl⟩
  · next A B a w U V A' B' es d =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hAU, hBV⟩, ha⟩, hw⟩ := h
    cases tyBeq_eq _ _ hAU
    cases tyBeq_eq _ _ hBV
    obtain ⟨hA, hB, -, -, -, hd, hes⟩ := hv
    have hes := hasEs_iff.mp hes
    have hk : ∀ a b, MapEntry.MapEntry a b ∈ es → HasV D a A := fun a b hm => (hes _ hm).1
    have hb : ∀ a b, MapEntry.MapEntry a b ∈ es → HasV D b B := fun a b hm => (hes _ hm).2
    have hg : ∀ a, HasV D (mget es d a) B := fun a => by
      rcases mget_mem es d a with h | ⟨b, hm, -⟩
      · rw [h]; exact hd
      · exact hb _ _ hm
    have iw := fun {x} (h : HasV D x B) => idEl_val (K := K) (C := C) (CT := CT) (Cd := Cd) hw h
    have ik := fun {x} (h : HasV D x A) => idEl_val (K := K) (C := C) (CT := CT) (Cd := Cd) ha h
    refine ⟨.MapV A' B' (dedupE es) d, .mmap (fun a b hm => (ik (hk a b (dedupTr_sub _ hm))).1)
      (fun a b hm => (iw (hb a b (dedupTr_sub _ hm))).1) (iw hd).1 (fun _ h => by cases h; exact hA)
      (fun _ h => by cases h; exact hB) (prims_distinct_dedupE es) (hc _ (idEl_dist hO ha (fun a hm => by
        obtain ⟨b, hm⟩ := entryKeys_mem hm
        exact hk a b (dedupTr_sub _ hm)) (prims_distinct_dedupE es))), ?_⟩
    have hrep : ∀ ys : List MapEntry, (∀ e ∈ ys, e ∈ es) → RepVE C.rep ys ys := by
      intro ys hys
      induction ys with
      | nil => exact .nil
      | cons e ys ih =>
        obtain ⟨a, b⟩ := e
        have hm := hys _ (.head _)
        exact .cons (.leaf (isLeaf_prim (ik (hk a b hm)).2.2.1)) (.leaf (isLeaf_prim (iw (hb a b hm)).2.2.1))
          (ih fun e he => hys e (.tail _ he))
    refine ⟨_, .map (hrep _ fun e he => dedupTr_sub _ he) (.leaf (isLeaf_prim (iw hd).2.2.1)), ?_⟩
    simp only [Own.VK]
    refine ⟨K.keyTag_stored fun _ h => by cases h; exact hA, ?_⟩
    have rk : ∀ x ∈ entryKeys es, Own.VK K C a x x CT ∧ Inox.Encoded.IsPrim x = true := fun x hx => by
      obtain ⟨b, hm⟩ := entryKeys_mem hx
      exact ⟨((ik (hk x b hm)).2.2.2 x).mpr rfl, (ik (hk x b hm)).2.2.1⟩
    refine mapLooks_dedup_left (Rk := fun x x' => Own.VK K C a x x' CT) (Rw := fun x x' => Own.VK K C w x x' CT) ?_
    cases hL : Lowered.tabAt (some A) a
    · exact (mapLooks_none hL).mpr ⟨((iw hd).2.2.2 d).mpr rfl, fun x hx _ => ⟨x, (rk x hx).1, ((iw (hg x)).2.2.2 _).mpr rfl⟩,
        fun x hx => ⟨x, .prim (rk x hx).2, (rk x hx).1, ((iw (hg x)).2.2.2 _).mpr rfl⟩,
        fun x b hm => ⟨b, ((iw (hb x b hm)).2.2.2 b).mpr rfl⟩⟩
    · exact (mapLooks_some hL).mpr ⟨fun x hx => ⟨x, .prim (Lowered.tabAt_prim hL hx),
          Own.vk_tab_refl hL (by cases a <;> first | rfl | simp [idElB] at ha) hx,
          by rw [mgetK_prim (Lowered.tabAt_prim hL hx)]; exact ((iw (hg x)).2.2.2 _).mpr rfl⟩,
        fun x hx _ => ⟨x, Own.vk_tab_mem (K := K) (C := C) (CT := CT) hL (rk x hx).1, (rk x hx).1,
          by rw [mgetK_prim (rk x hx).2]; exact ((iw (hg x)).2.2.2 _).mpr rfl⟩,
        fun x hx => .inl (Own.vk_tab_mem (K := K) (C := C) (CT := CT) hL (rk x hx).1),
        ⟨d, ((iw hd).2.2.2 d).mpr rfl⟩, fun x b hm => ⟨b, ((iw (hb x b hm)).2.2.2 b).mpr rfl⟩⟩
end

/-- The datatypes of the link `A` (`kindsPairs`) whose values the query may rebuild as values of the input:
the constructors of the link (`Link.κ`) of each are of no quotient, and none is of `typedInsts`. -/
def plainPairsB (R : InputRead) (L : Link) (es : List Id) (A : List (Id × Id)) : Bool :=
  A.all fun p => !(typedInsts R L es).contains p.1 &&
    L.κ.all fun q => q.1.2 != p.1 || (sort_equality R.program q.1.1).isNone

/-- The kinds of the instances of `flatInsts`, of datatypes without invariants and quotients whose values
are those of their types, whose values of the query are lowerings of values of the input (`flat_up`), at the
type of the query of these. -/
def flatCapB (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (k : LK) (T : Ty) : Bool :=
  let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
  W.all (fun s => (typedInsts R L es).contains s && flatInstB R r L W s) && repKind W.contains k &&
    setTags L.srt (L.instTargs R) k && (wrapsIn k).all (tauWrap L) &&
    tyBeq T (kindLowTy (quotData (dataOf r) L) k)

/-- Whether `capSyn` gives the term `u` the kind `k` and the type `T`. -/
def capSynB (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (k : LK) (T : Ty) (u : SmtTerm) : Bool :=
  match capSyn R r L es u with
  | some (k', T') => k'.eqB k && tyBeq T' T
  | none => false

/-- Whether the term `u` is a conditional of terms that `f` accepts at the kind `k` and the type `T`, or a construction of a
tuple of terms that it accepts at those of the components. -/
def capStructB (D : List Data) (f : LK → Ty → SmtTerm → Bool) (k : LK) (T : Ty) (u : SmtTerm) : Bool :=
  (match u with
    | .ite c a b => decide (__smtx_typeof c = .Bool) && f k T a && f k T b
    | _ => false) ||
  match k, T with
  | .tuple ks, .TupleType Ts => match findTuple D (trTs D Ts) with
    | some d => decide (smtHead u = .DtCons (nm d.name) d.decl 0) && decide ((smtArgs u).length = Ts.length) &&
      decide (ks.length = Ts.length) && ((smtArgs u).zip (ks.zip Ts)).all fun a => f a.2.1 a.2.2 a.1
    | none => false
  | _, _ => false

/-- Whether the term `u`, of the type `T`, has the value of what a value of the input of the kind `k` is
lowered to, to the depth `n`: a term that `capSyn` accepts, a conditional or a tuple of such terms (`capStructB`), a code (`quotCapCodeB`), a term of a type without datatypes whose values are
all lowerings of values of the kind, or of a set or a map of scalars that are lowered to themselves (`collIdB`),
or of datatypes of `plainPairsB` (`lamArgsB`) or of `flatCapB`, a constant that `Δ` defines as such a term, or the call of a function
that a lambda of the body of a function is lifted to, at such terms. -/
def quotCapB (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (Δ : List (SmtTerm × SmtTerm)) :
    Nat → LK → Ty → SmtTerm → Bool
  | 0, _, _, _ => false
  | n + 1, k, T, u => (capSynB R r L es k T u || capStructB (dataOf r) (quotCapB R r L es Δ n) k T u) || ((match k with
    | .code g => (T matches .IntegerType) && quotCapCodeB R r L g u
    | k => capValB (dataOf r) (queryVars r) T u &&
        ((kindsPairs [k] [T]).isEmpty && backsB (dataOf r) [] [k] [T] || collIdB k T ||
          lamArgsB (dataOf r) (L.sig R).ctors (L.sig R).kinds (ctorInsts R L) [k] [T] &&
            plainPairsB R L es (closePairs (dataOf r) (L.sig R).ctors (L.sig R).kinds (ctorInsts R L)
              ((dataOf r).length + 1) (kindsPairs [k] [T])) || flatCapB R r L es k T)) ||
    (Δ.any fun d => decide (d.1 = u) && Inox.Rules.valueSortB d.2 && quotCapB R r L es Δ n k T d.2) ||
    (sigsR r).any fun s => !s.prop && (tyBeq s.ret T && tyBeq T .IntegerType) &&
      decide (u = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs u)) &&
      match L.lf.lookup s.name with
      | some (_, _, h) => (LK.code h).eqB k &&
        decide ((lamCaps L s.name).length = s.params.length) &&
        decide ((smtArgs u).length = s.params.length) &&
        decide ((lamCaps L s.name).map Prod.fst).Nodup &&
        ((smtArgs u).zip ((lamCaps L s.name).zip s.params)).all fun a =>
          quotCapB R r L es Δ n ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1
      | none => false)

/-- Whether `l` is a lambda of the body of a function of the input that the link lifts to a function
(`Link.lf`), whose captured variables have values of their types in the query (`capValB`), or values of the input
(`quotCapB`, which also accepts real numbers), with the equation of its applications (`quotBodyOk`) for its body with the lets of the link moved into it. -/
def quotLiftOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (l : LiftLam) : Bool :=
  match L.lf.lookup l.sig.name with
  | some (ps, b, h) => (L.lc.lookup l.sig.name).isNone &&
    decide ((lamCaps L l.sig.name).map Prod.fst = l.caps.map LiftCap.src) &&
    decide (l.caps.map LiftCap.src).Nodup && decide (l.caps.map LiftCap.id).Nodup &&
    l.caps.all (fun p => capValB (dataOf r) (queryVars r) p.ty p.tm ||
      quotCapB R r L es l.defs 1000 ((L.sig R).lamKind l.sig.name p.src) p.ty p.tm) &&
    quotBodyOk R r L es l.eq h ps (letsE ((L.ld.lookup l.sig.name).getD []) b)
      (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars) &&
    (sigsR r).any (fun s => decide (s.name = l.sig.name) &&
      decide ((s.toDef (dataOf r)).ty = (l.sig.toDef (dataOf r)).ty) &&
      !s.prop && tysBeq (s.params.map Prod.snd) (l.caps.map LiftCap.ty))
  | none => false

/-- The codes of the lambdas of the bodies of functions that `quotLiftOk` accepts, wherever the query
creates them. -/
def quotLiftCodes (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List LamCode :=
  (((liftLams r (sigsR r) L).map fun l => { l with place := [] }).filter (quotLiftOk R r L es)).map
    (·.code (dataOf r) [])

/-- What the rules know of the lambdas of an input with quotients: the applications that run bodies. -/
def quotLamTab (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : LamTab :=
  ⟨quotLamCodes R r L es ++ quotLiftCodes R r L es, [], fun _ _ => false⟩

section
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs]
  {C : Inox.Lowered.Codes} {Cd : Vals} {CT : DCodes}

/-- `LinkLowers.expr`, in environments that bind no type parameters. -/
theorem _root_.Inox.Joined.LinkLowers.expr0 [ByResults] [G.Reads] [S.Selects Gs] (H : LinkLowers Gs G O Ps P S C Cd CT)
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT)
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers S Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hT : env_types env = []) {n : Int} {v : Value}
    (hv : feval Gs O Ps n env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' B', VK S.cmap C k v v' CT ∧
      ∀ m, B' ≤ m → feval G O P m env' e' = .Ok v' := by
  have hS := H.first
  obtain ⟨h0, v', h1, B', -, h2⟩ := lowers_eval0 hO hTW H.funs H.ctors H.none hsrc
    hAp.ok
    (H.unint.uns hS)
    H.unint.unsT
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨H.lam,
      fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun g t h => (by rw [hS.apptyp] at h; cases h), fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    H.inl
    ((H.refs hO hTW hsrc hAp).refsOk hS)
    ⟨H.merges, H.constOk,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (H.refs hO hTW hsrc hAp).2
    (H.unint.partialOk hS hAp)
    (hS.tyOk0 hO) n.toNat h B env env' hE hT n (Int.self_le_toNat n) v hv
  exact ⟨h0, v', max n B', h1, fun m hm => h2 m hm⟩

end

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] [ByResults] in
theorem quotDivLams_spec {Γ : Id → Option (Expr × LK)} {xs : List Id} {q : (List Param × Expr) × Id}
    (h : q ∈ quotDivLams R L Γ xs) : ∃ c g i p e k, L.lf.lookup c = some (q.1.1, q.1.2, g) ∧
      divLam? q.1.1 q.1.2 = some (i, q.2) ∧ (L.la.lookup c).getD [] = [p] ∧ p.1 = q.2 ∧
      Γ q.2 = some (e, k) ∧ q.2 ∉ xs ∧ (L.sig R).lamKind c q.2 = k ∧ L.ld.lookup c = none := by
  obtain ⟨c, -, h⟩ := List.mem_filterMap.mp h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, hc.1, by assumption, hc.2.1,
    LK.eqB_eq _ _ hc.2.2.1, Option.isNone_iff_eq_none.mp hc.2.2.2⟩

/-- **The body of a lambda keeps its value with applications of the lambdas of `quotDivLams` in the places of
its divisions**, in the graph that the constraints of the input are read with, where the variables `Γ` that
it captures have values that the query has the lowerings of. -/
theorem quotDivs_up {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) (hO : O.Sound) {Γ : Id → Option (Expr × LK)} {vs vars : List Binding} {B0 : Int}
    (hE : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) B0 Γ
      (.Env [] vs) (.Env [] vars) (linkCT O (linkCd O R.program) R L)) {xs : List Id} {us : List Value}
    {bs : List Binding} (hb : bind_all xs us = .Ok bs) {b : Expr} :
    UpIn (linkSrc E O R F) O R.program
      (FixedAt ((quotDivLams R L Γ xs).map Prod.snd) fun y => lookup_var (append_env bs vs) y) b
      (divApps ((quotDivLams R L Γ xs).map Prod.fst) ((quotDivLams R L Γ xs).map Prod.snd) b) := by
  have hprim : ∀ w, Inox.Encoded.IsPrim w = true → linkCap E O R F w = w := fun w hw => by
    cases w <;> simp only [Inox.Encoded.IsPrim, Bool.false_eq_true] at hw <;> rfl
  refine divApps_up hO (F := F) rfl (q := linkCap E O R F) hprim (fun _ => rfl) (fun q hq env hfix => ?_) b
  obtain ⟨q, hm, rfl⟩ := List.mem_map.mp hq
  obtain ⟨c, g, i, p, e, k, hlf, -, hla, hp, hΓ, hxs, hk, hld⟩ := quotDivLams_spec hm
  obtain ⟨tys, vars'⟩ := env
  obtain ⟨rfl, hfix⟩ := hfix
  have hy := hfix q.2 (List.mem_map_of_mem hm)
  obtain ⟨w, hw, hH, v, hv, -⟩ := hE _ _ _ hΓ
  replace hy : lookup_var vars' q.2 = .Ok w := by
    refine Eq.trans hy (Eq.trans ?_ hw)
    exact Inox.SameUpTo.lookup_append_bind xs us bs vs hb q.2 hxs
  obtain ⟨gg, -, hL⟩ := H.lifts c q.1.1 q.1.2 g (H.lf_some hlf)
  obtain ⟨-, -, j, -, hT⟩ := hL [v] vars' (by
    rw [hla]
    exact .cons ⟨w, by rw [hp]; exact hy, by rw [hp]; exact ⟨hk ▸ hH, hk ▸ hv⟩⟩ .nil)
  have hF := hT.1.2.1
  rw [hld, Option.getD_none, letsFn_nil hO] at hF
  rw [capture_map]
  exact hF

/-- **The applications of the code of a lambda whose equation `quotBodyOk` accepts run its body**, in
the graph of the query of an input with quotients: the code of `q` is one that the dispatcher `h` takes
for the closure of the lambda in the environment `vs`, whose values the values of the variables `Γ` are
lowered to. -/
theorem quotCode_runs {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F)
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {M : SmtModel}
    {q : LamCode} {c1 h : Id} {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)}
    (he : quotBodyOk R r L es q.eq h ps b Γ = true) {b0 : Expr}
    (hl : (L.lc.lookup c1 <|> L.lf.lookup c1) = some (ps, b0, h))
    (hb0 : b = letsE ((L.ld.lookup c1).getD []) b0) {vs vars : List Binding}
    (hEnv : EnvTy (dataOf r) q.ctx (.Env [] vars)) {B0 : Int}
    (hE : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) B0 Γ
      (.Env [] vs) (.Env [] vars) (linkCT O (linkCd O R.program) R L))
    (hkd0 : CapKinds R L c1 vs) (hcap : CapturesOk E O R L F (L.capCtx R c1) ps b vs) {j : Int}
    (hj : TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) h j (letsFn O R.program ((L.ld.lookup c1).getD []) ps b0
        (vs.map (mapBind (linkCap E O R F)))))
    (hcode : __smtx_model_eval M q.code = .Numeral j) :
    q.RunsIn (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M [] vars := by
  have := H.applies
  have := H.selects
  unfold quotBodyOk at he
  split at he
  swap
  · cases he
  next c xs ks k hpar hap =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hname, hnd⟩, hret⟩, hkd⟩, hlow⟩ := he
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  -- the function value is the code of the closure
  obtain ⟨i, rfl⟩ : ∃ i, f = .IntV i := by
    cases f <;> simp [HasV] at hf
    exact ⟨_, rfl⟩
  have hi : i = j := by
    rw [hcode] at hfc
    simpa [trV] using hfc
  subst hi
  have haT : HasV (dataOf r) a (sigOf q.eq).ret := by
    rw [show (sigOf q.eq).ret = s.ret from hh.ret.symm]
    exact Inox.Rules.sres_hasV hO hty hS hP hh.mem
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  have hsn : s.name = h := hh.name.trans hname
  -- the graph answers the application
  obtain ⟨gg, hgg⟩ : ∃ gg, linkGraph E O R r L Q es F h = some gg := H.answers h _ hap
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rw [fcall_graph (hsn ▸ hgg) hn] at hres
        exact hres
    · cases he
      rw [fapplyA_other (by intros; simp)] at hres
      cases hres
  obtain ⟨us, u, hus, hvks, hu, hua, hlen, hbody⟩ := H.lamRuns c1 ps b0 h hl ks k hap (by
    cases hc : L.clsDisp R h
    · exact .inl rfl
    · simp only [hc, Bool.true_and, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hkd
      rcases hkd with hkd | hkd
      · exact .inr (.inl hkd.1.1)
      · exact .inr (.inr hkd.2)) vs hkd0 (hb0 ▸ hcap) i hj gg hgg ws a hans
  rw [← hb0] at hbody
  -- the body has a value there, which is lowered to that of the body of the equation
  obtain ⟨b1, hb1⟩ := bind_all_ok (ids := param_ids ps) (vs := us) (by rw [param_ids_length, hlen])
  obtain ⟨b2, hb2⟩ := bind_all_ok (ids := xs0.map Prod.fst) (vs := ws) (by simpa using hws.length_eq.symm)
  obtain ⟨m, u2, hev, hveq⟩ := hbody b1 [] (sort_bindings (trim_vars (.Lambda ps b) [] vs)) hb1 (by simp only [capture])
  have hEc : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) B0
      (quotCapCtx Γ ps b (xs0.map Prod.fst))
      (.Env [] (sort_bindings (trim_vars (.Lambda ps b) [] vs))) (.Env [] vars)
      (linkCT O (linkCd O R.program) R L) := by
    intro z e' k' hz
    obtain ⟨hoc, hctx, -⟩ := quotCapCtx_spec hz
    obtain ⟨v, h1, h2⟩ := hE z _ _ hctx
    exact ⟨v, (Inox.Canon.lookup_sort_trim hoc vs).trans h1, h2⟩
  have hE' := envOk_lamBodyS hEc (ps := param_ids ps) (ys := xs0.map Prod.fst)
    (fun z e' k' _ hz => (quotCapCtx_spec hz).2.2) hnd hus hvks hb1 hb2
  -- so has the one with applications of lambdas in the places of divisions
  obtain ⟨b0, hb0, hlow⟩ := List.any_eq_true.mp hlow
  obtain ⟨m, hev⟩ : ∃ m, feval (linkSrc E O R F) O R.program m
      (.Env [] (append_env b1 (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) b0 = .Ok u2 := by
    rcases List.mem_cons.mp hb0 with rfl | hb0
    · exact ⟨m, hev⟩
    split at hb0
    · cases hb0
    cases List.mem_singleton.mp hb0
    exact quotDivs_up H hO hEc hb1 m _ _ ⟨rfl, fun _ _ => rfl⟩ hev
  obtain ⟨hu2, v', B', hv', hB'⟩ := (lamLowersB_sound hlow).elim
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h hE' rfl hev)
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h (envOk_sbvView hE') rfl hev)
  have hDk := dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  have hvT : HasV (dataOf r) v' (sigOf q.eq).ret :=
    (ev hO hty hS hP.data (call_ty' hO hty hS hP B') hh.body _ v'
      (envTy_bounds hEnv hws hb2) (hB' _ (Int.le_refl _))).1
  refine ⟨ws, b2, B', v', ⟨hws, rfl, hb2⟩, hB' _ (Int.le_refl _), ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hkd
  rcases hkd with hkd | ⟨⟨hrk, hkeys⟩, -⟩
  · rcases hveq with ⟨hf, -⟩ | ⟨-, rfl⟩
    · rw [hkd.2] at hf; cases hf
    · rcases hkd.1.2 with hk | hk
      · rw [vk_cls_unique H.clsData H.codeOne hk hu hua hv' haT hvT]
      · refine (H.holdOne _ _ _ hap hkd.1.1.1 hk.1 hu hua hv' haT hvT (hk.2.symm.imp id fun h => ?_)).symm
        split at h
        · exact ⟨_, rfl⟩
        · cases h
  · rcases hveq with ⟨-, hveq⟩ | ⟨-, rfl⟩
    · exact (lowered_same H.hyps hkeys hrk hu hu2 hua hv' hveq (eqTy_of_check hDk hret) haT hvT).symm
    · exact (lowered_unique H.hyps hkeys hrk hu hua hv' (eqTy_of_check hDk hret) haT hvT).symm

/-- The code `-1` has no applications in the graph of the query. -/
theorem dead_sres {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) {h : Id} {ks : List LK} {k : LK} (hap : (L.sig R).apps h = some (ks, k))
    {s : Sig} (hsn : s.name = h) {f : Value} (hf : HasV (dataOf r) f .IntegerType)
    (hfc : trV (dataOf r) f = .Numeral (-1)) {n : Int} {ws : List Value} {a : Value} :
    ¬ SRes (linkGraph E O R r L Q es F) O (linkProgram R r L) n s (f :: ws) a := by
  intro hres
  obtain ⟨i, rfl⟩ : ∃ i, f = .IntV i := by
    cases f <;> simp [HasV] at hf
    exact ⟨_, rfl⟩
  have hi : i = -1 := by simpa [trV] using hfc
  subst hi
  obtain ⟨gg, hgg⟩ : ∃ gg, linkGraph E O R r L Q es F h = some gg := H.answers h _ hap
  rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
  · by_cases hn : n ≤ 0
    · rw [fcall_zero hn] at hres; cases hres
    · rw [fcall_graph (hsn ▸ hgg) hn] at hres
      exact H.dead h ks k hap gg hgg _ _ hres
  · cases he
    rw [fapplyA_other (by intros; simp)] at hres
    cases hres

/-- A lambda with the code `-1` runs, as it has no applications. -/
theorem quotCode_dead {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) {M : SmtModel} {q : LamCode} {h : Id} {ps : List Param} {b : Expr}
    {Γ : Id → Option (Expr × LK)} (he : quotBodyOk R r L es q.eq h ps b Γ = true)
    (hcode : __smtx_model_eval M q.code = .Numeral (-1)) {vars : List Binding} :
    q.RunsIn (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M [] vars := by
  unfold quotBodyOk at he
  split at he
  swap
  · cases he
  next c xs ks k hpar hap =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hname, -⟩, -⟩, -⟩, -⟩ := he
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  exact (dead_sres H hap (hh.name.trans hname) hf (hfc.trans hcode) hres).elim

/-- **The applications of a lambda that `quotLamOk` accepts run its body**, in the graph of the query
of an input with quotients. -/
theorem quotLam_runs {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {e : Equation} (he : quotLamOk R r L es e = true)
    {q : LamCode} (hq : lamCode? (dataOf r) (queryVars r) (.Boolean true) e = some q) :
    q.Runs (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M := by
  unfold quotLamOk at he
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c xs hpar =>
  rw [hpar] at hq
  cases hq
  split at he
  swap
  · cases he
  next ps b h hlc =>
  simp only [Bool.and_eq_true] at he
  obtain ⟨hc, he⟩ := he
  replace hc : (queryVars r).lookup c = some .IntegerType := by
    split at hc
    · assumption
    · cases hc
  obtain ⟨bs, bs1, hb1, hE, -, hlam⟩ := H.vars
  cases hb1.symm.trans hbs
  obtain ⟨-, hld, hkd, hcap, j, hcj, hj, -⟩ := hlam.1 c ps b h hlc
  intro _
  refine ⟨[], bs', ⟨hEnv, fun z T hz => ?_⟩, quotCode_runs H.toQuotBase hO hTW hty hsrc hS hP he
    (c1 := c) (by rw [hlc]; rfl) (by rw [hld]; rfl) hEnv hE hkd hcap
    (by rw [hld, Option.getD_none, letsFn_nil hO]; exact hj) (hV c _ hc _ hcj)⟩
  obtain ⟨v, hv⟩ := Inox.Joined.bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
  exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩

/-- **The call of the function that a lambda of the body of a function is lifted to has the value of a
code of the closure of the lambda**, in the values `wf` of the variables that it captures, where the terms
of its arguments have the values `f` that these are lowered to. -/
theorem quotCall_spec {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) {M : SmtModel}
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) (hsp : s.prop = false) {ps : List Param} {b : Expr} {g : Id}
    (hlf : L.lf.lookup s.name = some (ps, b, g)) {α : Type} {as : List α} {src : α → Id}
    {ty : α → Ty} {tm : α → SmtTerm} {f wf : α → Value}
    (hsrc : (lamCaps L s.name).map Prod.fst = as.map src)
    (hst : s.params.map Prod.snd = as.map ty) (hn : (as.map src).Nodup)
    (hf : ∀ a ∈ as, HasV (dataOf r) (f a) (ty a))
    (hfe : ∀ a ∈ as, __smtx_model_eval M (tm a) = trV (dataOf r) (f a))
    (hwf : ∀ a ∈ as, LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R)
      (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F) s.name (src a) (wf a) (f a)) :
    (∀ a ∈ as, lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) (src a) = .Ok (wf a)) ∧
    CapKinds R L s.name (Inox.Classes.zipBind (as.map src) (as.map wf)) ∧
    CapturesOk E O R L F (L.capCtx R s.name) ps (letsE ((L.ld.lookup s.name).getD []) b)
      (Inox.Classes.zipBind (as.map src) (as.map wf)) ∧
    ∃ j, TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) g j (letsFn O R.program ((L.ld.lookup s.name).getD []) ps b
          ((Inox.Classes.zipBind (as.map src) (as.map wf)).map (mapBind (linkCap E O R F)))) ∧
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (as.map tm)) =
        .Numeral j ∧
      List.Forall₂ (fun p w' => ∃ w, lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) p.1 = .Ok w ∧
        LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
          (quotVals E O R L es F) s.name p.1 w w') ((L.la.lookup s.name).getD []) (as.map f) ∧
      -- and for its closure in any other values that are lowered to the same ones
      ∀ vs, List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
          (quotVals E O R L es F) s.name p.1 w w') ((L.la.lookup s.name).getD []) (as.map f) →
        CapturesOk E O R L F (L.capCtx R s.name) ps (letsE ((L.ld.lookup s.name).getD []) b) vs ∧
        TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
          (quotVals E O R L es F) g j (letsFn O R.program ((L.ld.lookup s.name).getD []) ps b
            (vs.map (mapBind (linkCap E O R F)))) := by
  have hb : ∀ a ∈ as,
      lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) (src a) = .Ok (wf a) := by
    intro a ha
    obtain ⟨w, h1, rfl⟩ := exists_of_forall₂ (lookups_zipBind src hn
      (Inox.Joined.forall₂_of_map (P := fun a v => v = wf a) wf as fun _ _ => rfl)) a ha
    exact h1
  obtain ⟨gg, hgg, hL⟩ := H.lifts _ ps b g (H.lf_some hlf)
  have hargs : List.Forall₂ (fun x v => ∃ w,
      lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) x = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) s.name x w v) (as.map src) (as.map f) :=
    List.forall₂_map_left_iff.mpr (Inox.Joined.forall₂_of_map f as fun a ha =>
      ⟨wf a, hb a ha, hwf a ha⟩)
  have hlow := List.forall₂_map_left_iff.mp
    (Eq.subst (motive := fun l => List.Forall₂ _ l (as.map f)) hsrc.symm hargs)
  obtain ⟨hkd, hcap, j, hgv, hj⟩ := hL _ _ hlow
  have hvs : List.Forall₂ (HasV (dataOf r)) (as.map f) (s.params.map Prod.snd) := by
    rw [hst]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr hf))
  have hsr : SRes (linkGraph E O R r L Q es F) O (linkProgram R r L) 1 s (as.map f) (.IntV j) := .inl ⟨hsp, by
    rw [Inox.Bridge.fcall_graph hgg (by decide)]
    exact hgv⟩
  have hfe' : (as.map tm).map (__smtx_model_eval M) = (as.map f).map (trV (dataOf r)) := by
    simp only [List.map_map]
    exact List.map_congr_left hfe
  refine ⟨hb, hkd, hcap, j, hj, ?_, hlow, fun vs hvs => ?_⟩
  · rw [eval_spine _ _ _ rfl, hfe', Inox.Rules.eval_of_sres hcalls hs hvs hsr]
    rfl
  · obtain ⟨-, hcap', j', hgv', hj'⟩ := hL _ vs hvs
    cases hgv.symm.trans hgv'
    exact ⟨hcap', hj'⟩

omit [FunTyping] [ByResults] in
/-- Lets around a lambda give a closure where they have values. -/
theorem eval_letsE_clo {O : Oracle} {P : Program} {g : Bool} {ps : List Param} {b : Expr} :
    ∀ {ds : List (Id × Expr)} {n : Int} {env : Env} {v : Value},
      eval O P g n env (letsE ds (.Lambda ps b)) = .Ok v → ∃ ps' b' e, v = .ClosureV ps' b' e
  | [], _, _, _, h => by
    simp only [letsE, List.foldr_nil, eval, Result.Ok.injEq] at h
    exact ⟨_, _, _, h.symm⟩
  | (x, a) :: ds, n, env, v, h => by
    simp only [letsE, List.foldr_cons, eval] at h
    split at h
    · exact eval_letsE_clo (ds := ds) h
    all_goals cases h

omit [FunTyping] [ByResults] in
/-- The function value of a lambda with lets around it is a closure. -/
theorem letsFn_clo {O : Oracle} {P : Program} {ds : List (Id × Expr)} {ps : List Param} {b : Expr}
    {vs : List Binding} : ∃ ps' b' e, letsFn O P ds ps b vs = .ClosureV ps' b' e := by
  unfold letsFn
  split
  · next h => exact eval_letsE_clo (Classical.choose_spec (Classical.choose_spec h))
  · exact ⟨_, _, _, rfl⟩

omit [FunTyping] in
/-- A code that a dispatcher takes for a function value is what the value is lowered to. -/
theorem takesCode_low {E : Bool → Id → Bool} {es : List Id} {F : Value → Prop} {g : Id} {j : Int}
    {ps : List Param} {b : Expr} {env : Env}
    (h : TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) g j (.ClosureV ps b env)) :
    Has (L.sig R).kinds (quotVals E O R L es F) (.code g) (.ClosureV ps b env) ∧
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) (.code g) (.ClosureV ps b env)
        (.IntV j) (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨h1, B, h2, h3⟩ := h
  exact ⟨.code h1, Inox.Lowered.vk_code_of h2 h3⟩

omit [FunTyping] [ByResults] in
theorem lookup_some_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {l : List (α × β)} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, h => by simp at h
  | (x, y) :: l, b, h => by
    by_cases hx : a = x
    · subst hx
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact .head _
    · unfold List.lookup at h
      rw [beq_false_of_ne hx] at h
      exact .tail _ (lookup_some_mem h)

omit [FunTyping] in
/-- The constructions of the datatypes of `plainPairsB` are values of the input as they are. -/
theorem plainPairs_dir {E : Bool → Id → Bool} {es : List Id} {F : Value → Prop} {A : List (Id × Id)}
    (h : plainPairsB R L es A = true) {p : Id × Id} (hp : p ∈ A) {c : Id} {tps : List Ty} {ks : List LK}
    (hc : (L.sig R).cmap.kinds c tps = some (p.1, ks)) (vs : List Value) :
    (linkCodes E O R.program (linkCd O R.program)).rep c tps vs = vs ∧
      (quotVals E O R L es F).data (.ADTV c tps vs) := by
  simp only [plainPairsB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨hT, hκ⟩ := h p hp
  have hc' : L.ctorKinds R c tps = some (p.1, ks) := hc
  refine ⟨?_, fun c' tps' vs' s ks' he hk hs => ?_⟩
  · unfold Link.ctorKinds at hc'
    dsimp only at hc'
    split at hc'
    swap
    · cases hc'
    split at hc'
    swap
    · cases hc'
    next hif =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc'
    obtain ⟨hi, -⟩ := hc'
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hif
    obtain ⟨⟨⟨x, hx⟩, -⟩, -⟩ := hif
    rw [hi] at hx
    have := hκ _ (lookup_some_mem hx)
    simp only [not_true_eq_false, false_or] at this
    exact linkCodes_own this tps vs
  · cases he
    have : L.ctorKinds R c tps = some (s, ks') := hk
    rw [hc'] at this
    cases this
    rw [hT] at hs
    cases hs

/-- A term that `quotCapB` accepts has the value of a value of its type, which one of the input of the
kind `k` is lowered to. -/
theorem quotCap_spec {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hqt : quotTypesCheck R L es = true)
    (hty : LogosTyping) (hD : dataCheck (dataOf r) = true) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {Δ : List (SmtTerm × SmtTerm)}
    (hΔ : ∀ d ∈ Δ, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) :
    ∀ {n : Nat} {k : LK} {T : Ty} {u : SmtTerm}, quotCapB R r L es Δ n k T u = true →
    ∃ v w, HasV (dataOf r) v T ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
      Has (L.sig R).kinds (quotVals E O R L es F) k w ∧
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k w v
        (linkCT O (linkCd O R.program) R L)
  | 0, _, _, _, h => by simp [quotCapB] at h
  | n + 1, k, T, u, h0 => by
    unfold quotCapB at h0
    rcases Bool.or_eq_true_iff.mp h0 with h | h0
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · unfold capSynB at h
        split at h
        swap
        · cases h
        next k' T' hs =>
        simp only [Bool.and_eq_true] at h
        cases LK.eqB_eq _ _ h.1
        cases tyBeq_eq _ _ h.2
        exact capSyn_spec H hD hbs hEnv hV hs
      · unfold capStructB at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · split at h
          swap
          · cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact capIte_spec (eval_bool hty hw h.1.1)
            (quotCap_spec H hO hTW hqt hty hD hbs hEnv hw hcalls hV hΔ h.1.2)
            (quotCap_spec H hO hTW hqt hty hD hbs hEnv hw hcalls hV hΔ h.2)
        · split at h
          swap
          · cases h
          split at h
          swap
          · cases h
          next d hd =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          exact capTuple_spec hD hd h.1.1.1 h.1.1.2 h.1.2 fun a ha =>
            quotCap_spec H hO hTW hqt hty hD hbs hEnv hw hcalls hV hΔ (h.2 a ha)
    simp only [Bool.or_eq_true (_ || _), Bool.or_eq_true] at h0
    rcases h0 with (h | h) | h
    · split at h
      · next g =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hT, h⟩ := h
        obtain rfl : T = .IntegerType := by
          split at hT
          · rfl
          · cases hT
        simp only [quotCapCodeB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
        obtain ⟨z, -, ⟨rfl, hz⟩, h⟩ := h
        replace hz : (queryVars r).lookup z.1 = some .IntegerType := by
          split at hz
          · assumption
          · cases hz
        obtain ⟨bs, bs1, hb1, hE, -, hlam⟩ := H.vars
        cases hb1.symm.trans hbs
        rcases h with h | h
        · split at h
          swap
          · cases h
          split at h
          swap
          · cases h
          next hctx =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w, -, hH, v, hv, hev⟩ := hE _ _ _ hctx
          have h1 := hev 1 (by decide)
          rw [fevalA] at h1
          exact ⟨v, w, hEnv _ _ hz v h1, hV _ _ hz v h1, hH, hv⟩
        · split at h
          swap
          · cases h
          next ps b g' hlc =>
          simp only [beq_iff_eq] at h
          subst h
          obtain ⟨-, -, -, -, j, hj1, hj2, -⟩ := hlam.1 _ _ _ _ hlc
          obtain ⟨a1, a2⟩ := takesCode_low hj2
          exact ⟨_, _, hEnv _ _ hz _ hj1, hV _ _ hz _ hj1, a1, a2⟩
      · next k _ =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
        obtain ⟨h, hk⟩ := h
        obtain ⟨v, hv, he⟩ := capVal_spec hty hD hw hEnv hV (fun x T hx =>
          Inox.Joined.bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hx))) h
        rcases hk with ((⟨hkp, hbk⟩ | hk) | ⟨hk, hpp⟩) | hk
        rotate_left
        · obtain ⟨w, hw1, hw2⟩ := collId_val (K := (L.sig R).cmap) (Cd := quotVals E O R L es F)
            (C := linkCodes E O R.program (linkCd O R.program)) (CT := linkCT O (linkCd O R.program) R L)
            hO (P := R.program) (fun _ h => h) hk hv
          exact ⟨v, w, hv, he, hw1, hw2⟩
        · obtain ⟨ws, hws, hwv⟩ := lamArgs_back (K := (L.sig R).cmap) (Cd := quotVals E O R L es F)
            (C := linkCodes E O R.program (linkCd O R.program)) (CT := linkCT O (linkCd O R.program) R L) hk
            (fun p hp c tps ks' hc vs => plainPairs_dir hpp hp hc vs) (.cons hv .nil)
          cases hws with
          | tupleCons hw1 hw2 =>
            simp only [VKs] at hwv
            exact ⟨v, _, hv, he, hw1, hwv.1⟩
        · simp only [flatCapB, Bool.and_eq_true, List.all_eq_true] at hk
          obtain ⟨⟨⟨⟨hW, hk1⟩, hk2⟩, hk3⟩, hT⟩ := hk
          cases tyBeq_eq _ _ hT
          obtain ⟨w, -, hw1, hw2, -⟩ := flat_up hO hTW hqt H.toQuotBase (fun s hs => by simpa using hW s hs)
            hk1 hk2 (List.all_eq_true.mpr hk3) hv
          exact ⟨v, w, hv, he, hw1, hw2⟩
        obtain ⟨ws, hws, hwv⟩ := back_vals (K := (L.sig R).cmap) (Cd := quotVals E O R L es F)
          (C := linkCodes E O R.program (linkCd O R.program)) (CT := linkCT O (linkCd O R.program) R L)
          (A := []) (cs := []) (D := dataOf r)
          (fun p hp => absurd hp List.not_mem_nil) rfl [v] hbk (hasVs_iff.mpr (.cons hv .nil))
        cases hws with
        | tupleCons hw1 hw2 =>
          simp only [VKs] at hwv
          exact ⟨v, _, hv, he, hw1, hwv.1⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨d, hd, ⟨rfl, hv⟩, h⟩ := h
      rw [eval_eq_true_eq (hΔ d hd) (Inox.Rules.ne_regLan_of_valueSortB hty hw hv)]
      exact quotCap_spec H hO hTW hqt hty hD hbs hEnv hw hcalls hV hΔ h
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨s, hs, ⟨⟨hsp, hsT, hT⟩, hu⟩, h⟩ := h
      cases tyBeq_eq _ _ hT
      split at h
      swap
      · cases h
      next ps b g hlf =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hk, hla⟩, hlu⟩, hnd⟩, hargs⟩ := h
      cases LK.eqB_eq _ _ hk
      generalize hl : (smtArgs u).zip ((lamCaps L s.name).zip s.params) = l at hargs
      have hl1 : l.map (·.1) = smtArgs u := by
        rw [← hl]; exact List.map_fst_zip (by simp; omega)
      have hl2 : l.map (·.2) = (lamCaps L s.name).zip s.params := by
        rw [← hl]; exact List.map_snd_zip (by simp; omega)
      have hsrc : (lamCaps L s.name).map Prod.fst = l.map (·.2.1.1) := by
        rw [show l.map (·.2.1.1) = ((l.map (·.2)).map (·.1)).map (·.1) by
          simp only [List.map_map]; rfl, hl2, List.map_fst_zip (by omega)]
      have hst : s.params.map Prod.snd = l.map (·.2.2.2) := by
        rw [show l.map (·.2.2.2) = ((l.map (·.2)).map (·.2)).map (·.2) by
          simp only [List.map_map]; rfl, hl2, List.map_snd_zip (by omega)]
      have : Nonempty Value := ⟨.UnitV⟩
      have hv := fun a ha => quotCap_spec H hO hTW hqt hty hD hbs hEnv hw hcalls hV hΔ (hargs a ha)
      choose! q w hq hqe hwh hwk using hv
      obtain ⟨-, -, -, j, hj, hve, -⟩ := quotCall_spec H.toQuotBase hcalls hs hsp hlf hsrc hst (hsrc ▸ hnd) hq hqe
        fun a ha => ⟨hwh a ha, hwk a ha⟩
      obtain ⟨_, _, _, he⟩ := letsFn_clo (O := O) (P := R.program) (ds := (L.ld.lookup s.name).getD [])
        (ps := ps) (b := b) (vs := (Inox.Classes.zipBind (l.map (·.2.1.1)) (l.map w)).map (mapBind (linkCap E O R F)))
      rw [he] at hj
      obtain ⟨a1, a2⟩ := takesCode_low hj
      exact ⟨.IntV j, _, trivial, by rw [hu, ← hl1, hve]; rfl, a1, a2⟩

omit [FunTyping] [ByResults] in
/-- The values that `f` gives the distinct `as`, where these are related to the values `bs`. -/
theorem forall₂_fun {α β : Type} [Nonempty β] {S : α → β → Prop} : ∀ {as : List α} {bs : List β}, as.Nodup →
    List.Forall₂ S as bs → ∃ f : α → β, bs = as.map f ∧ ∀ a ∈ as, S a (f a)
  | [], _, _, .nil => ⟨fun _ => Classical.arbitrary β, rfl, by simp⟩
  | a :: as, b :: bs, hn, .cons h hs => by
    classical
    obtain ⟨hna, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨f, rfl, hf⟩ := forall₂_fun hn hs
    have he : ∀ x ∈ as, (if x = a then b else f x) = f x := fun x hx => ite_eq_right fun (e : x = a) => hna (e ▸ hx)
    refine ⟨fun x => if x = a then b else f x, ?_, fun x hx => ?_⟩
    · simp only [List.map_cons, ite_true, List.cons.injEq, true_and]
      exact List.map_congr_left fun x hx => (he x hx).symm
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa using h
      · simpa only [he x hx] using hf x hx

/-- The values of the terms of what a lambda captures, in the environment of its body. -/
theorem capEnv_ok {M : SmtModel} {l : LiftLam} (hni : (l.caps.map LiftCap.id).Nodup) {f : LiftCap → Value}
    (hf : ∀ p ∈ l.caps, HasV (dataOf r) (f p) p.ty) (hfe : ∀ p ∈ l.caps, __smtx_model_eval M p.tm = trV (dataOf r) (f p)) :
    (l.code (dataOf r) []).EnvOk (dataOf r) M [] (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f)) ∧
      ∀ p ∈ l.caps, lookup_var (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f)) p.id = .Ok (f p) := by
  have hbQ := lookups_zipBind LiftCap.id hni (Inox.Joined.forall₂_of_map (P := fun p v => v = f p) f l.caps
    fun _ _ => rfl)
  replace hbQ : ∀ p ∈ l.caps, lookup_var (Inox.Classes.zipBind (l.caps.map LiftCap.id)
      (l.caps.map f)) p.id = .Ok (f p) := fun p hp => by
    obtain ⟨v, h1, rfl⟩ := exists_of_forall₂ hbQ p hp
    exact h1
  have hlkc : ∀ z T, (l.caps.map fun p => (p.id, p.ty)).lookup z = some T →
      ∃ p ∈ l.caps, p.id = z ∧ p.ty = T := fun z T hz => by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup hz)
    cases he
    exact ⟨p, hp, rfl, rfl⟩
  have hEt : EnvTy (dataOf r) (l.code (dataOf r) []).ctx
      (.Env [] (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f))) := by
    intro z T hz v hv
    obtain ⟨p, hp, rfl, rfl⟩ := hlkc z T (by simpa [LiftLam.code] using hz)
    simp only [env_vars] at hv
    rw [hbQ p hp] at hv
    cases hv
    exact hf p hp
  refine ⟨⟨hEt, fun z T hz => ?_⟩, hbQ⟩
  obtain ⟨p, hp, rfl, rfl⟩ := hlkc z T (by simpa [LiftLam.code] using hz)
  refine ⟨f p, hbQ p hp, ?_⟩
  have h1 : (l.code (dataOf r) []).caps.lookup p.id = some (p.ty, p.tm) :=
    Inox.Joined.lookup_nodup (p := (p.id, p.ty, p.tm))
      (by simpa only [LiftLam.code, List.map_map, Function.comp_def] using hni)
      (List.mem_map_of_mem (f := fun p : LiftCap => (p.id, p.ty, p.tm)) hp)
  simp only [LamCode.term, h1]
  exact hfe p hp

/-- The call of the function that a lambda is lifted to has the value `-1` where its arguments, which have the
values `f`, are of no values of the input. -/
theorem quotCall_dead {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) (hS : SigOk (dataOf r) (sigsR r)) {M : SmtModel}
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) (hsp : s.prop = false) {ps : List Param} {b : Expr} {g : Id}
    (hlf : L.lf.lookup s.name = some (ps, b, g)) {α : Type} {as : List α} {src : α → Id}
    {ty : α → Ty} {tm : α → SmtTerm} {f : α → Value}
    (hsrc : (lamCaps L s.name).map Prod.fst = as.map src)
    (hst : s.params.map Prod.snd = as.map ty) (hn : (as.map src).Nodup)
    (hf : ∀ a ∈ as, HasV (dataOf r) (f a) (ty a))
    (hfe : ∀ a ∈ as, __smtx_model_eval M (tm a) = trV (dataOf r) (f a))
    (hno : ¬ ∃ f' wf : α → Value, ∀ a ∈ as, HasV (dataOf r) (f' a) (ty a) ∧
      trV (dataOf r) (f' a) = trV (dataOf r) (f a) ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) s.name (src a) (wf a) (f' a)) :
    __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (as.map tm)) = .Numeral (-1) := by
  have : Nonempty Value := ⟨.UnitV⟩
  obtain ⟨hsg, -, -, -, -, -, heq, -⟩ := lfCheck_spec ((lamsClosed_spec H.lamsClosed).2.1 _ (Inox.Lowered.mem_of_lookup hlf)).1
  have hfree : s ∈ freeSigs r := by
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (heq e he rfl).elim
    · exact h
  obtain ⟨-, -, -, hqa, hfo⟩ := hsg s hfree rfl
  have hvs : List.Forall₂ (HasV (dataOf r)) (as.map f) (s.params.map Prod.snd) := by
    rw [hst]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr hf))
  obtain ⟨gg, hgg, hL⟩ := H.liftsDead _ ps b g hlf
  have hgv := hL _ ⟨s, hfree, rfl, hvs⟩ (by
    rintro ⟨us, vs, ⟨s2, hs2, hn2, hty2⟩, hc, hlow⟩
    obtain rfl : s2 = s := List.inj_on_of_nodup_map hS.nodup (List.mem_append_right _ hs2) hs hn2
    -- the arguments as a function of what is captured
    have h1 : List.Forall₂ (fun x v => ∃ w, lookup_var vs x = .Ok w ∧
        LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
          (quotVals E O R L es F) s2.name x w v) (as.map src) us :=
      Eq.subst (motive := fun l => List.Forall₂ _ l us) hsrc (List.forall₂_map_left_iff.mpr hlow)
    obtain ⟨f', rfl, hf'⟩ := forall₂_fun (List.Nodup.of_map _ hn) (List.forall₂_map_left_iff.mp h1)
    choose! wf hwf using hf'
    rw [hst] at hty2
    have hty' := List.forall₂_same.mp (List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp hty2))
    refine hno ⟨f', wf, fun a ha => ⟨hty' a ha, ?_, (hwf a ha).2⟩⟩
    have hqf : qArgF (dataOf r) (foDatas (dataOf r)) (ty a) = true := by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp (hst.symm ▸ List.mem_map_of_mem (f := ty) ha)
      exact he ▸ hqa p hp
    obtain ⟨hq, hfin⟩ := qArgF_spec hqf
    refine (trV_canonD hS.data (hty' a ha) (hf a ha) (foV_qArg hS.data hfo _ _ hq (hty' a ha))
      (foV_qArg hS.data hfo _ _ hq (hf a ha)) (noFin_hasV hfin (hty' a ha)) (noFin_hasV hfin (hf a ha))).mpr ?_
    have : ∀ (l : List α), canonDs (l.map f') = canonDs (l.map f) → ∀ a ∈ l, canonD (f' a) = canonD (f a) := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        intro h a ha
        simp only [List.map_cons, canonDs, List.cons.injEq] at h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h.1
        · exact ih h.2 a ha
    exact this as hc a ha)
  have hsr : SRes (linkGraph E O R r L Q es F) O (linkProgram R r L) 1 s (as.map f) (.IntV (-1)) := .inl ⟨hsp, by
    rw [Inox.Bridge.fcall_graph hgg (by decide)]
    exact hgv⟩
  have hfe' : (as.map tm).map (__smtx_model_eval M) = (as.map f).map (trV (dataOf r)) := by
    simp only [List.map_map]
    exact List.map_congr_left hfe
  rw [eval_spine _ _ _ rfl, hfe', Inox.Rules.eval_of_sres hcalls hs hvs hsr]
  rfl

/-- The environment of a lambda that `quotLiftOk` accepts: the values `vars` of the terms of the variables that it
captures. These are the lowerings of values `vs` of the input, and the code of the lambda is one that its dispatcher
takes for its closure there, or the code is `-1`. -/
theorem quotLift_env {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hqt : quotTypesCheck R L es = true) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {l : LiftLam} (he : quotLiftOk R r L es l = true) :
    __smtx_model_eval M (l.code (dataOf r) []).guard = .Boolean true → ∃ ps b h vars,
      L.lf.lookup l.sig.name = some (ps, b, h) ∧
      (L.lc.lookup l.sig.name <|> L.lf.lookup l.sig.name) = some (ps, b, h) ∧
      quotBodyOk R r L es l.eq h ps (letsE ((L.ld.lookup l.sig.name).getD []) b)
        (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars) = true ∧
      (l.code (dataOf r) []).EnvOk (dataOf r) M [] vars ∧
      (__smtx_model_eval M (l.code (dataOf r) []).code = .Numeral (-1) ∨ ∃ vs,
        EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
          (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) 1
          (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars) (.Env [] vs) (.Env [] vars)
          (linkCT O (linkCd O R.program) R L) ∧
        CapKinds R L l.sig.name vs ∧
        CapturesOk E O R L F (L.capCtx R l.sig.name) ps (letsE ((L.ld.lookup l.sig.name).getD []) b) vs ∧
        ∃ j, TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
            (quotVals E O R L es F) h j (letsFn O R.program ((L.ld.lookup l.sig.name).getD []) ps b
              (vs.map (mapBind (linkCap E O R F)))) ∧
          __smtx_model_eval M (l.code (dataOf r) []).code = .Numeral j ∧
          -- the values of the query of the captured variables, whose closures all have this code
          ∃ ws, List.Forall₂ (fun p w' => ∀ z k, lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars p.1 =
                some (.Variable z, k) → k = (L.sig R).lamKind l.sig.name p.1 ∧ lookup_var vars z = .Ok w')
              ((L.la.lookup l.sig.name).getD []) ws ∧
            List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
              LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
                (quotVals E O R L es F) l.sig.name p.1 w w') ((L.la.lookup l.sig.name).getD []) ws ∧
            ∀ vs, List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
              LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
                (quotVals E O R L es F) l.sig.name p.1 w w') ((L.la.lookup l.sig.name).getD []) ws →
              CapturesOk E O R L F (L.capCtx R l.sig.name) ps (letsE ((L.ld.lookup l.sig.name).getD []) b) vs ∧
              TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
                (quotVals E O R L es F) h j (letsFn O R.program ((L.ld.lookup l.sig.name).getD []) ps b
                  (vs.map (mapBind (linkCap E O R F))))) := by
  unfold quotLiftOk at he
  split at he
  swap
  · cases he
  next ps b h hlf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at he
  obtain ⟨⟨⟨⟨⟨⟨hlc, hla⟩, hns⟩, hni⟩, hcaps⟩, hbody⟩, s, hs, ⟨⟨hsn, hsd⟩, hsp⟩, hst⟩ := he
  have hst := tysBeq_eq _ _ hst
  have hD : dataCheck (dataOf r) = true := by
    simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1
  replace hlc : (L.lc.lookup l.sig.name <|> L.lf.lookup l.sig.name) = some (ps, b, h) := by
    rw [hlc]; exact hlf
  intro hg
  -- the values of the captured variables in the query
  have : Nonempty Value := ⟨.UnitV⟩
  have hval : ∀ p ∈ l.caps, ∃ v, HasV (dataOf r) v p.ty ∧ __smtx_model_eval M p.tm = trV (dataOf r) v := by
    intro p hp
    rcases Bool.or_eq_true_iff.mp (hcaps p hp) with h | h
    · exact capVal_spec hty hD hw hEnv hV (fun x T hx =>
        Inox.Joined.bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hx))) h
    · obtain ⟨v, -, h1, h2, -⟩ := quotCap_spec H hO hTW hqt hty hD hbs hEnv hw hcalls hV (guard_defs hg).1 h
      exact ⟨v, h1, h2⟩
  choose! f0 hf0 hfe0 using hval
  by_cases hlow : ∃ f wf : LiftCap → Value, ∀ p ∈ l.caps, HasV (dataOf r) (f p) p.ty ∧
      trV (dataOf r) (f p) = trV (dataOf r) (f0 p) ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) s.name p.src (wf p) (f p)
  swap
  · have hcode := quotCall_dead H.toQuotBase hS hcalls hs hsp (hsn ▸ hlf) (hsn ▸ hla) hst hns hf0 hfe0 hlow
    rw [hsd, hsn] at hcode
    exact ⟨ps, b, h, _, hlf, hlc, hbody, (capEnv_ok hni hf0 hfe0).1, .inl hcode⟩
  -- they are lowerings of values of the input
  obtain ⟨f, wf, hlow⟩ := hlow
  have hf := fun p hp => (hlow p hp).1
  have hfe : ∀ p ∈ l.caps, __smtx_model_eval M p.tm = trV (dataOf r) (f p) := fun p hp =>
    (hfe0 p hp).trans (hlow p hp).2.1.symm
  obtain ⟨hbI, hkd, hcap, j, hj, hcode, hws, hall⟩ := quotCall_spec H.toQuotBase hcalls hs hsp (hsn ▸ hlf) (hsn ▸ hla) hst hns
    hf hfe fun p hp => (hlow p hp).2.2
  rw [hsd, hsn] at hcode
  obtain ⟨hEv0, hbQ⟩ := capEnv_ok (r := r) hni hf hfe
  have hEv : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) 1
      (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars)
      (.Env [] (Inox.Classes.zipBind (l.caps.map LiftCap.src) (l.caps.map wf)))
      (.Env [] (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f)))
      (linkCT O (linkCd O R.program) R L) := by
    refine envOk_caps (ws := l.caps.map f) (List.forall₂_map_left_iff.mpr
      (Inox.Joined.forall₂_of_map f l.caps fun p hp => ?_))
    obtain ⟨-, -, h1, h2⟩ := hlow p hp
    exact ⟨wf p, hbI p hp, hbQ p hp, hsn ▸ h1, hsn ▸ h2⟩
  refine ⟨ps, b, h, _, hlf, hlc, hbody, hEv0, .inr ⟨_, hEv, hsn ▸ hkd, hsn ▸ hcap, j, hsn ▸ hj, hcode, l.caps.map f,
    ?_, hsn ▸ hws, hsn ▸ hall⟩⟩
  have hF : List.Forall₂ (fun x w' => ∀ z k, lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars x =
      some (.Variable z, k) → k = (L.sig R).lamKind l.sig.name x ∧
        lookup_var (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f)) z = .Ok w')
      (l.caps.map LiftCap.src) (l.caps.map f) := by
    refine List.forall₂_map_left_iff.mpr (Inox.Joined.forall₂_of_map f l.caps fun p hp z k hz => ?_)
    have hl : l.vars.lookup p.src = some p.id := Inox.Joined.lookup_nodup (l := l.vars) (p := (p.src, p.id))
      (by simpa only [LiftLam.vars, List.map_map, Function.comp_def] using hns)
      (List.mem_map_of_mem (f := fun p : LiftCap => (p.src, p.id)) hp)
    simp only [lamCapCtx, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq, Expr.Variable.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨rfl, hbQ p hp⟩
  exact List.forall₂_map_left_iff.mp (Eq.subst (motive := fun l' => List.Forall₂ _ l' (l.caps.map f)) hla.symm hF)

/-- **The applications of a lambda that `quotLiftOk` accepts run its body**, in the graph of the query of
an input with quotients. -/
theorem quotLift_runs {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hqt : quotTypesCheck R L es = true) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {l : LiftLam} (he : quotLiftOk R r L es l = true) :
    (l.code (dataOf r) []).Runs (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M := by
  intro hg
  obtain ⟨ps, b, h, vars, -, hlc, hbody, hE, hcode | ⟨vs, hEv, hkd, hcap, j, hj, hcode, -⟩⟩ :=
    quotLift_env H hO hTW hqt hty hsrc hS hbs hEnv hw hcalls hV he hg
  · exact ⟨[], vars, hE, quotCode_dead H.toQuotBase hbody hcode⟩
  · exact ⟨[], vars, hE, quotCode_runs H.toQuotBase hO hTW hty hsrc hS hP hbody hlc rfl hE.ty hEv hkd hcap hj hcode⟩

/-- **The rules about lambdas hold of those of `quotLamTab`**, in the models of the query that have the
values of its variables. -/
theorem quotLamTab_means {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hqt : quotTypesCheck R L es = true) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hw : model_wf M) (hA : Agrees (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) (queryVars r)
      (.Env [] bs') M) :
    (quotLamTab R r L es).Means (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M where
  runs q hq := by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
      exact quotLam_runs H hO hTW hty hsrc hS hP hbs hEnv hA.2.1 (List.mem_filter.mp he).2 hq
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
      exact quotLift_runs H hO hTW hqt hty hsrc hS hP hbs hEnv hw hA.1 hA.2.1 (List.mem_filter.mp hl).2
  fails _ h := by cases h
  same _ _ _ _ h := by cases h

end

end Inox.Certify
