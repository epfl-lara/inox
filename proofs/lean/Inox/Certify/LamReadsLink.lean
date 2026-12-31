/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamReads
public import Inox.Certify.BuiltLink
public import Inox.Certify.QuotLams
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
# The lambdas of a link that read their arguments with any representation

The query names the lambdas of an input with quotients by codes (`quotLamTab`). A function value that the
query has a code for is congruent (`FnVal`): it has equal results on two members of a class, also where the
one is built from another representation. Its body, where the variables of its reads have these
representations, is that of the semantics, and where it calls no other function that reads a member of a
class (`heldSet`), it has the same value on the graph that the constraints are read with
(`held_graph`). So the lowering of the body has the value that the graph of the query answers the
application with (`quotLamReads_runs`), and the equations of `lamReadsWith` hold.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend Inox.Lowered
open Inox.Rules (LamCode)
open Inox.Quotient (ReadSel readRep readFn ArgRel ArgsRel CongruentT fnFreeT adtsCmpT cmpT cmpSorts Veq)

/-- The read of the parameter `x` of a lambda: the variable `z` that stands for its representation, the read
function `g` at `tps`, and the quotient `q` with the kind `k` of its representations, of the instance `sd` of a
datatype in the query. -/
structure ParamRead where
  z : Id
  x : Id
  g : Id
  tps : List Ty
  sd : Id
  q : ClassSig
  k : LK

/-- The read of the parameter `x` of the kind `k` among `calls`. -/
def paramRead (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id)
    (calls : List (Id × List Ty × Expr)) (x : Id) (k : LK) (i : Nat) : Option ParamRead :=
  match calls.find? fun c => exprBeq c.2.2 (.Variable x), k with
  | some (g, tps, _), .data sd => (readClass R r L Q es W g sd).map fun q =>
      { z := "read$" ++ toString i, x, g, tps, sd, q := q.1, k := q.2 }
  | _, _ => none

/-- The kind `k` of a parameter of a dispatcher is that of the values of the type `t`: function values of
another dispatcher, or values that the program compares and whose equality the query keeps. -/
def argKindOk (R : InputRead) (L : Link) (es : List Id) (t : Ty) (k : LK) : Bool :=
  match k with
  | .code g => (match t with | .FunctionType _ _ => true | _ => false) && tysEqB [t] [erase (L.dTy R g)]
  | k => repKind (typedInsts R L es).contains k && setTags L.srt (L.instTargs R) k &&
      repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k &&
      tysEqB [t] [Inox.Lowered.kindTy L.srt (L.instTargs R) k] && cmpT (cmpSorts R.program) false t

/-- The lambda of `q`, of the parameters `ps` and the body `b`, whose dispatcher is `h`, with the lowering of its
body with variables for the representations of its parameters, where `Γ` gives the variables that it captures. -/
def lamReadsOf (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) (q : LamCode) (h : Id)
    (ps : List Param) (b : Expr) (Γ : Id → Option (Expr × LK)) : Option LamReads :=
  match (sigOf q.eq).params, (L.sig R).apps h, erase (L.dTy R h) with
  | (_, .IntegerType) :: xs, some (ks, k), .FunctionType ts u =>
    let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
    let P := R.program
    let ids := param_ids ps
    let body := readBody Q.readFns Q.sels ids b
    let calls := paramReads Q.readFns Q.sels ids 1000 body
    let opts := ((ids.zip ks).zipIdx.map fun p => paramRead R r L Q es W calls p.1.1 p.1.2 p.2)
    let rds := opts.filterMap id
    let rs : NamedReads := rds.map fun rd => ((rd.z, .Variable rd.x, rd.g), rd.tps)
    let named := nameReads rs 1000 body
    let zs := rds.map (·.z)
    let Γb := quotCapCtx Γ ps b (zs ++ xs.map Prod.fst)
    let Γ' := lamBodyCtx Γb (zs ++ ids) (zs ++ xs.map Prod.fst) (rds.map (·.k) ++ ks)
    if rds.isEmpty then none else
    match lower (L.sig R) (fun _ _ => none) 1000 Γ' named with
    | some (e, _) =>
      if decide ((sigOf q.eq).name = h) && L.runsB R h ks k && decide (zs ++ xs.map Prod.fst).Nodup &&
          decide (zs ++ ids).Nodup && decide (ids.length = ks.length) && decide (xs.length = ks.length) &&
          decide (ts.length = ks.length) && (ts.zip ks).all (fun p => argKindOk R L es p.1 p.2) &&
          repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k &&
          fnFreeT u && adtsCmpT P u && eqTyCheck (dataOf r) (sigOf q.eq).ret &&
          (readNamed P rs named).any (SameBody.sameBody ids b) && rs.all (fun r => rs.all fun r' => !occurs_free r.1.1 (readTerm P r'.1.2.2 r'.2 r'.1.2.1)) &&
          heldE (heldIds R.funs R.ctors R.sorts) (heldSet R.funs R.ctors R.sorts) named &&
          lamLowersB (L.sig R) Γ' named e k then
        some { code := q
               zs := rds.map fun rd => (rd.z, kindLowTy (quotData (dataOf r) L) rd.k)
               reads := opts.map (·.map (·.q)), body := e }
      else none
    | none => none
  | _, _, _ => none

/-! ## The representations of the arguments -/

theorem selectField_ctor {P : Program} {sel k s c : Id} {T : Ty} {θ : List Ty} {x : Value}
    (h : lookup_ctor (Inox.Quotient.ctors P) c = .Ok (.Constructor k s [.Param sel T])) :
    selectField P (.ADTV c θ [x]) sel = .Ok x := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [Inox.Quotient.ctors] at h
  simp only [selectField, h, select_field, dite_true]

/-- The arguments `us` are constructions of the representations `ms`, where `opts` has reads. -/
inductive RawOf (P : Program) : List (Option ParamRead) → List Value → List Value → Prop
  | nil : RawOf P [] [] []
  | skip {o : List (Option ParamRead)} {u : Value} {us ms : List Value} : RawOf P o us ms →
      RawOf P (none :: o) (u :: us) ms
  | read {rd : ParamRead} {o : List (Option ParamRead)} {sel c f k s : Id} {T : Ty} {θ : List Ty} {m : Value}
      {us ms : List Value} : ReadSel P rd.g sel → sort_equality P c = some f →
      lookup_ctor (Inox.Quotient.ctors P) c = .Ok (.Constructor k s [.Param sel T]) → RawOf P o us ms →
      RawOf P (some rd :: o) (.ADTV c θ [m] :: us) (m :: ms)

/-- The reads of the parameters have the representations, in the semantics. -/
theorem rawOf_reads {O : Oracle} {P : Program} {tys : List TypeBinding} {bs : List Binding} {n : Int} (hn : 1 < n) :
    ∀ {o : List (Option ParamRead)} {us ms : List Value} {ids : List Id}, RawOf P o us ms →
    o.length = ids.length → (∀ p ∈ o.zip ids, ∀ rd, p.1 = some rd → rd.x = p.2) →
    (∀ p ∈ ids.zip us, lookup_var bs p.1 = .Ok p.2) →
    List.Forall₂ (fun (rd : ParamRead) m =>
      feval noGraph O P n (.Env tys bs) (readTerm P rd.g rd.tps (.Variable rd.x)) = .Ok m) (o.filterMap id) ms
  | [], _, _, _, .nil, _, _, _ => .nil
  | none :: o, _, _, x :: ids, .skip h, hl, hx, hb => by
    simp only [List.filterMap_cons, id_eq]
    exact rawOf_reads hn h (by simpa using hl) (fun p hp => hx p (.tail _ hp)) fun p hp => hb p (.tail _ hp)
  | some rd :: o, _, _, x :: ids, .read (c := c) (θ := θ) (m := m) h1 h2 h3 h, hl, hx, hb => by
    simp only [List.filterMap_cons, id_eq]
    refine .cons ?_ (rawOf_reads hn h (by simpa using hl) (fun p hp => hx p (.tail _ hp)) fun p hp =>
      hb p (.tail _ hp))
    have hv : feval noGraph O P n (.Env tys bs) (.Variable rd.x) = .Ok (.ADTV c θ [m]) := by
      rw [fevalA, hx (some rd, x) (.head _) rd rfl]
      exact hb _ (.head _)
    unfold readTerm
    rcases h1 with h1 | ⟨h1, rfl, -⟩
    · rw [Inox.Quotient.readB_eq, h1]
      simp only [Option.isSome_some, ↓reduceIte]
      rw [fevalA]
      simp only [feval_listA, hv]
      exact Inox.Quotient.call_readFn rfl h1 hn (readRep_ctor h2 h3)
    · rw [Inox.Quotient.readB_eq, h1]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [fevalA_select, hv]
      exact selectField_ctor (θ := θ) h3

/-- `body_readNamed`, where the reads have these values in any way. -/
theorem body_readNamed' {Gs : Graph} {O : Oracle} {P : Program} {n : Int} {tys : List TypeBinding} :
    ∀ {rs : NamedReads} {ls : List Value} {bs : List Binding} {e e' : Expr}, readNamed P rs e = some e' →
    (∀ r ∈ rs, ∀ r' ∈ rs, occurs_free r.1.1 (readTerm P r'.1.2.2 r'.2 r'.1.2.1) = false) →
    List.Forall₂ (fun r l => feval Gs O P n (.Env tys bs) (readTerm P r.1.2.2 r.2 r.1.2.1) = .Ok l) rs ls →
    ∀ {bl : List Binding}, bind_all (rs.map (·.1.1)) ls = .Ok bl →
      feval Gs O P n (.Env tys (bl ++ bs)) e = feval Gs O P n (.Env tys bs) e'
  | [], _, _, _, _, h, _, hr, _, hb => by
    cases hr
    cases h
    rw [List.map_nil, bind_all] at hb
    cases hb
    rfl
  | ((z, a, g), tps) :: rs, _, bs, e, e', h, ha, hr, bl, hb => by
    cases hr with
    | @cons _ l _ ls h1 h2 =>
    simp only [readNamed, Option.bind_eq_some_iff] at h
    obtain ⟨e1, he, h⟩ := h
    rw [List.map_cons, bind_all] at hb
    split at hb <;> cases hb
    next bl' hb' =>
    rw [← body_readNamed' h (fun r hr r' hr' => ha r (.tail _ hr) r' (.tail _ hr')) h2 hb']
    refine Inox.Simplified.subst_eval (env := .Env tys (bl' ++ bs)) ?_ 1000 e e1 he
    rw [feval_bind_apart (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact ha r (.tail _ hr) _ (.head _)) hb']
    exact h1

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- A member of the class that an argument is lowered to is the lowering of a representation `m`, and the
construction of `m` is equal to the argument, and lowered to the same value of the query. -/
theorem raw_up (H : QuotBase (cmpSorts R.program) O R r L Q es F) {W : List Id} {e : Id × List Ty × Id}
    {q : ClassSig} (he : classAt R r L Q es W e = some q) {s : Id} {k : LK}
    (hk : L.ctorKinds R e.1 e.2.1 = some (s, [k])) (hkeys : keysIn (L.sig R).eqSorts (.data s) = true)
    (hcs : repKind (comparedSorts es.contains (L.sig R).clSorts) (.data s) = true) {x a m' : Value}
    (hx : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) x)
    (hxa : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s)
      x a (linkCT O (linkCd O R.program) R L))
    (haT : HasV (dataOf r) a (.ADTType q.d []))
    (hm : HasV (dataOf r) (.ADTV q.c [] [m']) (.ADTType q.d []))
    (ha : ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q
      (.ADTV q.c [] [m']) a) :
    HasV (dataOf r) m' (kindLowTy (quotData (dataOf r) L) k) ∧ ∃ f m, sort_equality R.program e.1 = some f ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k m ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k m m'
        (linkCT O (linkCd O R.program) R L) ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) (.ADTV e.1 e.2.1 [m]) ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s)
        (.ADTV e.1 e.2.1 [m]) a (linkCT O (linkCd O R.program) R L) ∧
      Veq O R.program x (.ADTV e.1 e.2.1 [m]) true := by
  obtain ⟨c, θ, s1, k1, f, kr, rfl, h1, h2, h3, -, -, h5, h6, h7, h8, -⟩ := classAt_spec he
  obtain ⟨rfl, rfl⟩ : s1 = s ∧ k1 = k := by rw [hk] at h1; cases h1; exact ⟨rfl, rfl⟩
  have h1' : (L.sig R).cmap.kinds c θ = some (s1, [k1]) := h1
  have hm' : HasV (dataOf r) m' (kindLowTy (quotData (dataOf r) L) k1) := by
    obtain ⟨-, ⟨d, i, fs, g1, g2, g3⟩, -⟩ := H.hyps.data _ _ _ _ _ h1' h7 h2
    simp only [HasV] at hm
    obtain ⟨-, d1, i1, fs1, a1, a2, a3⟩ := hm
    rw [g1] at a1; cases a1
    rw [g3] at a3
    exact a3.1
  refine ⟨hm', f, ?_⟩
  obtain ⟨n, a1', hn, ha1, hea⟩ := ha
  have habs : absBy (L.sig R).cmap (quotVals (cmpSorts R.program) O R L es F)
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (linkLows r L) c θ s1 k1 [.ADTV q.c [] [m']] = .Ok a1' := by
    by_cases h0 : n ≤ 0
    · rw [fcallA, dite_eq_left h0] at hn; cases hn
    · rwa [fcall_graph (linkGraph_abs H.base h6 h1) h0] at hn
  obtain ⟨-, _, _, m, _, he, -, a2, hd, a3, a4⟩ := absBy_some habs
  cases he
  have hM : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s1) (.ADTV c θ [m]) :=
    .data h1' (.tupleCons a2 .tupleNil) hd
  have hV := (H.hyps.veq_iff hkeys hcs hx hM hxa a4 h8 (by simp only [finFreeD, finFree]; exact H.hyps.finFree) haT ha1).2 hea.symm
  exact ⟨m, h3, a2, a3, hM, (H.hyps.veq_low hkeys hcs hx hM hxa).1 hV, hV⟩

/-- Function values and other arguments of the kinds of a dispatcher are related with equal ones. -/
theorem argRel_of (hO : O.Sound) (hTW : O.TypingWF R.program) (hS : Inox.Quotient.SortsCmp (cmpSorts R.program) R.program)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) {t : Ty} {k : LK} (hk : argKindOk R L es t k = true) {x y : Value}
    (hx : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k x)
    (hy : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k y)
    (h : x = y ∨ (∃ s, k = .data s) ∧ Veq O R.program x y true) :
    ArgRel O R.program (LinkRep (cmpSorts R.program) O R.program) t x y := by
  by_cases hc : ∃ g, k = .code g
  · obtain ⟨g, rfl⟩ := hc
    obtain rfl : x = y := h.resolve_right fun h => by obtain ⟨⟨s, h⟩, -⟩ := h; cases h
    simp only [argKindOk, Bool.and_eq_true] at hk
    obtain ⟨h1, h2⟩ := hk
    have h2 := tysEqB_eq h2
    simp only [List.cons.injEq, and_true] at h2
    obtain ⟨ts, u, rfl⟩ : ∃ ts u, t = .FunctionType ts u := by
      cases t <;> first | exact ⟨_, _, rfl⟩ | cases h1
    cases hx with
    | code hx => exact ⟨rfl, (hx.2.2 ts u h2.symm).1⟩
  · have hk' : (repKind (typedInsts R L es).contains k && setTags L.srt (L.instTargs R) k &&
      repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k &&
      tysEqB [t] [Inox.Lowered.kindTy L.srt (L.instTargs R) k] && cmpT (cmpSorts R.program) false t) = true := by
      cases k <;> first | exact hk | exact absurd ⟨_, rfl⟩ hc
    simp only [Bool.and_eq_true] at hk'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hk'
    have h5 := tysEqB_eq h5
    simp only [List.cons.injEq, and_true] at h5
    subst h5
    have good : ∀ v, Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k v →
        Inox.Quotient.Good O R.program (Inox.Quotient.fieldShapes R.program) (LinkRep (cmpSorts R.program) O R.program)
          (Inox.Quotient.shapeT (Inox.Lowered.kindTy L.srt (L.instTargs R) k)) v := fun v hv =>
      ⟨by rw [Inox.Lowered.shapeT_kindTy h1]; exact Inox.Quotient.hasS_of_boolRep (H.hyps.bools h3 hv),
        Inox.Quotient.pos_of_hasE hTW hO hS (hasE_of_has H.typedKinds H.typedTys (fun _ h => h) h1 h2 hv) h6
          (stored_of_has (fun _ h => h) h1 h2 hv)⟩
    refine (Inox.Quotient.argRel_data (Inox.Joined.dataT_kindTy k) (Inox.Quotient.adtCmp_of_cmpT h6)).2
      ⟨good x hx, good y hy, ?_⟩
    rcases h with rfl | ⟨-, h⟩
    · exact Inox.Quotient.veq_refl hO H.hyps.laws.bool (H.hyps.bools h3 hx)
    · exact h

/-- **The arguments of an application with any representations**: those of the semantics whose lowerings are the
arguments `ws` are related with constructions of the representations that `ms'` are lowerings of. -/
theorem raw_args (hO : O.Sound) (hTW : O.TypingWF R.program) (hS : Inox.Quotient.SortsCmp (cmpSorts R.program) R.program)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) {W : List Id} :
    ∀ {ks : List LK} {ts : List Ty} {o : List (Option ParamRead)} {us ws ms' : List Value},
    Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks) (.TupleV us) →
    VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) ks us ws
      (linkCT O (linkCd O R.program) R L) → ts.length = ks.length →
    (∀ p ∈ ts.zip ks, argKindOk R L es p.1 p.2 = true) → o.length = ks.length →
    (∀ p ∈ o.zip ks, ∀ rd, p.1 = some rd → p.2 = .data rd.sd ∧
      readClass R r L Q es W rd.g rd.sd = some (rd.q, rd.k)) →
    RawArgs (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
      (o.map (·.map (·.q))) ws ms' →
    ∃ us2 ms, ArgsRel O R.program (LinkRep (cmpSorts R.program) O R.program) ts us us2 ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks) (.TupleV us2) ∧
      VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) ks us2 ws
        (linkCT O (linkCd O R.program) R L) ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ((o.filterMap id).map (·.k)))
        (.TupleV ms) ∧
      VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        ((o.filterMap id).map (·.k)) ms ms' (linkCT O (linkCd O R.program) R L) ∧
      RawOf R.program o us2 ms
  | [], ts, o, us, ws, ms', h1, h2, h3, _, h4, _, h => by
    obtain rfl : ts = [] := by simpa using h3
    obtain rfl : o = [] := by simpa using h4
    cases h1
    cases h
    exact ⟨[], [], trivial, .tupleNil, by simp [VKs], .tupleNil, by simp [VKs], .nil⟩
  | k :: ks, t :: ts, od :: o, us, ws, ms', h1, h2, h3, ht, h4, ho, h => by
    cases h1 with
    | @tupleCons _ _ u us hu hus =>
    cases ws with
    | nil => simp [VKs] at h2
    | cons w ws =>
    simp only [VKs] at h2
    have hko := ht (t, k) (.head _)
    cases od with
    | none =>
      cases h with
      | skip h =>
      obtain ⟨us2, ms, a1, a2, a3, a4, a5, a6⟩ := raw_args hO hTW hS H hus h2.2 (by simpa using h3)
        (fun p hp => ht p (.tail _ hp)) (by simpa using h4) (fun p hp => ho p (.tail _ hp)) h
      exact ⟨u :: us2, ms, ⟨argRel_of hO hTW hS H hko hu hu (.inl rfl), a1⟩, .tupleCons hu a2,
        by simp only [VKs]; exact ⟨h2.1, a3⟩, a4, a5, .skip a6⟩
    | some rd =>
      cases h with
      | @read _ _ _ m' _ ms' b1 b2 b3 h =>
      obtain ⟨us2, ms, a1, a2, a3, a4, a5, a6⟩ := raw_args hO hTW hS H hus h2.2 (by simpa using h3)
        (fun p hp => ht p (.tail _ hp)) (by simpa using h4) (fun p hp => ho p (.tail _ hp)) h
      obtain ⟨hkd, hrc⟩ := ho (some rd, k) (.head _) rd rfl
      dsimp only at hkd
      subst hkd
      obtain ⟨sel, e, c1, -, c2, c3, k', s', T, c4⟩ := readClass_spec hrc
      have hko' := hko
      simp only [argKindOk, Bool.and_eq_true] at hko'
      obtain ⟨-, f, m, d1, d2, d3, d4, d5, d6⟩ := raw_up H c2 c3 hko'.1.1.2 hko'.1.1.1.2 hu h2.1 b1 b2 b3
      exact ⟨.ADTV e.1 e.2.1 [m] :: us2, m :: ms,
        ⟨argRel_of hO hTW hS H hko hu d4 (.inr ⟨⟨_, rfl⟩, d6⟩), a1⟩, .tupleCons d4 a2,
        by simp only [VKs]; exact ⟨d5, a3⟩, .tupleCons d2 a4,
        by simp only [List.filterMap_cons, id_eq, List.map_cons, VKs]; exact ⟨d3, a5⟩, .read c1 d1 c4 a6⟩
  | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _ => by simp at h

omit [FunTyping] [ByResults] in
/-- What `paramRead` finds. -/
theorem paramRead_spec {W : List Id} {calls : List (Id × List Ty × Expr)} {x : Id} {k : LK} {i : Nat} {rd : ParamRead}
    (h : paramRead R r L Q es W calls x k i = some rd) : rd.x = x ∧ k = .data rd.sd ∧
      readClass R r L Q es W rd.g rd.sd = some (rd.q, rd.k) := by
  unfold paramRead at h
  split at h
  · obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl, h1⟩
  · cases h

omit [FunTyping] [ByResults] in
theorem zip_of_map_zipIdx {α β γ : Type} {f : (α × β) × Nat → γ} : ∀ {as : List α} {bs : List β} {n : Nat}
    {p : γ × α} {p' : γ × β}, as.length = bs.length →
    (p ∈ (((as.zip bs).zipIdx n).map f).zip as → ∃ b i, p.1 = f ((p.2, b), i)) ∧
      (p' ∈ (((as.zip bs).zipIdx n).map f).zip bs → ∃ a i, p'.1 = f ((a, p'.2), i))
  | [], [], _, _, _, _ => by simp
  | a :: as, b :: bs, n, p, p', h => by
    simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := zip_of_map_zipIdx (f := f) (n := n + 1) (p := p) (p' := p') (as := as) (bs := bs)
      (by simpa using h)
    refine ⟨fun h => h.elim (fun h => ⟨b, n, by rw [h]⟩) h1, fun h => h.elim (fun h => ⟨a, n, by rw [h]⟩) h2⟩

/-- **The body of a lambda has the value of its application with any representations of the arguments that it
reads**, in the graph of the query of an input with quotients: the code of `q` is one that the dispatcher `h`
takes for a function value `cv` with the results, up to `ResRel`, of the closure of the lambda in the environment
`vs`, whose values the values of the variables `Γ` are lowered to. -/
theorem quotCode_reads (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hqt : quotTypesCheck R L es = true) (hh : heldOk R.funs R.ctors R.sorts = true) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {M : SmtModel} {q : LamCode} {h : Id} {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)} {B : LamReads}
    (he : lamReadsOf R r L Q es q h ps b Γ = some B) {vs vars : List Binding}
    {B0 : Int}
    (hE : EnvOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (L.sig R).kinds
      (quotVals (cmpSorts R.program) O R L es F) B0 Γ
      (.Env [] vs) (.Env [] vars) (linkCT O (linkCd O R.program) R L)) {j : Int} {cv : Value}
    (hj : TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (quotVals (cmpSorts R.program) O R L es F) h j cv)
    (hcv : ∀ ts u, erase (L.dTy R h) = .FunctionType ts u →
      ∀ us us', Inox.Quotient.ArgsRel O R.program (LinkRep (cmpSorts R.program) O R.program) ts us us' →
      ∀ n v, fapply noGraph O R.program n cv us = .Ok v →
        ∃ m w, fapply noGraph O R.program m (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) us' = .Ok w ∧
          Inox.Quotient.ResRel O R.program (LinkRep (cmpSorts R.program) O R.program) u v w)
    (hcode : __smtx_model_eval M q.code = .Numeral j) :
    B.code = q ∧ ∀ c C xs s, (sigOf B.code.eq).params = (c, C) :: xs → s ∈ sigsR r →
      s.name = (sigOf B.code.eq).name → s.params.map Prod.snd = C :: xs.map Prod.snd →
      s.ret = (sigOf B.code.eq).ret → ∀ f ws n a, HasV (dataOf r) f C →
      trV (dataOf r) f = __smtx_model_eval M B.code.code → List.Forall₂ (fun u p => HasV (dataOf r) u p.2) ws xs →
      SRes (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) n s (f :: ws) a →
      ∀ ms, RawArgs (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) B.reads ws ms →
      List.Forall₂ (HasV (dataOf r)) ms (B.zs.map Prod.snd) → ∀ bz bs, bind_all (B.zs.map Prod.fst) ms = .Ok bz →
      bind_all (xs.map Prod.fst) ws = .Ok bs →
      ∃ m a', feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) m
          (.Env [] (append_env bz (append_env bs vars))) B.body = .Ok a' ∧
        (HasV (dataOf r) a' (sigOf B.code.eq).ret → trV (dataOf r) a' = trV (dataOf r) a) := by
  have := H.applies
  have := H.selects
  have hSC : Inox.Quotient.SortsCmp (cmpSorts R.program) R.program := by
    simp only [quotTypesCheck, Bool.and_eq_true] at hqt
    exact sortsCmp_cmpSorts hqt.1.1.1.1.1.1.1.2
  unfold lamReadsOf at he
  split at he
  swap
  · cases he
  next c xs ks k ts u hpar hap hT =>
  dsimp only at he
  generalize hopts : (((param_ids ps).zip ks).zipIdx.map fun p => paramRead R r L Q es _ _ p.1.1 p.1.2 p.2) = opts at he
  generalize hnam : nameReads _ 1000 _ = named at he
  split at he
  · cases he
  split at he
  swap
  · cases he
  next e k' _ =>
  split at he
  swap
  · cases he
  next hchk =>
  cases he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hname, hruns⟩, hnq⟩, hni⟩, hl1⟩, hl2⟩, hl3⟩, hkinds⟩, hrk⟩, hkeys⟩, hff⟩, had⟩, hret⟩, hsame⟩,
    hapart⟩, hheld⟩, hlow⟩ := hchk
  refine ⟨rfl, ?_⟩
  intro c0 C0 xs0 s hp hmem hsn0 hstys hsret f ws n a hf hfc hws hres ms' hraw hmT bz bs' hbz hbs'
  dsimp only at hp hsn0 hsret hfc hraw hmT hbz
  have hpe := hp.symm.trans hpar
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
    rw [← hsret]
    exact Inox.Rules.sres_hasV hO hty hS hP hmem
      (by rw [hstys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  have hsn : s.name = h := hsn0.trans hname
  -- the graph answers the application
  obtain ⟨gg, hgg⟩ := H.answers h _ hap
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rw [fcall_graph (hsn ▸ hgg) hn] at hres
        exact hres
    · cases he
      rw [fapplyA_other (by intros; simp)] at hres
      cases hres
  obtain ⟨us, u1, m0, hus, hvks, hu, hua, hfap⟩ := H.codeRuns h ks k hap hruns i _ hj gg hgg ws a hans
  -- the closure of the lambda has an equal result with the other representations
  have hcong := hcv ts u hT
  have hol : opts.length = ks.length := by rw [← hopts]; simp [hl1]
  obtain ⟨us2, ms, hrel, hus2, hvks2, hms, hmsk, hro⟩ := raw_args hO hTW hSC H (o := opts) hus hvks hl3
    (List.all_eq_true.mp hkinds) hol (fun p hp rd hrd => by
      subst hopts
      obtain ⟨a, i, h1⟩ := (zip_of_map_zipIdx (p := (p.1, "")) (p' := p) hl1).2 hp
      exact (paramRead_spec (h1.symm.trans hrd)).2) hraw
  obtain ⟨m1, u2, hu2, hrr⟩ := hcong us us2 hrel m0 u1 hfap
  -- the body has this result, with variables for its reads
  simp only [capture] at hu2
  rw [fapplyA_closure] at hu2
  split at hu2
  · cases hu2
  split at hu2
  rotate_left
  · cases hu2
  · cases hu2
  next bs1 hbs1 =>
  have hbd : SameBody.Bound (param_ids ps) (.Env [] (append_env bs1
      (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) := fun x hx => by
    obtain ⟨v, hv⟩ := Inox.Joined.bind_all_mem hbs1 hx
    exact ⟨v, by simp only [env_vars, Inox.FLocal.append_env_eq]; exact lookup_append_ok hv _⟩
  obtain ⟨body1, hrn, hsb⟩ := (Option.any_eq_true ..).mp hsame
  obtain ⟨m2, hm2, hu3⟩ : ∃ m2, 1 < m2 ∧ feval noGraph O R.program m2 (.Env [] (append_env bs1
      (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) body1 = .Ok u2 := by
    refine ⟨max (m1 - 1) 2, by omega, ?_⟩
    rw [Inox.SameBody.sameBody_eval hsb hbd]
    exact (Inox.FMono.feval_mono_all hO (le_max_left _ _) _ _).ok hu2
  have hlen1 : (param_ids ps).length = us2.length := Classical.byContradiction fun h => by
    rw [Inox.Typing.bind_all_stuck_of_length _ _ (Ne.symm h)] at hbs1; cases hbs1
  have hoz : ∀ p ∈ opts.zip (param_ids ps), ∀ rd, p.1 = some rd → rd.x = p.2 := fun p hp rd hrd => by
    subst hopts
    obtain ⟨a, i, h1⟩ := (zip_of_map_zipIdx (p := p) (p' := (p.1, .int)) hl1).1 hp
    exact (paramRead_spec (h1.symm.trans hrd)).1
  have hids : (param_ids ps).Nodup := (List.nodup_append.mp hni).2.1
  have hrdv := rawOf_reads (O := O) (tys := []) (bs := append_env bs1
      (sort_bindings (trim_vars (.Lambda ps b) [] vs))) hm2 hro (by rw [hol, hl1]) hoz fun p hp => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, Inox.FLocal.append_env_eq]
    simp only [List.length_zip, Nat.lt_min] at hn
    exact lookup_append_ok (lookup_bind_get hids hbs1 n _ _ (List.getElem?_eq_getElem hn.1)
      (List.getElem?_eq_getElem hn.2)) _
  obtain ⟨bl, hbl⟩ := Inox.Bridge.bind_all_ok (ids := (opts.filterMap id).map (·.z)) (vs := ms) (by
    simpa using hrdv.length_eq)
  rw [← body_readNamed' hrn (fun r hr r' hr' => by
      simpa using List.all_eq_true.mp (List.all_eq_true.mp hapart r hr) r' hr')
    (List.forall₂_map_left_iff.mpr hrdv) (bl := bl) (by rw [← hbl, List.map_map]; rfl)] at hu3
  -- and on the graph that the constraints are read with
  have hu4 : feval (linkSrc (cmpSorts R.program) O R F) O R.program m2 (.Env [] (bl ++ append_env bs1
      (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) named = .Ok u2 := by
    exact held_graph hh heldIds_ctors (fun _ _ => rfl) (fun f hf => H.held.1 f hf)
      (fun s hs => ⟨rfl, H.held.2 s hs⟩) hheld hu3
  -- whose lowering has the lowering of it
  obtain ⟨hk1, -⟩ := List.nodup_append.mp hnq
  have hEc : EnvOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (L.sig R).kinds
      (quotVals (cmpSorts R.program) O R L es F) B0
      (quotCapCtx Γ ps b ((opts.filterMap id).map (·.z) ++ xs0.map Prod.fst))
      (.Env [] (sort_bindings (trim_vars (.Lambda ps b) [] vs))) (.Env [] vars)
      (linkCT O (linkCd O R.program) R L) := by
    intro z e' k' hz
    obtain ⟨hoc, hctx, -⟩ := quotCapCtx_spec hz
    obtain ⟨v, h1, h2⟩ := hE z _ _ hctx
    exact ⟨v, (Inox.Canon.lookup_sort_trim hoc vs).trans h1, h2⟩
  have hbz' : bind_all ((opts.filterMap id).map (·.z)) ms' = .Ok bz := by
    rw [← hbz, List.map_map]; rfl
  have hE' := envOk_lamBodyS hEc (ps := (opts.filterMap id).map (·.z) ++ param_ids ps)
    (ys := (opts.filterMap id).map (·.z) ++ xs0.map Prod.fst)
    (fun z e' k' _ hz => (quotCapCtx_spec hz).2.2) hnq (has_append hms hus2) (vks_append hmsk hvks2)
    (Inox.Steps.Quant.bind_all_append hbl hbs1) (Inox.Steps.Quant.bind_all_append hbz' hbs')
  rw [Inox.Steps.Quant.append_env_append, Inox.Steps.Quant.append_env_append] at hE'
  rw [← Inox.FLocal.append_env_eq] at hu4
  obtain ⟨hh2, v', B', hv', hB'⟩ := (lamLowersB_sound hlow).elim
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h hE' rfl hu4)
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h (envOk_sbvView hE') rfl hu4)
  refine ⟨B', v', hB' _ (Int.le_refl _), fun hvT => ?_⟩
  have hDk := dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  exact (lowered_same H.hyps hkeys hrk hu hh2 hua hv' ((Inox.Quotient.resRel_data hff had).1 hrr).2.2
    (eqTy_of_check hDk hret) haT hvT).symm

omit [FunTyping] [ByResults] in
theorem lamReadsOf_code {q : LamCode} {h : Id} {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)}
    {B : LamReads} (he : lamReadsOf R r L Q es q h ps b Γ = some B) : B.code = q := by
  unfold lamReadsOf at he
  split at he
  swap
  · cases he
  dsimp only at he
  split at he
  · cases he
  split at he
  swap
  · cases he
  split at he
  swap
  · cases he
  cases he
  rfl

/-- The rules about the reads of a lambda with the code `-1` hold, as it has no applications. -/
theorem quotCode_reads_dead (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    {M : SmtModel} {q : LamCode} {h : Id} {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)} {B : LamReads}
    (he : lamReadsOf R r L Q es q h ps b Γ = some B) (hcode : __smtx_model_eval M q.code = .Numeral (-1))
    {vars : List Binding} : ∀ c C xs s, (sigOf B.code.eq).params = (c, C) :: xs → s ∈ sigsR r →
      s.name = (sigOf B.code.eq).name → s.params.map Prod.snd = C :: xs.map Prod.snd →
      s.ret = (sigOf B.code.eq).ret → ∀ f ws n a, HasV (dataOf r) f C →
      trV (dataOf r) f = __smtx_model_eval M B.code.code → List.Forall₂ (fun u p => HasV (dataOf r) u p.2) ws xs →
      SRes (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) n s (f :: ws) a →
      ∀ ms, RawArgs (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) B.reads ws ms →
      List.Forall₂ (HasV (dataOf r)) ms (B.zs.map Prod.snd) → ∀ bz bs, bind_all (B.zs.map Prod.fst) ms = .Ok bz →
      bind_all (xs.map Prod.fst) ws = .Ok bs →
      ∃ m a', feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) m
          (.Env [] (append_env bz (append_env bs vars))) B.body = .Ok a' ∧
        (HasV (dataOf r) a' (sigOf B.code.eq).ret → trV (dataOf r) a' = trV (dataOf r) a) := by
  have hBq := lamReadsOf_code he
  unfold lamReadsOf at he
  split at he
  swap
  · cases he
  next c xs ks k ts u hpar hap hT =>
  have hname : (sigOf q.eq).name = h := by
    dsimp only at he
    split at he
    · cases he
    split at he
    swap
    · cases he
    split at he
    swap
    · cases he
    next hchk =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hname, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
    exact hname
  rw [hBq]
  intro c0 C0 xs0 s hp hs hsn hst hret f ws n a hf hfc hws hres
  have hpe := hp.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  exact (dead_sres H hap (hsn.trans hname) hf (hfc.trans hcode) hres).elim

omit [FunTyping] [ByResults] in
/-- The classes that the lambda of `lamReadsOf` reads are ones of the quotients. -/
theorem lamReadsOf_reads {q : LamCode} {h : Id} {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)}
    {B : LamReads} (he : lamReadsOf R r L Q es q h ps b Γ = some B) {c : ClassSig} (hc : some c ∈ B.reads) :
    ∃ e ∈ Q.abs, classAt R r L Q es (flatInsts R r L (es.length + 1) (typedInsts R L es)) e = some c := by
  unfold lamReadsOf at he
  split at he
  swap
  · cases he
  dsimp only at he
  split at he
  · cases he
  split at he
  swap
  · cases he
  split at he
  swap
  · cases he
  cases he
  obtain ⟨o, ho, h1⟩ := List.mem_map.mp hc
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp ho
  obtain ⟨rd, hrd, rfl⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨_, e, -, he, h2, -⟩ := readClass_spec (paramRead_spec hrd).2.2
  exact ⟨e, he, h2⟩

/-- The lambdas of `Link.lc` whose bodies read members of the classes of their arguments. -/
def quotLamReadsL (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List LamReads :=
  (lamEqs r).filterMap fun e => match (sigOf e).params with
    | (c, .IntegerType) :: _ => match L.lc.lookup c, (queryVars r).lookup c with
      | some (ps, b, h), some .IntegerType =>
        (lamCode? (dataOf r) (queryVars r) (.Boolean true) e).bind fun q => lamReadsOf R r L Q es q h ps b (L.ctx R)
      | _, _ => none
    | _ => none

/-- The lambdas of the bodies of functions (`Link.lf`) whose bodies read members of the classes of their
arguments. -/
def quotLamReadsF (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List LamReads :=
  ((liftLams r (sigsR r) L).map fun l => { l with place := [] }).filterMap fun l =>
    match L.lf.lookup l.sig.name, L.ld.lookup l.sig.name with
    | some (ps, b, h), none =>
      (lamReadsOf R r L Q es (l.code (dataOf r) []) h ps b (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars)).bind
        fun B => if quotLiftOk R r L es l then some B else none
    | _, _ => none

/-- The lambdas of an input with quotients whose bodies read members of the classes of their arguments. -/
def quotLamReads (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List LamReads :=
  if (quotClasses R r L Q es).isEmpty then [] else quotLamReadsL R r L Q es ++ quotLamReadsF R r L Q es

omit [FunTyping] [ByResults] in
theorem quotLamReads_reads {B : LamReads} (hB : B ∈ quotLamReads R r L Q es) {c : ClassSig} (hc : some c ∈ B.reads) :
    c ∈ quotClasses R r L Q es := by
  obtain ⟨e, he, h2⟩ : ∃ e ∈ Q.abs,
      classAt R r L Q es (flatInsts R r L (es.length + 1) (typedInsts R L es)) e = some c := by
    unfold quotLamReads at hB
    split at hB
    · cases hB
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨e, -, h⟩ := List.mem_filterMap.mp hB
      split at h
      swap
      · cases h
      split at h
      swap
      · cases h
      obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
      exact lamReadsOf_reads h hc
    · obtain ⟨l, -, h⟩ := List.mem_filterMap.mp hB
      split at h
      swap
      · cases h
      obtain ⟨B', h, h'⟩ := Option.bind_eq_some_iff.mp h
      split at h' <;> cases h'
      exact lamReadsOf_reads h hc
  unfold quotLamReads at hB
  split at hB
  · cases hB
  next hne =>
  unfold quotClasses at hne ⊢
  dsimp only at hne ⊢
  split at hne
  · next hW =>
    rw [ite_eq_left hW]
    exact List.mem_filterMap.mpr ⟨e, he, h2⟩
  · exact absurd rfl hne

/-- **The bodies of the lambdas of `quotLamReads` have the values of their applications**, with any members of
the classes that they read. -/
theorem quotLamReads_runs {Own : Value → Ty → Prop} {vs' : List Value}
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hqt : quotTypesCheck R L es = true)
    (hh : heldOk R.funs R.ctors R.sorts = true) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {bs' : List Binding} (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {B : LamReads} (hB : B ∈ quotLamReads R r L Q es) :
    B.Runs (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M := by
  unfold quotLamReads at hB
  split at hB
  · cases hB
  rcases List.mem_append.mp hB with hB | hB
  · obtain ⟨e, -, h⟩ := List.mem_filterMap.mp hB
    split at h
    swap
    · cases h
    next c xs hpar =>
    split at h
    swap
    · cases h
    next ps b h0 hlc hc =>
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    unfold lamCode? at hq
    rw [hpar] at hq
    cases hq
    obtain ⟨bs, bs1, hb1, hE, -, hlam⟩ := H.vars
    cases hb1.symm.trans hbs
    obtain ⟨-, hld, hkd, hcap, j, hcj, hj⟩ := hlam.1 c ps b h0 hlc
    have hcap' : CapturesOk (cmpSorts R.program) O R L F (L.inCtx R c) ps b bs := fun y w hy hw =>
      capOk_in hO (by rw [hld]; simpa using hcap y w hy hw)
    obtain ⟨hBq, hr⟩ := quotCode_reads (M := M) H.toQuotBase hO hTW hqt hh hty hsrc hS hP h hE
      hj (H.lamCaps c ps b h0 (by rw [hlc]; rfl) bs hcap' · · · hj.1) (hV c _ hc _ hcj)
    intro _
    rw [hBq]
    refine ⟨[], bs', ⟨hEnv, fun z T hz => ?_⟩, hBq ▸ hr⟩
    obtain ⟨v, hv⟩ := Inox.Joined.bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
    exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩
  · obtain ⟨l, -, h⟩ := List.mem_filterMap.mp hB
    split at h
    swap
    · cases h
    next ps b h0 hlf hld =>
    obtain ⟨B', h, h'⟩ := Option.bind_eq_some_iff.mp h
    split at h' <;> cases h'
    next hok =>
    intro hg
    have hBq := lamReadsOf_code h
    rw [hBq] at hg
    obtain ⟨ps', b', h', vars, hlf', hlc', -, hE, hlow⟩ :=
      quotLift_env H hO hTW hqt hty hsrc hS hbs hEnv hw hcalls hV hok hg
    cases hlf.symm.trans hlf'
    rcases hlow with hcode | ⟨vs, hEv, -, hcap, j, hj, hcode⟩
    · exact ⟨[], vars, hBq ▸ hE, quotCode_reads_dead H.toQuotBase h hcode⟩
    rw [hld, Option.getD_none, letsFn_nil hO] at hj
    rw [hld, Option.getD_none] at hcap
    have hcap' : CapturesOk (cmpSorts R.program) O R L F (L.inCtx R l.sig.name) ps b vs := fun y w hy hw =>
      capOk_in hO (by rw [hld]; simpa using hcap y w hy hw)
    obtain ⟨-, hr⟩ := quotCode_reads H.toQuotBase hO hTW hqt hh hty hsrc hS hP h hEv hj
      (H.lamCaps _ ps b h0 hlc' vs hcap' · · · hj.1) hcode
    exact ⟨[], vars, hBq ▸ hE, hr⟩

end

end Inox.Certify
