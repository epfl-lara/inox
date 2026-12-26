/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.PairTypes
public import Inox.TypedTerms.Steps
public import Inox.TypeSubst
public import Inox.Lowered.KindLike
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The clauses that the typing of a term gives

Of the terms `rs` of a script that hold values of types of the input, and of those that hold their
parts (`Inox.TypedTerms.close`), `typingClauses` gives the clauses that the typings tell, each with
the conditions under which the term may not hold a value of its type:

- the predicate of a refinement at its term (`predLeaf`), as a translation `pr` of the predicates
  of the input gives it, of which only `PredOk` matters: what it gives of a predicate that holds is
  true;
- the invariant of the sort of a datatype at its term (`invLeaf`), which is the predicate that calls
  its function (`holds_call_of_invariant`), so `pr` translates it too;
- the call of the typing symbol of its type, up to the names of bound variables and to the type
  parameters that its environment binds (`typingLeaf`), for every type, those of functions too;
- of an element that Logos chooses of a set, that it is one of it (`chosenClauses`).

`typingClauses_sound` is the one theorem about them: they hold in each model where the clauses of
the script hold and where the terms `rs` hold values of their types, for every type.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

/-! ## The clauses -/

/-- `c`, or one of the conditions `G`. -/
def orAll (G : List SmtTerm) (c : SmtTerm) : SmtTerm :=
  G.foldr (fun g acc => .or g acc) c

/-- What a typed term gives by itself: terms that are true where it holds a value of its type. -/
abbrev Leaf := TRef → List SmtTerm

/-- The clauses that `leaf` gives of the terms `gs`. -/
def leafClauses (leaf : Leaf) (gs : List (List SmtTerm × TRef)) : List SmtTerm :=
  gs.flatMap fun (G, r) => (leaf r).filterMap fun c =>
    if __smtx_typeof (orAll G c) = .Bool then some (orAll G c) else none

/-- The elements that Logos chooses of sets are members of them: without them, they are not the
same sets. -/
def chosenClauses (sc : Scan) : List SmtTerm :=
  sc.chosen.filterMap fun (S, T) =>
    let t := SmtTerm.map_diff S (.set_empty T)
    let c := SmtTerm.or (.eq S (.set_empty T)) (.not (.eq (.set_minus S (.set_singleton t)) S))
    if decide (__smtx_typeof S = .Set T) && decide (__smtx_typeof t = T) && decide (T ≠ .None) &&
      decide (__smtx_typeof c = .Bool) then some c else none

/-- The clauses that the typings of the terms `rs`, and of their parts to the depth `n`, give. -/
def typingClauses (D : List Data) (cs : List Constructor) (ss : List ADTSort) (K : CMap)
    (leaf : Leaf) (n : Nat) (sc : Scan) (rs : List TRef) : List SmtTerm :=
  let front := rs.map fun r => ([], r)
  leafClauses leaf (close (steps D cs ss K sc) n front front) ++ chosenClauses sc

/-- A translation of the predicates of the input, in a type environment and where the variables
have the values of the terms of `ctx`, to terms that are true where the predicate holds. -/
abbrev PredTr := List TypeBinding → List CVar → Expr → List SmtTerm

/-- The predicate of a refinement at its term. -/
def predLeaf (pr : PredTr) : Leaf := fun r => match r.T with
  | .RefinementType y U p => pr r.tenv (⟨y, r.k, U, r.A, r.z⟩ :: r.ctx) p
  | _ => []

/-- The variable of the value in the calls of invariants. -/
def invVar : Id := "inv"

/-- The invariant of the sort of a datatype at its term: the call of its function there, at the
arguments of the type, is a predicate that `pr` translates. -/
def invLeaf (ss : List ADTSort) (pr : PredTr) : Leaf := fun r => match r.T with
  | .ADTType s args => match lookup_sort ss s with
    | .Ok (.Sort _ _ (some f) _) =>
      pr r.tenv (⟨invVar, r.k, r.T, r.A, r.z⟩ :: r.ctx) (.FunctionInvocation f args [.Variable invVar])
    | _ => []
  | _ => []

/-- The lowerings of a value of the kind `k` are lowerings of it of the kind `k'`. -/
def kindLe (k k' : LK) : Bool := Sub k k'

theorem kindLe_sound {K : CMap} {C : Codes} {CT : DCodes} {k k' : LK} (h : kindLe k k' = true)
    {v w : Value} (hv : VK K C k v w CT) : VK K C k' v w CT := vk_sub h hv

/-- The lowerings of a value of the kind `k` are lowerings of it of the kind `k'` of a typing
symbol, or of one that applies its function values by other graphs (`LK.like`). -/
def symLe (k k' : LK) : Bool := kindLe k k' || k'.like k

theorem symLe_sound {K : CMap} {C : Codes} {CT : DCodes} {k k' : LK} (h : symLe k k' = true)
    {v w : Value} (hv : VK K C k v w CT) : ∃ k'', k'.like k'' = true ∧ VK K C k'' v w CT := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ⟨k', like_refl k', kindLe_sound h hv⟩
  · exact ⟨k, h, hv⟩

/-- The calls of the typing symbols of `tys`, functions of `S`, on the term of `r`, of those of its
type and of a kind whose lowerings those of its kind are, which `ok` allows for the type of the symbol. -/
def typingLeaf (D : List Data) (S : List Sig) (tys : List (Id × LK × Ty)) (ok : Ty → LK → Bool) :
    Leaf := fun r =>
  tys.filterMap fun (g, _) => match tys.find? (·.1 == g), S.find? (fun s => s.name == g) with
    | some (_, k, T), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && tyBeq B r.A && symLe r.k k && sameClosed r.tenv r.T T && ok T r.k then
          some (.Apply (.UConst (nm s.name) (s.toDef D).ty) r.z)
        else none
      | _ => none
    | _, _ => none

variable [FunTyping] [FunCodes]

/-! ## They hold -/

section Sound
variable {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- What `leaf` gives of a term is true where it holds a value of its type. -/
def LeafOk (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (leaf : Leaf) : Prop :=
  ∀ r, RefHold D O Ps K C CT M r → ∀ c ∈ leaf r, __smtx_model_eval M c = .Boolean true

/-- What `pr` gives of a predicate is true where the predicate holds, where its variables have
values whose lowerings the terms of `ctx` hold. -/
def PredOk (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (pr : PredTr) : Prop :=
  ∀ tenv ctx bs p, CtxOk D O Ps K C CT M tenv ctx bs → O.holds Ps (.Env tenv bs) p = true →
    ∀ c ∈ pr tenv ctx p, __smtx_model_eval M c = .Boolean true

/-- `PredOk` for the predicates that the evaluator of the proofs evaluates to true on the graph
`Gs`. -/
def PredEvalOk (Gs : Graph) (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (CT : DCodes) (M : SmtModel) (pr : PredTr) : Prop :=
  ∀ tenv ctx bs p, CtxOk D O Ps K C CT M tenv ctx bs →
    (∃ n, ftruth Gs O Ps n (.Env tenv bs) p = .Ok true) →
    ∀ c ∈ pr tenv ctx p, __smtx_model_eval M c = .Boolean true

theorem LeafOk.append {l1 l2 : Leaf} (h1 : LeafOk D O Ps K C CT M l1)
    (h2 : LeafOk D O Ps K C CT M l2) : LeafOk D O Ps K C CT M fun r => l1 r ++ l2 r := by
  intro r hr c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 r hr c hc
  · exact h2 r hr c hc

theorem predLeaf_ok (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hR : C.RepTyped O Ps)
    {pr : PredTr}
    (h : PredOk D O Ps K C CT M pr) : LeafOk D O Ps K C CT M (predLeaf pr) := by
  rintro ⟨tenv, ctx, z, k, T, A⟩ ⟨bs, hc, v, w, he, hA, hT, hV⟩ c hm
  unfold predLeaf at hm
  simp only at hc he hA hT hV hm
  split at hm
  · next y U p =>
    obtain ⟨hU, hp⟩ := typed_unfold hO hTW hR hT
    exact h tenv (⟨y, k, U, A, z⟩ :: ctx) (.Binding y v :: bs) p ⟨rfl, ⟨w, he, hA, hU, hV⟩, hc⟩ hp c hm
  · cases hm

/-- The invariant of a value holds where the call of its function at a variable of that value
does. -/
theorem holds_call_of_invariant (hTW : O.Answered) {P : Program} {f : Id}
    {args : List Ty} {tenv : List TypeBinding} {x : Id} {v : Value} {bs : List Binding}
    (h : O.invariant_holds P f args tenv v = true) :
    O.holds P (.Env tenv (.Binding x v :: bs)) (.FunctionInvocation f args [.Variable x]) = true :=
  hTW.answer_of_step (q := .holds P _ _) fun qa hqa => by
    obtain ⟨E, hE, _, hs⟩ := (hTW.true_detC (.invariant_holds P f args tenv v)
      (by simp [Question.IsExt]) h).unfold
    have hi := hs qa hqa.1 fun r γ e => hqa.2 r γ (hE r γ e)
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hi ⊢
    obtain ⟨fuel, r, hr⟩ := hi
    exact ⟨fuel, r, by simpa [eval_with, eval_list_with, lookup_var, env_vars, env_types] using hr⟩

theorem invLeaf_ok (hO : O.Sound) (hTW : O.Answered) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality}
    {ft : FunctionTypes} (hR : C.RepTyped O (.Program fns cs ss is fe ft)) {pr : PredTr}
    (h : PredOk D O (.Program fns cs ss is fe ft) K C CT M pr) :
    LeafOk D O (.Program fns cs ss is fe ft) K C CT M (invLeaf ss pr) := by
  rintro ⟨tenv, ctx, z, k, T, A⟩ ⟨bs, hc, v, w, hv⟩ c hm
  unfold invLeaf at hm
  simp only at hc hv hm
  split at hm
  · next s args =>
    split at hm
    · next s1 tps1 f eq1 hls =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hls', _, _, hi, -⟩ :=
        typed_unfold hO hTW hR hv.2.2.1
      rw [hls] at hls'
      cases hls'
      exact h tenv (⟨invVar, k, _, A, z⟩ :: ctx) (.Binding invVar v :: bs) _
        ⟨rfl, ⟨w, hv⟩, hc⟩ (holds_call_of_invariant hTW (hi f rfl)) c hm
    · cases hm
  · cases hm

/-- Whether a value has a type, in an environment, and whether it has the same type that reads no
variable are equivalent questions. -/
theorem sq_sameClosed {P : Program} {tenv : List TypeBinding} {T T' : Ty}
    (h : sameClosed tenv T T' = true) (bs bs' : List Binding) (v : Value) :
    QEquiv.SQ (.has_type P (.Env tenv bs) v T) (.has_type P (.Env [] bs') v T') := by
  have hp := sameClosed_pairs h
  refine .inr (Classes.Gen.step (QEquiv.QE.has_type (Equivalent.eqv_refl v)
      ⟨tenv, [], bs, bs', [], rfl, rfl, [], hp, ?_⟩))
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  exact absurd (hm _ List.mem_cons_self) (by simp)

/-- Values have a type, in an environment, exactly when they have the same type that reads no
variable. -/
theorem has_type_sameClosed (hTW : O.Answered) {P : Program}
    {tenv : List TypeBinding} {T T' : Ty} (h : sameClosed tenv T T' = true)
    (bs bs' : List Binding) (v : Value) :
    O.has_type P (.Env tenv bs) v T = O.has_type P (.Env [] bs') v T' :=
  hTW.respecting _ _ (sq_sameClosed h bs bs' v)

/-- Values have a type, in an environment, exactly when they have the same type that reads no
variable, in any other environment. -/
theorem has_type_sameIn (hTW : O.Answered) {P : Program}
    {tenv tenv' : List TypeBinding} {T T' : Ty} (h : sameIn tenv tenv' T T' = true)
    (bs bs' : List Binding) (v : Value) :
    O.has_type P (.Env tenv bs) v T = O.has_type P (.Env tenv' bs') v T' := by
  refine hTW.respecting _ _ (.inr (Classes.Gen.step (QEquiv.QE.has_type (Equivalent.eqv_refl v)
      ⟨tenv, tenv', bs, bs', [], rfl, rfl, [], sameIn_pairs h, ?_⟩)))
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  exact absurd (hm _ List.mem_cons_self) (by simp)

theorem typingLeaf_ok (hTW : O.Answered) {G : Graph} {P : Program}
    {S : List Sig} {tys : List (Id × LK × Ty)} {CF : Ty → Codes} {ok : Ty → LK → Bool}
    (hCF : CodesAtTy O Ps K C CT CF ok)
    (hG : ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) → ∃ gg, G g = some gg ∧
      ∀ w, TypingAtC O Ps K (CF T) CT (.Env [] []) k T w → gg [w] = .Ok (.BoolV true))
    (hcalls : CallsOk G O P D S 1 M) : LeafOk D O Ps K C CT M (typingLeaf D S tys ok) := by
  rintro ⟨tenv, ctx, z, k, T, A⟩ ⟨bs, -, v, w, he, hA, hT, hvc⟩ c hm
  simp only at he hA hT hvc
  obtain ⟨⟨g, k0, T0⟩, -, hm⟩ := List.mem_filterMap.mp hm
  simp only at hm
  split at hm
  · next g1 k1 T1 s hf hs =>
    split at hm
    · next B hB =>
      split at hm
      · next hok =>
        cases hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨⟨hprop, hBA⟩, hk⟩, hsame⟩, hokT⟩ := hok
        have hBA := tyBeq_eq _ _ hBA
        subst hBA
        have hT0 := hT.1
        rw [has_type_sameClosed hTW hsame bs []] at hT0
        have hsS := List.mem_of_find?_eq_some hs
        have hname : s.name = g := by simpa using List.find?_some hs
        obtain ⟨gg, hGg, hgg⟩ := hG _ _ _ _ hf
        rw [← hname] at hGg
        have hcall : fcall G O P 1 s.name [] [] [w] = .Ok (.BoolV true) := by
          rw [fcall_graph hGg (by decide)]
          obtain ⟨k'', hl, hv⟩ := symLe_sound hk (hCF.vk hokT hT0 hvc)
          exact hgg w ⟨k'', hl, v, hT0, hv⟩
        have hF : List.Forall₂ (HasV D) [w] (s.params.map Prod.snd) := by
          rw [hB]; exact .cons hA .nil
        have happ := hcalls.1 s hsS hprop [] [w] _ hF hcall
        rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) z)
            = spine (.UConst (nm s.name) (s.toDef D).ty) [z] from rfl,
          eval_spine M _ _ rfl]
        simp only [List.map_cons, List.map_nil, he]
        simp only [List.map_cons, List.map_nil] at happ
        rw [happ]
        rfl
      · cases hm
    · cases hm
  · cases hm

theorem or_true (hty : LogosTyping) (hwf : model_wf M) {a b : SmtTerm}
    (htb : __smtx_typeof (.or a b) = .Bool)
    (h : __smtx_model_eval M a = .Boolean true ∨ __smtx_model_eval M b = .Boolean true) :
    __smtx_model_eval M (.or a b) = .Boolean true := by
  obtain ⟨ha, hb⟩ := typeof_or_bool htb
  obtain ⟨x, hx⟩ := eval_bool hty hwf ha
  obtain ⟨y, hy⟩ := eval_bool hty hwf hb
  show __smtx_model_eval_or _ _ = _
  rw [hx, hy]
  rw [hx, hy] at h
  cases x <;> cases y <;> simp_all [__smtx_model_eval_or, native_or]

/-- A disjunction holds where one of its operands does. -/
theorem orAll_true (hty : LogosTyping) (hwf : model_wf M) {c : SmtTerm} :
    ∀ {G : List SmtTerm}, __smtx_typeof (orAll G c) = .Bool →
      ((∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ __smtx_model_eval M c = .Boolean true) →
      __smtx_model_eval M (orAll G c) = .Boolean true
  | [], _, h => by
    rcases h with ⟨g, hg, -⟩ | h
    · cases hg
    · exact h
  | g :: G, ht, h => by
    simp only [orAll, List.foldr] at ht ⊢
    have ht' : __smtx_typeof (orAll G c) = .Bool := (typeof_or_bool ht).2
    refine or_true hty hwf ht ?_
    rcases h with ⟨g', hg', hgt⟩ | h
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact .inl hgt
      · exact .inr (orAll_true hty hwf ht' (.inl ⟨g', hg', hgt⟩))
    · exact .inr (orAll_true hty hwf ht' (.inr h))

theorem leafClauses_sound (hty : LogosTyping) (hwf : model_wf M) {leaf : Leaf}
    (hl : LeafOk D O Ps K C CT M leaf) {gs : List (List SmtTerm × TRef)}
    (hgs : GHold D O Ps K C CT M gs) :
    ∀ c ∈ leafClauses leaf gs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨⟨G, r⟩, hgm, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨c0, hc0, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  · next htb =>
    cases hc
    exact orAll_true hty hwf htb ((hgs G r hgm).imp_right fun hr => hl r hr c0 hc0)
  · cases hc

theorem chosenClauses_sound (hty : LogosTyping) (hwf : model_wf M) (sc : Scan) :
    ∀ c ∈ chosenClauses sc, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨⟨S, T⟩, -, hc⟩ := List.mem_filterMap.mp hc
  simp only at hc
  split at hc
  · next h =>
    cases hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hST, htT⟩, hTN⟩, hcb⟩ := h
    refine or_true hty hwf hcb ?_
    obtain ⟨m, hm, hmt, hmc⟩ := set_of_term hty hwf hST
    by_cases hne : m = .default T (.Boolean false)
    · left
      show __smtx_model_eval_eq _ _ = _
      rw [hm, hne, eval_set_empty]
      exact Inox.Fresh.eval_eq_self _
    · right
      have hmem0 := choose_mem hwf.2.2.2 hmt hmc hne
      have hmem : __smtx_map_lookup m (__smtx_model_eval M (.map_diff S (.set_empty T))) =
          .Boolean true := by rw [eval_choose hm]; exact hmem0
      obtain ⟨hxt, hxc⟩ := hty.1 M (.map_diff S (.set_empty T)) hwf (by rw [htT]; exact hTN)
      rw [htT] at hxt
      obtain ⟨m', hm', -, hnot⟩ := minus_sub M.usortDom hmt hmc hxt hxc
      have hev : __smtx_model_eval M
          (.set_minus S (.set_singleton (.map_diff S (.set_empty T)))) = .Set m' := by
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [hm]
        conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
        exact hm'
      show __smtx_model_eval_not (__smtx_model_eval_eq _ _) = _
      rw [hev, hm]
      have : m' ≠ m := fun h => hnot (h ▸ hmem)
      simp [__smtx_model_eval_eq, native_veq, __smtx_model_eval_not, native_not, this]
  · cases hc

/-- The terms `rs` hold values of their types. -/
def RefsHold (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (rs : List TRef) : Prop := ∀ r ∈ rs, RefHold D O Ps K C CT M r

/-- The clauses that typings give hold where the clauses `Cs` of the script hold and where the
typed terms hold values of their types, for every type: refinements, sets, bags, maps, tuples,
dependent tuples, datatypes, functions and type parameters, nested in any way. -/
theorem typingClauses_sound (hO : O.Sound) (hTW : O.Answered) (hD : DataOk D)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hty : LogosTyping) (hwf : model_wf M) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hR : C.RepTyped O (.Program fns cs ss is fe ft)) {leaf : Leaf} (hl : LeafOk D O (.Program fns cs ss is fe ft) K C CT M leaf)
    {Cs ts : List SmtTerm} (hC : ∀ c ∈ Cs, __smtx_model_eval M c = .Boolean true)
    {dflts : List (SmtTerm × SmtTerm)} (hdf : DfltsOk M dflts)
    {fo : Id → Bool} (hfo : FoCtors fo K.kinds) (hKA : AnyFields K) {rs : List TRef}
    (hrs : RefsHold D O (.Program fns cs ss is fe ft) K C CT M rs) (n : Nat) :
    ∀ c ∈ typingClauses D cs ss K leaf n (scanOf Cs ts dflts fo) rs,
      __smtx_model_eval M c = .Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have h0 : GHold D O (.Program fns cs ss is fe ft) K C CT M (rs.map fun r => ([], r)) := by
      intro G r hm
      obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm
      cases heq
      exact .inr (hrs _ hr')
    exact leafClauses_sound hty hwf hl (close_sound
      (fun r hr => steps_sound hO hTW hD hR hK hty hwf (constDefs_ok hty hwf hC) hdf hfo hKA hr) n _ _ h0 h0) c hc
  · exact chosenClauses_sound hty hwf _ c hc

end Sound

end Inox.TypedTerms
