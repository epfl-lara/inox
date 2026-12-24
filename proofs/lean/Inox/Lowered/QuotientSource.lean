/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientReps
public import Inox.Lowered.LowersBoth
public import Inox.Lowered.EqHalts
public import Inox.Quotient.Contract
import all Inox.Semantics

@[expose] public section

/-!
# How the graphs read and construct the values of quotients

The input reads the representation of a value of a quotient by functions that its graph answers
with that of the chosen member of the class (`Inox.Quotient.readChosen`), which the lowered program
reads by the field of the lowered value (`read_chosen`). The lowered program constructs a value of a
quotient by a function that its graph answers with the lowering of its class (`absBy`), which is that
of all values whose representations are lowered to the argument (`abs_chosen`), since the equivalence
holds of representations that the input finds equal. So the lowering reads an input with quotients as
it needs to where the solver's assumption of the quotients holds (`source_of_assumption`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Inox.Quotient (Ev Veq Shape HasS Laws least readRep readChosen QuotientAssumption)

open Classical in
/-- The function that constructs the values of the quotient of the constructor `c` at `tps`, with a
representation of the kind `k`, on the graph of the lowered program: the lowering of the values that
the input constructs of what is lowered to the argument. -/
noncomputable def absBy (K : CMap) (Cd : Vals) (C : Codes) (CT : DCodes) (c : Id) (tps : List Ty)
    (s : Id) (k : LK) : List Value → Result Value
  | [x'] => if h : ∃ w', ∀ x, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) → VK K C k x x' CT →
      VK K C (.data s) (.ADTV c tps [x]) w' CT then .Ok h.choose else .Stuck
  | _ => .Stuck

section
variable {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {E E' E'' : Id → Bool} {D : Id → List Ty} {σ : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

theorem eqKind_clK (hE : ∀ s, E s = true → E'' s = true) {k : LK} (h : eqKind E k = true) :
    clK E' E'' k = true := by
  cases k <;> simp_all [eqKind, clK]

/-- The values of a kind of `E` have lowerings where they are their own representatives. -/
theorem lowering_own (hE : BaseOk K.kinds E D)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    {k : LK} {v : Value} (h : Has K.kinds Cd k v) :
    (eqKind E k = true → ∃ v', Own.VK K C k v v' CT) ∧
      ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (eqKind E) = true →
        ∃ vs', Own.VKs K C ks vs vs' CT := by
  induction h with
  | int | bool => exact ⟨fun _ => ⟨_, ⟨_, rfl⟩, rfl⟩, fun _ _ h => by cases h⟩
  | str h | bv h => exact ⟨fun _ => ⟨_, ⟨_, rfl, h⟩, rfl⟩, fun _ _ h => by cases h⟩
  | real h => exact ⟨fun _ => ⟨_, ⟨_, _, rfl, h⟩, rfl⟩, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun h => by simp [eqKind] at h, fun ks vs h1 h2 _ => ?_⟩
    cases h1; cases h2
    exact ⟨[], trivial⟩
  | tupleCons _ _ ih ihr =>
    refine ⟨fun h => by simp [eqKind] at h, fun ks vs h1 h2 hk => ?_⟩
    cases h1; cases h2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨v', h1⟩ := ih.1 hk.1
    obtain ⟨vs', h2⟩ := ihr.2 _ _ rfl rfl hk.2
    exact ⟨v' :: vs', h1, h2⟩
  | @data s c tps ks vs hc h hd ih =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    obtain ⟨c', hc'⟩ := hK _ _ _ _ hc hk
    obtain ⟨vs', h1⟩ := ih.2 _ _ rfl rfl (hE _ _ _ _ hc hk).1
    exact ⟨.ADTV c' [] vs', Own.vk_data.mpr (.mk hc' hc (Own.vks_rels.mp h1))⟩
  | _ => exact ⟨fun h => by simp [eqKind] at h, fun _ _ h => by cases h⟩

/-- A value of a kind of `E` has a lowering, that of its representatives. -/
theorem lowering_ex (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : Laws O Ps Rep)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hrep : C.rep = chosenRep O Ps F Rep) (hR : RepsOk O Ps P K.kinds Cd C.rep) {k : LK}
    {v : Value} (hk : eqKind E k = true) (h : Has K.kinds Cd k v) : ∃ v', VK K C k v v' CT := by
  obtain ⟨w, hw⟩ := (chosen_ends hO hQ hS hL _).1 (Nat.lt_succ_self (sizeOf v)) hk h
  rw [← hrep] at hw
  obtain ⟨v', hv⟩ := (lowering_own (C := C) (CT := CT) hQ.eqOk hK (has_repV hR hw h)).1 hk
  exact ⟨v', vk_rep.mpr ⟨w, hw, hv⟩⟩

/-- The representation in a value of the kind of a quotient is one of the quotient. -/
theorem RepKinds.rep (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hQ : QuotKinds Ps K.kinds E D σ)
    {c s f : Id} {tps : List Ty} {ks : List LK} {x : Value} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, ks)) (h : Has K.kinds Cd (.data s) (.ADTV c tps [x])) :
    Rep f tps x := by
  have hs := hQ.quot hf hc
  have h := hS.shape hs h
  rw [(hQ.eqOk _ _ _ _ hc hs).2] at h
  cases h with
  | adt _ h1 => rw [hf] at h1; cases h1
  | quot _ h1 h2 => rw [hf] at h1; cases h1; exact h2

/-- **The equalities of the quotients return** on the values of the kinds, under the laws of their
equivalences: with `eqHalts_of`, so do the comparisons of the values of the kinds that have such
values inside. -/
theorem RepKinds.ownHalts (hS : RepKinds O Ps K.kinds Cd E D σ F Rep)
    (hQ : QuotKinds Ps K.kinds E D σ) (hL : Laws O Ps Rep) : OwnHalts O Ps K.kinds Cd E' :=
  ownHalts_of_laws hL (fun hc h1 h2 => by
    have hs := hQ.quot hc h1
    have e := (Inox.Quotient.sort_equality_same (hQ.sort h2) (hQ.sort h1)).trans hc
    exact ⟨hQ.inj hc e, (hQ.eqOk _ _ _ _ h1 hs).2.symm.trans (hQ.eqOk _ _ _ _ h2 hs).2⟩)
    fun hc _ h => by
      have h0 := h
      cases h with
      | data hk hv _ =>
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ((has_tuple_length hv).trans (hQ.one hc hk))
        exact ⟨x, rfl, hS.rep hQ hc hk h0⟩

open Classical in
/-- The graph of the lowered program answers the function that constructs the values of a quotient
as the input constructs them (`Source.abs`), where the equivalence of the quotient holds of
representations that the input finds equal. -/
theorem abs_chosen (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : Laws O Ps Rep)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hrep : C.rep = chosenRep O Ps F Rep) (hR : RepsOk O Ps P K.kinds Cd C.rep)
    (hE : ∀ s, E s = true → E'' s = true) (hq : KeepsEq O Ps P K.kinds Cd K C CT E' E'')
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
    {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {x x' : Value} (hx : Has K.kinds Cd k x)
    (hd : Cd.data (.ADTV c tps [x])) (h : VK K C k x x' CT) :
    ∃ w', absBy K Cd C CT c tps s k [x'] = .Ok w' ∧ VK K C (.data s) (.ADTV c tps [x]) w' CT := by
  have hs := hQ.quot hf hc
  have hk : eqKind E k = true := by simpa using (hQ.eqOk _ _ _ _ hc hs).1
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have h0 : ∃ w', ∀ y, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) → VK K C k y x' CT →
      VK K C (.data s) (.ADTV c tps [y]) w' CT := by
    obtain ⟨w', hw⟩ := lowering_ex (CT := CT) hO hQ hS hL hK hrep hR (k := .data s) hs (hdat hx hd)
    refine ⟨w', fun y hy hdy hyx => ?_⟩
    obtain ⟨r, N, hN⟩ := Inox.Quotient.veq_total hO hL (hS.hasS hk hy) (hS.hasS hk hx)
    have e1 := hN N (Int.le_refl _)
    have e2 := (hq.el (eqKind_clK hE hk)).eq ⟨hy, hyx⟩ ⟨hx, h⟩ e1
    simp only [decide_true] at e2
    subst e2
    have hxy : Veq O Ps (.ADTV c tps [y]) (.ADTV c tps [x]) true :=
      (Inox.Quotient.veq_quot_true hO hf).2 (hcongr _ _ _ _ _ hf
        (hS.rep hQ hf hc (hdat hy hdy)) (hS.rep hQ hf hc (hdat hx hd)) ⟨N, hN⟩)
    obtain ⟨M, hM⟩ := hxy
    obtain ⟨w, hwy⟩ := lowering_ex (CT := CT) hO hQ hS hL hK hrep hR (k := .data s) hs (hdat hy hdy)
    have hel := hq.el (eqKind_clK (k := .data s) hE hs)
    have e3 := hel.eq ⟨hdat hy hdy, hwy⟩ ⟨hdat hx hd, hw⟩ (hM M (Int.le_refl _))
    exact (hel.right ⟨hdat hy hdy, hwy⟩ ⟨hdat hx hd, hw⟩ (of_decide_eq_true e3.symm)).2
  exact ⟨_, by rw [absBy, dite_eq_left h0], h0.choose_spec x hx hd h⟩

theorem select_one {ps : List Param} {f : Id} {v : Value} (h : fieldNames ps = [f]) :
    select_field ps [v] f = .Ok v := by
  match ps, h with
  | [.Param g B], hn =>
    simp only [fieldNames, List.cons.injEq, and_true] at hn
    subst hn
    simp [select_field]
  | .Param _ _ :: .Param _ _ :: _, hn => simp [fieldNames] at hn

/-- The graph of the input answers the function that reads the field `sel` of the values of a
quotient as the lowered program reads the field `f'` of their lowerings (`Source.read`). -/
theorem read_chosen (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : Laws O Ps Rep)
    (hrep : C.rep = chosenRep O Ps F Rep) {s sel f' : Id} {k : LK}
    (hf : ∀ c tps ks, K.kinds c tps = some (s, ks) → ks = [k] ∧
      (∃ f ps, sort_equality Ps c = some f ∧ CtorIn c ps Ps ∧ fieldNames ps = [sel]) ∧
      ∀ c', K c tps = some c' → ∃ ps, CtorIn c' ps P ∧ fieldNames ps = [f'])
    {v v' : Value} (hv : Has K.kinds Cd (.data s) v) (h : VK K C (.data s) v v' CT) :
    ∃ r r', readChosen Ps (least O Ps F Rep) sel [v] = .Ok r ∧ Has K.kinds Cd k r ∧
      VK K C k r r' CT ∧ selectOf P v' f' = .Ok r' := by
  obtain ⟨c, tps, vs, c', tps', tps0, ks, vs', rfl, rfl, hc0, hk0, hvs⟩ := vk_data_inv h
  have hH := hv
  cases hv with
  | @data s c tps ks vs hc hvs0 _ =>
  obtain ⟨rfl, ⟨f, qs, hq, hin, hns⟩, -⟩ := hf _ _ _ hc
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (has_tuple_length hvs0)
  obtain ⟨rfl, -, hsel⟩ := hf _ _ _ hk0
  obtain ⟨r, e1, e2, e3, -⟩ := chosen_spec hO hQ hS hL (hQ.quot hq hc) hq hH
  have hread : ∀ z, readRep Ps sel (.ADTV c tps [z]) = .Ok z := by
    intro z
    cases Ps with
    | Program fns cs ss is eqm ft =>
    obtain ⟨s', hl⟩ := hin
    simp only [readRep, hq, hl]
    exact select_one hns
  obtain ⟨ps, hp, hn⟩ := hsel _ hc0
  rw [hrep, e2] at hvs
  cases e3 with
  | data hc2 h1 _ =>
  rw [hc] at hc2; cases hc2
  cases h1 with
  | tupleCons h1 _ =>
  match vs', hvs with
  | [r'], hvs =>
  refine ⟨r, r', by simp only [readChosen, hread, e1], h1, hvs.1, ?_⟩
  cases P with
  | Program fns cs ss is eqm ft =>
  obtain ⟨s', hl⟩ := hp
  simp only [selectOf, hl]
  exact select_one hn

/-- What the input constructs on the graph `Gs`, of values of the kinds `T` of the fields, is of the
values that `Cd` doesn't tell from others by their kinds (`Source.good`). -/
def ConstructsOk (Gs : Graph) (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) : Prop :=
  ∀ {A : Asm} {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {w : Value} {s : Id}
    {ks : List LK}, A.Le (asmC Gs O Ps) → fconstructA A Gs O Ps fuel env c tps vs = .Ok w →
      T c (erase_all (O.resolve_all (env_types env) tps)) = some (s, ks) →
        Has T Cd (.tuple ks) (.TupleV vs) → Cd.data w

/-- The signature `S` reads and constructs the quotients of `Ps` by functions that the graphs `Gs`
and `G` answer with the members `ch` of the classes and their lowerings by `C`: the graph `Gs` answers
no functions that are inlined nor invariants, and `G` answers what the others are lowered to alike
(`ans`). The constructors of the sorts with equivalences of their own are those of `S.quots`, and
those of the datatypes of `E` are lowered. -/
structure QuotSig (Gs G : Graph) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (E : Id → Bool) (ch : Value → Value) : Prop where
  inl : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none
  inv : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
    Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
      lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none
  ans : ∀ f o g ks k hs, S.funs f o = some (g, ks, k) → Gs f = some hs →
    ∃ gg, G g = some gg ∧ ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.cmap C ks vs vs' CT →
        (∀ v, hs vs = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧ gg vs' = .Ok v') ∧
        (hs vs = .Stuck → gg vs' = .Stuck)
  quots : ∀ c, S.quots c = false → sort_equality Ps c = none
  ctors : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true →
    ∃ c', S.ctors c tps = some c'
  abs : ∀ c tps g s k, S.absf c tps = some (g, s, k) → (∃ f, sort_equality Ps c = some f) ∧
    S.kinds c tps = some (s, [k]) ∧ G g = some (absBy S.cmap Cd C CT c tps s k)
  read : ∀ f s f' k, S.reads f s = some (f', k) → ∃ sel, Gs f = some (readChosen Ps ch sel) ∧
    ∀ c tps ks, S.kinds c tps = some (s, ks) → ks = [k] ∧
      (∃ f ps, sort_equality Ps c = some f ∧ CtorIn c ps Ps ∧ fieldNames ps = [sel]) ∧
      ∀ c', S.ctors c tps = some c' → ∃ ps, CtorIn c' ps P ∧ fieldNames ps = [f']

/-- A program with quotients is read as the lowering needs it, with the least members of the classes
as their representatives, where the equivalences of the quotients are equivalences of their
representations (`hL`), and hold of those that the input finds equal (`hcongr`). The datatypes `E`,
which have the quotients, are among those whose values the lowered program compares (`hE`), and the
values of the kinds of functions are closures (`hcl`). -/
theorem source_chosen {Gs G : Graph} {S : LSig} {code : Int → Option (Value → Prop)}
    (hO : O.Sound) (hC : Ctors Ps P S) (hE : ∀ s, E s = true → S.clSorts s = true)
    (hQ : QuotKinds Ps S.kinds E D σ) (hK : RepKinds O Ps S.kinds Cd E D σ F Rep)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env)
    (hCd : ConstructsOk Gs O Ps S.kinds Cd) (hL : Laws O Ps Rep)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
    (hS : QuotSig Gs G Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT E (least O Ps F Rep)) :
    Source Gs G O Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT := by
  have hR := repsOk_chosen (P := P) hO hQ hK hL hcongr hC.noEq hcl
  have hkeep : KeepsEq O Ps P S.kinds Cd S.cmap (repCodes code (chosenRep O Ps F Rep)) CT S.eqSorts
    S.clSorts := keepsEq_reps (K := S.cmap) hO hC.ctorInj hC.eqKinds hC.clKinds hC.noEq hR
    (hK.ownHalts hQ hL)
  refine ⟨hS.inl, hS.inv, hS.ans, hkeep, hCd, fun c h tps vs => chosenRep_own (hS.quots c h) tps vs,
    fun c tps g s k h => ?_, fun f s f' k h => ?_⟩
  · obtain ⟨⟨f, hf⟩, hc, hg⟩ := hS.abs c tps g s k h
    exact ⟨hS.ctors _ _ _ _ hc (hQ.quot hf hc), hc, _, hg, fun x x' hx hd hv =>
      abs_chosen (K := S.cmap) hO hQ hK hL hS.ctors rfl hR hE hkeep hcongr hf hc hx hd hv⟩
  · obtain ⟨sel, hg, hf⟩ := hS.read f s f' k h
    exact ⟨_, hg, fun v v' hv h => read_chosen (K := S.cmap) hO hQ hK hL rfl hf hv h⟩

/-- `source_chosen` of what the solver assumes of a program with quotients, for the graph
(`classGraph`) that reads the chosen members of the classes and answers the functions `A`. -/
theorem source_of_assumption {G : Graph} {S : LSig} {code : Int → Option (Value → Prop)}
    {A : Id → Option (List Ty)} {vars : List (Id × Ty)} {qs : List Expr}
    (hO : O.Sound) (hC : Ctors Ps P S) (hE : ∀ s, E s = true → S.clSorts s = true)
    (hQ : QuotKinds Ps S.kinds E D σ) (hK : RepKinds O Ps S.kinds Cd E D σ F Rep)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env)
    (hCd : ConstructsOk (Inox.Quotient.classGraph O Ps (least O Ps F Rep) A) O Ps S.kinds Cd)
    (hA : QuotientAssumption Rep O Ps F A vars qs)
    (hS : QuotSig (Inox.Quotient.classGraph O Ps (least O Ps F Rep) A) G Ps P S
      (repCodes code (chosenRep O Ps F Rep)) Cd CT E (least O Ps F Rep)) :
    Source (Inox.Quotient.classGraph O Ps (least O Ps F Rep) A) G O Ps P S
      (repCodes code (chosenRep O Ps F Rep)) Cd CT :=
  source_chosen hO hC hE hQ hK hcl hCd hA.laws hA.equal hS

end

end Inox.Lowered
