/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Typings
public import Inox.Joined.ClosedEnv
public import Inox.ArgVals
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Typing functions whose fields are matched by their kinds

The typing function of a datatype with an invariant checks, for each constructor, the refinements of
its fields, the typing functions of its fields and its invariant (`Inox.Joined.typFnEntryOk`). There,
the other fields are matched with those of Logos by `fieldPair`, one case for each shape of type.
`guardsOkK` matches them instead by the rule that tells the parameters of quantifiers that need no
guard (`free`, which the link gives by `Link.freeElem`): each value of the type of the field of Logos
is what some value of the type of the field is lowered to, at the kind of the field. So fields of sets,
maps, bags, tuples, function values and datatypes, at any depth, are matched by one rule, and a value
that the typing function holds of is lowered from some value of the type (`upK_fields`): the value is
chosen, as the function value behind a code can't be read back from the code.

The invariant only reads the fields of primitive kinds (`maskFs`), whose values are lowered to
themselves.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Encoded (IsPrim)

/-- The kinds of primitive values that are lowered to themselves. -/
def primKB : LK → Bool
  | .int | .prim | .bool | .bv _ _ | .real | .str => true
  | _ => false

theorem vk_primKB {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {u w : Value} (hk : primKB k = true)
    (h : VK K C k u w CT) : w = u := by
  cases k <;> simp only [primKB, Bool.false_eq_true] at hk <;> simp only [VK] at h <;> exact h.2

/-- A value of a type that mentions no variable is of it in every environment of variables. -/
theorem has_type_openK {O : Oracle} (hT : O.Answered) {P : Program} {v : Value}
    {T : Ty} {E : List Binding} (hc : closedIn 100 [] T = true)
    (ht : O.has_type P (.Env [] []) v T = true) : O.has_type P (.Env [] E) v T = true := by
  have := hT.respecting _ _ (sq_has_type_closed (P := P) (v := v) (tys := []) (E := []) (E' := E) hc)
  simp only [Oracle.answer] at this
  rw [← this]; exact ht

/-- `free` gives the type of Logos `T'` and the kind `k` to the type `U`. -/
def freeAt (free : Ty → Option (Ty × LK)) (U T' : Ty) (k : LK) : Bool :=
  (free U).any fun (A, k') => tyEq 100 A T' && LK.eqB k' k

theorem freeAt_spec {free : Ty → Option (Ty × LK)} {U T' : Ty} {k : LK} (h : freeAt free U T' k = true) :
    free U = some (T', k) := by
  unfold freeAt at h
  cases h1 : free U with
  | none => rw [h1] at h; cases h
  | some q =>
    obtain ⟨A, k'⟩ := q
    rw [h1] at h
    simp only [Option.any_some, Bool.and_eq_true] at h
    rw [Inox.Lowered.tyEq_eq _ _ _ h.1, LK.eqB_eq _ _ h.2]

/-- The guards of the fields `fs` of a constructor of the input, matched with the fields `fs'` of its
constructor of Logos, at the selections of these from `p`, are the conjuncts `cs`, and `iv` accepts the
rest: for a refinement by a predicate on the value alone of a base that `free` matches with the field of
Logos at a primitive kind, the predicate at the selection; for a type with a typing function of `A`, of the
kind of its type, the call of the typing function at the selection; none for the other fields, which
`free` matches with those of Logos at their kinds `fk`. The types of the fields mention no variable. -/
def guardsOkK (A : List (Ty × Id × Id)) (free : Ty → Option (Ty × LK)) (fk : Param → LK)
    (nm : Id → List Ty → Id) (p : Id) (iv : List Expr → Bool) : List Param → List Param → List Expr → Bool
  | [], [], cs => iv cs
  | .Param f U :: fs, .Param f' T' :: fs', cs =>
    let sel := Expr.ADTSelector (.Variable p) f'
    closedIn 100 [] U && match U with
    | .RefinementType y B q =>
      Inox.Input.pureExprCheck y q && freeAt free B (baseTy T') (fk (.Param f U)) &&
      primKB (fk (.Param f U)) &&
      decide (pkind (fun z => if z = y then some (valKOf T') else none) q = some .bool) &&
      match cs with
      | c :: cs => exprEq 100 c (substVar y sel q) && guardsOkK A free fk nm p iv fs fs' cs
      | [] => false
    | U =>
      match typFnOf A U, cs with
      | some (g, s'), .FunctionInvocation g' [] [a] :: cs =>
        g' == g && exprEq 100 a sel && tyEq 100 T' (.ADTType s' []) &&
          LK.eqB (fk (.Param f U)) (fieldKindOfTy nm U) && guardsOkK A free fk nm p iv fs fs' cs
      | some _, _ => false
      | none, _ => freeAt free U T' (fk (.Param f U)) && guardsOkK A free fk nm p iv fs fs' cs
  | _, _, _ => false

/-- The fields `fs'` of Logos, where those whose fields `fs` of the input aren't of a primitive kind
(`fk`) are of the unit type, which an invariant doesn't read (`fieldSel`). -/
def maskFs (fk : Param → LK) : List Param → List Param → List Param
  | .Param f U :: fs, .Param f' T' :: fs' =>
    .Param f' (if primKB (fk (.Param f U)) then T' else .UnitType) :: maskFs fk fs fs'
  | _, fs' => fs'

/-- A field that the invariant reads from the masked fields is one of a primitive kind, read as from the
fields themselves. -/
theorem fieldSel_mask {fk : Param → LK} {p g : Id} {ix : List Int} {e : Expr} {k : ValK} :
    ∀ {fs fs' : List Param}, fieldSel p fs (maskFs fk fs fs') g ix = some (e, k) →
      fieldSel p fs fs' g ix = some (e, k) ∧ ∃ U, Param.Param g U ∈ fs ∧ primKB (fk (.Param g U)) = true
  | .Param f U :: fs, .Param f' T' :: fs', h => by
    unfold maskFs fieldSel at h
    unfold fieldSel
    by_cases hfg : f = g
    · subst hfg
      simp only [ite_true] at h ⊢
      by_cases hk : primKB (fk (.Param f U)) = true
      · simp only [hk, ite_true] at h
        exact ⟨h, U, List.Mem.head _, hk⟩
      · simp only [hk] at h
        cases ix with
        | nil => simp [tupComp, valKOf] at h
        | cons => simp [tupComp] at h
    · simp only [hfg, ite_false] at h ⊢
      obtain ⟨h1, U', hm, hk⟩ := fieldSel_mask h
      exact ⟨h1, U', List.mem_cons_of_mem _ hm, hk⟩
  | [], _, h => by simp [fieldSel] at h
  | .Param _ _ :: _, [], h => by simp [maskFs, fieldSel] at h

/-- The body `e` of a typing function of `p` checks, for each constructor `c` of `cs` of the input, whether
`p` is of the constructor that `κ` matches with `c` at the instance `i`, and then the guards of its fields
(`guardsOkK`, at the kinds `fk`) and what `iv` accepts for the invariant; it is `true` for the others. -/
def branchesOkK (A : List (Ty × Id × Id)) (free : Ty → Option (Ty × LK)) (fk : Param → LK)
    (nm : Id → List Ty → Id) (L : Link) (Q : Program) (p i : Id)
    (iv : Id → List Param → List Param → List Expr → Bool) : List Constructor → Expr → Bool
  | [], e => isTrueE e
  | .Constructor c _ fs :: cs, e =>
    match L.κ.lookup (c, i) with
    | some c' => match lookup_ctor (Inox.Simplified.ctorsOf Q) c' with
      | .Ok (.Constructor _ _ fs') =>
        if guardsOkK A free fk nm p (iv c fs fs') fs fs' [] then branchesOkK A free fk nm L Q p i iv cs e
        else match e with
          | .IfExpr (.IsConstructor (.Variable p') c'') g rest =>
            p' == p && c'' == c' && guardsOkK A free fk nm p (iv c fs fs') fs fs' (conjsOf g) &&
              branchesOkK A free fk nm L Q p i iv cs rest
          | _ => false
      | _ => false
    | none => false

/-- Where the body of a typing function of `branchesOkK` holds of a value of the constructor that `κ`
matches with the constructor `c` of the input, the fields of `c` have guards that hold. -/
theorem branches_semK {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {A : List (Ty × Id × Id)} {free : Ty → Option (Ty × LK)} {fk : Param → LK} {nm : Id → List Ty → Id}
    {L : Link} {p i c' : Id} {tps : List Ty} {vs : List Value}
    {iv : Id → List Param → List Param → List Expr → Bool}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV c' tps vs)) :
    ∀ (cs : List Constructor) (e : Expr), branchesOkK A free fk nm L Q p i iv cs e = true →
      fevalA As G O Q fuel env e = .Ok (.BoolV true) →
      (cs.filterMap fun | .Constructor c _ _ => L.κ.lookup (c, i)).Nodup →
      ∀ c s fs, Constructor.Constructor c s fs ∈ cs → L.κ.lookup (c, i) = some c' →
      ∃ s2 fs', lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 fs') ∧
        ∃ gs, guardsOkK A free fk nm p (iv c fs fs') fs fs' gs = true ∧
          ∀ e ∈ gs, fevalA As G O Q fuel env e = .Ok (.BoolV true)
  | [], _, _, _, _, _, _, _, hm, _ => by simp at hm
  | .Constructor c1 s1 fs1 :: cs, e, h, he, hnd, c, s, fs, hm, hk => by
    simp only [List.filterMap_cons] at hnd
    simp only [branchesOkK] at h
    split at h
    · next c1' hk1 =>
      rw [hk1] at hnd
      simp only [List.nodup_cons] at hnd
      obtain ⟨hn1, hnd⟩ := hnd
      have hmem : ∀ c0 s0 fs0, Constructor.Constructor c0 s0 fs0 ∈ cs →
          L.κ.lookup (c0, i) = some c' → c1' ≠ c' := by
        intro c0 s0 fs0 hm0 hk0 heq
        subst heq
        exact hn1 (List.mem_filterMap.mpr ⟨_, hm0, by simp [hk0]⟩)
      split at h
      · next k1 s1' fs1' hl1 =>
        rcases List.mem_cons.mp hm with hm | hm
        · simp only [Constructor.Constructor.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          rw [hk] at hk1
          cases hk1
          have hl1' := hl1
          obtain ⟨_, _, _, hn⟩ := Inox.Simplified.lookup_ctor_mem hl1
          cases hn
          split at h
          · next hg => exact ⟨_, _, hl1', [], hg, fun _ h => by simp at h⟩
          · split at h
            · next p' c'' g rest =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨rfl, rfl⟩, hg⟩, -⟩ := h
              simp only [fevalA, feval_boolA, hp] at he
              rw [dite_eq_left (by simp)] at he
              exact ⟨_, _, hl1', _, hg, conjsG_true he⟩
            · cases h
        · have hne := hmem c s fs hm hk
          split at h
          · exact branches_semK hp cs e h he hnd c s fs hm hk
          · split at h
            · next p' c'' g rest =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨rfl, rfl⟩, -⟩, h⟩ := h
              simp only [fevalA, feval_boolA, hp] at he
              rw [dite_eq_right (by simpa using hne)] at he
              exact branches_semK hp cs rest h he hnd c s fs hm hk
            · cases h
      · cases h
    · cases h

/-- The guards of the fields of a value (`guardsOkK`), where the calls of typing functions at its fields
have Boolean values, have Boolean values. -/
theorem guards_totalK {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {Q : Program} (hO : O.Sound)
    (hTQ : O.TypingWF Q) {A : List (Ty × Id × Id)} {free : Ty → Option (Ty × LK)} {fk : Param → LK}
    {nm : Id → List Ty → Id} {p : Id}
    {env : Env} {c' : Id} {tps : List Ty} {s2 : Id} {iv : List Expr → Bool}
    (hiv : ∀ cs, iv cs = true → TotL As G O Q env cs) :
    ∀ (fs fs' pre : List Param) (vpre vs : List Value) (cs : List Expr) (E : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOkK A free fk nm p iv fs fs' cs = true →
      O.params_have_types Q E vs fs' = true →
      (∀ w ∈ vs, ∀ U g s'' E', (U, g, s'') ∈ A → O.has_type Q E' w (.ADTType s'' []) = true →
        ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] (env_types env) [w] = .Ok (.BoolV b)) →
      TotL As G O Q env cs
  | [], [], _, _, _, cs, _, _, _, _, _, h, _, _ => hiv cs h
  | .Param x U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, cs, E, hp, hc, hpre, hn, h, ht,
      hih => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel : ∀ fuel, fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w :=
      fun fuel => feval_sel hp hc hpre hnf
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hw, ht⟩ := ht
    have hrec := fun cs' (h' : guardsOkK A free fk nm p iv fs fs' cs' = true) =>
      guards_totalK hO hTQ hiv fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) ws cs' _
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' ht
        (fun w' hw' => hih w' (List.mem_cons_of_mem _ hw'))
    simp only [guardsOkK, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hq, -⟩, -⟩, hk⟩, h⟩ := h
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        refine totL_cons ?_ (hrec cs' h)
        · have hpe := Inox.Input.pureExprCheck_sound hq
          have hl : lookup_var (env_vars (.Env [] [.Binding y w])) y = .Ok w := by
            simp [env_vars, lookup_var]
          obtain ⟨w', hw', c, rfl⟩ := pkind_eval (A := As) (G := G) (P := Q) (fuel := 0) hO.toSoundRest q
            (.Env [] [.Binding y w]) _ _ (fun z k hz => by
              split at hz
              · next hzy => subst hzy; cases hz; exact ⟨w, hl, valKOf_has hO hTQ hw⟩
              · cases hz) hk
          have hself := feval_substVar (A := As) (G := G) hO (Q := Q) (Q' := Q) (fuel := 0)
            (s := .Variable y) (by simpa only [fevalA] using hl) hpe [] []
          rw [substVar_self hpe] at hself
          rw [hself, ← feval_substVar hO (hsel 0) hpe] at hw'
          exact tot_of hO hw'
      · cases h
    · next U0 hU =>
      split at h
      · next g s' g' a cs' hg =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hgg, ha⟩, hT⟩, -⟩, h⟩ := h
        subst g'
        have := Inox.Lowered.exprEq_eq _ _ _ ha
        subst this
        have hT := Inox.Lowered.tyEq_eq _ _ _ hT
        subst hT
        refine totL_cons ?_ (hrec cs' h)
        · obtain ⟨b, f0, hb⟩ := hih w (List.Mem.head _) _ g s' E (typFnOf_mem hg) hw
          exact ⟨b, f0, fun f hf => by simp only [fevalA, feval_listA, hsel]; exact hb f hf⟩
      · cases h
      · simp only [Bool.and_eq_true] at h
        exact hrec _ h.2
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => by
    simp [guardsOkK] at h
  | .Param _ _ :: _, .Param _ _ :: _, _, _, [], _, _, _, _, _, _, _, ht, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht

/-- The body of a typing function of `branchesOkK`, at a value of a constructor of Logos whose fields are
typed and where the calls of typing functions at its fields have Boolean values, has a Boolean value. -/
theorem branches_totalK {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {Q : Program} (hO : O.Sound)
    (hTQ : O.TypingWF Q) {A : List (Ty × Id × Id)} {free : Ty → Option (Ty × LK)} {fk : Param → LK}
    {nm : Id → List Ty → Id} {L : Link} {i : Id}
    {p : Id} {env : Env} {cv : Id} {tps : List Ty} {vs : List Value}
    {sv : Id} {fsv : List Param} {E : Env} {iv : Id → List Param → List Param → List Expr → Bool}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV cv tps vs))
    (hl : lookup_ctor (Inox.Simplified.ctorsOf Q) cv = .Ok (.Constructor cv sv fsv))
    (hn : (paramNames fsv).Nodup) (ht : O.params_have_types Q E vs fsv = true)
    (hih : ∀ w ∈ vs, ∀ U g s'' E', (U, g, s'') ∈ A → O.has_type Q E' w (.ADTType s'' []) = true →
      ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] (env_types env) [w] = .Ok (.BoolV b)) :
    ∀ (cs : List Constructor) (e : Expr), branchesOkK A free fk nm L Q p i iv cs e = true →
      (∀ c s fs, Constructor.Constructor c s fs ∈ cs → L.κ.lookup (c, i) = some cv →
        ∀ es, iv c fs fsv es = true → TotL As G O Q env es) →
      Tot As G O Q env e
  | [], e, h, _ => by
    cases e with
    | BooleanLiteral b =>
      cases b
      · simp [branchesOkK, isTrueE] at h
      · exact tot_of (f0 := 0) (b := true) hO (by simp [fevalA])
    | _ => simp [branchesOkK, isTrueE] at h
  | .Constructor c1 s1 fs1 :: cs, e, h, hiv => by
    have hiv' := fun c s fs hm => hiv c s fs (List.mem_cons_of_mem _ hm)
    simp only [branchesOkK] at h
    split at h
    · next c' hk1 =>
      split at h
      · next k1 s1' fs1' hl1 =>
        obtain ⟨_, _, _, hn1⟩ := Inox.Simplified.lookup_ctor_mem hl1
        cases hn1
        split at h
        · exact branches_totalK hO hTQ hp hl hn ht hih cs e h hiv'
        · split at h
          · next p' c'' g rest =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨hpp, hcc⟩, hg⟩, hr⟩ := h
            subst p' c''
            by_cases hc : c' = cv
            · subst hc
              rw [hl] at hl1
              simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hl1
              obtain ⟨-, -, rfl⟩ := hl1
              have hgt := guards_totalK (cs := conjsOf g) hO hTQ
                (hiv c1 s1 fs1 (List.Mem.head _) hk1) _ fsv [] [] vs E
                (by simpa using hp) (by simpa using hl) rfl (by simpa using hn) hg ht hih
              obtain ⟨b, f0, hb⟩ := conjs_total hgt
              exact ⟨b, f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dite_eq_left (by simp)]
                exact hb f hf⟩
            · obtain ⟨b, f0, hb⟩ := branches_totalK hO hTQ hp hl hn ht hih cs rest hr hiv'
              exact ⟨b, f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dite_eq_right (by simpa using hc)]
                exact hb f hf⟩
          · cases h
      · cases h
    · cases h

/-- The values `us` of the fields `fs` of the input are the values `ws` of Logos, at the fields of
primitive kinds. -/
def EqPrim (fk : Param → LK) : List Param → List Value → List Value → Prop
  | f :: fs, u :: us, w :: ws => (primKB (fk f) = true → w = u) ∧ EqPrim fk fs us ws
  | [], [], [] => True
  | _, _, _ => False

theorem eqPrim_self (fk : Param → LK) : ∀ (fs : List Param) (ws : List Value), fs.length = ws.length →
    EqPrim fk fs ws ws
  | [], [], _ => trivial
  | _ :: fs, _ :: ws, h => ⟨fun _ => rfl, eqPrim_self fk fs ws (by simpa using h)⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem eqPrim_of_vks {K : CMap} {C : Codes} {CT : DCodes} (fk : Param → LK) :
    ∀ {fs : List Param} {us ws : List Value}, VKs K C (fs.map fk) us ws CT → EqPrim fk fs us ws
  | [], [], [], _ => trivial
  | _ :: fs, _ :: us, _ :: ws, h => ⟨fun hk => vk_primKB hk h.1, eqPrim_of_vks fk h.2⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [VKs] at h

/-- The selections of the fields that an invariant reads from the masked fields (`maskFs`), which are of
primitive kinds, have the values of the fields of the value of the input that the fields are lowered from. -/
theorem fieldSel_valK {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) {fk : Param → LK} {p : Id} {env : Env}
    {c' : Id} {tps : List Ty} {s2 g : Id} {ix : List Int} {e : Expr} {k : ValK} :
    ∀ (fs fs' pre : List Param) (vpre ws us : List Value) (E : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ ws)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      O.params_have_types Q E ws fs' = true → EqPrim fk fs us ws →
      fieldSel p fs (maskFs fk fs fs') g ix = some (e, k) →
      ∃ w, LowV As G O Q env e k w ∧ ∃ u, select_field fs us g = .Ok u ∧ tupSelV u ix = .Ok w
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, [], us, E, _, _, _, _, ht, _, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, [], E, _, _, _, _, _, hv, _ => by
    simp [EqPrim] at hv
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, u :: us, E, hp, hc, hpre, hn, ht, hv, h => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    simp only [EqPrim] at hv
    unfold maskFs fieldSel at h
    by_cases hfg : f = g
    · subst hfg
      simp only [ite_true] at h
      by_cases hk : primKB (fk (.Param f U)) = true
      · simp only [hk, ite_true] at h
        have hwu := hv.1 hk
        subst hwu
        split at h
        · next T'' hT =>
          split at h
          · cases h
          · next hk' =>
            cases h
            obtain ⟨w'', hsv, hty⟩ := tupComp_val hO hTQ ix hT ht.1
            exact ⟨w'', ⟨valKOf_has hO hTQ hty, fun fuel => feval_tupPath ix (feval_sel hp hc hpre hnf) hsv⟩,
              w, by simp only [select_field, dite_true], hsv⟩
        · cases h
      · simp only [hk] at h
        cases ix with
        | nil => simp [tupComp, valKOf] at h
        | cons => simp [tupComp] at h
    · simp only [hfg, ite_false] at h
      obtain ⟨w', h1, h2⟩ := fieldSel_valK (As := As) (G := G) hO hTQ fs fs' (pre ++ [.Param f' T'])
        (vpre ++ [w]) ws us _ (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' ht.2 hv.2 h
      exact ⟨w', h1, by simpa only [select_field, hfg, dite_false] using h2⟩
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [fieldSel] at h
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h => by simp [maskFs, fieldSel] at h

/-- The selections of the collections that an invariant reads from the masked fields (`maskFs`), which are of
fields of primitive kinds, have the values of the fields of the value of the input that the fields are lowered
from. -/
theorem fieldColl_valK {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) {fk : Param → LK} {p : Id} {env : Env}
    {c' : Id} {tps : List Ty} {s2 g : Id} {ix : List Int} {e : Expr} {k : CollK} :
    ∀ (fs fs' pre : List Param) (vpre ws us : List Value) (E : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ ws)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      O.params_have_types Q E ws fs' = true → EqPrim fk fs us ws →
      fieldColl p fs (maskFs fk fs fs') g ix = some (e, k) →
      ∃ w, CollLowV As G O Q env e k w ∧ k.has w ∧ ∃ u, select_field fs us g = .Ok u ∧ tupSelV u ix = .Ok w
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, [], us, E, _, _, _, _, ht, _, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, [], E, _, _, _, _, _, hv, _ => by
    simp [EqPrim] at hv
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, u :: us, E, hp, hc, hpre, hn, ht, hv, h => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    simp only [EqPrim] at hv
    unfold maskFs fieldColl at h
    by_cases hfg : f = g
    · subst hfg
      simp only [ite_true] at h
      by_cases hk : primKB (fk (.Param f U)) = true
      · simp only [hk, ite_true] at h
        have hwu := hv.1 hk
        subst hwu
        split at h
        · next T'' hT =>
          obtain ⟨k', hk', he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨w'', hsv, hty⟩ := tupComp_val hO hTQ ix hT ht.1
          have hw := collKOf_has hO hTQ hk' hty
          exact ⟨w'', ⟨CollK.shape_of_has hw, fun fuel => feval_tupPath ix (feval_sel hp hc hpre hnf) hsv⟩,
            hw, w, by simp only [select_field, dite_true], hsv⟩
        · cases h
      · simp only [hk] at h
        cases ix with
        | nil => simp [tupComp, collKOf] at h
        | cons => simp [tupComp] at h
    · simp only [hfg, ite_false] at h
      obtain ⟨w', h1, h0, h2⟩ := fieldColl_valK (As := As) (G := G) hO hTQ fs fs' (pre ++ [.Param f' T'])
        (vpre ++ [w]) ws us _ (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' ht.2 hv.2 h
      exact ⟨w', h1, h0, by simpa only [select_field, hfg, dite_false] using h2⟩
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [fieldColl] at h
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h => by simp [maskFs, fieldColl] at h

/-- Each typing function `g` of `T`, of the values of the datatype `s'` of Logos, is that of `T` with fields
matched by their kinds: `T` is a sort of the input without type parameters, `s'` a datatype of Logos
without type parameters, each of whose constructors `κ` matches with one of the sort, of as many fields,
of distinct names, and the body of `g` checks the guards of the fields of the constructors of the sort
(`branchesOkK`, at the kinds of the fields `Link.fieldKind` and with the rule `free` for the fields
without guards) and its invariant, which reads the fields of primitive kinds (`invTail`, `maskFs`), and
`κ` matches the constructors with distinct constructors of `s'`. -/
def typFnEntryK (R : InputRead) (L : Link) (Q : Program) (free : Ty → Option (Ty × LK))
    (A : List (Ty × Id × Id)) : Ty × Id × Id → Bool :=
  fun (T, g, s') => match T with
  | .ADTType s [] => let i := L.nm s []
    L.srt i == s &&
    (match lookup_sort (Inox.Simplified.sortsOf Q) s' with
      | .Ok (.Sort s0 tps _ _) => s0 == s' && tps.isEmpty
      | _ => false) &&
    ((instCtors R s).filterMap fun | .Constructor c _ _ => L.κ.lookup (c, i)).Nodup &&
    (match lookup_fun (progFuns Q) g, lookup_sort R.sorts s with
    | .Ok (.FunDef g0 [] [p] _ _ body), .Ok (.Sort s0 tps inv _) =>
      g0 == g && s0 == s && tps.isEmpty &&
        branchesOkK A free (L.fieldKind R i) L.nm L Q p i
          (fun c fs fs' => invTail R.funs inv p c fs (maskFs (L.fieldKind R i) fs fs')) (instCtors R s) body
    | _, _ => false) &&
    ((Inox.Simplified.ctorsOf Q).all fun
      | .Constructor c'' s2 fs' => s2 != s' || match L.ctorPre c'' with
        | some (c, j) => j == i && L.κ.lookup (c, i) == some c'' && (paramNames fs').Nodup &&
          match lookup_ctor R.ctors c with
          | .Ok (.Constructor c0 s0 fs) => c0 == c && s0 == s && fs.length == fs'.length
          | _ => false
        | none => false) &&
    (instCtors R s).all fun
      | .Constructor c _ _ => match L.κ.lookup (c, i) with
        | some c'' => match lookup_ctor (Inox.Simplified.ctorsOf Q) c'' with
          | .Ok (.Constructor _ s3 _) => s3 == s'
          | _ => false
        | none => false
  | _ => false

/-- The conjuncts of an invariant that reads the masked fields (`invTail`, `maskFs`) have a Boolean value,
which is that of the invariant at a value of the input whose fields are the values `us` at the fields of
primitive kinds, with enough fuel. -/
theorem invTail_valK {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) {R : InputRead} {fk : Param → LK} {p : Id} {env : Env}
    {c c' : Id} {tps : List Ty} {s s2 : Id} {fs fs' : List Param}
    {ws us : List Value} {E : Env} {inv : Option Id} {es : List Expr}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV c' tps ws))
    (hc : lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 fs'))
    (hn : (paramNames fs').Nodup) (ht : O.params_have_types Q E ws fs' = true)
    (he : EqPrim fk fs us ws)
    (hlc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs))
    (h : invTail R.funs inv p c fs (maskFs fk fs fs') es = true) :
    ∃ b, (∀ fuel, feval_andA As G O Q fuel env es = .Ok (.BoolV b)) ∧
      ∀ f, inv = some f → ∀ Ts args tenv, ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
        call_with O qa R.program true fuel f args tenv [.ADTV c Ts us] = .Ok (.BoolV b) := by
  have h' : invTail R.funs inv p c (Inox.Simplified.substParams [] fs) (maskFs fk fs fs') es = true := by
    rwa [Inox.Simplified.substParams_nil]
  refine invTail_valOf hO (fun g ix e k hs => ?_) (fun g ix e k hs => ?_) hlc h'
  · rw [Inox.Simplified.substParams_nil] at hs
    exact fieldSel_valK (As := As) (G := G) hO hTQ fs fs' [] [] ws us E (by simpa using hp)
      (by simpa using hc) rfl (by simpa using hn) ht he hs
  · rw [Inox.Simplified.substParams_nil] at hs
    obtain ⟨w, h1, h0, u, h2, h3⟩ := fieldColl_valK (As := As) (G := G) hO hTQ fs fs' [] [] ws us E
      (by simpa using hp) (by simpa using hc) rfl (by simpa using hn) ht he hs
    exact ⟨w, h1, u, w, h2, h3, .refl h0⟩

/-- **The calls of the typing functions of `A0 ++ AK` at values of their datatypes of Logos have Boolean
values**, where those of `A0` do and those of `AK` are of `typFnEntryK`. -/
theorem typing_totalK {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {R : InputRead} {L : Link}
    {A0 AK : List (Ty × Id × Id)} {free : Ty → Option (Ty × LK)} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) (hAK : AK.all (typFnEntryK R L Q free (A0 ++ AK)) = true)
    (hG : ∀ T g s', (T, g, s') ∈ AK → G g = none)
    (hold : ∀ n v, sizeOf v < n → ∀ U g s' E tenv, (U, g, s') ∈ A0 →
      O.has_type Q E v (.ADTType s' []) = true →
      ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] tenv [v] = .Ok (.BoolV b)) :
    ∀ n v, sizeOf v < n → ∀ U g s' E tenv, (U, g, s') ∈ A0 ++ AK →
      O.has_type Q E v (.ADTType s' []) = true →
      ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] tenv [v] = .Ok (.BoolV b)
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, U, g, s', E, tenv, hm, h => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hold _ v hsz U g s' E tenv hm h
    have hc := List.all_eq_true.mp hAK _ hm
    cases U with
    | ADTType s Ts =>
      cases Ts with
      | cons => simp [typFnEntryK] at hc
      | nil =>
      simp only [typFnEntryK, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨-, hsQ⟩, hnd⟩, hfn⟩, hcs⟩, -⟩ := hc
      have hnd := of_decide_eq_true hnd
      have hG' := hG _ _ _ hm
      cases Q with
      | Program fns cs ss is eqs ft =>
      (rw [(hTQ.so hO).has_type] at h <;> try twf)
      cases v with
      | ADTV c'' tps' vs =>
        simp only at h
        split at h
        · next c1 s2 fields' hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            simp only [Inox.Simplified.sortsOf, hls, Bool.and_eq_true, beq_iff_eq,
              List.isEmpty_iff] at hsQ
            obtain ⟨-, rfl⟩ := hsQ
            have hpv' : O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] []) vs fields'
                = true := by simpa [bind_types] using hpv
            obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
            cases hk
            have hcc := List.all_eq_true.mp hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
              obtain ⟨⟨⟨hji, hκ⟩, hnodup⟩, hcc⟩ := hcc
              split at hfn
              · rename_i g0 p _ _ body s4 tps4 inv4 eq4 hlf hls4
                simp only [Bool.and_eq_true, beq_iff_eq] at hfn
                obtain ⟨⟨⟨hg0, -⟩, -⟩, hbr⟩ := hfn
                subst g0
                simp only [progFuns] at hlf
                have hp : lookup_var (env_vars (.Env [] [.Binding p (.ADTV c''
                    (erase_all (O.resolve_all (env_types E) [])) vs)])) p =
                    .Ok (.ADTV c'' (erase_all (O.resolve_all (env_types E) [])) vs) := by
                  simp [env_vars, lookup_var]
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                have hiv : ∀ c s1 fs, Constructor.Constructor c s1 fs ∈ instCtors R s →
                    L.κ.lookup (c, L.nm s []) = some c'' →
                    ∀ es, invTail R.funs inv4 p c fs (maskFs (L.fieldKind R (L.nm s [])) fs fields') es = true →
                      TotL As G O (.Program fns cs ss is eqs ft)
                        (.Env [] [.Binding p
                          (.ADTV c'' (erase_all (O.resolve_all (env_types E) [])) vs)]) es := by
                  intro c s1 fs hcm hck es hes
                  split at hcc
                  · next c0 s0 fs0 hlc0 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                    obtain ⟨⟨hc0, hs0⟩, hlen⟩ := hcc
                    subst c0 s0
                    have := filterMap_nodup_inj hnd hcm
                      (y := .Constructor _ s fs0) (by
                        simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                        exact (Inox.Simplified.lookup_ctor_mem hlc0).1) hck (beq_iff_eq.mp hκ)
                    simp only [Constructor.Constructor.injEq] at this
                    obtain ⟨rfl, rfl, rfl⟩ := this
                    obtain ⟨b, h1, -⟩ := invTail_valK (As := As) (G := G) (us := vs) hO hTQ hp
                      (by simpa [Inox.Simplified.ctorsOf] using hlc) hnodup hpv'
                      (eqPrim_self _ _ _ (by
                        rw [← params_len hO hTQ hpv']; simpa using hlen)) hlc0 hes
                    exact ⟨b, 0, fun f _ => h1 f⟩
                  · cases hcc
                obtain ⟨b, f0, hb⟩ := branches_totalK hO hTQ hp
                  (by simpa [Inox.Simplified.ctorsOf] using hlc) hnodup hpv'
                  (fun w hw U g s'' E' hm' ht' =>
                    typing_totalK hO hTQ hAK hG hold n w (hvs w hw) U g s'' E' _ hm' ht')
                  (instCtors R s) body hbr hiv
                refine ⟨b, max f0 0 + 1, fun f hf => ?_⟩
                unfold fcallA
                rw [dite_eq_right (by omega), hG']
                simp only [hlf, bind_all, bind_types]
                exact hb (f - 1) (by omega)
              · cases hfn
            · cases hcc
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp [typFnEntryK] at hc

section UpK
variable {O : Oracle} {As : Asm} {G : Graph} {Ps Q : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {nm : Id → List Ty → Id}

/-- Each value of the type of Logos that `free` gives a type of the input is what a value of the type,
of the kind that `free` gives, is lowered to. -/
def FreeUp (O : Oracle) (Ps Q : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (free : Ty → Option (Ty × LK)) : Prop :=
  ∀ U U' k, free U = some (U', k) → ∀ E w, O.has_type Q E w U' = true →
    ∃ u, O.has_type Ps (.Env [] []) u U = true ∧ Has T Cd k u ∧ VK K C k u w CT

/-- Values of the query smaller than `n`, of the datatype of Logos of a typing function of `A` that holds
of them, are lowered from values of its type, at the kind of the type. -/
def UpKIH (O : Oracle) (As : Asm) (G : Graph) (Ps Q : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (nm : Id → List Ty → Id)
    (A : List (Ty × Id × Id)) (n : Nat) : Prop :=
  ∀ w, sizeOf w < n → ∀ U g s' E', (U, g, s') ∈ A → O.has_type Q E' w (.ADTType s' []) = true →
    (∃ fuel tenv, fcallA As G O Q fuel g [] tenv [w] = .Ok (.BoolV true)) →
    ∃ u, O.has_type Ps (.Env [] []) u U = true ∧ Has T Cd (fieldKindOfTy nm U) u ∧
      VK K C (fieldKindOfTy nm U) u w CT

/-- **The fields whose guards (`guardsOkK`) hold, at the selections from the value of `p`, are lowered from
values of their types**, at their kinds `fk`, in any environment of variables. -/
theorem upK_fields [G.Reads] (hO : O.Sound) (hTW : O.TypingWF Ps) (hTQ : O.TypingWF Q)
    {A : List (Ty × Id × Id)} {free : Ty → Option (Ty × LK)} {fk : Param → LK}
    {nm : Id → List Ty → Id} {p : Id} {iv : List Expr → Bool} {env : Env} {c' : Id} {tps : List Ty}
    {s2 : Id} {fuel : Int} {n : Nat}
    (hfree : FreeUp O Ps Q K C CT T Cd free) (ih : UpKIH O As G Ps Q K C CT T Cd nm A n) :
    ∀ (fs fs' pre : List Param) (vpre ws : List Value) (cs : List Expr) (vars : List Binding) (E' : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ ws)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOkK A free fk nm p iv fs fs' cs = true →
      (∀ e ∈ cs, fevalA As G O Q fuel env e = .Ok (.BoolV true)) →
      (∀ w ∈ ws, sizeOf w < n) →
      O.params_have_types Q E' ws fs' = true →
      ∃ us, O.params_have_types Ps (.Env [] vars) us fs = true ∧ VKs K C (fs.map fk) us ws CT ∧
        Has T Cd (.tuple (fs.map fk)) (.TupleV us) ∧
        ∃ cs0, iv cs0 = true ∧ ∀ e ∈ cs0, fevalA As G O Q fuel env e = .Ok (.BoolV true)
  | [], [], _, _, [], cs, _, _, _, _, _, _, h, hcs, _, _ =>
    ⟨[], hO.params_of_det Oracle.Det.params_nil, trivial, .tupleNil, cs, h, hcs⟩
  | [], [], _, _, _ :: _, _, _, _, _, _, _, _, _, _, _, ht => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, [], cs, vars, E', _, _, _, _, _, _, _, ht => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, cs, vars, E', hp, hc, hpre, hn, h, hcs,
      hsz, ht => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel : ∀ fuel, fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w :=
      fun fuel => feval_sel hp hc hpre hnf
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hw, ht⟩ := ht
    -- the other fields, once this one is lowered from `u`
    have hrec := fun cs' (h' : guardsOkK A free fk nm p iv fs fs' cs' = true)
        (hcs' : ∀ e ∈ cs', fevalA As G O Q fuel env e = .Ok (.BoolV true)) (u : Value) =>
      upK_fields hO hTW hTQ hfree ih fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) ws cs'
        (.Binding f u :: vars) (env_bind E' f' w)
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' hcs'
        (fun w' hw' => hsz w' (List.mem_cons_of_mem _ hw')) ht
    -- a field lowered from `u`, of its type, with the rest lowered too
    have hcons : ∀ cs' u, guardsOkK A free fk nm p iv fs fs' cs' = true →
        (∀ e ∈ cs', fevalA As G O Q fuel env e = .Ok (.BoolV true)) →
        O.has_type Ps (.Env [] []) u U = true → closedIn 100 [] U = true →
        Has T Cd (fk (.Param f U)) u → VK K C (fk (.Param f U)) u w CT →
        ∃ us, O.params_have_types Ps (.Env [] vars) us (.Param f U :: fs) = true ∧
          VKs K C ((Param.Param f U :: fs).map fk) us (w :: ws) CT ∧
          Has T Cd (.tuple ((Param.Param f U :: fs).map fk)) (.TupleV us) ∧
          ∃ cs0, iv cs0 = true ∧ ∀ e ∈ cs0, fevalA As G O Q fuel env e = .Ok (.BoolV true) := by
      intro cs' u h' hcs' hu hcl hh hv
      obtain ⟨us, a, b, c, d⟩ := hrec cs' h' hcs' u
      exact ⟨u :: us, hTW.params_cons_up hO (has_type_openK hTW hcl hu) a, ⟨hv, b⟩, .tupleCons hh c, d⟩
    simp only [guardsOkK, Bool.and_eq_true] at h
    obtain ⟨hcl, h⟩ := h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hq, hfB⟩, hpk⟩, -⟩, h⟩ := h
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        have hpe := Inox.Input.pureExprCheck_sound hq
        have hct := hcs _ (List.Mem.head _)
        rw [feval_substVar hO (Q' := Ps) (hsel fuel) hpe [] []] at hct
        obtain ⟨u, hu, hh, hv⟩ := hfree _ _ _ (freeAt_spec hfB) E' w (has_type_baseTy hO hTQ T' hw)
        have hwu := vk_primKB hpk hv
        subst hwu
        refine hcons cs' w h (fun e he => hcs e (List.mem_cons_of_mem _ he)) ?_ hcl hh hv
        exact hTW.refinement_up hO hu (hTW.holds_of_eval_true hO (fuel := fuel)
          (eval_pure_alike_true hO hpe (.inl rfl) hct))
      · cases h
    · next U0 hU =>
      split at h
      · next g s' g' a cs' hg =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hgg, ha⟩, hT⟩, hk⟩, h⟩ := h
        subst g'
        have := Inox.Lowered.exprEq_eq _ _ _ ha
        subst this
        have hT := Inox.Lowered.tyEq_eq _ _ _ hT
        subst hT
        have hct := hcs _ (List.Mem.head _)
        simp only [fevalA, feval_listA, hsel] at hct
        obtain ⟨u, hu, hh, hv⟩ := ih w (hsz w (List.Mem.head _)) _ g s' E' (typFnOf_mem hg) hw
          ⟨fuel, _, hct⟩
        rw [LK.eqB_eq _ _ hk] at hcons
        exact hcons cs' u h (fun e he => hcs e (List.mem_cons_of_mem _ he)) hu hcl hh hv
      · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hf, h⟩ := h
        obtain ⟨u, hu, hh, hv⟩ := hfree _ _ _ (freeAt_spec hf) E' w hw
        exact hcons _ u h hcs hu hcl hh hv
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _, _, h, _, _, _ => by
    simp [guardsOkK] at h

/-- **A value of the datatype of Logos of a typing function of `AK` (`typFnEntryK`) that holds of it is
lowered from some value of the type of the typing function**, at the kind of the type, where the values
that `free` gives and those that the typing functions of `A0` hold of are. -/
theorem upK_guarded [G.Reads] {R : InputRead} {L : Link} {A0 AK : List (Ty × Id × Id)}
    {free : Ty → Option (Ty × LK)} (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q)
    (hAK : AK.all (typFnEntryK R L Q free (A0 ++ AK)) = true)
    (hG : ∀ T g s', (T, g, s') ∈ AK → G g = none) (hCd : Cd.Typed O R.program)
    (hrepG : ∀ m ∈ AK, ∀ s Ts, m.1 = .ADTType s Ts → ∀ c fs tps vs,
      lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → C.rep c tps vs = vs)
    (hfree : FreeUp O R.program Q (L.sig R).cmap C CT (L.sig R).kinds Cd free)
    (hold : ∀ n, UpKIH O As G R.program Q (L.sig R).cmap C CT (L.sig R).kinds Cd L.nm A0 n) :
    ∀ n, UpKIH O As G R.program Q (L.sig R).cmap C CT (L.sig R).kinds Cd L.nm (A0 ++ AK) n
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, w, hsz, U, g, s', E', hm, h, ⟨fuel, tenv, hf⟩ => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hold _ w hsz U g s' E' hm h ⟨fuel, tenv, hf⟩
    have ih := upK_guarded hO hTW hTQ hAK hG hCd hrepG hfree hold n
    have hc := List.all_eq_true.mp hAK _ hm
    cases U with
    | ADTType s Ts =>
      cases Ts with
      | cons => simp [typFnEntryK] at hc
      | nil =>
      simp only [typFnEntryK, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hsrt, hsQ⟩, hnd⟩, hfn⟩, hcs⟩, -⟩ := hc
      rw [beq_iff_eq] at hsrt
      have hnd := of_decide_eq_true hnd
      have hG' := hG _ _ _ hm
      cases Q with
      | Program fns cs ss is eqs ft =>
      (rw [(hTQ.so hO).has_type] at h <;> try twf)
      cases w with
      | ADTV c'' tps' vs =>
        simp only at h
        split at h
        · next c1 s2 fields' hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            simp only [Inox.Simplified.sortsOf, hls, Bool.and_eq_true, beq_iff_eq,
              List.isEmpty_iff] at hsQ
            obtain ⟨-, rfl⟩ := hsQ
            have hpv' : O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] []) vs fields'
                = true := by simpa [bind_types] using hpv
            obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
            cases hk
            have hcc := List.all_eq_true.mp hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · next c j hpre =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcc
              obtain ⟨⟨⟨hji, hκ⟩, hnodup⟩, hcc⟩ := hcc
              subst hji
              split at hcc
              · next c0 s0 fs hlc0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                obtain ⟨⟨hc0, hs0⟩, hl⟩ := hcc
                subst c0 s0
                split at hfn
                · rename_i g0 p _ _ body s4 tps4 inv4 eq4 hlf hls4
                  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hfn
                  obtain ⟨⟨⟨hg0, hs4⟩, rfl⟩, hbr⟩ := hfn
                  subst g0 s4
                  unfold fcallA at hf
                  split at hf
                  · cases hf
                  rw [hG'] at hf
                  simp only [progFuns] at hlf
                  simp only [hlf, bind_all, bind_types] at hf
                  have hp := (show ∀ w, lookup_var (env_vars (.Env [] [.Binding p w])) p = .Ok w from
                    fun w => by simp [env_vars, lookup_var]) (.ADTV c'' (erase_all (O.resolve_all (env_types E') [])) vs)
                  have hcm : Constructor.Constructor c s fs ∈ instCtors R s := by
                    simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                    exact (Inox.Simplified.lookup_ctor_mem hlc0).1
                  obtain ⟨s5, fs', hl', gs, hg, hgs⟩ :=
                    branches_semK hp (instCtors R s) body hbr hf (by simpa using hnd) c s fs hcm hκ
                  simp only [Inox.Simplified.ctorsOf, hlc, Result.Ok.injEq,
                    Constructor.Constructor.injEq] at hl'
                  obtain ⟨-, -, rfl⟩ := hl'
                  have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                    have := List.sizeOf_lt_of_mem hw
                    simp only [Value.ADTV.sizeOf_spec] at hsz
                    omega
                  obtain ⟨us, a, vr, d, cs0, hcs0, hcst⟩ := upK_fields hO hTW hTQ hfree ih fs fields' [] [] vs gs
                    [] (.Env [] []) (by simpa using hp) (by simpa [Inox.Simplified.ctorsOf] using hlc) rfl
                    (by simpa using hnodup) hg hgs hvs hpv'
                  have hK : (L.sig R).kinds c [] = some (L.nm s [], fs.map (L.fieldKind R (L.nm s []))) := by
                    simp only [Link.sig, Link.ctorKinds, hlc0, hκ, hsrt, Link.instTargs, Link.instFields, hls4,
                      List.isEmpty_nil, ite_true, tysEqB_refl, Option.isSome_some, beq_self_eq_true,
                      Bool.and_self, List.zip_nil_left, Inox.Simplified.substParams_nil]
                  have ht : O.has_type R.program (.Env [] []) (.ADTV c [] us) (.ADTType s []) = true := by
                    simp only [InputRead.program] at a ⊢
                    refine hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => ?_)
                    have ha := hqa.2 _ _ (hTW.det_params hO a)
                    have hE : Env.Env (bind_types [] [] (env_types (Env.Env [] []))) [] = .Env [] [] := rfl
                    simp only [Oracle.rhsWith, hlc0, hls4, hE, ha]
                    simp only [env_types, Inox.Scoped.resolve_all_nil hO, erase_all, decide_true, Bool.true_and]
                    cases inv4 with
                    | none => rfl
                    | some f =>
                      simp only []
                      refine hqa.2 _ _ (hTW.detC_of_det (Oracle.Det.leaf fun qa _ => ?_))
                      obtain ⟨b, h1, h2⟩ := invTail_valK (As := As) (G := G) (us := us) hO hTQ hp
                        (by simpa [Inox.Simplified.ctorsOf] using hlc) hnodup hpv'
                        (eqPrim_of_vks _ vr) hlc0 hcs0
                      have hb : b = true := by
                        have := feval_andA_all (fuel := fuel - 1) hcst
                        rw [h1] at this
                        simpa using this
                      subst hb
                      obtain ⟨N, h2⟩ := h2 f rfl [] [] []
                      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
                      exact ⟨N, .BoolV true, by simpa only [InputRead.program] using h2 qa N (by omega),
                        by simp [value_holds_with]⟩
                  refine ⟨.ADTV c [] us, ht, .data hK d (hCd _ _ _ _ _ _ ht), vk_adt_iff.mpr ⟨_, _, _, _, _, rfl,
                    (by show L.ctorAt R c [] = _; rw [ctorAt_eq hlc0]; exact hκ), hK,
                    by rw [hrepG _ hm _ _ rfl _ _ _ _ hlc0]; exact vr⟩⟩
                · cases hfn
              · cases hcc
            · cases hcc
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp [typFnEntryK] at hc

/-- A value of a datatype of the query is of one sort only. -/
theorem adt_sort_uniq (hO : O.Sound) (hTQ : O.TypingWF Q) {E E' : Env} {v : Value} {a b : Id}
    (ha : O.has_type Q E v (.ADTType a []) = true) (hb : O.has_type Q E' v (.ADTType b []) = true) : a = b := by
  cases Q with
  | Program fns cs ss is eqs ft =>
  (rw [(hTQ.so hO).has_type] at ha <;> try twf)
  (rw [(hTQ.so hO).has_type] at hb <;> try twf)
  cases v with
  | ADTV c tps vs =>
    simp only at ha hb
    split at ha
    · next c1 s2 fs hlc =>
      rw [hlc] at hb
      simp only at hb
      split at ha
      · split at hb
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
          exact ha.1.1.trans hb.1.1.symm
        · cases hb
      · cases ha
    · cases ha
  | _ => simp at ha

/-- The values `u` of the input that a value `v` of the query of the datatype of Logos of a typing function
of `AK` is lowered from, of the type of the typing function and of its kind. -/
def KGood (O : Oracle) (Ps Q : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (nm : Id → List Ty → Id)
    (AK : List (Ty × Id × Id)) (v u : Value) : Prop :=
  (∃ c tps vs, v = .ADTV c tps vs) ∧ ∃ e ∈ AK, (∃ E', O.has_type Q E' v (.ADTType e.2.2 []) = true) ∧
    O.has_type Ps (.Env [] []) u e.1 = true ∧ Has T Cd (fieldKindOfTy nm e.1) u ∧
      VK K C (fieldKindOfTy nm e.1) u v CT

open Classical in
/-- `up`, but at the values of the datatypes of Logos of the typing functions of `AK`, one of the values of the
input that they are lowered from (`KGood`), where there is one. -/
noncomputable def upVK (O : Oracle) (Ps Q : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (nm : Id → List Ty → Id)
    (AK : List (Ty × Id × Id)) (up : Value → Value) (v : Value) : Value :=
  if h : ∃ u, KGood O Ps Q K C CT T Cd nm AK v u then Classical.choose h else up v

theorem upVK_of_not {AK : List (Ty × Id × Id)} {up : Value → Value} {v : Value}
    (h : ∀ e ∈ AK, ∀ E', O.has_type Q E' v (.ADTType e.2.2 []) ≠ true) :
    upVK O Ps Q K C CT T Cd nm AK up v = up v := by
  have hn : ¬ ∃ u, KGood O Ps Q K C CT T Cd nm AK v u := by
    rintro ⟨u, -, e, he, ⟨E', hE⟩, -⟩
    exact h e he E' hE
  unfold upVK
  rw [dite_eq_right_of_eq_false (eq_false hn)]

theorem upVK_of_notADT {AK : List (Ty × Id × Id)} {up : Value → Value} {v : Value}
    (h : ∀ c tps vs, v ≠ .ADTV c tps vs) : upVK O Ps Q K C CT T Cd nm AK up v = up v := by
  have hn : ¬ ∃ u, KGood O Ps Q K C CT T Cd nm AK v u := by
    rintro ⟨u, ⟨c, tps, vs, hv⟩, -⟩
    exact h c tps vs hv
  unfold upVK
  rw [dite_eq_right_of_eq_false (eq_false hn)]

/-- A value of the query of a sort that is none of those of `AK` is lowered by `up`. -/
theorem upVK_of_sort (hO : O.Sound) (hTQ : O.TypingWF Q) {AK : List (Ty × Id × Id)} {up : Value → Value}
    {v : Value} {E : Env} {s' : Id} (hv : O.has_type Q E v (.ADTType s' []) = true)
    (hs : ∀ e ∈ AK, e.2.2 ≠ s') : upVK O Ps Q K C CT T Cd nm AK up v = up v :=
  upVK_of_not fun e he _ h => hs e he (adt_sort_uniq hO hTQ h hv)

/-- A value of the query of the sort `s'` of an entry `(U, g, s')` of `AK`, whose sorts are distinct, is lowered
from `upVK` of it, where it is lowered from some value of the input of `U`. -/
theorem upVK_spec (hO : O.Sound) (hTQ : O.TypingWF Q) {AK : List (Ty × Id × Id)} {up : Value → Value}
    (hnd : (AK.map (·.2.2)).Nodup) {U : Ty} {g s' : Id} (hm : (U, g, s') ∈ AK) {v : Value} {E : Env}
    (hv : O.has_type Q E v (.ADTType s' []) = true)
    (hu : ∃ u, O.has_type Ps (.Env [] []) u U = true ∧ Has T Cd (fieldKindOfTy nm U) u ∧
      VK K C (fieldKindOfTy nm U) u v CT) :
    O.has_type Ps (.Env [] []) (upVK O Ps Q K C CT T Cd nm AK up v) U = true ∧
      Has T Cd (fieldKindOfTy nm U) (upVK O Ps Q K C CT T Cd nm AK up v) ∧
      VK K C (fieldKindOfTy nm U) (upVK O Ps Q K C CT T Cd nm AK up v) v CT := by
  obtain ⟨u, hu⟩ := hu
  have hadt : ∃ c tps vs, v = .ADTV c tps vs := by
    cases Q with
    | Program fns cs ss is eqs ft =>
    (rw [(hTQ.so hO).has_type] at hv <;> try twf)
    cases v with
    | ADTV c tps vs => exact ⟨c, tps, vs, rfl⟩
    | _ => simp at hv
  have hex : ∃ u, KGood O Ps Q K C CT T Cd nm AK v u := ⟨u, hadt, _, hm, ⟨E, hv⟩, hu⟩
  unfold upVK
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, e, he, ⟨_, hE⟩, h⟩ := Classical.choose_spec hex
  have hes : e.2.2 = s' := adt_sort_uniq hO hTQ hE hv
  have : e = (U, g, s') := by
    obtain ⟨U', g', s''⟩ := e
    simp only at hes
    subst hes
    have := List.inj_on_of_nodup_map hnd he hm rfl
    exact this
  subst this
  exact h

end UpK

end Inox.Joined
