/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.RefParts
public import Inox.Joined.PathTy
public import Inox.Joined.FnSorts
public import Inox.Joined.ClosedEnv
public import Inox.Joined.PiTypings
public import Inox.Lowered.TypingOf
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The refinements of the types of the parts of the variables of the input, where these parts are selected

A part of a variable of the query, selected by fields of constructors and components of tuples (`inTyAt`), is
lowered from the part of the variable of the input that selects the fields of the constructors of the input that
the link matches with those of the query (`inPartOf`). Where the type of the input there is a refinement, its
predicate holds of the part of the input wherever the parts selected from are of the constructors of the
selections (`guardIn`): the value of the variable is of its type, so each part is of the type there, and the
predicate of the refinement holds of it in the semantics (`guardIn_holds`). The graph that the input is read with
has the same values of the predicates that it answers none of the reads of (`RefsOn`), and it answers no
selection of a field that isn't of a quotient (`LSig.Selects`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lowered Inox.Bridge

theorem unRef_eq_stripRefs (T : Ty) : unRef T = stripRefs T := by
  fun_induction unRef T with
  | case1 x U p ih => rw [stripRefs, ih]
  | case2 T h => cases T <;> first | rfl | exact absurd rfl (h _ _ _)

/-- The value of a field at a position, of fields of their types, is of the type of the field there. -/
theorem params_get_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {fs : List Param} {vs : List Value} {E : Env}, O.params_have_types P E vs fs = true →
    ∀ {j : Nat} {f : Id} {F : Ty}, fs[j]? = some (.Param f F) →
      ∃ a E', vs[j]? = some a ∧ env_types E' = env_types E ∧ O.has_type P E' a F = true
  | [], _, _, _, _, _, _, h => by simp at h
  | .Param g U :: fs, [], E, hp, _, _, _, _ => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf); simp at hp
  | .Param g U :: fs, w :: vs, E, hp, j, f, F, hf => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf)
    simp only [Bool.and_eq_true] at hp
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Param.Param.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      exact ⟨w, E, rfl, rfl, hp.1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hf
      obtain ⟨a, E', h1, h2, h3⟩ := params_get_typed hO hTW hp.2 hf
      exact ⟨a, E', by simpa using h1, by rw [h2, Inox.Simplified.env_types_bind], h3⟩

/-- A value of a type is of the type without the refinements at its top. -/
theorem has_type_unRef {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {P : Program} {E : Env} {v : Value}
    {T : Ty} (h : O.has_type P E v T = true) : O.has_type P E v (unRef T) = true := by
  rw [unRef_eq_stripRefs]; exact has_type_stripRefs hO hTW h

/-- The sort of a constructor. -/
def sortOfCtor : Constructor → Id
  | .Constructor _ s _ => s

/-- The sort `s` has one constructor of `cs`, which its values are of. -/
def oneCtorOf (cs : List Constructor) (s : Id) : Bool := (cs.filter (sortOfCtor · == s)).length == 1

theorem oneCtorOf_eq {cs : List Constructor} {s : Id} (h : oneCtorOf cs s = true) {k k' : Constructor}
    (hk : k ∈ cs) (hk' : k' ∈ cs) (hs : sortOfCtor k = s) (hs' : sortOfCtor k' = s) : k = k' := by
  simp only [oneCtorOf, beq_iff_eq, List.length_eq_one_iff] at h
  obtain ⟨k0, h0⟩ := h
  have h1 : k ∈ cs.filter (sortOfCtor · == s) := List.mem_filter.mpr ⟨hk, by simp [hs]⟩
  have h2 : k' ∈ cs.filter (sortOfCtor · == s) := List.mem_filter.mpr ⟨hk', by simp [hs']⟩
  rw [h0, List.mem_singleton] at h1 h2
  rw [h1, h2]

/-- The part of a variable of the input that is lowered to the part `a` of a variable of the query, where `vr`
gives the variable of the input that a variable of the query is lowered from, `κ` matches the constructors, `D` has
the datatypes of the query and `cs` the constructors of the input, with the selections on the way: the part of the
input selected from and its constructor, and those of the query, where the sort has other constructors. The fields of
the input selected are the first of their names, and none that a graph answers (`qf`). -/
def inPartOf (vr : Id → Option Id) (κ : List ((Id × Id) × Id)) (cs : List Constructor) (qf : Id → Bool)
    (D : List Data) : Expr → Option (Expr × List (Expr × Id × Expr × Id))
  | .Variable y => (vr y).map fun x => (.Variable x, [])
  | .ADTSelector a s => match inPartOf vr κ cs qf D a, findSel D s with
    | some (ai, gs), some (d, i, j, _) => match d.ctors[i]? with
      | some (c', _) => match ctorOfQ κ c' with
        | some c => match lookup_ctor cs c with
          | .Ok (.Constructor _ s0 fs) => match fs[j]? with
            | some (.Param f _) =>
              if qf f || fs.findIdx? (paramName · == f) != some j then none
              else some (.ADTSelector ai f, gs ++ if oneCtorOf cs s0 then [] else [(ai, c, a, c')])
            | none => none
          | _ => none
        | none => none
      | none => none
    | _, _ => none
  | .TupleSelect a i => (inPartOf vr κ cs qf D a).map fun (ai, gs) => (.TupleSelect ai i, gs)
  | _ => none

/-- `e` where the parts of the input that `gs` selects from are of their constructors, else `true`. -/
def guardIn (gs : List (Expr × Id × Expr × Id)) (e : Expr) : Expr :=
  gs.foldr (fun g acc => .IfExpr (.IsConstructor g.1 g.2.1) acc (.BooleanLiteral true)) e

/-- `e` where the parts of the query that `gs` selects from are of their constructors, else `true`. -/
def guardQ (gs : List (Expr × Id × Expr × Id)) (e : Expr) : Expr :=
  gs.foldr (fun g acc => .IfExpr (.IsConstructor g.2.2.1 g.2.2.2) acc (.BooleanLiteral true)) e

theorem guardIn_append (gs : List (Expr × Id × Expr × Id)) (g : Expr × Id × Expr × Id) (e : Expr) :
    guardIn (gs ++ [g]) e = guardIn gs (.IfExpr (.IsConstructor g.1 g.2.1) e (.BooleanLiteral true)) := by
  simp [guardIn, List.foldr_append]

/-- Where the parts of the query that `gs` selects from are of the constructors of the selections, which `K`
says, an expression that holds under the guards of these constructors (`guardQ`) holds. -/
theorem guardQ_true {G : Graph} {O : Oracle} {P : Program} {env : Env} {K : List (Expr × Id)}
    (hK : KnownCtors G O P env K) :
    ∀ (gs : List (Expr × Id × Expr × Id)) {c : Expr} {m : Int},
      (gs.all fun g => K.any fun q => Inox.Lowered.exprEq 1000 q.1 g.2.2.1 && q.2 == g.2.2.2) = true →
      feval G O P m env (guardQ gs c) = .Ok (.BoolV true) → feval G O P m env c = .Ok (.BoolV true)
  | [], _, _, _, h => h
  | g :: gs, c, m, hg, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨⟨e, d⟩, hm, hq⟩ := List.any_eq_true.mp hg.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨he, rfl⟩ := hq
    have he := Inox.Lowered.exprEq_eq _ _ _ he
    obtain ⟨vs, hvs⟩ := hK _ hm
    have hc : feval G O P m env (.IsConstructor g.2.2.1 g.2.2.2) = .Ok (.BoolV true) := by
      rw [fevalA, ← he, hvs m]; simp
    have h' : feval G O P m env (.IfExpr (.IsConstructor g.2.2.1 g.2.2.2) (guardQ gs c) (.BooleanLiteral true)) =
        .Ok (.BoolV true) := h
    rw [fevalA, feval_boolA, hc] at h'
    exact guardQ_true hK gs hg.2 (by simpa using h')

/-- Expressions whose values are Booleans wherever they have one. -/
def refBool : Expr → Bool
  | .Equals _ _ | .Not _ | .And _ | .Or _ | .IsConstructor _ _ | .BooleanLiteral _ => true
  | _ => false

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

theorem fevalA_refBool {e : Expr} (he : refBool e = true) {w : Value} (h : fevalA A G O P n env e = .Ok w) :
    ∃ b, w = .BoolV b := by
  unfold refBool at he
  split at he
  · rw [fevalA] at h
    repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h))
  · rw [fevalA] at h
    repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h))
  · rw [fevalA] at h; obtain ⟨c, h, -⟩ := feval_andA_bool h; exact ⟨c, h⟩
  · rw [fevalA] at h; obtain ⟨c, h, -⟩ := feval_orA_bool h; exact ⟨c, h⟩
  · rw [fevalA] at h
    repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h))
  · rw [fevalA] at h; cases h; exact ⟨_, rfl⟩
  · cases he

end

/-- The field of a value selected by name is the one at the first position of the name. -/
theorem select_field_idx : ∀ {fs : List Param} {vs : List Value} {f : Id} {j : Nat} {w : Value},
    fs.findIdx? (paramName · == f) = some j → vs[j]? = some w → select_field fs vs f = .Ok w
  | [], _, _, _, _, h, _ => by simp at h
  | .Param g _ :: fs, [], _, _, _, _, hw => by simp at hw
  | .Param g _ :: fs, v :: vs, f, j, w, h, hw => by
    rw [select_field]
    by_cases hg : g = f
    · subst hg
      simp only [List.findIdx?_cons, paramName, beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
      simp [hw]
    · simp only [hg, ↓reduceDIte]
      simp only [List.findIdx?_cons, paramName, beq_iff_eq, hg, ite_false] at h
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp h
      exact select_field_idx hj' (by simpa using hw)

/-- The component of a tuple at a position from 1. -/
theorem nth_getElem : ∀ {vs : List Value} {i : Int} {w : Value}, 1 ≤ i → vs[(i - 1).toNat]? = some w →
    nth vs i = .Ok w
  | [], _, _, _, h => by simp at h
  | v :: vs, i, w, hi, h => by
    rw [nth]
    by_cases h1 : i = 1
    · subst h1
      simp only [Int.sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at h
      simp [h]
    · simp only [h1, ↓reduceDIte]
      have hi' : 1 ≤ i - 1 := by omega
      have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
      rw [this, List.getElem?_cons_succ] at h
      exact nth_getElem hi' h

section
variable {Gs : Graph} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}

local notation "P" => Program.Program fns cs ss is eqs ft

/-- **The parts of the input that `inPartOf` gives are of the types of the input at the parts** (`inTyAt`) where
the parts selected from are of the constructors of the selections: an expression that holds of each value of the
type at the part, as the value of the part, holds under the guards of these constructors (`guardIn`). The graph
answers no selection of a field of the input that isn't of a quotient. -/
theorem guardIn_true (hO : O.Sound) (hTW : O.TypingWF P) {S : LSig} [hS : S.Selects Gs]
    {vr : Id → Option Id} {κ : List ((Id × Id) × Id)} {ok : Ty → Bool} {pk : Id → Bool} {D : List Data}
    (hpk : Inox.Local.PlainSorts O P pk)
    {bs : List Binding} {y x : Id} {v : Value} {T : Ty} {E0 : Env}
    (hvr : vr y = some x) (hx : lookup_var bs x = .Ok v) (hE0 : env_types E0 = [])
    (hv : O.has_type P E0 v T = true) :
    ∀ (a : Expr) {ai : Expr} {gs : List (Expr × Id × Expr × Id)} {U : Ty}, partRoot a = some y →
      inPartOf vr κ cs S.quotf D a = some (ai, gs) → inTyAt cs ss κ ok pk D T a = some U → ∀ e : Expr,
      (∀ u E, (∀ m, feval Gs O P m (.Env [] bs) ai = .Ok u) → env_types E = [] → O.has_type P E u U = true →
        ∃ m, feval Gs O P m (.Env [] bs) e = .Ok (.BoolV true)) →
      ∃ m, feval Gs O P m (.Env [] bs) (guardIn gs e) = .Ok (.BoolV true) := by
  intro a
  fun_induction partRoot a with
  | case1 y' =>
    intro ai gs U hr hp hU e he
    simp only [Option.some.injEq] at hr
    subst hr
    simp only [inPartOf, hvr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [inTyAt, Option.some.injEq] at hU
    subst hU
    exact he v E0 (fun m => by simp [fevalA, env_vars, hx]) hE0 hv
  | case2 a s ih =>
    intro ai gs U hr hp hU e he
    rw [inPartOf] at hp
    split at hp
    · next ai0 gs0 d i j Tj ha hsel =>
      split at hp
      · next c' fc hc' =>
        split at hp
        · next c hq =>
          split at hp
          · next c0 s0 fs hlc =>
            split at hp
            · next f F hfj =>
              split at hp
              · cases hp
              · next hqf =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at hqf
                obtain ⟨hqf, hidx⟩ := hqf
                -- the type at the part selected from
                rw [inTyAt] at hU
                split at hU
                · next U0 d' i' j' T' hUa hsel' =>
                  rw [hsel] at hsel'
                  simp only [Option.some.injEq, Prod.mk.injEq] at hsel'
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hsel'
                  split at hU
                  · cases hU
                  · split at hU
                    · next s1 tps c'' fc' hun hdi =>
                      rw [hc'] at hdi
                      simp only [Option.some.injEq, Prod.mk.injEq] at hdi
                      obtain ⟨rfl, rfl⟩ := hdi
                      rw [hq] at hU
                      simp only at hU
                      rw [hlc] at hU
                      split at hU
                      · next _ s' fs' _ ps _ _ hlc2 hls =>
                        simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hlc2
                        obtain ⟨-, rfl, rfl⟩ := hlc2
                        split at hU
                        · next hs =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hs
                          obtain ⟨rfl, -⟩ := hs
                          rw [hfj] at hU
                          simp only [Option.bind_some] at hU
                          -- the values of the type at the part selected from are of its constructors
                          have hctor : ∀ u E, O.has_type P E u U0 = true → ∃ c1 vtps us, u = .ADTV c1 vtps us ∧
                              (oneCtorOf cs s0 = true → c1 = c) := by
                            intro u E htu
                            have hu' := has_type_unRef hO hTW.toAnswered htu
                            rw [hun] at hu'
                            obtain ⟨c1, vtps, us, fs1, -, -, -, -, rfl, -, hlc1, -, -⟩ := has_type_adt_lk hO hTW hu'
                            refine ⟨c1, vtps, us, rfl, fun hsole => ?_⟩
                            obtain ⟨hm1, -⟩ := Inox.Simplified.lookup_ctor_mem hlc1
                            obtain ⟨hm, s2, fs2, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
                            simp only [Constructor.Constructor.injEq] at hk
                            obtain ⟨rfl, -, -⟩ := hk
                            have := oneCtorOf_eq hsole hm1 hm rfl rfl
                            simp only [Constructor.Constructor.injEq] at this
                            exact this.1
                          -- and where one is of the constructor of the selection, its field there is of the type
                          -- at the part
                          have hfield : ∀ u E, (∀ m, feval Gs O P m (.Env [] bs) ai0 = .Ok u) → env_types E = [] →
                              O.has_type P E u U0 = true → ∀ vtps us, u = .ADTV c vtps us →
                              ∃ m, feval Gs O P m (.Env [] bs) e = .Ok (.BoolV true) := by
                            intro u E hu hE htu vtps us hueq
                            subst hueq
                            have hu' := has_type_unRef hO hTW.toAnswered htu
                            rw [hun] at hu'
                            obtain ⟨c1, vtps', us', fs1, s3, tparams, inv1, eq1, heq, -, hlc1, hls1, hps⟩ :=
                              has_type_adt_lk hO hTW hu'
                            simp only [Value.ADTV.injEq] at heq
                            obtain ⟨rfl, rfl, rfl⟩ := heq
                            rw [hlc] at hlc1
                            simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hlc1
                            obtain ⟨-, -, rfl⟩ := hlc1
                            rw [hls] at hls1
                            simp only [Result.Ok.injEq, ADTSort.Sort.injEq] at hls1
                            obtain ⟨-, rfl, -, -⟩ := hls1
                            obtain ⟨a1, E1, ha1, hE1, ht1⟩ := params_get_typed hO hTW hps hfj
                            have hE1' : env_types E1 = bind_types ps tps [] := by
                              rw [hE1, hE]; rfl
                            obtain ⟨E2, hE2, ht2⟩ := fieldTyAt_typed hO hTW.toAnswered hpk hE1' hU ht1
                            have hsf : ∀ m, feval Gs O P m (.Env [] bs) (.ADTSelector ai0 f) = .Ok a1 := by
                              intro m
                              rw [fevalA, hu m]
                              simp only [hS.none f (Bool.eq_false_iff.mpr hqf), hlc]
                              exact select_field_idx hidx ha1
                            exact he a1 E2 hsf hE2 ht2
                          by_cases hsole : oneCtorOf cs s0 = true
                          · -- one constructor: no guard
                            simp only [hsole, ite_true, List.append_nil]
                            refine ih hr ha hUa _ fun u E hu hE htu => ?_
                            obtain ⟨c1, vtps, us, rfl, hs1⟩ := hctor u E htu
                            obtain rfl := hs1 hsole
                            exact hfield _ E hu hE htu vtps us rfl
                          simp only [hsole, Bool.false_eq_true, ite_false]
                          rw [guardIn_append]
                          refine ih hr ha hUa _ fun u E hu hE htu => ?_
                          obtain ⟨c1, vtps, us, rfl, -⟩ := hctor u E htu
                          by_cases hcc : c1 = c
                          · subst hcc
                            obtain ⟨m, hm⟩ := hfield _ E hu hE htu vtps us rfl
                            refine ⟨m, ?_⟩
                            have hc : feval Gs O P m (.Env [] bs) (.IsConstructor ai0 c1) = .Ok (.BoolV true) := by
                              rw [fevalA, hu m]; simp
                            rw [fevalA, feval_boolA]
                            dsimp only
                            rw [hc]
                            simpa using hm
                          · refine ⟨0, ?_⟩
                            have hc : feval Gs O P 0 (.Env [] bs) (.IsConstructor ai0 c) = .Ok (.BoolV false) := by
                              rw [fevalA, hu 0]; simp [Ne.symm hcc]
                            rw [fevalA, feval_boolA]
                            dsimp only
                            rw [hc]
                            simp [fevalA]
                        · cases hU
                      · cases hU
                    · cases hU
                · cases hU
            · cases hp
          · cases hp
        · cases hp
      · cases hp
    · cases hp
  | case3 a i ih =>
    intro ai gs U hr hp hU e he
    simp only [inPartOf, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hp
    obtain ⟨ai0, gs0, ha, rfl, rfl⟩ := hp
    rw [inTyAt] at hU
    split at hU
    · next U0 hUa =>
      split at hU
      · next Ts hun =>
        split at hU
        · next hi =>
          refine ih hr ha hUa _ fun u E hu hE htu => ?_
          have hu' := has_type_unRef hO hTW.toAnswered htu
          rw [hun] at hu'
          obtain ⟨us, rfl, hus⟩ := (Inox.Lowered.has_type_tuple hO hTW.toAnswered).mp hu'
          obtain ⟨a1, ha1⟩ : ∃ a1, us[(i - 1).toNat]? = some a1 := by
            have hl := hus.length_eq
            have := (List.getElem?_eq_some_iff.mp hU).1
            exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
          refine he a1 E (fun m => ?_) hE (Inox.Bridge.forall₂_getElem?
            (R := fun v t => O.has_type P E v t = true) hus ha1 hU)
          rw [fevalA, hu m]
          exact nth_getElem hi ha1
        · cases hU
      · cases hU
    · cases hU
  | case4 e h1 h2 h3 =>
    intro ai gs U hr
    cases e <;> first
      | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _)
      | simp at hr

/-- A value of a refinement type makes its predicate true, of the kind that the graph evaluates as the
semantics, in any environment that binds the variable of the refinement to it. -/
theorem refine_feval (hO : O.Sound) (hTW : O.TypingWF P) {S : LSig} [S.Selects Gs] {fn : Bool}
    (hR : RefsOn Gs O P (truthOk S) fn) {E : Env} (hE : env_types E = []) {u : Value} {z : Id} {B : Ty}
    {p : Expr} (htu : O.has_type P E u (.RefinementType z B p) = true) (hpu : pureIn [z] p = true)
    (hok : truthOk S p = true) (hb : refBool p = true) (bs : List Binding) :
    ∃ m, feval Gs O P m (env_bind (.Env [] bs) z u) p = .Ok (.BoolV true) := by
  have hwf := hTW.toAnswered.wf (q := .has_type P E u (.RefinementType z B p)) htu
  rw [(hTW.so hO).has_type _ _ _ _ hwf] at htu
  simp only [Bool.and_eq_true] at htu
  have hh : O.holds P (env_bind E z u) p = true := htu.2
  have hwfH := hTW.toAnswered.wf (q := .holds P (env_bind E z u) p) hh
  rw [(hTW.so hO).holds _ _ _ hwfH] at hh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
  obtain ⟨fuel, w, hw, hvh⟩ := hh
  have hw' : eval O P true fuel (env_bind (.Env [] bs) z u) p = .Ok w := by
    rw [← hw]
    refine (eval_agree (xs := [z]) (fun x hx' => ?_) ?_ p hpu).symm
    · simp only [List.mem_singleton] at hx'
      subst hx'
      cases E
      simp [env_bind, env_vars, lookup_var]
    · cases E
      simp only [env_bind, env_types] at hE ⊢
      exact hE
  obtain ⟨m, hm⟩ := hR.value _ p hok fuel w hw'
  obtain ⟨b, rfl⟩ := fevalA_refBool hb hm
  simp only [value_holds] at hvh
  subst hvh
  exact ⟨m, hm⟩

/-- **The refinement of the type of the input at a part of a variable holds of the part of the input** where the
parts selected from are of the constructors of the selections (`guardIn`), on a graph that gives the predicates of
`truthOk` their values in the semantics (`RefsOn`) and answers no selection of a field that isn't of a quotient: the
value of the variable is of its type, and so of the refinement at the part. The predicate mentions only the
variable of the refinement and is of a Boolean. -/
theorem guardIn_holds (hO : O.Sound) (hTW : O.TypingWF P) {S : LSig} [S.Selects Gs] {fn : Bool}
    (hR : RefsOn Gs O P (truthOk S) fn)
    {vr : Id → Option Id} {κ : List ((Id × Id) × Id)} {ok : Ty → Bool} {pk : Id → Bool} {D : List Data}
    (hpk : Inox.Local.PlainSorts O P pk)
    {bs : List Binding} {y x : Id} {v : Value} {T : Ty} {E0 : Env}
    (hvr : vr y = some x) (hx : lookup_var bs x = .Ok v) (hE0 : env_types E0 = [])
    (hv : O.has_type P E0 v T = true) {a ai : Expr} {gs : List (Expr × Id × Expr × Id)} {z : Id} {B : Ty}
    {p : Expr} (hr : partRoot a = some y) (hp : inPartOf vr κ cs S.quotf D a = some (ai, gs))
    (hU : inTyAt cs ss κ ok pk D T a = some (.RefinementType z B p)) (hpu : pureIn [z] p = true)
    (hok : truthOk S p = true) (hb : refBool p = true) :
    ∃ m, ftruth Gs O P m (.Env [] bs) (guardIn gs (.Let z ai p)) = .Ok true := by
  obtain ⟨m, hm⟩ := guardIn_true hO hTW hpk hvr hx hE0 hv a hr hp hU (.Let z ai p) fun u E hu hE htu => by
    obtain ⟨m, hm⟩ := refine_feval hO hTW hR hE htu hpu hok hb bs
    exact ⟨m, by rw [fevalA, hu m]; exact hm⟩
  refine ⟨m, ?_⟩
  have hpf : Inox.FMono.propForm (guardIn gs (.Let z ai p)) = false := by
    cases gs <;> rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, hm]
  rfl

end

end Inox.Joined
