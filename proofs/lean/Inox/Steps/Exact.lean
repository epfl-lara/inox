/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Logic
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps that keep the result both ways

A step in the body of a definition of a program with partial functions must also keep where the
body gets stuck (`Lowered.BodyTo`). The checks here accept steps that keep every result
(`Equiv`), from what the types of the parameters say, which the facts give as kinds
(`Fact.kinded`), and from the functions whose results are Booleans (`Fact.boolFn`):

- the selection of a field of a value of a datatype has a value where the constructor of the value
  is known (`kindOf`), from the testers around the step (`litsOf`), so that a let of the selection
  is its body where the variable is the selection (`letInline`);
- a tester on a value of a datatype is decided by the testers around it (`tester`);
- the connectives have the same results where their operands do, among which calls, applications of
  function values and variables whose values are Booleans (`boolEquiv`);
- nested assumptions are one of the conjunction of what they assume (`assumeAnd`);
- an assumption of `true` is its body, and a conditional on a literal is its branch
  (`trueAssume`, `litIte`).
-/

namespace Inox.Steps.Exact

open Inox.Semantics Inox.Simplified Inox.Lowered

/-! ## What the facts say of the constructors -/

/-- The subterms of the proposition `e` of the value `b` whose values its value decides, with
their values, `n` deep. -/
def litsOf : Nat → Bool → Expr → List (Bool × Expr)
  | 0, b, e => [(b, e)]
  | n + 1, b, .Not e => litsOf n (!b) e
  | n + 1, true, .And es => es.flatMap (litsOf n true)
  | n + 1, false, .Or es => es.flatMap (litsOf n false)
  | n + 1, false, .Implies a c => litsOf n true a ++ litsOf n false c
  | _ + 1, b, e => [(b, e)]

/-- The expressions whose values the facts give. -/
def factLits (Fs : List Fact) : List (Bool × Expr) :=
  Fs.flatMap fun
    | .holds e | .outer e => litsOf 100 true e
    | _ => []

/-- Whether the facts say that `a` is of the constructor `c`, or that it isn't. -/
def isLit (Fs : List Fact) (b : Bool) (a : Expr) (c : Id) : Bool :=
  (factLits Fs).any fun
    | (b', .IsConstructor a' c') => b' == b && c' == c && exprEq 1000 a' a
    | _ => false

/-- The constructors of the datatype `s` that `a` may be of. -/
def candidates (cs : List Constructor) (K : KindTab) (Fs : List Fact)
    (a : Expr) (s : Id) : List Id :=
  let all := cs.filterMap fun
    | .Constructor c _ _ => if (K.at c s).isSome then some c else none
  match all.find? (isLit Fs true a) with
  | some c => [c]
  | none => all.filter fun c => !isLit Fs false a c

/-- The kind of the field `f` of the fields `fs` of the kinds `ks`. -/
def fieldKind (f : Id) : List Param → List LK → Option LK
  | .Param g _ :: fs, k :: ks => if g = f then some k else fieldKind f fs ks
  | _, _ => none

/-- The kind of the values of `e`, `n` deep, where the variables of `xs` have the kinds that these give
them, by the kinds `K` of the fields of the constructors and of the results of the function values, and
whether `e` surely has a value where the facts hold. -/
def kindG (cs : List Constructor) (K : KindTab) (xs : List (Id × LK)) (Fs : List Fact) :
    Nat → Expr → Option (Bool × LK)
  | 0, _ => none
  | _ + 1, .IntegerLiteral _ => some (true, .int)
  | _ + 1, .BooleanLiteral _ => some (true, .bool)
  | n + 1, .Variable x => ((xs.find? (·.1 == x)).map fun p => (true, p.2)).or (Fs.findSome? fun
    | .binds y v => if y = x then (kindG cs K xs Fs n v).map fun p => (true, p.2) else none
    | _ => none)
  | n + 1, .ADTSelector a f =>
    (match kindG cs K xs Fs n a with
    | some (t, .data s) =>
      match candidates cs K Fs a s with
      | [c] => match lookup_ctor cs c, K.at c s with
        | .Ok (.Constructor _ _ fs), some ks => (fieldKind f fs ks).map (t, ·)
        | _, _ => none
      | _ => none
    | _ => none).or
      -- the field of a construction is what it is made of
      (match a with
      | .ADT _ _ es => es.findSome? fun e =>
        if selectCheck cs (.ADTSelector a f) e then (kindG cs K xs Fs n e).map fun p : Bool × LK => (false, p.2) else none
      | _ => none)
  | n + 1, .Application f es =>
    match kindG cs K xs Fs n f with
    | some (_, .code g) => match K.apps g, es.mapM (fun e => (kindG cs K xs Fs n e).map (·.2)) with
      | some (ks, k), some ks' => if LK.eqBs ks ks' then some (false, k) else none
      | _, _ => none
    | _ => none
  | _ + 1, _ => none

/-- The first of the facts that gives kinds. -/
def kinded (Fs : List Fact) : Option (KindTab × List (Id × LK)) :=
  Fs.findSome? fun
    | .kinded K xs => some (K, xs)
    | _ => none

/-- The kind of the values of `e`, `n` deep, by the facts, and whether it surely has one. -/
def kindAt (cs : List Constructor) (Fs : List Fact) (n : Nat) (e : Expr) :
    Option (KindTab × Bool × LK) :=
  (kinded Fs).bind fun (K, xs) => (kindG cs K xs Fs n e).map (K, ·)

/-- The kind of the value that `e` has where the facts hold, where they say that it has one,
`n` deep. -/
def kindOf (cs : List Constructor) (Fs : List Fact) (n : Nat) (e : Expr) : Option (KindTab × LK) :=
  match kindAt cs Fs n e with
  | some (K, true, k) => some (K, k)
  | _ => none

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem eval_and_all {fuel : Int} {env : Env} : ∀ {es : List Expr},
    feval_andA As noGraph O P fuel env es = .Ok (.BoolV true) →
      ∀ e ∈ es, fevalA As noGraph O P fuel env e = .Ok (.BoolV true)
  | [], _, _, h => by cases h
  | a :: es, h, e, he => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hb1 =>
        subst hb1
        rcases List.mem_cons.mp he with rfl | he
        · exact eval_bool_ok.mp hb
        · exact eval_and_all h e he
      · cases h
    · cases h
    · cases h

theorem eval_or_none {fuel : Int} {env : Env} : ∀ {es : List Expr},
    feval_orA As noGraph O P fuel env es = .Ok (.BoolV false) →
      ∀ e ∈ es, fevalA As noGraph O P fuel env e = .Ok (.BoolV false)
  | [], _, _, h => by cases h
  | a :: es, h, e, he => by
    rw [feval_orA] at h
    split at h
    · next b hb =>
      split at h
      · cases h
      · next hb1 =>
        rcases List.mem_cons.mp he with rfl | he
        · rw [eval_bool_ok.mp hb]; simpa using hb1
        · exact eval_or_none h e he
    · cases h
    · cases h

theorem litsOf_eval {fuel : Int} {env : Env} : ∀ (n : Nat) (b : Bool) (e : Expr),
    fevalA As noGraph O P fuel env e = .Ok (.BoolV b) →
      ∀ p ∈ litsOf n b e, fevalA As noGraph O P fuel env p.2 = .Ok (.BoolV p.1)
  | 0, b, e, h, p, hp => by
    simp only [litsOf, List.mem_singleton] at hp; subst hp; exact h
  | n + 1, b, e, h, p, hp => by
    unfold litsOf at hp
    split at hp
    · next heq => cases heq
    · next m b' e' heq =>
      cases heq
      refine litsOf_eval n _ e' ?_ p hp
      simp only [fevalA] at h
      split at h
      · next v hv => cases h; rw [eval_bool_ok.mp hv]; simp
      · cases h
      · cases h
    · next m es heq =>
      cases heq
      obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
      simp only [fevalA] at h
      exact litsOf_eval n _ a (eval_and_all h a ha) p hp
    · next m es heq =>
      cases heq
      obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
      simp only [fevalA] at h
      exact litsOf_eval n _ a (eval_or_none h a ha) p hp
    · next m a c heq =>
      cases heq
      simp only [fevalA] at h
      split at h
      · next v hv =>
        split at h
        · next hv1 =>
          subst hv1
          rcases List.mem_append.mp hp with hp | hp
          · exact litsOf_eval n _ a (eval_bool_ok.mp hv) p hp
          · refine litsOf_eval n _ c ?_ p hp
            split at h
            · next w hw => cases h; exact eval_bool_ok.mp hw
            · cases h
            · cases h
        · cases h
      · cases h
      · cases h
    · simp only [List.mem_singleton] at hp; subst hp; exact h

theorem factLits_eval {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∀ p ∈ factLits Fs, fevalA As noGraph O P fuel env p.2 = .Ok (.BoolV p.1) := by
  intro p hp
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp hp
  cases f <;> simp only [List.not_mem_nil] at hp
  · exact litsOf_eval _ _ _ (hF _ hf) p hp
  · exact litsOf_eval _ _ _ (hF _ hf) p hp

/-- Whether the facts give the value of `t`, and `t'` is this value. -/
def factLit (Fs : List Fact) (t t' : Expr) : Bool :=
  match t' with
  | .BooleanLiteral b => (factLits Fs).any fun p => p.1 == b && exprEq 1000 p.2 t
  | _ => false

theorem factLit_equiv {Fs : List Fact} {t t' : Expr} (h : factLit Fs t t' = true) :
    Equiv (A := As) O P Fs t t' := by
  intro fuel env hF
  unfold factLit at h
  split at h
  · obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← exprEq_eq _ _ _ h.2, factLits_eval hF p hp, h.1, fevalA]
  · cases h

theorem factLit_refines {Fs : List Fact} {t t' : Expr} (h : factLit Fs t t' = true) :
    Refines (A := As) O P Fs t t' :=
  fun fuel env _ hF hv => (factLit_equiv h fuel env hF).symm.trans hv

theorem isLit_eval {Fs : List Fact} {fuel : Int} {env : Env} {b : Bool} {a : Expr} {c d : Id}
    {tps : List Ty} {vs : List Value} (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env)
    (ha : fevalA As noGraph O P fuel env a = .Ok (.ADTV d tps vs)) (h : isLit Fs b a c = true) :
    b = decide (c = d) := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  split at h
  · next b' a' c' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, he⟩ := h
    have := factLits_eval hF _ hp
    simp only [exprEq_eq _ _ _ he, fevalA, ha] at this
    simpa using this.symm
  · cases h

theorem candidates_mem {cs : List Constructor} {K : KindTab}
    {Fs : List Fact} {fuel : Int} {env : Env} {a : Expr} {s d : Id} {ks : List LK}
    {vtps : List Ty} {vs : List Value} (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env)
    (ha : fevalA As noGraph O P fuel env a = .Ok (.ADTV d vtps vs)) (hK : K.at d s = some ks)
    {k : Constructor} (hd : lookup_ctor cs d = .Ok k) : d ∈ candidates cs K Fs a s := by
  have hall : d ∈ cs.filterMap fun
      | .Constructor c _ _ => if (K.at c s).isSome then some c else none := by
    obtain ⟨hm, s', fs, rfl⟩ := lookup_ctor_mem hd
    exact List.mem_filterMap.mpr ⟨_, hm, by simp [hK]⟩
  unfold candidates
  simp only
  split
  · next c hc =>
    have := isLit_eval hF ha (List.find?_some hc)
    simp only [true_eq_decide_iff] at this
    simp [this]
  · refine List.mem_filter.mpr ⟨hall, ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    cases h : isLit Fs false a d with
    | false => rfl
    | true => have := isLit_eval hF ha h; simp at this

theorem fieldKind_select {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {f : Id} {k : LK} : ∀ {fs : List Param} {ks : List LK} {vs : List Value},
      fieldKind f fs ks = some k → Has K Cd (.tuple ks) (.TupleV vs) →
        ∃ v, select_field fs vs f = .Ok v ∧ Has K Cd k v
  | [], _, _, h, _ => by simp [fieldKind] at h
  | .Param _ _ :: _, [], _, h, _ => by simp [fieldKind] at h
  | .Param g T :: fs, k' :: ks, vs, h, hv => by
    cases hv with
    | tupleCons hv hr =>
      rw [select_field]
      simp only [fieldKind] at h
      split at h
      · next hg => cases h; exact ⟨_, by simp [hg], hv⟩
      · next hg => simp only [hg, dite_false]; exact fieldKind_select h hr

theorem has_list {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {fuel : Int} {env : Env}
    {f : Expr → Option LK} : ∀ {es : List Expr} {ks : List LK} {vs : List Value},
      (∀ e ∈ es, ∀ k v, f e = some k → fevalA As noGraph O P fuel env e = .Ok v → Has K Cd k v) →
      es.mapM f = some ks → feval_listA As noGraph O P fuel env es = .Ok vs →
        Has K Cd (.tuple ks) (.TupleV vs)
  | [], _, _, _, h, hv => by
    simp only [feval_listA, Result.Ok.injEq] at hv
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h hv; exact .tupleNil
  | e :: es, _, _, ih, h, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨T, hT, Ts, hTs, rfl⟩ := h
    simp only [feval_listA] at hv
    split at hv
    · next w hw =>
      split at hv
      · next ws hws =>
        cases hv
        exact .tupleCons (ih e List.mem_cons_self _ _ hT hw)
          (has_list (fun a ha => ih a (List.mem_cons_of_mem _ ha)) hTs hws)
      · cases hv
      · cases hv
    · cases hv
    · cases hv

section
variable {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : _}

theorem kindG_ok {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env)
    {K : KindTab} {xs : List (Id × LK)} {Cd : Vals}
    (hxs : ∀ p ∈ xs, ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧ Has K.kinds Cd p.2 w)
    (hR : Results K Cd noGraph O (.Program fns cs ss is eqm ft) As)
    (hc : ∀ c s tps ks, K.kinds c tps = some (s, ks) →
      K.targs s = tps ∧ ∃ s' fs, lookup_ctor cs c = .Ok (.Constructor c s' fs)) :
    ∀ (n : Nat) (e : Expr) {t : Bool} {k : LK}, kindG cs K xs Fs n e = some (t, k) →
      (∀ v, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v → Has K.kinds Cd k v) ∧
      (t = true → ∃ v, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v)
  | 0, _, _, _, h => by simp [kindG] at h
  | n + 1, e, t, k, h => by
    unfold kindG at h
    split at h
    · cases ‹_ = 0›
    · cases h
      simp only [fevalA, Result.Ok.injEq]
      exact ⟨fun v hv => hv ▸ .int _, fun _ => ⟨_, rfl⟩⟩
    · cases h
      simp only [fevalA, Result.Ok.injEq]
      exact ⟨fun v hv => hv ▸ .bool _, fun _ => ⟨_, rfl⟩⟩
    · next m x heq =>
      cases heq
      have hx : ∀ {w}, lookup_var (env_vars env) x = .Ok w →
          fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env (.Variable x) = .Ok w := fun h => by
        cases env; simpa [fevalA, env_vars] using h
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        obtain ⟨w, hw, hk⟩ := hxs p (List.mem_of_find?_eq_some hp)
        have hpx : p.1 = x := by simpa using List.find?_some hp
        rw [hpx] at hw
        exact ⟨fun v hv => by cases (hx hw).symm.trans hv; exact hk, fun _ => ⟨w, hx hw⟩⟩
      · obtain ⟨f, hf, hs⟩ := List.exists_of_findSome?_eq_some h
        have hh := hF f hf
        split at hs
        · next y v =>
          split at hs
          · next hy =>
            subst hy
            obtain ⟨⟨t', k'⟩, hk, he⟩ := Option.map_eq_some_iff.mp hs
            cases he
            obtain ⟨w, hw, hv⟩ := hh
            exact ⟨fun u hu => by
              cases (hx hw).symm.trans hu
              exact (kindG_ok hF hxs hR hc n v hk).1 _ hv, fun _ => ⟨w, hx hw⟩⟩
          · cases hs
        · cases hs
    · next m a f heq =>
      cases heq
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      rotate_left
      · split at h
        · next c tps es =>
          obtain ⟨e, -, h⟩ := List.exists_of_findSome?_eq_some h
          split at h
          · next hs =>
            obtain ⟨⟨t1, k1⟩, hk, he⟩ := Option.map_eq_some_iff.mp h
            cases he
            exact ⟨fun v hv => (kindG_ok hF hxs hR hc n e hk).1 v
              (selectCheck_refines (Fs := Fs) ⟨_, _, _, _, _, rfl⟩ hs _ _ v hF hv), fun h => by cases h⟩
          · cases h
        · cases h
      split at h
      · next t' s hka =>
        obtain ⟨h1, h2⟩ := kindG_ok hF hxs hR hc n a hka
        have key : ∀ u, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env a = .Ok u →
            t' = t ∧ ∃ v, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env (.ADTSelector a f) = .Ok v ∧
              Has K.kinds Cd k v := by
          intro u hu
          cases h1 u hu with
          | @data _ d vtps ks vs hd hvs =>
            obtain ⟨ht, s', fs, hl⟩ := hc _ _ _ _ hd
            have hd := KindTab.at_of hd ht
            have hm := candidates_mem (cs := cs) hF hu hd hl
            split at h
            · next c heq =>
              rw [heq] at hm
              cases List.mem_singleton.mp hm
              simp only [hl, hd] at h
              obtain ⟨k', hfk, he⟩ := Option.map_eq_some_iff.mp h
              cases he
              obtain ⟨v, h1, h2⟩ := fieldKind_select hfk hvs
              exact ⟨rfl, v, by simp only [fevalA, hu, hl, h1], h2⟩
            · cases h
        have ht : t' = t := by
          split at h
          · split at h
            · obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp h; cases he; rfl
            · cases h
          · cases h
        refine ⟨fun v hv => ?_, fun htt => ?_⟩
        · have hv0 := hv
          simp only [fevalA] at hv
          split at hv
          · next u hu =>
            obtain ⟨-, w, hw, hk⟩ := key u hu
            cases hw.symm.trans hv0; exact hk
          · cases hv
          · cases hv
        · obtain ⟨u, hu⟩ := h2 (ht.trans htt)
          obtain ⟨-, w, hw, -⟩ := key u hu
          exact ⟨w, hw⟩
      · cases h
    · next m f es heq =>
      cases heq
      split at h
      · next t' g hkf =>
        split at h
        · next ks k' ks' hap hks =>
          split at h
          · next he =>
            cases h
            refine ⟨fun v hv => ?_, fun h => by cases h⟩
            simp only [fevalA] at hv
            split at hv
            · next u hu =>
              split at hv
              · next vs hvs =>
                have hcg := (kindG_ok hF hxs hR hc n f hkf).1 u hu
                have hl := has_list (K := K.kinds) (Cd := Cd) (fun e _ k v he hv => by
                  obtain ⟨⟨t1, k1⟩, hk, he⟩ := Option.map_eq_some_iff.mp he
                  cases he
                  exact (kindG_ok hF hxs hR hc n e hk).1 v hv) hks hvs
                rw [← LK.eqBs_eq _ _ he] at hl
                cases hcg with | code hcg => exact hR.kind g ks k u hap hcg vs hl _ _ hv
              · cases hv
              · cases hv
            · cases hv
            · cases hv
          · cases h
        · cases h
      · cases h
    · cases h

theorem kindAt_ok {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env)
    {n : Nat} {e : Expr} {K : KindTab} {t : Bool} {k : LK} (h : kindAt cs Fs n e = some (K, t, k)) :
    ∃ Cd : Vals, Results K Cd noGraph O (.Program fns cs ss is eqm ft) As ∧
      (∀ c s tps ks, K.kinds c tps = some (s, ks) →
        K.targs s = tps ∧ ∃ s' fs, lookup_ctor cs c = .Ok (.Constructor c s' fs)) ∧
      (∀ v, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v → Has K.kinds Cd k v) ∧
      (t = true → ∃ v, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v) := by
  obtain ⟨⟨K', xs⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  obtain ⟨f, hf, hs⟩ := List.exists_of_findSome?_eq_some hk
  have hh := hF f hf
  split at hs
  · cases hs
    obtain ⟨Cd, hxs, hR, hc⟩ := hh
    exact ⟨Cd, hR, hc, kindG_ok hF hxs hR hc n e hp⟩
  · cases hs

theorem kindOf_eval {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env)
    (n : Nat) (e : Expr) {K : KindTab} {k : LK} (h : kindOf cs Fs n e = some (K, k)) :
    ∃ v, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v ∧
      (∃ Cd : Vals, Has K.kinds Cd k v ∧
        Results K Cd noGraph O (.Program fns cs ss is eqm ft) As) ∧ ∀ c s tps ks, K.kinds c tps = some (s, ks) →
        K.targs s = tps ∧ ∃ s' fs, lookup_ctor cs c = .Ok (.Constructor c s' fs) := by
  unfold kindOf at h
  split at h
  · next hk =>
    cases h
    obtain ⟨Cd, hR, hc, h1, h2⟩ := kindAt_ok hF hk
    obtain ⟨v, hv⟩ := h2 rfl
    exact ⟨v, hv, ⟨Cd, h1 v hv, hR⟩, hc⟩
  · cases h

end

end

/-! ## Expressions of Boolean values -/

/-- The type at which a function value takes the argument `e`, by what the facts say of its value: that
of an integer, of a Boolean, or of a variable of a fact `arg`. -/
def argTy (cs : List Constructor) (Fs : List Fact) (e : Expr) : Option Ty :=
  match e with
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | _ => match kindAt cs Fs 1000 e with
    | some (_, _, .int) => some .IntegerType
    | some (_, _, .bool) => some .BooleanType
    | _ => match e with
      | .Variable x => Fs.findSome? fun
        | .arg y T => if y = x then some T else none
        | _ => none
      | _ => none

/-- Whether the applications of `f` to `es` have values of the type `U`: `f` has a function value from
the types of the arguments to `U`, by its kind. -/
def appTy (cs : List Constructor) (Fs : List Fact) (U : Ty) (f : Expr) (es : List Expr) : Bool :=
  match kindAt cs Fs 1000 f with
  | some (K, _, .code g) => (es.mapM (argTy cs Fs)).any fun Ts => K.resFns (.FunctionType Ts U) == some g
  | _ => false

/-- Whether the values of `e` are Booleans by their kind. -/
def boolKind (cs : List Constructor) (Fs : List Fact) (e : Expr) : Bool :=
  match kindAt cs Fs 1000 e with
  | some (_, _, .bool) => true
  | _ => false

/-- Whether the values of `e` are Booleans, `n` deep, where the facts hold: those of a call of a
function of `Fact.boolFn`, of an application of a function value of Boolean results, of a variable of the type or the kind of Booleans or of a let of a
Boolean, and of the connectives and the comparisons. -/
def boolVal (cs : List Constructor) (Fs : List Fact) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => boolShaped (n + 1) e || boolKind cs Fs e ||
    match e with
    | .Variable x => Fs.any fun
      | .typed y T => y == x && Inox.Steps.Logic.isBoolTy T
      | .binds y v => y == x && boolVal cs Fs n v
      | _ => false
    | .FunctionInvocation f _ _ => Fs.any fun
      | .boolFn g => g == f
      | _ => false
    | .Application f es => appTy cs Fs .BooleanType f es
    | .IfExpr _ a b => boolVal cs Fs n a && boolVal cs Fs n b
    | .Assume _ a | .PropAssume _ a => boolVal cs Fs n a
    | _ => false

/-- `t` and `t'` have Boolean values, and the same results where their atoms do. -/
def boolEquiv (cs : List Constructor) (Fs : List Fact) (t t' : Expr) : Bool :=
  boolVal cs Fs 1000 t && boolVal cs Fs 1000 t' &&
    equivCheck (Fs.filterMap Fact.expr?) (.Not (.Not t)) (.Not (.Not t'))

/-- A let of a value that has one, whose body is `t'` where the variable is the value. -/
def letInline (cs : List Constructor) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Let x v b => (kindOf cs Fs 1000 v).isSome && (subst x v 1000 b).any (exprEq 1000 · t')
  | _ => false

/-- A tester that the testers around it decide, on a value of a datatype. -/
def tester (cs : List Constructor) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .IsConstructor a c, .BooleanLiteral b =>
    match kindOf cs Fs 1000 a with
    | some (K, .data s) =>
      let l := candidates cs K Fs a s
      if b then l.all (· == c) else !l.contains c
    | _ => false
  | _, _ => false

/-- The conjuncts of `e`, `n` deep. -/
def conjuncts : Nat → Expr → List Expr
  | n + 1, .And es => es.flatMap (conjuncts n)
  | _, e => [e]

/-- What the nested assumptions at the top of `e` assume, and their body. -/
def assumed : Expr → List Expr × Expr
  | .Assume p a => let (ps, b) := assumed a; (conjuncts 100 p ++ ps, b)
  | e => ([], e)

/-- `t` and `t'` assume the same conjuncts, in the same order, of the same body. -/
def assumeAnd (t t' : Expr) : Bool :=
  let (ps, b) := assumed t
  let (ps', b') := assumed t'
  exprEq 1000 b b' && ps.length == ps'.length &&
    (ps.zip ps').all fun (p, p') => exprEq 1000 p p'

/-- The checks of the steps that keep the result both ways, whatever their rule. -/
def exactCheck (cs : List Constructor) (Fs : List Fact) (t t' : Expr) : Bool :=
  letInline cs Fs t t' || tester cs Fs t t' || Logic.trueAssume Fs t t' || Logic.litIte Fs t t' ||
    assumeAnd t t' || boolEquiv cs Fs t t'

section
variable {As : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : _}

theorem argTy_ok {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env) {T : Ty} {e : Expr}
    {v : Value} (h : argTy cs Fs e = some T)
    (hv : fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v) :
    ArgV O (.Program fns cs ss is eqm ft) T v := by
  unfold argTy at h
  split at h
  · cases h; simp only [fevalA, Result.Ok.injEq] at hv; exact hv ▸ .int _
  · cases h; simp only [fevalA, Result.Ok.injEq] at hv; exact hv ▸ .bool _
  · split at h
    · next hk =>
      cases h
      obtain ⟨_, -, -, hk, -⟩ := kindAt_ok hF hk
      cases hk _ hv; exact .int _
    · next hk =>
      cases h
      obtain ⟨_, -, -, hk, -⟩ := kindAt_ok hF hk
      cases hk _ hv; exact .bool _
    · split at h
      · next x =>
        obtain ⟨f, hf, h⟩ := List.exists_of_findSome?_eq_some h
        have hh := hF f hf
        split at h
        · next y T' =>
          split at h
          · next hy =>
            cases h; subst hy
            obtain ⟨w, hw, ho⟩ := hh
            have hx : lookup_var (env_vars env) y = .Ok v := by
              cases env; simpa [fevalA, env_vars] using hv
            cases hw.symm.trans hx
            exact ho
          · cases h
        · cases h
      · cases h

theorem argTys_ok {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env) :
    ∀ {es : List Expr} {Ts : List Ty} {vs : List Value}, es.mapM (argTy cs Fs) = some Ts →
      feval_listA As noGraph O (.Program fns cs ss is eqm ft) fuel env es = .Ok vs →
        Ts.length = vs.length ∧ ∀ p ∈ Ts.zip vs, ArgV O (.Program fns cs ss is eqm ft) p.1 p.2
  | [], _, _, h, hv => by
    simp only [feval_listA, Result.Ok.injEq] at hv
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h hv; simp
  | e :: es, _, _, h, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨T, hT, Ts, hTs, rfl⟩ := h
    simp only [feval_listA] at hv
    split at hv
    · next w hw =>
      split at hv
      · next ws hws =>
        cases hv
        obtain ⟨hl, ih⟩ := argTys_ok hF hTs hws
        refine ⟨by simp [hl], fun p hp => ?_⟩
        rcases List.mem_cons.mp (by simpa only [List.zip_cons_cons] using hp) with rfl | hp
        · exact argTy_ok hF hT hw
        · exact ih p hp
      · cases hv
      · cases hv
    · cases hv
    · cases hv

theorem appTy_ok {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env) {f : Expr}
    {U : Ty} {es : List Expr} {v : Value} (h : appTy cs Fs U f es = true)
    (hv : fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env (.Application f es) = .Ok v) :
    OfTy cs ss U v := by
  simp only [fevalA] at hv
  split at hv
  · next u hu =>
    split at hv
    · next vs hvs =>
      unfold appTy at h
      split at h
      · next K _ g hk =>
        obtain ⟨Ts, hTs, hg⟩ := Option.any_eq_true _ _ |>.mp h
        obtain ⟨Cd, hp, -, hk, -⟩ := kindAt_ok hF hk
        obtain ⟨h1, h2⟩ := argTys_ok hF hTs hvs
        cases hk _ hu with | code hc => exact hp.type _ _ _ _ (beq_iff_eq.mp hg) hc vs h1 h2 _ _ hv
      · cases h
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem boolVal_eval {Fs : List Fact} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env) :
    ∀ (n : Nat) (e : Expr) {v : Value}, boolVal cs Fs n e = true →
      fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v → ∃ b, v = .BoolV b
  | 0, _, _, h, _ => by simp [boolVal] at h
  | n + 1, e, v, h, hv => by
    unfold boolVal at h
    rcases Bool.or_eq_true_iff.mp h with h' | h'
    · rcases Bool.or_eq_true_iff.mp h' with h' | h'
      · exact boolShaped_bool fuel env _ _ h' hv
      · unfold boolKind at h'
        split at h'
        · next hk =>
          obtain ⟨_, -, -, hk, -⟩ := kindAt_ok hF hk
          cases hk _ hv; exact ⟨_, rfl⟩
        · cases h'
    clear h
    rename _ => h
    split at h
    · next x =>
      obtain ⟨f, hf, h'⟩ := List.any_eq_true.mp h
      clear h
      rename _ => h
      have hh := hF f hf
      have hx : lookup_var (env_vars env) x = .Ok v := by
        cases env; simpa [fevalA, env_vars] using hv
      split at h
      · next y T =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨w, hw, ho⟩ := hh
        cases hw.symm.trans hx
        exact Inox.Steps.Logic.ofTy_bool h ho
      · next y u =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨w, hw, hu⟩ := hh
        cases hw.symm.trans hx
        exact boolVal_eval hF n u h hu
      · cases h
    · next f tps es =>
      obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
      have hh := hF g hg
      split at h
      · cases beq_iff_eq.mp h
        simp only [fevalA] at hv
        split at hv
        · exact hh _ _ _ _ _ hv
        · cases hv
        · cases hv
      · cases h
    · next f es => exact Inox.Steps.Logic.ofTy_bool rfl (appTy_ok hF h hv)
    · next c a b =>
      simp only [Bool.and_eq_true] at h
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · exact boolVal_eval hF n a h.1 hv
        · exact boolVal_eval hF n b h.2 hv
      · cases hv
      · cases hv
    · next p a =>
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · exact boolVal_eval hF n a h hv
        · cases hv
      · cases hv
      · cases hv
    · next p a => exact boolVal_eval hF n a h (Inox.FMono.feval_propAssume_body hv)
    · cases h

/-- The double negation of an expression whose values are Booleans has its results. -/
theorem not_not_eval {P : Program} {fuel : Int} {env : Env} {e : Expr}
    (h : ∀ v, fevalA As noGraph O P fuel env e = .Ok v → ∃ b, v = .BoolV b) :
    fevalA As noGraph O P fuel env (.Not (.Not e)) = fevalA As noGraph O P fuel env e := by
  simp only [fevalA, feval_boolA]
  cases he : fevalA As noGraph O P fuel env e with
  | Ok v => obtain ⟨b, rfl⟩ := h v he; simp
  | Stuck => rfl
  | OutOfFuel => rfl

/-- The result `r` where the propositions `ps` are assumed, one after the other. -/
noncomputable def underAll (As : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (r : Result Value) :
    List Expr → Result Value
  | [] => r
  | p :: ps => match feval_boolA As noGraph O P fuel env p with
    | .Ok b => if b = true then underAll As O P fuel env r ps else .Stuck
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

theorem underAll_append {P : Program} {fuel : Int} {env : Env} {r : Result Value} :
    ∀ ps qs : List Expr, underAll As O P fuel env r (ps ++ qs) =
      underAll As O P fuel env (underAll As O P fuel env r qs) ps
  | [], _ => rfl
  | p :: ps, qs => by simp only [List.cons_append, underAll, underAll_append ps qs]

theorem underAll_and {P : Program} {fuel : Int} {env : Env} {r : Result Value} :
    ∀ es : List Expr, underAll As O P fuel env r [.And es] = underAll As O P fuel env r es
  | [] => by simp [underAll, feval_boolA, fevalA, feval_andA]
  | e :: es => by
    have ih := underAll_and (P := P) (fuel := fuel) (env := env) (r := r) es
    simp only [underAll] at ih ⊢
    rw [feval_boolA, fevalA, feval_andA]
    rw [feval_boolA, fevalA] at ih
    cases feval_boolA As noGraph O P fuel env e with
    | Ok b => cases b <;> simp_all
    | Stuck => rfl
    | OutOfFuel => rfl

theorem underAll_conjuncts {P : Program} {fuel : Int} {env : Env} :
    ∀ (n : Nat) (e : Expr) (r : Result Value),
      underAll As O P fuel env r (conjuncts n e) = underAll As O P fuel env r [e]
  | 0, e, r => by cases e <;> rfl
  | n + 1, e, r => by
    unfold conjuncts
    split
    · next m es heq =>
      cases heq
      rw [underAll_and]
      induction es with
      | nil => rfl
      | cons a es ih =>
        rw [List.flatMap_cons, underAll_append, ih, underAll_conjuncts n a]
        rfl
    · rfl

theorem assumed_eval {P : Program} {fuel : Int} {env : Env} : ∀ e : Expr,
    fevalA As noGraph O P fuel env e =
      underAll As O P fuel env (fevalA As noGraph O P fuel env (assumed e).2) (assumed e).1 := by
  intro e
  unfold assumed
  split
  · next p a =>
    simp only [underAll_append, underAll_conjuncts, ← assumed_eval a, underAll]
    rw [fevalA]
    cases feval_boolA As noGraph O P fuel env p with
    | Ok b => cases b <;> simp
    | Stuck => rfl
    | OutOfFuel => rfl
  · rfl
termination_by e => sizeOf e

theorem assumeAnd_eval {P : Program} {fuel : Int} {env : Env} {t t' : Expr}
    (h : assumeAnd t t' = true) :
    fevalA As noGraph O P fuel env t = fevalA As noGraph O P fuel env t' := by
  have hz : ∀ {ps ps' : List Expr}, ps.length = ps'.length →
      (ps.zip ps').all (fun (p, p') => exprEq 1000 p p') = true → ps = ps' := by
    intro ps
    induction ps with
    | nil => intro ps' hl _; cases ps' <;> simp_all
    | cons p ps ih =>
      intro ps' hl h
      cases ps' with
      | nil => simp at hl
      | cons p' ps' =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
        rw [exprEq_eq _ _ _ h.1, ih (by simpa using hl) h.2]
  simp only [assumeAnd, Bool.and_eq_true, beq_iff_eq] at h
  rw [assumed_eval t, assumed_eval t', hz h.1.2 h.2, exprEq_eq _ _ _ h.1.1]

theorem exactCheck_equiv {Fs : List Fact} {t t' : Expr} (h : exactCheck cs Fs t t' = true) :
    Equiv (A := As) O (.Program fns cs ss is eqm ft) Fs t t' := by
  intro fuel env hF
  simp only [exactCheck, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · unfold letInline at h
    split at h
    · next x v b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨K, k⟩, hk⟩ := Option.isSome_iff_exists.mp h.1
      obtain ⟨w, hw, -⟩ := kindOf_eval hF _ _ hk
      cases hs : subst x v 1000 b with
      | none => simp [hs] at h
      | some b' =>
        simp only [hs, Option.any_some] at h
        simp only [fevalA, hw]
        rw [subst_eval hw 1000 b b' hs, exprEq_eq _ _ _ h.2]
    · cases h
  · unfold tester at h
    split at h
    · next a c b =>
      split at h
      · next K s hk =>
        obtain ⟨w, hw, ⟨Cd, hk, -⟩, hc⟩ := kindOf_eval hF _ _ hk
        cases hk with
        | @data _ d vtps ks vs hd hvs =>
          obtain ⟨ht, s', fs, hl⟩ := hc _ _ _ _ hd
          have hd := KindTab.at_of hd ht
          have hm := candidates_mem (cs := cs) hF hw hd hl
          simp only [fevalA, hw]
          split at h
          · next hb =>
            subst hb
            have := beq_iff_eq.mp (List.all_eq_true.mp h d hm)
            simp [this]
          · next hb =>
            have hb : b = false := by simpa using hb
            subst hb
            have : c ≠ d := fun he => by subst he; simp [hm] at h
            simp [this]
      · cases h
    · cases h
  · unfold Logic.trueAssume at h
    split at h
    · next b => rw [← exprEq_eq _ _ _ h]; simp [fevalA, feval_boolA]
    · cases h
  · unfold Logic.litIte at h
    split at h
    · next c a b => rw [← exprEq_eq _ _ _ h]; cases c <;> simp [fevalA, feval_boolA]
    · cases h
  · exact assumeAnd_eval h
  · simp only [boolEquiv, Bool.and_eq_true] at h
    rw [← not_not_eval fun v => boolVal_eval hF _ _ h.1.1,
      ← not_not_eval (e := t') fun v => boolVal_eval hF _ _ h.1.2]
    exact equivCheck_equiv h.2 fuel env hF

end

/-! ## Functions of Boolean results -/

/-- The expression `e` gives a Boolean, where the variables `xs` have Boolean values and the
calls of the functions of `B` do. -/
def boolBody (B : List Id) : List Id → Expr → Bool
  | xs, .Variable x => xs.contains x
  | xs, .IfExpr _ a b => boolBody B xs a && boolBody B xs b
  | xs, .Let x v b => boolBody B (if boolBody B xs v then x :: xs else xs.filter (· != x)) b
  | xs, .Assume _ b | xs, .PropAssume _ b => boolBody B xs b
  | _, .FunctionInvocation f _ _ => B.contains f
  | _, e => boolShaped 1 e

/-- The functions of `B` whose bodies give Booleans where the calls of those of `B` do. -/
def boolFnStep (fns : List FunDef) (B : List Id) : List Id :=
  B.filter fun f => match lookup_fun fns f with
    | .Ok (.FunDef _ _ _ _ _ body) => boolBody B [] body
    | _ => false

/-- `boolFnStep` until it keeps its functions, at most `n` times. -/
def boolFnIter (fns : List FunDef) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, B =>
    let B' := boolFnStep fns B
    if B'.length == B.length then B else boolFnIter fns n B'

/-- The functions whose calls that have values have Boolean ones, by their bodies. -/
def boolFns (fns : List FunDef) : List Id :=
  boolFnIter fns (fns.length + 1) (fns.map fun | .FunDef f _ _ _ _ _ => f)

theorem boolFnIter_ok {fns : List FunDef} : ∀ (n : Nat) (B : List Id),
    ∀ f ∈ boolFnIter fns n B, ∃ g tps ps pts r body,
      lookup_fun fns f = .Ok (.FunDef g tps ps pts r body) ∧
        boolBody (boolFnIter fns n B) [] body = true
  | 0, _, _, h => by simp [boolFnIter] at h
  | n + 1, B, f, h => by
    simp only [boolFnIter] at h ⊢
    split at h
    · next hl =>
      have he : boolFnStep fns B = B :=
        List.filter_sublist.eq_of_length (beq_iff_eq.mp hl)
      simp only [hl, ite_true]
      have hf : f ∈ boolFnStep fns B := he.symm ▸ h
      have hf := (List.mem_filter.mp hf).2
      split at hf
      · next g tps ps pts r body hb => exact ⟨g, tps, ps, pts, r, body, hb, hf⟩
      · cases hf
    · next hl =>
      simp only [hl]
      exact boolFnIter_ok n _ f h

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem boolBody_eval {B : List Id} {fuel : Int}
    (ihc : ∀ f ∈ B, ∀ tps tenv vs v, fcallA As noGraph O P fuel f tps tenv vs = .Ok v →
      ∃ b, v = .BoolV b) :
    ∀ (e : Expr) (xs : List Id) (env : Env) (v : Value),
      (∀ x ∈ xs, ∀ w, lookup_var (env_vars env) x = .Ok w → ∃ b, w = .BoolV b) →
      boolBody B xs e = true → fevalA As noGraph O P fuel env e = .Ok v → ∃ b, v = .BoolV b := by
  intro e xs env v hx h hv
  unfold boolBody at h
  split at h
  · next x =>
    exact hx x (List.contains_iff_mem.mp h) v (by cases env; simpa [fevalA, env_vars] using hv)
  · next c a b =>
    simp only [Bool.and_eq_true] at h
    simp only [fevalA] at hv
    split at hv
    · split at hv
      · exact boolBody_eval ihc a xs env v hx h.1 hv
      · exact boolBody_eval ihc b xs env v hx h.2 hv
    · cases hv
    · cases hv
  · next x a b =>
    simp only [fevalA] at hv
    split at hv
    · next w hw =>
      refine boolBody_eval ihc b _ _ v ?_ h hv
      intro y hy u hu
      have hl : lookup_var (env_vars (env_bind env x w)) y =
          if y = x then .Ok w else lookup_var (env_vars env) y := by
        cases env; by_cases hyx : y = x <;> simp [env_bind, env_vars, lookup_var, hyx]
      rw [hl] at hu
      split at hu
      · next hyx =>
        cases hu
        split at hy
        · next hb => exact boolBody_eval ihc a xs env _ hx hb hw
        · subst hyx; simp at hy
      · next hyx =>
        refine hx y ?_ u hu
        split at hy
        · exact (List.mem_cons.mp hy).resolve_left hyx
        · exact (List.mem_filter.mp hy).1
    · cases hv
    · cases hv
  · next p b =>
    simp only [fevalA] at hv
    split at hv
    · split at hv
      · exact boolBody_eval ihc b xs env v hx h hv
      · cases hv
    · cases hv
    · cases hv
  · next p b => exact boolBody_eval ihc b xs env v hx h (Inox.FMono.feval_propAssume_body hv)
  · next f tps es =>
    simp only [fevalA] at hv
    split at hv
    · exact ihc f (List.contains_iff_mem.mp h) _ _ _ _ hv
    · cases hv
    · cases hv
  · exact boolShaped_bool fuel env _ _ h hv
termination_by e => sizeOf e

theorem boolFns_hold {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _} (fuel : Int) (env : Env) :
    ∀ f ∈ (boolFns fns).map Fact.boolFn,
      f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel env := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have key : ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ f ∈ boolFns fns, ∀ tps tenv vs v,
      fcallA As noGraph O (.Program fns cs ss is eqm ft) n f tps tenv vs = .Ok v →
        ∃ b, v = .BoolV b := by
    intro k
    induction k with
    | zero =>
      intro n hn f hf tps tenv vs v h
      rw [fcallA] at h
      split at h
      · cases h
      · omega
    | succ k ih =>
      intro n hn f hf tps tenv vs v h
      obtain ⟨g, tparams, params, pts, rt, body, hb, hB⟩ := boolFnIter_ok _ _ f hf
      rw [fcallA] at h
      split at h
      · cases h
      · simp only [hb] at h
        split at h
        · exact boolBody_eval (fun f hf => ih (n - 1) (by omega) f hf) body [] _ v (by simp) hB h
        · cases h
        · cases h
  exact fun n => key n.toNat n (Nat.le_refl _) g hg

end

end Inox.Steps.Exact
