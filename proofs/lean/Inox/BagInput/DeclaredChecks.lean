/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueChecksHooks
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
# The encodings of values of declared types pass value checks

The hooks of `value_rel` (`QHooks`) for `QD`: the encoding of a value of a type of the sorts of the
input (`declared_type` of its erasure) is checked by `value_checks` in the encoded program, at the
encoded type, under instances that `instances-ok` accepts:

- sets and maps, whatever the kinds of their elements and keys: the scalars among their encodings
  are distinct where those among the values are (`prims_distinct_rel`), since scalars are their own
  encodings (`rel_prim`);
- pure closures: a closure checked at a declared type of functions has parameters of declared types
  (`declared_params_of_erase`), since `value_checks` asks that their erasures be those of the type.

The closures of lambda entries are those that `QLD` describes.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Joined

/-! ## Declared types, up to erasure -/

section Declared
variable {ss : List ADTSort}

theorem declared_types_split : ∀ {ts us : List Ty}, declared_types ss (append_types ts us) = true →
    declared_types ss ts = true ∧ declared_types ss us = true
  | [], _, h => ⟨rfl, h⟩
  | t :: ts, us, h => by
    simp only [append_types, declared_types, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, (declared_types_split h.2).1⟩, (declared_types_split h.2).2⟩

mutual
/-- A type whose erasure is declared is declared: `declared_type` doesn't read the predicates of
refinements. -/
theorem declared_of_erase : ∀ t : Ty, declared_type ss (erase t) = true → declared_type ss t = true
  | .TupleType ts, h => by
    simp only [erase, declared_type] at h ⊢; exact declared_of_erase_all ts h
  | .SetType u, h => by simp only [erase, declared_type] at h ⊢; exact declared_of_erase u h
  | .BagType u, h => by simp only [erase, declared_type] at h ⊢; exact declared_of_erase u h
  | .MapType u w, h => by
    simp only [erase, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_erase u h.1, declared_of_erase w h.2⟩
  | .FunctionType ts u, h => by
    simp only [erase, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_erase_all ts h.1, declared_of_erase u h.2⟩
  | .ADTType s ts, h => by
    simp only [erase, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨by simpa only [same_arity_erase] using h.1, declared_of_erase_all ts h.2⟩
  | .RefinementType _ u _, h => by
    simp only [erase, declared_type] at h ⊢; exact declared_of_erase u h
  | .PiType ps u, h => by
    simp only [erase, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_params_of_erase ps h.1, declared_of_erase u h.2⟩
  | .SigmaType ps u, h => by
    simp only [erase, declared_type, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := declared_types_split h
    simp only [declared_types, Bool.and_eq_true] at h2
    exact ⟨declared_params_of_erase ps h1, declared_of_erase u h2.1⟩
  | .PropType, h => h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => rfl

theorem declared_of_erase_all : ∀ ts : List Ty, declared_types ss (erase_all ts) = true →
    declared_types ss ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, declared_types, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_erase t h.1, declared_of_erase_all ts h.2⟩

theorem declared_params_of_erase : ∀ ps : List Param, declared_types ss (erase_params ps) = true →
    declared_params ss ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [erase_params, declared_types, declared_params, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_erase t h.1, declared_params_of_erase ps h.2⟩
end

theorem mem_erase_all {t : Ty} : ∀ {ts : List Ty}, t ∈ erase_all ts → ∃ u ∈ ts, t = erase u
  | [], h => by simp [erase_all] at h
  | u :: ts, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨u, List.mem_cons_self, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := mem_erase_all h
      exact ⟨w, List.mem_cons_of_mem _ hw, rfl⟩

theorem erase_mem_erase_all {t : Ty} : ∀ {ts : List Ty}, t ∈ ts → erase t ∈ erase_all ts
  | [], h => by cases h
  | u :: ts, h => by
    simp only [erase_all, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (erase_mem_erase_all h)

theorem erase_params_types : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => rfl
  | .Param _ t :: ps => by simp only [erase_params, param_types, erase_all, erase_params_types ps]

theorem declared_ctx_zip {ids : List Id} {ts : List Ty} (h : declared_types ss ts = true) :
    ∀ x u, ctx_type (zip_params ids ts) x = some u → declared_type ss u = true :=
  fun _ _ hx => declared_types_mem _ h _ (ctx_type_zip_memT hx)

/-- The types of the fields of a constructor of declared fields, at declared type arguments, are
declared. -/
theorem declared_field_types {cs : List Constructor}
    (hcsd : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → declared_params ss fl = true)
    {s c : Id} {tps fts : List Ty} (hf : field_types cs ss s tps c = some fts)
    (ht : declared_types ss tps = true) : declared_types ss fts = true := by
  unfold field_types at hf
  split at hf
  · rename_i d s2 fields hl
    split at hf
    · split at hf
      · cases hf
        exact declared_subst_types (declared_ctx_zip ht) _
          (declared_param_types _ (hcsd _ _ _ (lookup_ctor_mem hl)))
      · cases hf
    · cases hf
  · cases hf

end Declared

/-! ## Sets and maps -/

section Collections
variable {O : Oracle} {Ps P : Program} {N : Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {K : EncCfg}

/-- Values that relate to distinct values are distinct, whatever their kind. -/
theorem distinct_fwd {inv bi eq b1 b2 : Id} (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {k : Kind}
    {xs xs' : List Value} (h : SetOps.Each (Rel O P N R E T0 S k) xs xs')
    (hd : ∃ fuel, distinct_values O Ps fuel xs = .Ok true) :
    ∃ fuel, distinct_values O P fuel xs' = .Ok true := by
  obtain ⟨fuel, hf⟩ := hd
  obtain ⟨m, _, hm⟩ := SetOps.distinct_up hB.sound (rel_value_eq hB) (rel_closure hB k) h hf
  exact ⟨m, hm m (Int.le_refl _)⟩

/-- The encoding of a set whose encoded elements are checked. -/
theorem set_checkD {inv bi eq b1 b2 : Id} (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hR : PrimSame R) {gt0 : List Inst}
    {L0 : List LambdaEntry} {gt' : List Inst} {L' : List LambdaEntry} {u t t' : Ty}
    {xs xs' : List Value}
    (hc : value_checks O Ps gt0 L0 (.SetType u) (.SetV t xs) = true)
    (hr : Rel O P N R E T0 S (kindOf K (.SetType u)) (.SetV t xs) (.SetV t' xs'))
    (h : ∀ x' ∈ xs', value_checks O P gt' L' (encTy N (erase u)) x' = true) :
    value_checks O P gt' L' (encTy N (erase (.SetType u))) (.SetV t' xs') = true := by
  simp only [kindOf] at hr
  obtain ⟨_, _, _, _, he, he', hE, ht⟩ := rel_set_inv hr
  cases he; cases he'
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hu, hd⟩, -⟩ := hc
  simp only [erase, encTy]
  rw [value_checks]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨tyEnc_check ht hu, ⟨prims_distinct_rel hR hE hd.1, distinct_fwd hB hE hd.2⟩⟩, all_check_of h⟩

/-- The encoding of a map whose encoded keys, values and default are checked. -/
theorem map_checkD {inv bi eq b1 b2 : Id} (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hR : PrimSame R) {gt0 : List Inst}
    {L0 : List LambdaEntry} {gt' : List Inst} {L' : List LambdaEntry} {k w kt vt kt' vt' : Ty}
    {xs xs' : List MapEntry} {d d' : Value}
    (hc : value_checks O Ps gt0 L0 (.MapType k w) (.MapV kt vt xs d) = true)
    (hr : Rel O P N R E T0 S (kindOf K (.MapType k w)) (.MapV kt vt xs d) (.MapV kt' vt' xs' d'))
    (h : ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' →
      value_checks O P gt' L' (encTy N (erase k)) a' = true ∧
        value_checks O P gt' L' (encTy N (erase w)) b' = true)
    (hd : value_checks O P gt' L' (encTy N (erase w)) d' = true) :
    value_checks O P gt' L' (encTy N (erase (.MapType k w))) (.MapV kt' vt' xs' d') = true := by
  simp only [kindOf] at hr
  obtain ⟨_, _, _, _, _, _, _, _, he, he', hE, -, hkt, hvt⟩ := rel_map_inv hr
  cases he; cases he'
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hku, hwu⟩, hdis⟩, -⟩ := hc
  simp only [erase, encTy]
  rw [value_checks]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨tyEnc_check hkt hku, tyEnc_check hvt hwu⟩, ⟨prims_distinct_rel hR hE.keys hdis.1, distinct_fwd hB hE.keys hdis.2⟩⟩,
    map_check_of h, hd⟩

end Collections

/-! ## The hooks -/

/-- The encoding `v'` of a value of the type `t`, if `t` is of the sorts `ss` of the input, is
checked in the encoded program `P` at the encoded type, with the lambdas `L'`, under instances that
`instances-ok` accepts. -/
def QD (O : Oracle) (P : Program) (L' : List LambdaEntry) (ss : List ADTSort) (N : Bags.Names)
    (t : Ty) (v' : Value) : Prop :=
  declared_type ss (erase t) = true → ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧
    value_checks O P g L' (encTy N (erase t)) v' = true

/-- What the encodings of the closures of the lambdas of the input that `L` lists give: `QD` of the
closure, from what the check of the closure in the input `Pi` gives (the erasures of the types of its
parameters, the type of its body under some instances, its captured variables and its declared type
bindings), and from `QD` of its captured values. -/
def QLD (O : Oracle) (Pi P : Program) (L' : List LambdaEntry) (ss : List ADTSort) (N : Bags.Names)
    (ps : List Param) (b : Expr) (ctx : List Param) (tys : List TypeBinding) (ps' : List Param)
    (b' : Expr) (tys' : List TypeBinding) : Prop :=
  ∀ ts u vars vars',
    erase_all (subst_types (env_subst O tys) (param_types ps)) = erase_all ts →
    (∃ gt0, instances_ok Pi gt0 gt0 = true ∧ type_of Pi gt0 (env_subst O tys)
      (append_params (zip_params (param_ids ps) (erase_all (subst_types (env_subst O tys) (param_types ps))))
        (entryCtx O tys ctx)) b = some (erase u)) →
    ctx_bound (entryCtx O tys ctx) vars = true → declared_params ss ctx = true →
    declared_params ss (env_subst O tys) = true →
    (∀ x v t, lookup_var vars x = .Ok v → ctx_type (entryCtx O tys ctx) x = some t →
      ∃ v', lookup_var vars' x = .Ok v' ∧ QD O P L' ss N (erase t) v') →
    QD O P L' ss N (.FunctionType ts u) (.ClosureV ps' b' (.Env tys' vars'))

section Hooks
variable {O : Oracle} {N : Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {K : EncCfg}
  {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes}
  {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
  {eqv2 : FunctionEquality} {ft2 : FunctionTypes} {gt : List Inst} {L L' : List LambdaEntry}
  {inv bi eq b1 b2 : Id}

/-- `combine_gen` for checks of encodings, which agreeing instances keep. -/
theorem combine_valChecks {P : Program} {α : Type} (f : α → Ty) (w : α → Value) (l : List α)
    (h : ∀ a ∈ l, ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧
      value_checks O P g L' (f a) (w a) = true) :
    ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧ ∀ a ∈ l, value_checks O P g L' (f a) (w a) = true :=
  combine_gen (fun a g => value_checks O P g L' (f a) (w a) = true)
    (fun _ _ _ hA h => value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h) l h

/-- The sorts of the input have the equalities in the encoded program that they have in the input. -/
theorem _root_.Inox.Encoded.ProgFit.sameEq (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {s : Id}
    (hs : ∃ srt, lookup_sort ss s = .Ok srt) : sort_has_equality ss' s = sort_has_equality ss s := by
  obtain ⟨srt, hs⟩ := hs
  simp only [sort_has_equality, hs, hF.sort _ _ hs]

/-- The encodings of types with an equality have one in the encoded program. -/
theorem _root_.Inox.Encoded.ProgFit.eqEnc (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) :
    (∀ t, eq_type ss (eq_sorts cs ss true) true t = true →
      eq_type ss' (eq_sorts cs' ss' true) true (encTy N t) = true) ∧
    ∀ ts, eq_types ss (eq_sorts cs ss true) true ts = true →
      eq_types ss' (eq_sorts cs' ss' true) true (encTys N ts) = true := by
  have hw : (true && sort_has_equality ss' N.wbag) = true := by
    obtain ⟨_, hwbag⟩ := hF.wrap
    simp [sort_has_equality, hwbag]
  have hE : ∀ s, sort_has_equality ss s = true → sort_has_equality ss' s = true := fun s h => by
    rw [hF.sameEq, h]
    simp only [sort_has_equality] at h
    split at h
    · next hs => exact ⟨_, hs⟩
    · cases h
  have hA : ∀ s ts, sort_arity_fits ss s ts = true → sort_arity_fits ss' s (encTys N ts) = true := by
    intro s ts h
    rw [arity_congr _ _ (encTys_len N ts)]
    simp only [sort_arity_fits] at h ⊢
    split at h
    · next hs => rw [hF.sort s _ hs]; exact h
    · cases h
  exact ⟨eq_type_encTy hw hE hF.eqSorts hA, eq_types_encTys hw hE hF.eqSorts hA⟩

/-- The encoded fields of a sort have an equality where the check asks for one. -/
theorem _root_.Inox.Encoded.ProgFit.fieldsEq (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {s : Id}
    (hs : ∃ srt, lookup_sort ss s = .Ok srt) {ts : List Ty}
    (h : (!sort_has_equality ss s || eq_types ss (eq_sorts cs ss true) true ts) = true) :
    (!sort_has_equality ss' s || eq_types ss' (eq_sorts cs' ss' true) true (encTys N ts)) = true := by
  rw [hF.sameEq hs]
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp id (hF.eqEnc.2 ts)

/-- The trees of the encodings of the elements of bags have an equality. -/
theorem _root_.Inox.Encoded.ProgFit.treeEq (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {t : Ty}
    (h : eq_type ss (eq_sorts cs ss true) true t = true) :
    eq_type ss' (eq_sorts cs' ss' true) true (.ADTType N.bag [encTy N t]) = true := by
  obtain ⟨_, hbag, _⟩ := hF.bagSort
  simp [eq_type, eq_types, sort_has_equality, hbag, hF.bagEq, sort_arity_fits, ids_fit, hF.eqEnc.1 t h]

/-- The hooks of `value_rel` for `QD`, for an input whose functions have no type parameters
(`ProgFit`), whose constructors have fields of declared types, and whose instances `instances-ok`
accepts. -/
theorem qHooksD
    (hB : BaseCore O (.Program fs cs ss is' eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) N R E T0 S
      inv bi eq b1 b2)
    (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hO : O.SoundRest)
    (hRp : PrimSame R)
    (hIF : InstsFit N K (.Program fs cs ss is' eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2))
    (hKv : ∀ x t, occurs_free_type x (K.elemTy t) = false)
    (hKd : ∀ t, declared_type ss t = true → declared_type ss (K.elemTy t) = true)
    (hcsd : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → declared_params ss fl = true)
    (hgtd : InstResults (declared_type ss) gt) :
    QHooks O (.Program fs' cs' ss' is2 eqv2 ft2) N R E T0 S K fs cs ss is' eqv ft gt L
      (QD O (.Program fs' cs' ss' is2 eqv2 ft2) L' ss N)
      (QLD O (.Program fs cs ss is' eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) L' ss N) where
  base := fun t v v' hb hc hr _ =>
    ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h, base_check hRp hb hc hr _ _ _⟩
  tuple := by
    intro ts xs xs' hc hr hq hd
    simp only [erase, declared_type] at hd
    obtain ⟨g, hok, hfo, hall⟩ := combine_valChecks (P := .Program fs' cs' ss' is2 eqv2 ft2) (L' := L')
      (fun p : Ty × Value => encTy N (erase p.1)) Prod.snd (ts.zip xs')
      (fun p hp => hq p hp (declared_types_mem _ hd _ (erase_mem_erase_all (List.of_mem_zip hp).1)))
    exact ⟨g, hok, hfo, tuple_check hc hr hall⟩
  adt := by
    intro s tps c vtps xs fts tps' xs' hf hc hr hq hd
    simp only [erase, declared_type, Bool.and_eq_true] at hd
    have hfd := declared_field_types hcsd hf (declared_of_erase_all _ hd.2)
    obtain ⟨g, hok, hfo, hall⟩ := combine_valChecks (P := .Program fs' cs' ss' is2 eqv2 ft2) (L' := L')
      (fun p : Ty × Value => encTy N (erase p.1)) Prod.snd ((erase_all fts).zip xs')
      (fun p hp => hq p hp (by
        obtain ⟨t', ht', e⟩ := mem_erase_all (List.of_mem_zip hp).1
        rw [e, erase_erase]
        exact declared_erase _ _ (declared_types_mem _ hfd _ ht')))
    obtain ⟨gE, hokE, hcall, -⟩ := value_insts (L := []) hF hIF hgt (by simp) (by simp)
    have hfoE := Inox.Joined.funsOk_of_ok hokE
    have hA : InstAgree (instL g) (instL (gE ++ g)) := instAgree_shadow hokE hok hfoE
    exact ⟨gE ++ g, instances_ok_append hokE hok hfoE, funsOk_append hfoE hfo,
      adt_check (fun _ _ _ _ _ h => hF.fieldsEnc h) hf hc hr
        (fun hqk _ hfe => equality_ok_append _
          (equality_ok_enc hF (instDecl_of_all hgt) (instDecl_of_all hokE) hcall.1 hfe (equality_ok_erase hqk)))
        (hF.fieldsEq (by simp only [field_types] at hf; split at hf
                         · split at hf
                           · next hs => exact ⟨_, hs⟩
                           · cases hf
                         · cases hf))
        fun p hp => value_checks_mono hA _ _ (Nat.lt_succ_self _) _ (hall p hp)⟩
  set := by
    intro u t xs t' xs' hc hr hq hd
    simp only [erase, declared_type] at hd
    obtain ⟨g, hok, hfo, hall⟩ := combine_valChecks (P := .Program fs' cs' ss' is2 eqv2 ft2) (L' := L')
      (fun _ => encTy N (erase u)) id xs' (fun x hx => hq x hx hd)
    exact ⟨g, hok, hfo, set_checkD hB hRp hc hr hall⟩
  bag := by
    intro u t xs ys hc hys hr hd
    simp only [erase, declared_type] at hd
    obtain ⟨g, hok, hfo, hall⟩ := combine_gen
      (fun (e : BagEntry) g => match e with
        | .BagEntry y _ => value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L'
          (encTy N (erase u)) y = true)
      (fun e g g' hA h => by
        obtain ⟨y, n⟩ := e
        exact value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h) ys
      (fun e he => by
        obtain ⟨y, n⟩ := e
        exact entriesRel_right hys y n he hd)
    have hq : eq_type ss (eq_sorts cs ss true) true (erase u) = true := by
      have hc' := hc
      rw [value_checks] at hc'
      simp only [bag_elem_type, Bool.and_eq_true] at hc'
      exact hc'.1.1.2
    have hdE := hF.declEnc _ hd
    obtain ⟨gE, hokE, -, hbg, -⟩ := value_insts (L := [encTy N (erase u)]) hF hIF hgt
      (by simp [erase_encTy_erase]) (by simpa using hdE)
    have hfoE := Inox.Joined.funsOk_of_ok hokE
    have heq := fun A hA hc => (hbg A hA hc).2.2
    have hA : InstAgree (instL g) (instL (gE ++ g)) := instAgree_shadow hokE hok hfoE
    exact ⟨gE ++ g, instances_ok_append hokE hok hfoE, funsOk_append hfoE hfo,
      bag_check hF.bags hF.bagSort hF.wrap (hB.erased _)
        (equality_ok_append _ (wrap_equality_ok hF (erase_encTy_erase u)
          (heq _ (by simp) (hF.cmpEnc hq hdE)))) (hF.treeEq hq) hc
        (entriesRel_mono hys fun y n hm _ =>
          value_checks_mono hA _ _ (Nat.lt_succ_self _) _ (hall (.BagEntry y n) hm)) hr⟩
  map := by
    intro k w kt vt xs d kt' vt' xs' d' hc hr hq hd hdd
    simp only [erase, declared_type, Bool.and_eq_true] at hdd
    obtain ⟨g, hok, hfo, hall⟩ := combine_gen
      (fun (e : MapEntry) g => match e with
        | .MapEntry a b => value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase k)) a = true ∧
          value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase w)) b = true)
      (fun e g g' hA h => by
        obtain ⟨a, b⟩ := e
        exact ⟨value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h.1,
          value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h.2⟩) xs'
      (fun e he => by
        obtain ⟨a, b⟩ := e
        obtain ⟨ga, hoka, hfoa, hca⟩ := (hq a b he).1 hdd.1
        obtain ⟨gb, hokb, hfob, hcb⟩ := (hq a b he).2 hdd.2
        exact ⟨ga ++ gb, instances_ok_append hoka hokb hfoa, funsOk_append hfoa hfob,
          value_checks_mono (by rw [instL_append]; exact instAgree_append _ _) _ _ (Nat.lt_succ_self _) _ hca,
          value_checks_mono (instAgree_shadow hoka hokb hfoa) _ _ (Nat.lt_succ_self _) _ hcb⟩)
    obtain ⟨gd, hokd, hfod, hcd⟩ := hd hdd.2
    refine ⟨g ++ gd, instances_ok_append hok hokd hfo, funsOk_append hfo hfod, ?_⟩
    have hA1 : InstAgree (instL g) (instL (g ++ gd)) := by rw [instL_append]; exact instAgree_append _ _
    refine map_checkD hB hRp hc hr (fun a' b' hm => ?_)
      (value_checks_mono (instAgree_shadow hok hokd hfo) _ _ (Nat.lt_succ_self _) _ hcd)
    have := hall _ hm
    exact ⟨value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ this.1,
      value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ this.2⟩
  refine := fun x u p v' h hd => by simp only [erase] at hd ⊢; exact h hd
  closure := by
    intro ts u ps b tys vars c ps' b' tys' vars' hc hcb hcap hty hr hQv hcv hbr hd
    have hpts0 : erase_all (subst_types (env_subst O tys) (param_types ps)) = erase_all ts := by
      have hc' := hc
      rw [value_checks] at hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      exact hc'.1
    rcases hbr with ⟨hp, rfl, hdc, hgf, -, rfl, rfl, rfl⟩ | ⟨hds, ctx, -, hdc, rfl, hql⟩
    · -- the captured values of the context
      obtain ⟨gc, hokc, hfoc, hallc⟩ := combine_gen (P := .Program fs' cs' ss' is2 eqv2 ft2)
        (fun x g => ∀ v t, occurs_free x (.Lambda ps b) = true → lookup_var vars x = .Ok v →
          ctx_type c x = some t → ∃ v', lookup_var vars' x = .Ok v' ∧
            value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase t)) v' = true)
        (fun x g g' hA h v t h1 h2 h3 => by
          obtain ⟨v', hv', hc'⟩ := h v t h1 h2 h3
          exact ⟨v', hv', value_checks_mono hA _ _ (Nat.lt_succ_self _) _ hc'⟩)
        (param_ids c) (fun x _ => by
          by_cases hx : ∃ v t, occurs_free x (.Lambda ps b) = true ∧ lookup_var vars x = .Ok v ∧
              ctx_type c x = some t
          · obtain ⟨v, t, h1, h2, h3⟩ := hx
            obtain ⟨v', hv', hq⟩ := hQv x v t h2 h3
            obtain ⟨g, hok, hfo, hcg⟩ := hq (by
              rw [erase_erase]; exact declared_erase _ _ (ctxDeclared_params hdc x t h3))
            refine ⟨g, hok, hfo, fun v1 t1 _ h2' h3' => ?_⟩
            rw [h2] at h2'; cases h2'
            rw [h3] at h3'; cases h3'
            exact ⟨v', hv', by rw [erase_erase] at hcg; exact hcg⟩
          · exact ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h,
              fun v t h1 h2 h3 => absurd ⟨v, t, h1, h2, h3⟩ hx⟩)
      -- the body
      have hT : type_of (.Program fs cs ss is' eqv ft) gt [] (bodyCtx [] c ps) b = some (erase u) := by
        simp only [is_type] at hty
        split at hty
        · rename_i T hT; simp only [decide_eq_true_eq] at hty; subst hty; exact hT
        · cases hty
      have hpts : erase_all (param_types ps) = erase_all ts := by
        simp only [env_subst] at hpts0
        rw [← erase_substs_nil]; exact hpts0
      -- the parameters, of the types that the declared type of the closure erases to
      have hps : declared_params ss ps = true := by
        simp only [erase, declared_type, Bool.and_eq_true] at hd
        refine declared_params_of_erase ps ?_
        rw [erase_params_types, hpts]; exact hd.1
      have hTy : ∀ ctx e T, CtxDeclared ss ctx → pure_expr ss e = true →
          type_of (.Program fs cs ss is' eqv ft) gt [] ctx e = some T → declared_type ss T = true :=
        fun ctx e T hc he hT => type_of_declared' hcsd hgtd (fun x u h => by simp [ctx_type] at h) hc he hT
      have hbp : pure_expr ss' (enc N K (.Program fs cs ss is' eqv ft) gt [] (bodyCtx [] c ps) b) = true :=
        pure_enc (sub := []) hF.declEnc hKd (fun x u h => by simp [ctx_type] at h) hTy _ _
          (bodyCtx_declared hps hdc) hp
      obtain ⟨gb, hokb, hfob, htb, hdb, -⟩ := enc_typed_insts (K := K) hF hIF hgt hT (gapFree_body hgf) (tysDecl_of_pure hbp)
      refine ⟨gb ++ gc, instances_ok_append hokb hokc hfob, funsOk_append hfob hfoc, ?_⟩
      refine closure_enc_check (Pi := .Program fs cs ss is' eqv ft) (P' := .Program fs' cs' ss' is2 eqv2 ft2)
        hO hKv hF.declEnc hKd
        hTy
        hpts hp hps hdc hcb (fun x v t h1 h2 h3 => ?_) hcv
        (type_of_mono (by rw [instL_append]; exact instAgree_append _ _)
          (encLamBody_typed hdb hT (erase_erase u) htb))
      obtain ⟨v', hv', hcv'⟩ := hallc x (mem_ids_of_ctx_type h3) v t h1 h2 h3
      exact ⟨v', hv', value_checks_mono (instAgree_shadow hokb hokc hfob) _ _ (Nat.lt_succ_self _) _ hcv'⟩
    · exact hql ts u vars vars' hpts0 ⟨gt, hgt, is_type_inv hty⟩ hcb hdc hds hQv hd

end Hooks

end Inox.Encoded
