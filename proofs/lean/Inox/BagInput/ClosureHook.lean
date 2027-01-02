/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.AnnBag
public import Inox.BagInput.LamEncOf
public import Inox.BagInput.GapFreePure
public import Inox.BagInput.BagsOkTyped
public import Inox.BagInput.ProgFitCheck
public import Inox.KeyKindSubst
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
# The hook of closures of `Ann` for a coverage

`closureHook_of_fit` gives the hook of closures of `annHooks_declared`: for a pure closure, `gapFree` from
`pure_expr` (`gapFree_pure`), the signature from `closureFit_nil_of`, and `bagsOk` as given; for the
closures of the lambdas of the input, `LamEnc` from `lamEnc_of`; and at the captured types, the
types without the datatype of the encoder or propositions, from `declared_params` where the
datatype of the encoder isn't a sort of the program.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section Declared
variable {ss : List ADTSort} {N : Inox.Bags.Names}

mutual
/-- A declared type doesn't mention the datatype of the encoder, where it isn't a sort. -/
theorem declared_noBag (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ t : Ty, declared_type ss t = true → noBag N t = true
  | .TupleType ts, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBags hW ts h
  | .SetType u, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .BagType u, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .MapType u w, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW u h.1, declared_noBag hW w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBags hW ts h.1, declared_noBag hW u h.2⟩
  | .ADTType s ts, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    refine ⟨?_, declared_noBags hW ts h.2⟩
    have h1 := h.1
    split at h1
    · rename_i ha
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      exact hW _ ha
    · cases h1
  | .RefinementType _ u _, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .PiType ps u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBagPs hW ps h.1, declared_noBag hW u h.2⟩
  | .SigmaType ps u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBagPs hW ps h.1, declared_noBag hW u h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [noBag]
theorem declared_noBags (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ ts : List Ty, declared_types ss ts = true → noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW t h.1, declared_noBags hW ts h.2⟩
theorem declared_noBagPs (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ ps : List Param, declared_params ss ps = true → noBagPs N ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, noBagPs, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW t h.1, declared_noBagPs hW ps h.2⟩
end

/-- The types of a declared context are declared. -/
theorem declared_ctx_type : ∀ {c : List Param} {x : Id} {t : Ty}, declared_params ss c = true →
    ctx_type c x = some t → declared_type ss t = true
  | [], _, _, _, h => by simp [ctx_type] at h
  | .Param y u :: c, x, t, hd, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    simp only [ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_ctx_type hd.2 h

theorem declared_mem : ∀ {c : List Param} {x : Id} {t : Ty}, declared_params ss c = true →
    Param.Param x t ∈ c → declared_type ss t = true
  | [], _, _, _, h => by cases h
  | .Param _ _ :: c, x, t, hd, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    rcases List.mem_cons.1 h with e | h
    · cases e; exact hd.1
    · exact declared_mem hd.2 h

end Declared

/-- The sorts of the input are sorts of the signature of the coverage, with as many type parameters
as it gives them, and those with type parameters are sorts whose kinds hold them (`genOf`). -/
def sortArityCheck (C : Coverage) (R0 : InputRead) : Bool :=
  R0.sorts.all fun | .Sort s xs _ _ => match sortArity C.sig s with
    | some n => xs.length == n && (xs.isEmpty || genOf C s)
    | none => false

theorem same_arity_length : ∀ {xs : List Id} {ts : List Ty}, same_arity xs ts = true → ts.length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [same_arity] at h
  | _ :: xs, _ :: ts, h => by
    simp only [same_arity] at h; simp only [List.length_cons, same_arity_length h]

section Arity
variable {C : Coverage} {R0 : InputRead}

/-- A sort of the input has the arity that the signature gives it, and if it has type parameters, it
is one whose kind holds them. -/
theorem sortArityCheck_lookup (h : sortArityCheck C R0 = true) {s : Id} {srt : ADTSort}
    (hs : lookup_sort R0.sorts s = .Ok srt) : ∃ xs inv eqm, srt = .Sort s xs inv eqm ∧
      sortArity C.sig s = some xs.length ∧ (xs.isEmpty || genOf C s) = true := by
  obtain ⟨hm, xs, inv, eqm, rfl⟩ := lookup_sort_some hs
  simp only [sortArityCheck, List.all_eq_true] at h
  have hc := h _ hm
  refine ⟨xs, inv, eqm, rfl, ?_⟩
  split at hc
  · rename_i n hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨by rw [hn, hc.1], hc.2⟩
  · cases hc

mutual
/-- The types that the input declares have the type arguments that the signature gives their sorts. -/
theorem paramTyOk_declared (h : sortArityCheck C R0 = true) : ∀ t : Ty,
    declared_type R0.sorts t = true → paramTyOk C.sig t = true
  | .TupleType ts, hd => by
    simp only [declared_type, paramTyOk] at hd ⊢; exact paramTysOk_declared h ts hd
  | .SetType u, hd => by simp only [declared_type, paramTyOk] at hd ⊢; exact paramTyOk_declared h u hd
  | .BagType u, hd => by simp only [declared_type, paramTyOk] at hd ⊢; exact paramTyOk_declared h u hd
  | .RefinementType _ u _, hd => by
    simp only [declared_type, paramTyOk] at hd ⊢; exact paramTyOk_declared h u hd
  | .MapType u w, hd => by
    simp only [declared_type, paramTyOk, Bool.and_eq_true] at hd ⊢
    exact ⟨paramTyOk_declared h u hd.1, paramTyOk_declared h w hd.2⟩
  | .FunctionType ts u, hd => by
    simp only [declared_type, paramTyOk, Bool.and_eq_true] at hd ⊢
    exact ⟨paramTysOk_declared h ts hd.1, paramTyOk_declared h u hd.2⟩
  | .ADTType s ts, hd => by
    simp only [declared_type, paramTyOk, Bool.and_eq_true] at hd ⊢
    refine ⟨?_, paramTysOk_declared h ts hd.2⟩
    split
    · rename_i n hl
      have ha := hd.1
      split at ha
      · rename_i s' xs inv eqm hs
        obtain ⟨_, _, _, he, hn, -⟩ := sortArityCheck_lookup h hs
        cases he
        rw [hl] at hn; cases hn
        simp only [beq_iff_eq, same_arity_length ha]
      · cases ha
    · rfl
  | .PiType ps u, hd => by
    simp only [declared_type, paramTyOk, Bool.and_eq_true] at hd ⊢
    exact ⟨paramPsOk_declared h ps hd.1, paramTyOk_declared h u hd.2⟩
  | .SigmaType ps u, hd => by
    simp only [declared_type, paramTyOk, Bool.and_eq_true] at hd ⊢
    exact ⟨paramPsOk_declared h ps hd.1, paramTyOk_declared h u hd.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _
  | .TypeParameter _, _ => by simp [paramTyOk]
theorem paramTysOk_declared (h : sortArityCheck C R0 = true) : ∀ ts : List Ty,
    declared_types R0.sorts ts = true → paramTysOk C.sig ts = true
  | [], _ => rfl
  | t :: ts, hd => by
    simp only [declared_types, paramTysOk, Bool.and_eq_true] at hd ⊢
    exact ⟨paramTyOk_declared h t hd.1, paramTysOk_declared h ts hd.2⟩
theorem paramPsOk_declared (h : sortArityCheck C R0 = true) : ∀ ps : List Param,
    declared_params R0.sorts ps = true → paramPsOk C.sig ps = true
  | [], _ => rfl
  | .Param _ t :: ps, hd => by
    simp only [declared_params, paramPsOk, Bool.and_eq_true] at hd ⊢
    exact ⟨paramTyOk_declared h t hd.1, paramPsOk_declared h ps hd.2⟩
end

mutual
/-- The types that the input declares are written types of keys of `keyOkK` at the configuration of
the encoder (`kty_kindOf`). -/
theorem keyOk_declared (h : sortArityCheck C R0 = true) : ∀ t : Ty,
    declared_type R0.sorts t = true → keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true
  | .TupleType ts, hd => by
    simp only [declared_type, keyOkK] at hd ⊢; exact keyOksK_declared h ts hd
  | .SetType u, hd => by simp only [declared_type, keyOkK] at hd ⊢; exact keyOk_declared h u hd
  | .RefinementType _ u _, hd => by
    simp only [declared_type, keyOkK] at hd ⊢; exact keyOk_declared h u hd
  | .MapType u w, hd => by
    simp only [declared_type, keyOkK, Bool.and_eq_true] at hd ⊢
    exact ⟨keyOk_declared h u hd.1, keyOk_declared h w hd.2⟩
  | .SigmaType ps u, hd => by
    simp only [declared_type, keyOkK, Bool.and_eq_true] at hd ⊢
    exact ⟨keyOkPK_declared h ps hd.1, keyOk_declared h u hd.2⟩
  | .ADTType s ts, hd => by
    simp only [declared_type, Bool.and_eq_true] at hd
    obtain ⟨ha, hts⟩ := hd
    split at ha
    · rename_i s' xs inv eqm hs
      obtain ⟨_, _, _, he, hn, hg⟩ := sortArityCheck_lookup h hs
      cases he
      have hl := same_arity_length ha
      simp only [keyOkK, Bool.and_eq_true, beq_iff_eq]
      refine ⟨by rw [hl]; exact hn, ?_⟩
      have hg' : (K0 C).gen s = genOf C s := rfl
      by_cases hgs : genOf C s
      · simp only [hg', hgs, ↓reduceIte]; exact keyOksK_declared h ts hts
      · simp only [hgs, Bool.or_false, List.isEmpty_iff] at hg
        subst hg
        have : ts = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst this
        simp [hg', hgs]
    · cases ha
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _
  | .TypeParameter _, _ | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp [keyOkK]
theorem keyOksK_declared (h : sortArityCheck C R0 = true) : ∀ ts : List Ty,
    declared_types R0.sorts ts = true →
      keyOkKs (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) ts = true
  | [], _ => rfl
  | t :: ts, hd => by
    simp only [declared_types, keyOkKs, Bool.and_eq_true] at hd ⊢
    exact ⟨keyOk_declared h t hd.1, keyOksK_declared h ts hd.2⟩
theorem keyOkPK_declared (h : sortArityCheck C R0 = true) : ∀ ps : List Param,
    declared_params R0.sorts ps = true →
      keyOkKP (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) ps = true
  | [], _ => rfl
  | .Param _ t :: ps, hd => by
    simp only [declared_params, keyOkKP, Bool.and_eq_true] at hd ⊢
    exact ⟨keyOk_declared h t hd.1, keyOkPK_declared h ps hd.2⟩
end

end Arity

section Unerase
variable {N : Inox.Bags.Names}

theorem noBags_append_inv : ∀ {ts us : List Ty}, noBags N (append_types ts us) = true →
    noBags N ts = true ∧ noBags N us = true
  | [], _, h => by simpa [append_types, noBags] using h
  | t :: ts, us, h => by
    simp only [append_types, noBags, Bool.and_eq_true] at h ⊢
    have := noBags_append_inv h.2
    exact ⟨⟨h.1, this.1⟩, this.2⟩

mutual
/-- A type whose erasure doesn't mention the datatype of the encoder doesn't either. -/
theorem noBag_unerase : ∀ t : Ty, noBag N (erase t) = true → noBag N t = true
  | .BagType t, h => by simp only [noBag, erase] at h ⊢; exact noBag_unerase t h
  | .TupleType ts, h => by simp only [noBag, erase] at h ⊢; exact noBags_unerase ts h
  | .SetType t, h => by simp only [noBag, erase] at h ⊢; exact noBag_unerase t h
  | .MapType k v, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢; exact ⟨noBag_unerase k h.1, noBag_unerase v h.2⟩
  | .FunctionType ts t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_unerase ts h.1, noBag_unerase t h.2⟩
  | .ADTType s ts, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noBags_unerase ts h.2⟩
  | .RefinementType y t p, h => by simp only [noBag, erase] at h ⊢; exact noBag_unerase t h
  | .PiType ps t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_unerase ps h.1, noBag_unerase t h.2⟩
  | .SigmaType ps t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    have := noBags_append_inv h
    simp only [noBags, Bool.and_true] at this
    exact ⟨noBagPs_unerase ps this.1, noBag_unerase t this.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [noBag]
theorem noBags_unerase : ∀ ts : List Ty, noBags N (erase_all ts) = true → noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBags, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_unerase t h.1, noBags_unerase ts h.2⟩
theorem noBagPs_unerase : ∀ ps : List Param, noBags N (erase_params ps) = true → noBagPs N ps = true
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [noBagPs, erase_params, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_unerase t h.1, noBagPs_unerase ps h.2⟩
end

end Unerase

section Pure
variable {C : Coverage} {R0 : InputRead} {O : Oracle} {fs : List FunDef} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst} {L : List LambdaEntry}

/-- What `closure_rel` asks of the pure closures that check at a type without the datatype of the
encoder, where the bags of their bodies pass `bagsOk` by their typing. -/
theorem pureEnc_of_fit (hel : elemsOk C.plain = true) (hFA : FitAll C R0) (hO : O.Sound)
    (hgt : instances_ok R0.program gt gt = true) (har : sortArityCheck C R0 = true)
    (hgen : EqSorts C R0.sorts (eq_sorts R0.ctors R0.sorts true))
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors →
      (s != C.names.wbag) = true ∧ noBagPs C.names fl = true)
    (hgtB : InstResults (noBag C.names) gt) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    {ts : List Ty} {u : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars : List Binding} (hD : declared_type R0.sorts (.FunctionType ts u) = true)
    (hc : value_checks O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L (.FunctionType ts u)
      (.ClosureV ps b (.Env tys vars)) = true) :
    PureEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.ctors R0.sorts
      (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars := by
  intro c hpc
  obtain ⟨hp, rfl, hd, -, -, hty⟩ := hpc
  simp only [program_sorts] at hp hd
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hpts := hc.1
  simp only [env_subst, subst_nils] at hpts hty ⊢
  have hdt : declared_types R0.sorts ts = true := by
    simp only [declared_type, Bool.and_eq_true] at hD; exact hD.1
  have hts : noBags C.names ts = true := declared_noBags hW ts hdt
  have hdp : declared_types R0.sorts (param_types ps) = true :=
    declared_of_erase_all _ (declared_of_erase_all _ (by rw [hpts]; exact declared_erase_all _ ts hdt))
  have hpk : ∀ t ∈ param_types ps, (K_of C).paramOk t = true := fun t ht => Bool.and_eq_true_iff.2
    ⟨paramTyOk_declared har t (declared_types_mem _ hdp t ht), keyOk_declared har t (declared_types_mem _ hdp t ht)⟩
  have hpn : noBags C.names (param_types ps) = true :=
    noBags_unerase _ (noBags_unerase _ (by rw [hpts]; exact noBags_erase _ ts hts))
  have hq : ∀ t, declared_type R0.sorts t = true → noBag C.names t = true :=
    fun t ht => declared_noBag hW t ht
  have hg : gapFree C.names (K_of C) b = true := gapFree_pure hq
    (fun t ht => Bool.and_eq_true_iff.2 ⟨paramTyOk_declared har t ht, keyOk_declared har t ht⟩)
    (fun t ht => keyOk_declared har t ht) (fun g ts _ => hco g ts)
    (fun g ts hd => ucallOkOf_of_noBag fun t ht => hq t (declared_types_mem _ hd _ ht)) hp
  have hg0 : gapFree C.names { K_of C with quant := false } b = true := gapFree_pure (K := { K_of C with quant := false }) hq
    (fun t ht => Bool.and_eq_true_iff.2 ⟨paramTyOk_declared har t ht, keyOk_declared har t ht⟩)
    (fun t ht => keyOk_declared har t ht) (fun g ts _ => hco g ts)
    (fun g ts hd => ucallOkOf_of_noBag fun t ht => hq t (declared_types_mem _ hd _ ht)) hp
  refine ⟨?_, ?_, ?_⟩
  · simp only [gapFree, Bool.not_eq_true'] at hg
    simp [gapFree, anyE, gapE, hg]
    exact ⟨hpk, fun t ht => noBags_mem hpn t ht⟩
  · simp only [bagsOk]
    refine bagsOk_K_of_typed (K' := { K_of C with quant := false }) rfl hgen hcs hgtB (by simp [ctx_type])
      (fun x t hx => ?_) hg0 hty
    rw [ctx_type_append] at hx
    rcases Option.or_eq_some_iff.1 hx with ht' | ⟨-, hx⟩
    · have hm := ctx_type_zip_mem ht'
      simp only [subst_nils] at hm
      rw [hpts] at hm
      exact noBags_mem (noBags_erase _ ts hts) _ hm
    · exact hq t (declared_ctx_type hd hx)
  · obtain ⟨Te, hT, hF, hA⟩ := closureFit_nil_of (C := C) (R0 := R0) hel (hFA gt hgt) hO
    have := hA ps
    simp only [env_subst, subst_nils] at this hT hF
    exact ⟨Te, hT, hF, this (List.all_eq_true.2 hpk)⟩

end Pure

/-- The types of the context of an entry, in a substitution, are those of the entry's own
context, substituted. -/
theorem ctx_type_entry (s : List Param) : ∀ {ctx : List Param} {x : Id} {t : Ty},
    ctx_type (zip_params (param_ids ctx) (erase_all (subst_params s ctx))) x = some t →
      ∃ T, Param.Param x T ∈ ctx ∧ t = erase (subst_type s T)
  | [], _, _, h => by simp [param_ids, zip_params, ctx_type] at h
  | .Param y T :: ctx, x, t, h => by
    simp only [param_ids, subst_params, erase_all, zip_params, ctx_type] at h
    split at h
    · rename_i hxy
      cases h; subst hxy; exact ⟨T, List.mem_cons_self, rfl⟩
    · obtain ⟨T', hm, rfl⟩ := ctx_type_entry s h
      exact ⟨T', List.mem_cons_of_mem _ hm, rfl⟩

section Hook
variable {C : Coverage} {R0 : InputRead} {O : Oracle} {fs : List FunDef} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst} {L : List LambdaEntry}
  {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}

/-- `AnnHooks` for the configuration of a coverage, at the types of the sorts of the input
(`declared_type`), which are without the datatype of the encoder and without propositions, where the
fields of the constructors are such types, the sorts satisfy `EqSorts`, and the hook of closures
holds. Propositions are left out: a captured proposition is an arbitrary formula. -/
theorem annHooks_declared {C : Coverage} (hel : elemsOk C.plain = true) {O : Oracle} {P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {S : Sig}
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
    {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst} {L : List LambdaEntry}
    {Q : Ty → Value → Prop}
    {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (hgen : EqSorts C ss (eq_sorts cs ss true)) (hW : ∀ a, lookup_sort ss C.names.wbag ≠ .Ok a)
    (hcs : ∀ c c' srt fields, lookup_ctor cs c = .Ok (.Constructor c' srt fields) →
      declared_params ss fields = true)
    (hky : ∀ k, declared_type ss k = true → S.keyTy (fun i T => T = elemsAt C i) (kindOf (K_of C) k) (erase k))
    (hclo : ∀ ts u ps b tys vars, declared_type ss (.FunctionType ts u) = true →
      value_checks O (Pin fs cs ss is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      PureEnc O C.names S (elemsAt C) (K_of C) cs ss (Pin fs cs ss is' eqv ft) gt L u ps b tys vars ∧
        LamEnc O C.names S (elemsAt C) (K_of C) (Pin fs cs ss is' eqv ft) gt L QL ps b tys ∧
        ∀ c x t, PureCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c ∨
              LamCtx O (Pin fs cs ss is' eqv ft) gt L u ps b tys vars c →
          ctx_type c x = some t → declared_type ss (erase t) = true) :
    AnnHooks O P C.names R E (elemsAt C) S (K_of C) fs cs ss is' eqv ft gt L Q QL
      (fun t => declared_type ss t = true) where
  tuple ts h t ht := by simp only [declared_type] at h; exact declared_types_mem _ h t ht
  adt srt tps c fts h hft t ht := by
    simp only [declared_type, Bool.and_eq_true] at h
    unfold field_types at hft
    split at hft
    · rename_i fields hc
      split at hft
      · split at hft
        · cases hft
          exact declared_types_mem _ (declared_erase_all _ _ (declared_subst_types
            (fun x u hx => declared_types_mem _ h.2 u (ctx_type_zip_mem hx)) _
            (declared_param_types _ (hcs _ _ _ _ hc)))) t ht
        · cases hft
      · cases hft
    · cases hft
  adtEnc srt tps h := by
    simp only [declared_type, Bool.and_eq_true] at h
    have := noBags_erase C.names _ (declared_noBags hW _ h.2)
    exact ⟨.inr this, fun _ => this⟩
  set u h := by
    simp only [declared_type] at h; exact ⟨h, .inr (noBag_erase _ u (declared_noBag hW u h))⟩
  bag u t xs h hc := by
    simp only [declared_type] at h
    exact ⟨h, bagHook_of hel hgen (declared_noBag hW u h) hc⟩
  map k w h := by
    simp only [declared_type, Bool.and_eq_true] at h
    exact ⟨h.1, h.2, .inr (noBag_erase _ k (declared_noBag hW k h.1)),
      .inr (noBag_erase _ w (declared_noBag hW w h.2)), hky k h.1⟩
  refine x u p h := by simpa only [declared_type] using h
  prop e env h _ := by simp [declared_type] at h
  closure := hclo

/-- The hook of closures of `annHooks_declared` for a coverage. Pure closures take theirs from
`pureEnc_of_fit`; the closures of the lambdas `L` take `LamEnc` as given (`lamEnc_of` gives it from a
certificate); the captured values of a pure closure have declared types, and those of an entry of
`L` have the types of its context, which are declared, in a declared substitution. -/
theorem closureHook_of_fit (hel : elemsOk C.plain = true) (hFA : FitAll C R0) (hO : O.Sound)
    (hgt : instances_ok R0.program gt gt = true) (har : sortArityCheck C R0 = true)
    (hgen : EqSorts C R0.sorts (eq_sorts R0.ctors R0.sorts true))
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors →
      (s != C.names.wbag) = true ∧ noBagPs C.names fl = true)
    (hgtB : InstResults (noBag C.names) gt) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    (hlam : ∀ ts u ps b tys vars, declared_type R0.sorts (.FunctionType ts u) = true →
      value_checks O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) (Pin fs R0.ctors R0.sorts is' eqv ft) gt L QL ps b tys) :
    ∀ ts u ps b tys vars, declared_type R0.sorts (.FunctionType ts u) = true →
      value_checks O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      PureEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.ctors R0.sorts
          (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars ∧
        LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) (Pin fs R0.ctors R0.sorts is' eqv ft) gt L QL ps b tys ∧
        ∀ c x t, PureCtx O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars c ∨
              LamCtx O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars c →
          ctx_type c x = some t → declared_type R0.sorts (erase t) = true := by
  intro ts u ps b tys vars hD hc
  refine ⟨pureEnc_of_fit hel hFA hO hgt har hgen hW hcs hgtB hco hD hc, hlam ts u ps b tys vars hD hc, ?_⟩
  intro c x t hcc ht
  rcases hcc with ⟨-, -, hd, -⟩ | ⟨⟨ctx, hm, hdc, rfl⟩, hd, -⟩
  · simp only [program_sorts] at hd
    exact declared_erase _ _ (declared_ctx_type hd ht)
  · simp only [program_sorts] at hd hdc
    obtain ⟨T, hT, rfl⟩ := ctx_type_entry _ ht
    rw [erase_erase]
    exact declared_erase _ _ (declared_subst (fun _ _ h => declared_ctx_type hd h) _ (declared_mem hdc hT))

end Hook

/-- What the hooks of `Ann` take of the input with bags: the datatype of the encoder isn't one of its
sorts, and its constructors aren't of it and have fields of declared types. -/
def plainCheck (N : Inox.Bags.Names) (R0 : InputRead) : Bool :=
  (match lookup_sort R0.sorts N.wbag with | .Ok _ => false | _ => true) &&
    R0.ctors.all fun | .Constructor _ s fl => (s != N.wbag) && declared_params R0.sorts fl

theorem ctor_mem_of_lookup : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctor_mem_of_lookup h)

section Plain
variable {N : Inox.Bags.Names} {R0 : InputRead} (h : plainCheck N R0 = true)
include h

theorem plainCheck_sort : ∀ a, lookup_sort R0.sorts N.wbag ≠ .Ok a := by
  intro a ha
  simp only [plainCheck, ha, Bool.false_and] at h
  cases h

theorem plainCheck_mem : ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors →
    (s != N.wbag) = true ∧ declared_params R0.sorts fl = true := by
  intro c s fl hm
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hm
  simpa using this

theorem plainCheck_ctor : ∀ c c' srt fields, lookup_ctor R0.ctors c = .Ok (.Constructor c' srt fields) →
    declared_params R0.sorts fields = true :=
  fun _ _ _ _ hl => (plainCheck_mem h _ _ _ (ctor_mem_of_lookup hl)).2

end Plain

end Inox.BagInput
