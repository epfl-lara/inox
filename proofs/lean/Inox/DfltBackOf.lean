/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypesFitCheck
public import Inox.DfltEnc
public import Inox.ExprEq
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
# What default expressions take of the two programs

`dfltBack_of` gives `DfltBack`, what the default expressions of the encoded program take of the input,
from a finite check of the two programs (`dfltBackCheck`), where the encoded program fits the input
(`ProgFit`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Joined Inox.Input

/-- The instance of a function without type parameters. -/
def monoInst (gt : List Inst) (f : Id) : Option Inst :=
  gt.find? fun i => match i with
    | .Instance nm itps _ _ => nm == f && itps.isEmpty
    | .Interp _ _ _ _ | .Assumption _ _ _ => false

theorem erase_all_nil {ts : List Ty} (h : erase_all ts = []) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [erase_all] at h; cases h

theorem monoInst_eq (f : Id) : ∀ gt : List Inst, find_instance gt f [] = monoInst gt f
  | [] => rfl
  | .Interp _ _ _ _ :: gt
  | .Assumption .. :: gt => by
    have ih := monoInst_eq f gt
    unfold monoInst at ih ⊢
    simp only [find_instance, List.find?, ih]
  | .Instance nm itps ts r :: gt => by
    have ih := monoInst_eq f gt
    unfold monoInst at ih ⊢
    simp only [find_instance, List.find?, ih]
    by_cases h1 : nm = f
    · cases itps with
      | nil => simp [h1, erase_all]
      | cons t itps => simp [erase_all]
    · have h2 : (nm == f) = false := by simp [h1]
      simp [h1, h2]

/-- The check of `equality_ok` for a sort without type parameters whose equality is `f`. -/
def monoEqOk (gt : List Inst) (f : Id) (Fs : List Ty) : Bool := match monoInst gt f with
  | some (.Instance _ _ ts r) => tyEq (erase r) .BooleanType &&
      tysEq (erase_all ts) (append_types (erase_all Fs) (erase_all Fs))
  | _ => false

theorem monoEqOk_sound {ss : List ADTSort} {gt : List Inst} {s f : Id} {n : Id} {ps : List Id} {i : Option Id}
    {Fs : List Ty} (hs : lookup_sort ss s = .Ok (.Sort n ps i (some f))) (h : monoEqOk gt f Fs = true) :
    equality_ok ss gt s [] Fs = true := by
  unfold monoEqOk at h
  simp only [equality_ok, hs, monoInst_eq]
  split at h
  · next e =>
    simp only [Bool.and_eq_true] at h
    simp only [e, tyEq_eq h.1, tysEq_eq h.2, decide_true, Bool.and_self]
  · cases h

/-- The check of `DfltBack` for the constructors `D`: the encoder's bags have none, the sorts of the input
whose values the encoded program compares are compared in the input, the fields of the constructors of the
input are of declared types, and the sorts of `D` have no invariant in the input, where their equalities
have instances if they have ones in the encoded program. -/
def dfltBackCheck (N : Names) (cs cs' : List Constructor) (ss ss' : List ADTSort) (gt gt' : List Inst)
    (D : List (Id × Id)) : Bool :=
  (D.lookup N.wbag).isNone &&
  (comparable_sorts cs' ss').all (fun s => (match lookup_sort ss s with | .Ok _ => false | _ => true) ||
    mem_id s (comparable_sorts cs ss)) &&
  cs.all (fun k => match k with | .Constructor _ _ fl => declared_types ss (param_types fl)) &&
  D.all fun (s, c) => match lookup_sort ss s with
    | .Ok (.Sort _ ps i q) => i.isNone && match q with
      | none => true
      | some f => ps.isEmpty && ((monoInst gt' f).isNone || match ctorTys cs ss s [] c with
        | some Fs => monoEqOk gt f Fs && eq_types ss (eq_sorts cs ss true) true (erase_all Fs)
        | none => true)
    | _ => true

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] : ∀ {D : List (α × β)} {s : α} {c : β},
    D.lookup s = some c → (s, c) ∈ D
  | [], _, _, h => by cases h
  | (a, b) :: D, s, c, h => by
    simp only [List.lookup] at h
    split at h
    · next e => cases h; rw [beq_iff_eq.mp e]; exact .head _
    · exact .tail _ (mem_of_lookup h)

theorem mem_id_all {p : Id → Bool} {s : Id} : ∀ {xs : List Id}, xs.all p = true → mem_id s xs = true → p s = true
  | [], _, h => by simp [mem_id] at h
  | x :: xs, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [mem_id, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact h ▸ ha.1
    · exact mem_id_all ha.2 h

theorem declared_zip_types {ss : List ADTSort} : ∀ (xs : List Id) {ts : List Ty}, declared_types ss ts = true →
    ∀ x u, ctx_type (zip_params xs ts) x = some u → declared_type ss u = true
  | [], _, _, _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, _, _, h => by simp [zip_params, ctx_type] at h
  | y :: xs, t :: ts, hd, x, u, h => by
    simp only [declared_types, Bool.and_eq_true] at hd
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_zip_types xs hd.2 x u h

theorem lookup_ctor_named : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs ∧ ∃ s fs, k = .Constructor c s fs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d a b :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · next e => cases h; subst e; exact ⟨.head _, _, _, rfl⟩
    · have := lookup_ctor_named h; exact ⟨.tail _ this.1, this.2⟩

theorem lookup_sort_named : ∀ {ss : List ADTSort} {s n : Id} {ps : List Id} {i q : Option Id},
    lookup_sort ss s = .Ok (.Sort n ps i q) → n = s
  | [], _, _, _, _, _, h => by simp [lookup_sort] at h
  | .Sort _ _ _ _ :: ss, s, n, ps, i, q, h => by
    simp only [lookup_sort] at h
    split at h
    · next e => cases h; exact e.symm
    · exact lookup_sort_named h

theorem lookup_ctor_ok : ∀ {cs : List Constructor} {c s : Id} {fl : List Param},
    .Constructor c s fl ∈ cs → ∃ k, lookup_ctor cs c = .Ok k
  | .Constructor d a b :: cs, c, s, fl, h => by
    simp only [lookup_ctor]
    split
    · exact ⟨_, rfl⟩
    · next e =>
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl e
      · exact lookup_ctor_ok h

section
variable {N : Names} {ss : List ADTSort} {es es' : List Id}
  (hM : ∀ s d, lookup_sort ss s = .Ok d → mem_id s es' = true → mem_id s es = true)
set_option linter.unusedSectionVars false in
include hM in
mutual
/-- The input compares the values of the declared types that the encoded program compares those of the
encoding of, where it does so for its sorts. -/
theorem comparable_of_encTy : ∀ t : Ty, declared_type ss t = true → comparable_type es' (encTy N t) = true →
    comparable_type es t = true
  | .BagType t, hd, h => by
    simp only [declared_type] at hd
    simp only [encTy, comparable_type, comparable_types, Bool.and_eq_true] at h ⊢
    exact comparable_of_encTy t hd h.2.1
  | .SetType t, hd, h => by
    simp only [declared_type] at hd
    simp only [comparable_type, encTy] at h ⊢; exact comparable_of_encTy t hd h
  | .MapType k w, hd, h => by
    simp only [declared_type, Bool.and_eq_true] at hd
    simp only [comparable_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨comparable_of_encTy k hd.1 h.1, comparable_of_encTy w hd.2 h.2⟩
  | .TupleType ts, hd, h => by
    simp only [declared_type] at hd
    simp only [comparable_type, encTy] at h ⊢; exact comparable_of_encTys ts hd h
  | .ADTType s ts, hd, h => by
    simp only [declared_type, Bool.and_eq_true] at hd
    simp only [comparable_type, encTy, Bool.and_eq_true] at h ⊢
    refine ⟨?_, comparable_of_encTys ts hd.2 h.2⟩
    cases hl : lookup_sort ss s with
    | Ok d => exact hM s d hl h.1
    | Stuck => simp [hl] at hd
    | OutOfFuel => simp [hl] at hd
  | .FunctionType _ _, _, h | .RefinementType _ _ _, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [encTy, comparable_type] at h
  | .PropType, _, _ | .TypeParameter _, _, _ | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _
  | .CharType, _, _ | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ => by simp [comparable_type]
theorem comparable_of_encTys : ∀ ts : List Ty, declared_types ss ts = true →
    comparable_types es' (encTys N ts) = true → comparable_types es ts = true
  | [], _, _ => rfl
  | t :: ts, hd, h => by
    simp only [declared_types, Bool.and_eq_true] at hd
    simp only [encTys, comparable_types, Bool.and_eq_true] at h ⊢
    exact ⟨comparable_of_encTy t hd.1 h.1, comparable_of_encTys ts hd.2 h.2⟩
end
end

/-- `DfltBack` from its check, where the encoded program fits the input. -/
theorem dfltBack_of {N : Names} {inv bi eq : Id} {fs fs' : List FunDef} {cs cs' : List Constructor}
    {ss ss' : List ADTSort} {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes}
    (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {gt gt' : List Inst} {D : List (Id × Id)}
    (h : dfltBackCheck N cs cs' ss ss' gt gt' D = true) : DfltBack N cs cs' ss ss' gt gt' D := by
  simp only [dfltBackCheck, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine { wbag := h1, fields := ?_, inv := ?_, eq := ?_, cmp := ?_ }
  · intro s c _ Us Fs' hd hF'
    simp only [declared_type, Bool.and_eq_true] at hd
    obtain ⟨srt, hs⟩ : ∃ srt, lookup_sort ss s = .Ok srt := by
      cases hl : lookup_sort ss s with
      | Ok srt => exact ⟨srt, rfl⟩
      | Stuck => simp [hl] at hd
      | OutOfFuel => simp [hl] at hd
    have hs' := hF.sort s srt hs
    have hct := ctorTys_sort hF'
    obtain ⟨n0, tparams, i0, q0⟩ := srt
    -- The constructor is one of the input
    cases hc' : lookup_ctor cs' c with
    | Stuck => simp [ctor_sort, hc'] at hct
    | OutOfFuel => simp [ctor_sort, hc'] at hct
    | Ok k' =>
    obtain ⟨hm, s1, fl', rfl⟩ := lookup_ctor_named hc'
    simp only [ctor_sort, hc', Option.some.injEq] at hct
    subst hct
    obtain ⟨fl0, hm0, -⟩ := hF.sortCtors _ _ hs c fl' hm
    obtain ⟨k, hk⟩ := lookup_ctor_ok hm0
    have hk' := hF.ctor c k hk
    obtain ⟨hmk, s2, fl, rfl⟩ := lookup_ctor_named hk
    rw [hc'] at hk'
    simp only [encCtor, Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have ha : same_arity tparams Us = true := by simpa only [hs] using hd.1
    have hFs : field_types cs ss s1 Us c = some (subst_types (zip_params tparams Us) (param_types fl)) := by
      simp only [field_types, hk, hs, ha]; simp
    have he := hF.fieldsEnc hFs
    rw [field_types_eq, hF'] at he
    cases he
    refine ⟨_, by rw [← field_types_eq]; exact hFs, erase_all_enc N _, declared_erase_all _ _
      (declared_subst_types (declared_zip_types tparams hd.2) _ (List.all_eq_true.mp h3 _ hmk))⟩
  · intro s c hD srt hs
    have := List.all_eq_true.mp h4 _ (mem_of_lookup hD)
    obtain ⟨n0, ps, i, q⟩ := srt
    simp only [hs, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact ⟨ps, q, by rw [lookup_sort_named hs, this.1]⟩
  · intro s c hD Us Fs Fs' hFs hq
    have hck := List.all_eq_true.mp h4 _ (mem_of_lookup hD)
    cases hs : lookup_sort ss s with
    | Stuck => simp [ctorTys, hs] at hFs
    | OutOfFuel => simp [ctorTys, hs] at hFs
    | Ok srt =>
    obtain ⟨n0, ps, i, q⟩ := srt
    simp only [hs, Bool.and_eq_true] at hck
    cases q with
    | none => exact ⟨by simp only [equality_ok, hs], .inl (by simp [sort_has_equality, hs])⟩
    | some f =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hck
      obtain ⟨-, rfl, hck⟩ := hck
      have hU : Us = [] := by
        unfold ctorTys at hFs
        rw [hs] at hFs
        split at hFs
        · next e =>
          cases e
          split at hFs
          · next hb => simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact List.eq_nil_of_length_eq_zero hb.2.symm
          · cases hFs
        · cases hFs
      subst hU
      rcases hck with hck | hck
      · simp only [equality_ok, hF.sort s _ hs, encTys, monoInst_eq, Option.isNone_iff_eq_none.mp hck] at hq
        cases hq
      · rw [hFs] at hck
        simp only [Bool.and_eq_true] at hck
        exact ⟨monoEqOk_sound hs hck.1, .inr hck.2⟩
  · intro t _ hd hc
    refine comparable_of_encTy (es' := comparable_sorts cs' ss') (fun s d hl hm => ?_) t hd hc
    have := mem_id_all h2 hm
    simpa only [hl, Bool.false_or] using this

end Inox.Encoded
