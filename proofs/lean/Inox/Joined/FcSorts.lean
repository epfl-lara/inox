/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FcTy
public import Inox.Joined.BoolInv
public import Inox.Joined.NoAsm
import all Inox.Semantics

@[expose] public section


/-!
# Sorts whose typings are determined

`fcSorts` leaves out the sorts with an invariant, as whether a value has its type then depends on what the
invariant evaluates to. Where its evaluation comes to no assumption and gives a Boolean, it reads no answers, so the typings
of the values of the sort are determined too. `SortsOk` are the sets of sorts with such invariants or none, and `safeSorts`
computes one. The types over them are those of `fcTy`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The invariant `f` comes to no assumption, and gives a Boolean. -/
def InvPlain (P : Program) (f : Id) : Prop := (safeAll P).fn f = true ∧ boolInv (progFuns P) f = true

/-- The sorts of `L` have no equality of their own, invariants only of `InvPlain`, and fields of types of `fcTy` over `L`. -/
def SortsOk (P : Program) (L : List Id) : Prop :=
  ∀ s ∈ L, ∃ s0 tparams inv, lookup_sort (pSs P) s = .Ok (.Sort s0 tparams inv none) ∧ (∀ f, inv = some f → InvPlain P f) ∧
    ∀ c c0 fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) →
      ∀ F ∈ param_types fs, fcTy (pSs P) L (tparams.contains ·) F = true

theorem sortsOk_fc (P : Program) : SortsOk P (fcSorts (pCs P) (pSs P)) := by
  intro s hs
  have h1 := (fcSorts_ok hs).1
  unfold sortFieldsFc at h1
  split at h1
  · next s0 tparams hl =>
    refine ⟨s0, tparams, none, hl, (fun _ h => by cases h), fun c c0 fs hc => ?_⟩
    have hF := List.all_eq_true.mp h1 _ (lookup_ctor_mem' hc)
    simpa only [bne_self_eq_false, Bool.false_or, List.all_eq_true] using hF
  · cases h1

section
variable (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (S : Safe)

/-- Whether the sort `s` is as `SortsOk` asks, given the sorts `L`, where the functions of `S` come to no assumption. -/
def sortSafe (L : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams inv none) => (inv.all fun f => S.fn f && boolInv fs f) && cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (fcTy ss L (tparams.contains ·))
  | _ => false

/-- The greatest set of sorts of `sortSafe`, computed from all sorts, and checked. -/
def safeSorts : List Id :=
  let L := filterIter (sortSafe fs cs ss S) (ss.length + 1) ((ss.map fun | .Sort s _ _ _ => s).eraseDups)
  if L.all (sortSafe fs cs ss S L) then L else []
end

theorem safeSorts_ok {P : Program} {S : Safe} (hS : SafeIn S P) : SortsOk P (safeSorts (progFuns P) (pCs P) (pSs P) S) := by
  intro s hs
  unfold safeSorts at hs ⊢
  dsimp only at hs ⊢
  split at hs
  · rename_i hall
    rw [ite_eq_left hall]
    generalize filterIter _ _ _ = L at hs hall
    have h := List.all_eq_true.mp hall s hs
    unfold sortSafe at h
    split at h
    · next s0 tparams inv hl =>
      rw [Bool.and_eq_true] at h
      refine ⟨s0, tparams, inv, hl, fun f hf => ?_, fun c c0 fs hc => ?_⟩
      · subst hf
        have := h.1
        simp only [Option.all_some, Bool.and_eq_true] at this
        exact ⟨(le_safeAll hS).fn _ this.1, this.2⟩
      · have hF := List.all_eq_true.mp h.2 _ (lookup_ctor_mem' hc)
        simpa only [bne_self_eq_false, Bool.false_or, List.all_eq_true] using hF
    · cases h
  · cases hs

/-- The fields of a constructor at type arguments of `fcTy` over sorts of `SortsOk`: the types of the fields with the type
arguments in place of the type parameters, which are of `fcTy`. -/
theorem sorts_ctor {P : Program} {L : List Id} (hL : SortsOk P L) {s : Id} {tps : List Ty} {bd : Id → Bool}
    (hT : fcTy (pSs P) L bd (.ADTType s tps) = true) {c c0 : Id} {fs : List Param}
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams inv, lookup_sort (pSs P) s = .Ok (.Sort s0 tparams inv none) ∧ (∀ f, inv = some f → InvPlain P f) ∧
      (∀ F ∈ param_types fs, fcTy (pSs P) L (tparams.contains ·) F = true) ∧
      ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) ∧
      ∀ F ∈ erase_all Fs, fcTy (pSs P) L bd F = true := by
  simp only [fcTy, Bool.and_eq_true, List.contains_iff_mem, fcTys_iff] at hT
  obtain ⟨⟨hs, har⟩, hts⟩ := hT
  obtain ⟨s0, tparams, inv, hl, hinv, hF⟩ := hL s hs
  replace hF := hF _ _ _ hc
  simp only [sortAr, hl, beq_iff_eq] at har
  have hσ : ∀ x, tparams.contains x = true → ∃ U,
      Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) x = some U ∧ fcTy (pSs P) L bd U = true := by
    intro x hx
    rw [Inox.TypeSubst.bindS_bind_types_lookup]
    have key : ∀ (ids : List Id) (Us : List Ty), ids.length = Us.length → x ∈ ids →
        ∃ U ∈ Us, (ids.zip Us).lookup x = some U := by
      intro ids
      induction ids with
      | nil => intro _ _ h; simp at h
      | cons y ids ih =>
        intro Us hlen hm
        cases Us with
        | nil => simp at hlen
        | cons U Us =>
          simp only [List.zip_cons_cons, List.lookup_cons]
          by_cases hxy : x = y
          · subst hxy; exact ⟨U, by simp, by simp⟩
          · have hb : (x == y) = false := by simp [hxy]
            obtain ⟨U', hU, he⟩ := ih Us (by simpa using hlen) ((List.mem_cons.mp hm).resolve_left hxy)
            exact ⟨U', by simp [hU], by rw [hb]; exact he⟩
    obtain ⟨U, hU, he⟩ := key tparams tps har (by simpa using hx)
    exact ⟨U, he, hts U hU⟩
  have hsh : ∀ F ∈ param_types fs, fcTy (pSs P) L bd (Inox.TypeSubst.dsubst
      (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps [])) F) = true := fun F hm => fc_dsubst hσ (hF F hm)
  have hFs : erase_all ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x)) =
      (param_types fs).map (Inox.TypeSubst.dsubst
        (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) := by
    rw [show (fun x => (tparams.zip tps).lookup x) = Inox.TypeSubst.bindS Inox.TypeSubst.noS
      (bind_types tparams tps []) from funext fun x => (Inox.TypeSubst.bindS_bind_types_lookup tparams tps x).symm]
    generalize param_types fs = l at hsh
    induction l with
    | nil => rfl
    | cons F l ih =>
      rw [List.map_cons, List.map_cons, erase_all_cons, ih fun F h => hsh F (.tail _ h), esubst,
        erase_tsubst_dsubst (fun _ => rfl) F, fc_erase (hsh F (.head _))]
  refine ⟨s0, tparams, inv, hl, hinv, hF, _, by simp [ctorTys, hc, hl, har], hFs, fun F hm => ?_⟩
  rw [hFs] at hm
  obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
  exact hsh F0 hm0

end Inox.Joined
