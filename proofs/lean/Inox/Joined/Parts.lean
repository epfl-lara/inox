/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PathTy
public import Inox.Joined.LowTyped
public import Inox.Joined.FreeVars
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
# The parts of the sets and maps of the input

The typing of a set that Inox unfolds names an element and the rest of the set, and that of a map a
key, its value, the default and the rest (`PartDef`), where the set or the map is the value of a path
of the input (`partTy`): a variable, or a component or field of the value of a path, which has no
value where the value is of a constructor without the field.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes
open Inox.Simplified (OfTy OfTys substTy substTys substPs substParams)

/-! ## Types of fields -/

section
variable {ok bd : Id → Bool} {σ : List (Id × Ty)}

mutual
/-- The two substitutions of type arguments give a plain type the same type. -/
theorem tsubst_substTy : ∀ {T : Ty}, Inox.Local.plainTy ok bd T = true →
    Inox.Local.tsubst (fun a => σ.lookup a) T = substTy σ T
  | .TypeParameter a, _ => by
    simp only [Inox.Local.tsubst, substTy]
    cases σ.lookup a <;> rfl
  | .TupleType ts, h => by
    simp only [Inox.Local.plainTy] at h
    simp only [Inox.Local.tsubst, substTy, tsubsts_substTys h]
  | .SetType u, h | .BagType u, h => by
    simp only [Inox.Local.plainTy] at h
    simp only [Inox.Local.tsubst, substTy, tsubst_substTy h]
  | .MapType u w, h => by
    simp only [Inox.Local.plainTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, substTy, tsubst_substTy h.1, tsubst_substTy h.2]
  | .ADTType s ts, h => by
    simp only [Inox.Local.plainTy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [List.isEmpty_iff.mp h]; simp [Inox.Local.tsubst, Inox.Local.tsubsts, substTy, substTys]
    · simp only [Inox.Local.tsubst, substTy, tsubsts_substTys h.2]
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp [Inox.Local.plainTy, Inox.Local.primTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem tsubsts_substTys : ∀ {Ts : List Ty}, Inox.Local.plainTys ok bd Ts = true →
    Inox.Local.tsubsts (fun a => σ.lookup a) Ts = substTys σ Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [Inox.Local.plainTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, substTys, tsubst_substTy h.1, tsubsts_substTys h.2]
end

end

/-- The type of the field `sel` of the values of the sort `s` at the type arguments `tps`, at those
of its constructors that have the field, where they all have it at one type. -/
def partSelTy (R : InputRead) (s : Id) (tps : List Ty) (sel : Id) : Option Ty :=
  let tyOf : Constructor → Option Ty := fun
    | .Constructor _ _ fs => (fieldTy fs sel).bind fun U =>
      (fieldTyAt (plainOk R) (sortSub R.sorts s tps) U).filter
        (Inox.Lowered.tyEq 1000 (substTy (sortSub R.sorts s tps) U))
  match R.ctors.findSome? (fun | k@(.Constructor _ s' _) => if s' == s then tyOf k else none) with
  | some T =>
    if R.ctors.all (fun
        | k@(.Constructor _ s' fs) => s' != s || (fieldTy fs sel).isNone ||
          (tyOf k).any (Inox.Lowered.tyEq 1000 · T)) && sortArgsOk R.sorts s tps then some T else none
  | none => none

theorem partSelTy_spec {R : InputRead} {s sel : Id} {tps : List Ty} {T : Ty}
    (h : partSelTy R s tps sel = some T) {c : Id} {fs : List Param}
    (hc : Constructor.Constructor c s fs ∈ R.ctors) :
    fieldTy fs sel = none ∨
      ∃ U, fieldTy fs sel = some U ∧ fieldTyAt (plainOk R) (sortSub R.sorts s tps) U = some T ∧
        substTy (sortSub R.sorts s tps) U = T := by
  unfold partSelTy at h
  simp only at h
  split at h
  · split at h
    · next hall =>
      cases h
      simp only [Bool.and_eq_true] at hall
      have hf := List.all_eq_true.mp hall.1 _ hc
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Option.isNone_iff_eq_none,
        Option.any_eq_true] at hf
      rcases hf with hf | ⟨T', hT', he⟩
      · exact .inl hf
      · obtain rfl := Inox.Lowered.tyEq_eq _ _ _ he
        obtain ⟨U, hU, hT'⟩ := Option.bind_eq_some_iff.mp hT'
        obtain ⟨hU', hs⟩ := Option.filter_eq_some_iff.mp hT'
        exact .inr ⟨U, hU, hU', Inox.Lowered.tyEq_eq _ _ _ hs⟩
    · cases h
  · cases h

/-- The type `T` is none of dependent tuples, whose values the input types as plain ones
(`sigPlain`). -/
def noSig : Ty → Bool
  | .SigmaType _ _ => false
  | _ => true

/-- The type `T`, where it mentions no variable and is none of dependent tuples. -/
def partClosed (T : Ty) : Option Ty := if noSig T then pathClosedTy T else none

theorem partClosed_some {T T' : Ty} (h : partClosed T = some T') :
    T = T' ∧ closedIn 100 [] T = true ∧ noSig T = true := by
  unfold partClosed at h
  split at h
  · next hs => obtain ⟨he, hc⟩ := closedTy_some h; exact ⟨he, hc, hs⟩
  · cases h

theorem sigPlain_noSig {T : Ty} (h : noSig T = true) : sigPlain T = T := by
  cases T <;> first | rfl | cases h

/-- The type of the path `p` of the input, one that mentions no variable: that of a variable, or of
a component or field of the value of a path. -/
def partTy (R : InputRead) : Nat → Expr → Option Ty
  | 0, _ => none
  | n + 1, e => (match e with
    | .Variable x => (R.vars.lookup x).map (R.tyOf x)
    | .TupleSelect a i => match (partTy R n a).map stripRefs with
      | some (.TupleType ts) => if 1 ≤ i then ts[(i - 1).toNat]? else none
      | _ => none
    | .ADTSelector a sel => match (partTy R n a).map stripRefs with
      | some (.ADTType s tps) => partSelTy R s tps sel
      | _ => none
    | _ => none).bind partClosed

/-- The variables of a path are those of the input. -/
theorem partTy_vars {R : InputRead} : ∀ {n : Nat} {p : Expr} {T : Ty}, partTy R n p = some T →
    ∀ z, occurs_free z p = true → z ∈ R.vars.map Prod.fst
  | 0, _, _, h => by simp [partTy] at h
  | n + 1, p, T, h => by
    unfold partTy at h
    obtain ⟨U, hp, -⟩ := Option.bind_eq_some_iff.mp h
    split at hp
    · next x =>
      obtain ⟨T0, hx, -⟩ := Option.map_eq_some_iff.mp hp
      intro z hz
      simp only [occurs_free, decide_eq_true_eq] at hz
      subst hz
      exact List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hx, rfl⟩
    · next a i =>
      split at hp
      · next ts ha =>
        obtain ⟨Ta, ha, -⟩ := Option.map_eq_some_iff.mp ha
        exact fun z hz => partTy_vars ha z (by simpa only [occurs_free] using hz)
      · cases hp
    · next a sel =>
      split at hp
      · next s tps ha =>
        obtain ⟨Ta, ha, -⟩ := Option.map_eq_some_iff.mp ha
        exact fun z hz => partTy_vars ha z (by simpa only [occurs_free] using hz)
      · cases hp
    · cases hp

theorem ofTy_stripRefs {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → OfTy cs ss (stripRefs T) v
  | .RefinementType _ _ _, _, h => by
    cases h with | refine h => simp only [stripRefs]; exact ofTy_stripRefs h
  | .TupleType _, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h
  | .CharType, _, h | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h
  | .FPType _ _, _, h | .RoundingModeType, _, h | .TypeParameter _, _, h | .SetType _, _, h
  | .BagType _, _, h | .MapType _ _, _, h | .ADTType _ _, _, h | .PropType, _, h => h

theorem isFnTy_stripRefs : ∀ {T : Ty}, isFnTy (stripRefs T) = false → isFnTy T = false
  | .RefinementType _ T _, h => by
    simp only [stripRefs] at h; simp only [isFnTy]; exact isFnTy_stripRefs h
  | .TupleType _, h | .FunctionType _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .IntegerType, h | .BooleanType, h | .UnitType, h
  | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => h

/-- The component `i` of values related to types. -/
theorem forall2_nth {Q : Ty → Value → Prop} :
    ∀ {ts : List Ty} {vs : List Value}, List.Forall₂ Q ts vs → ∀ {m : Nat} {T : Ty} {w : Value},
      ts[m]? = some T → vs[m]? = some w → Q T w
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons h _, 0, _, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2; exact h
  | _, _, .cons _ hr, m + 1, _, _, h1, h2 => by
    rw [List.getElem?_cons_succ] at h1 h2; exact forall2_nth hr h1 h2

/-- The value of a field of a construction is of the type of the field. -/
theorem select_field_ofTy {cs : List Constructor} {ss : List ADTSort} {σ : List (Id × Ty)} :
    ∀ {fs : List Param} {vs : List Value} {f : Id} {U : Ty} {u : Value},
      List.Forall₂ (OfTy cs ss) ((substParams σ fs).map paramTy) vs → fieldTy fs f = some U →
      select_field fs vs f = .Ok u → OfTy cs ss (substTy σ U) u
  | [], _, _, _, _, _, h, _ => by simp [fieldTy] at h
  | .Param g T :: fs, vs, f, U, u, hv, hf, hs => by
    simp only [substParams, List.map_cons, paramTy] at hv
    cases hv with
    | cons h1 h2 =>
      simp only [fieldTy] at hf
      simp only [select_field] at hs
      by_cases hg : g = f
      · subst hg
        simp only [ite_true, Option.some.injEq] at hf
        simp only [dite_true, Result.Ok.injEq] at hs
        subst hf hs; exact h1
      · rw [ite_eq_right hg] at hf
        rw [dite_eq_right hg] at hs
        exact select_field_ofTy h2 hf hs

theorem select_field_none : ∀ {fs : List Param} {vs : List Value} {f : Id}, fieldTy fs f = none →
    ∀ u, select_field fs vs f ≠ .Ok u
  | [], vs, _, _, _ => by cases vs <;> simp [select_field]
  | .Param g T :: fs, [], _, _, _ => by simp [select_field]
  | .Param g T :: fs, v :: vs, f, h, u => by
    simp only [fieldTy] at h
    by_cases hg : g = f
    · simp [hg] at h
    · rw [ite_eq_right hg] at h
      simp only [select_field]
      rw [dite_eq_right hg]
      exact select_field_none h u

/-- The expression `p` of the input has a value of the type `T`, one value at any fuel, or none. -/
def PartVal (O : Oracle) (R : InputRead) (bs : List Binding) (p : Expr) (T : Ty) : Prop :=
  (∃ v, (∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) p = .Ok v) ∧
    O.has_type R.program (.Env [] []) v T = true ∧
    (isFnTy T = false → OfTy R.ctors R.sorts T v)) ∨
  ∀ A (G : Graph), G.Reads → ∀ fuel v, fevalA A G O R.program fuel (.Env [] bs) p ≠ .Ok v

/-- A path of the input has a value of its type or none. -/
theorem partTy_eval {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 → ∃ v, lookup_var bs x = .Ok v ∧
      O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true ∧
      (isFnTy (R.tyOf x T0) = false → OfTy R.ctors R.sorts (sigPlain (R.tyOf x T0)) v)) :
    ∀ n p T, partTy R n p = some T → PartVal O R bs p T
  | 0, _, _, h => by simp [partTy] at h
  | n + 1, p, T, h => by
    unfold partTy at h
    obtain ⟨U, hp, hU⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, hcl, hsg⟩ := partClosed_some hU
    split at hp
    · next x =>
      obtain ⟨T0, hx, rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨v, hv, hvT, hvO⟩ := hV x T0 hx
      refine .inl ⟨v, fun A G hG fuel => by simpa [fevalA, env_vars] using hv,
        has_type_closed hO hTW hcl hvT, fun hf => ?_⟩
      have := hvO hf
      rwa [sigPlain_noSig hsg] at this
    · next a i =>
      split at hp
      · next ts ha =>
        obtain ⟨Ta, ha, hTa⟩ := Option.map_eq_some_iff.mp ha
        split at hp
        · next hi =>
          rcases partTy_eval hO hTW hV n a _ ha with ⟨va, hva, hvaT, hvaO⟩ | hn
          · replace hvaT := has_type_stripRefs hO hTW hvaT
            replace hvaO := ofTy_stripRefs (hvaO (isFnTy_stripRefs (by rw [hTa]; rfl)))
            rw [hTa] at hvaT hvaO
            obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hvaT
            obtain ⟨ys, he, hys⟩ := ofTy_tuple hvaO
            cases he
            obtain ⟨w, hw, hwT⟩ := nth_typed vs _ hvs i U hi hp
            have hg : vs[(i - 1).toNat]? = some w := by
              have hlt : (i - 1).toNat < vs.length := by
                rw [← hys.length_eq]
                exact (List.getElem?_eq_some_iff.mp hp).1
              have h1 := nth_succ_of_getElem? vs (i - 1).toNat _ (List.getElem?_eq_getElem hlt)
              rw [show (1 : Int) + ((i - 1).toNat : Int) = i by omega, hw] at h1
              rw [List.getElem?_eq_getElem hlt]
              cases h1; rfl
            exact .inl ⟨w, fun A G hG fuel => by simp [fevalA, hva A G hG fuel, hw], hwT,
              fun _ => forall2_nth hys hp hg⟩
          · refine .inr fun A G hG fuel v hv => ?_
            rw [fevalA] at hv
            cases ha' : fevalA A G O R.program fuel (.Env [] bs) a with
            | Ok u => exact hn A G hG fuel u ha'
            | _ => simp [ha'] at hv
        · cases hp
      · cases hp
    · next a sel =>
      split at hp
      · next s tps ha =>
        obtain ⟨Ta, ha, hTa⟩ := Option.map_eq_some_iff.mp ha
        rcases partTy_eval hO hTW hV n a _ ha with ⟨va, hva, hvaT, hvaO⟩ | hn
        · replace hvaT := has_type_stripRefs hO hTW hvaT
          replace hvaO := ofTy_stripRefs (hvaO (isFnTy_stripRefs (by rw [hTa]; rfl)))
          rw [hTa] at hvaT hvaO
          obtain ⟨cI, vtps, vs, fs, tparams, rfl, hc, hσ, hp0⟩ :=
            Inox.Joined.has_type_adt hO hTW hvaT
          obtain ⟨c, ys, fs', tparams', inv, eq, he, hc', hs', hys⟩ := ofTy_adt hvaO
          cases he
          rw [hc] at hc'
          cases hc'
          have hev : ∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) (.ADTSelector a sel) =
              select_field fs vs sel := fun A G hG fuel => by
            have := hva A G hG fuel
            simp only [InputRead.program] at this ⊢
            simp only [fevalA, this, hc, Graph.Reads.sel]
          rcases partSelTy_spec hp (lookup_ctor_mem' hc) with hnf | hf
          · exact .inr fun A G hG fuel v hv => select_field_none hnf v (by rw [← hev A G hG fuel]; exact hv)
          · obtain ⟨U0, hU0, hT', hT2⟩ := hf
            obtain ⟨u, E'', hsel, hE'', ht⟩ := select_field_ty hO hTW hp0 hU0
            have hσ' : sortSub R.sorts s tps = tparams'.zip tps := by simp only [sortSub, hs']
            rw [hσ] at hT'
            obtain ⟨⟨te, bs'⟩, hE', ht'⟩ :=
              fieldTyAt_typed hO hTW (plainOk_plain O R) (by rw [hE'']; rfl) hT' ht
            simp only [env_types] at hE'
            subst hE'
            refine .inl ⟨u, fun A G hG fuel => by rw [hev A G hG fuel, hsel],
              has_type_closed hO hTW hcl ht', fun _ => ?_⟩
            rw [hσ'] at hT2
            rw [← hT2]
            simp only [fieldsAt, hc, hs'] at hys
            exact select_field_ofTy hys hU0 hsel
        · refine .inr fun A G hG fuel v hv => ?_
          rw [fevalA] at hv
          cases ha' : fevalA A G O R.program fuel (.Env [] bs) a with
          | Ok u => exact hn A G hG fuel u ha'
          | _ => simp [ha'] at hv
      · cases hp
    · cases hp

/-! ## The values of types without functions -/

section
variable {cs : List Constructor} {ss : List ADTSort}

/-- A value of a type whose values can be compared is a value of the type without its
refinements. -/
theorem valTy_of_ofTy : ∀ (n : Nat) (x : Value) (A : Ty), sizeOf x < n → OfTy cs ss A x →
    foTy ss (foSorts cs ss) (erase A) = true → valTy cs ss (erase A) x = true
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, A, hsz, hx, hk => by
    have hl : ∀ (Ts : List Ty) (ys : List Value), (∀ y ∈ ys, sizeOf y < n) →
        List.Forall₂ (OfTy cs ss) Ts ys → foTys ss (foSorts cs ss) (erase_all Ts) = true →
        valTys cs ss (erase_all Ts) ys = true := by
      intro Ts ys hs h
      induction h with
      | nil => intro _; simp [erase_all, valTys]
      | @cons A y Ts ys h _ ih =>
        intro h1
        simp only [erase_all, foTys, Bool.and_eq_true] at h1
        simp only [erase_all, valTys, Bool.and_eq_true]
        exact ⟨valTy_of_ofTy n y A (hs _ (.head _)) h h1.1, ih (fun z hz => hs z (.tail _ hz)) h1.2⟩
    rw [← erase_bareTy] at hk ⊢
    replace hx := ofTy_bareTy.mpr hx
    have hne := fun x U p => bareTy_ne x U p A
    have hns := fun ps U => bareTy_ne_sigma ps U A
    generalize bareTy A = A at hx hk hne hns ⊢
    have hvr := vr_of_ofTy hx
    cases hx with
    | int | bool | real | str | char | unit | rm | bv | fp | tparam => simp_all [erase, valTy, baseV]
    | refine => exact absurd rfl (hne _ _ _)
    | fn | pi | bag | prop => simp [erase, foTy] at hk
    | sigma => exact absurd rfl (hns _ _)
    | tuple h =>
      have h := forall_ofTys h
      rw [map_paramTy] at h
      simp only [erase, foTy] at hk
      simp only [erase, valTy]
      refine hl _ _ (fun y hy => ?_) h hk
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | @set A A' xs h he hn =>
      simp only [erase, foTy] at hk
      simp only [erase, valTy, Bool.and_eq_true]
      refine ⟨valAll_iff.mpr fun y hy => valTy_of_ofTy n y A ?_ (h y hy) hk,
        storedOk_iff.mpr ⟨he.trans (erase_erase A).symm, prims_distinct_ofTy h hn⟩⟩
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | @map A B A' B' es d h1 h2 hd hA hB hn =>
      simp only [erase, foTy, Bool.and_eq_true] at hk
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      simp only [erase, valTy, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨valMap_iff.mpr fun e he => ?_, valTy_of_ofTy n d B (by omega) hd hk.2⟩,
        storedOk_iff.mpr ⟨hA.trans (erase_erase A).symm,
          prims_distinct_ofTy (cs := cs) (ss := ss) (T := A) (fun k hm => ?_) hn⟩⟩,
        by simpa only [erase_erase] using hB⟩
      · obtain ⟨a, b⟩ := e
        exact ⟨valTy_of_ofTy n a A (hs a b he).1 (h1 a b he) hk.1,
          valTy_of_ofTy n b B (hs a b he).2 (h2 a b he) hk.2⟩
      · obtain ⟨w, hm⟩ := mem_keys.mp hm; exact h1 k w hm
    | @adt c s tps fs vs tparams inv eq hc hs hlen hvs vtps he =>
      subst he
      have hF : ctorTys cs ss s (erase_all tps) c =
          some ((param_types fs).map (esubst fun x => (eraseSub (tparams.zip tps)).lookup x)) := by
        simp only [ctorTys, hc, hs, erase_all_len, hlen, beq_self_eq_true, Bool.and_self, ite_true,
          zip_erase_all]
      have he : ∀ ps : List Param,
          erase_all ((param_types ps).map (esubst fun x => (eraseSub (tparams.zip tps)).lookup x)) =
            erase_all ((substParams (tparams.zip tps) ps).map paramTy) := by
        intro ps
        induction ps with
        | nil => simp [param_types, substParams]
        | cons p ps ih =>
          obtain ⟨f, T⟩ := p
          simp only [param_types, substParams, List.map_cons, paramTy, erase_all, ih, esubst,
            erase_tsubst_substTy]
      have hfo := ctorTys_foTys hF (by simpa only [erase] using hk)
      rw [he] at hfo
      simp only [erase, valTy, hF, he, decide_true, Bool.true_and]
      refine hl _ _ (fun y hy => ?_) (forall_ofTys hvs) hfo
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega

end

/-! ## The equations of the parts -/

section
open Classical
variable {O : Oracle} {P : Program} (hO : O.Sound) {A : Asm} {G : Graph} {n : Int}
  {bs : List Binding}
include hO

/-- The set `p` is empty where its value has no elements. -/
theorem set_empty_eval {U : Ty} {p : Expr} {B : Ty} {xs : List Value}
    (hp : fevalA A G O P n (.Env [] bs) p = .Ok (.SetV B xs)) :
    fevalA A G O P n (.Env [] bs) (.Equals p (.FiniteSet [] U)) =
      .Ok (.BoolV (decide (xs = []))) := by
  have hF : fevalA A G O P n (.Env [] bs) (.FiniteSet [] U) = .Ok (.SetV U []) := by
    rw [fevalA]; simp [feval_listA, set_insert_all, env_types, resolve_empty hO]
  rw [fevalA, hp, hF]
  dsimp only
  rw [value_eq_set_c hO.toSoundRest fun _ _ _ h => by cases h]
  dsimp only
  congr 2
  rw [decide_eq_decide, canonD_set_eq]
  refine ⟨fun h => List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_, fun h => by subst h; simp⟩
  obtain ⟨_, hy, _⟩ := h.1 x hx
  cases hy

/-- A set with members is the union of the set of one of them and of the set. -/
theorem set_parts_eval {U : Ty} (hU : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase U) = true)
    (hUc : FoKeys P (erase U))
    {p : Expr} {e rest : Id} {B : Ty} {x : Value} {xs : List Value}
    (hp : fevalA A G O P n (.Env [] bs) p = .Ok (.SetV B xs))
    (hv : OfTy (pCs P) (pSs P) (.SetType U) (.SetV B xs)) (hx : x ∈ xs)
    (he : lookup_var bs e = .Ok x) (hr : lookup_var bs rest = .Ok (.SetV B xs)) :
    fevalA A G O P n (.Env [] bs) (.Equals p
      (.SetUnion (.SetAdd (.FiniteSet [] U) (.Variable e)) (.Variable rest))) = .Ok (.BoolV true) := by
  have hR := hO.toSoundRest
  obtain ⟨_, _, he', hvx⟩ := ofTy_set hv
  cases he'
  have hval : ∀ y ∈ xs, valTy (pCs P) (pSs P) (erase U) y = true := fun y hy =>
    valTy_of_ofTy _ _ _ (Nat.lt_succ_self _) (hvx y hy) hU
  have h1 : ∀ z ∈ [x], valTy (pCs P) (pSs P) (erase U) z = true := by simpa using hval x hx
  obtain ⟨r, hr1, hrv, hrc⟩ := set_insert_all_fo (n := n) hR hU hUc h1 hval
  have hF : fevalA A G O P n (.Env [] bs) (.SetUnion (.SetAdd (.FiniteSet [] U) (.Variable e))
      (.Variable rest)) = .Ok (.SetV U r) := by
    have h0 : fevalA A G O P n (.Env [] bs) (.FiniteSet [] U) = .Ok (.SetV U []) := by
      rw [fevalA]; simp [feval_listA, set_insert_all, env_types, resolve_empty hO]
    have h1 : fevalA A G O P n (.Env [] bs) (.SetAdd (.FiniteSet [] U) (.Variable e)) =
        .Ok (.SetV U [x]) := by
      have hx1 := set_insert_fo (n := n) hR hU hUc (xs := []) (fun _ h => by cases h) (hval x hx)
      rw [fevalA]
      simp only [feval_setA, h0, fevalA, env_vars, he, set_elems, set_with, hx1]
      simp
    rw [fevalA]
    simp only [feval_setA, h1, fevalA, env_vars, hr, set_elems, set_with, hr1]
  rw [fevalA, hp, hF]
  dsimp only
  rw [value_eq_set_c hR fun y hy z hz =>
    ⟨value_eq_canonD hR hU hUc (hrv z hz) (hval y hy), value_eq_canonD hR hU hUc (hval y hy) (hrv z hz)⟩]
  dsimp only
  rw [decide_eq_true]
  refine canonD_set_iff.mpr fun κ => ?_
  rw [hrc κ, cls_cons]
  by_cases hk : eqKey x = κ
  · have : cls κ xs ≠ [] := fun h => by
      have := mem_cls.mpr ⟨hx, hk⟩; rw [h] at this; cases this
    simp [hk, this]
  · simp [hk, cls]

omit hO in
/-- The program counts the type of keys of a map of the type `.MapType K V` as infinite where the
erasure of `K` is `countless`. -/
theorem ofTy_map_keysInf {K V k0 v0 : Ty} {es : List MapEntry} {d : Value}
    (hv : OfTy (pCs P) (pSs P) (.MapType K V) (.MapV k0 v0 es d)) (hc : countless (erase K) = true) :
    keysInf P k0 = true := by
  cases hv with
  | map _ _ _ hek _ _ => exact keysInf_of_erase hek hc

/-- The map `p` is compared with the map without entries of its default. -/
theorem map_empty_eval {K V : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase K) = true)
    (hM : FoKeys P (erase (.MapType K V)))
    (hV : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase V) = true)
    {p : Expr} {k0 v0 : Ty} {es : List MapEntry} {d : Value} {dv : Id}
    (hp : fevalA A G O P n (.Env [] bs) p = .Ok (.MapV k0 v0 es d))
    (hv : OfTy (pCs P) (pSs P) (.MapType K V) (.MapV k0 v0 es d))
    (hd : lookup_var bs dv = .Ok d) :
    fevalA A G O P n (.Env [] bs) (.Equals p (.FiniteMap [] (.Variable dv) K V)) =
      .Ok (.BoolV (decide (canonD (.MapV k0 v0 es d) = canonD (.MapV K V [] d)))) := by
  have hF : fevalA A G O P n (.Env [] bs) (.FiniteMap [] (.Variable dv) K V) =
      .Ok (.MapV K V [] d) := by
    rw [fevalA]; simp [feval_map_entriesA, fevalA, env_vars, hd, env_types, resolve_empty hO]
  obtain ⟨_, _, _, _, he, hdT, hkv⟩ := ofTy_entries hv
  cases he
  have hval : ∀ {T : Ty}, foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true →
      ∀ {y}, OfTy (pCs P) (pSs P) T y → valTy (pCs P) (pSs P) (erase T) y = true := fun hT _ hy =>
    valTy_of_ofTy _ _ _ (Nat.lt_succ_self _) hy hT
  simp only [erase] at hM
  replace hM : (countless (erase K) = true ∧ FoKeys P (erase K)) ∧ FoKeys P (erase V) :=
    ⟨⟨hM.countless, hM.mapK⟩, hM.mapV⟩
  have hk0 := ofTy_map_keysInf hv hM.1.1
  rw [fevalA, hp, hF]
  dsimp only
  rw [value_eq_map_c hO.toSoundRest hk0 ?_ ?_]
  · intro x hx y hy
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    rw [List.append_nil] at hx hy
    exact value_eq_canonD hO.toSoundRest hK hM.1.2 (hval hK (hkv a b hx).1) (hval hK (hkv a' b' hy).1)
  · intro a b ha hb
    rcases hb with rfl | ⟨y, hy, -⟩
    · refine value_eq_canonD hO.toSoundRest hV hM.2 (hval hV ?_) (hval hV hdT)
      rcases ha with rfl | ⟨⟨a', _⟩, hx, rfl⟩
      · exact hdT
      · exact (hkv a' _ hx).2
    · cases hy

/-- A map with entries is its update at the first of its keys by the value of the key. -/
theorem map_parts_eval {K V : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase K) = true)
    (hM : FoKeys P (erase (.MapType K V)))
    (hV : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase V) = true)
    {p : Expr} {k0 v0 : Ty} {a b : Value} {es : List MapEntry} {d : Value} {kv vv rest : Id}
    (hp : fevalA A G O P n (.Env [] bs) p = .Ok (.MapV k0 v0 (.MapEntry a b :: es) d))
    (hv : OfTy (pCs P) (pSs P) (.MapType K V) (.MapV k0 v0 (.MapEntry a b :: es) d))
    (hk : lookup_var bs kv = .Ok a) (hw : lookup_var bs vv = .Ok b)
    (hr : lookup_var bs rest = .Ok (.MapV k0 v0 (.MapEntry a b :: es) d)) :
    fevalA A G O P n (.Env [] bs) (.Equals p
      (.MapUpdated (.Variable rest) (.Variable kv) (.Variable vv))) = .Ok (.BoolV true) := by
  have hR := hO.toSoundRest
  simp only [erase] at hM
  replace hM : (countless (erase K) = true ∧ FoKeys P (erase K)) ∧ FoKeys P (erase V) :=
    ⟨⟨hM.countless, hM.mapK⟩, hM.mapV⟩
  have hk0 := ofTy_map_keysInf hv hM.1.1
  obtain ⟨_, _, _, _, he, hdT, hkv⟩ := ofTy_entries hv
  cases he
  have hval : ∀ {T : Ty}, foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true →
      ∀ {y}, OfTy (pCs P) (pSs P) T y → valTy (pCs P) (pSs P) (erase T) y = true := fun hT _ hy =>
    valTy_of_ofTy _ _ _ (Nat.lt_succ_self _) hy hT
  have hka := hval hK (hkv a b (.head _)).1
  have hks : ∀ x ∈ (MapEntry.MapEntry a b :: es),
      valTy (pCs P) (pSs P) (erase K) (entryKey x) = true := fun ⟨x, y⟩ hx => hval hK (hkv x y hx).1
  obtain ⟨r, hrm, hrs, hrc⟩ := map_remove_fo hR hK hM.1.2 (n := n) hka hks
  have hr2 : r.Sublist es := by
    rcases List.sublist_cons_iff.mp hrs with h | ⟨r', rfl, -⟩
    · exact h
    · have h := hrc (eqKey a)
      rw [clsE_cons] at h; simp [entryKey] at h
  have hF : fevalA A G O P n (.Env [] bs) (.MapUpdated (.Variable rest) (.Variable kv)
      (.Variable vv)) = .Ok (.MapV k0 v0 (.MapEntry a b :: r) d) := by
    rw [fevalA]
    simp only [fevalA, env_vars, hk, hw, hr, map_put, hrm]
  rw [fevalA, hp, hF]
  dsimp only
  have hmem : ∀ e ∈ (MapEntry.MapEntry a b :: r), e ∈ (MapEntry.MapEntry a b :: es) := fun e he =>
    (hr2.cons_cons (.MapEntry a b)).subset he
  rw [value_eq_map_c hR hk0 ?_ ?_]
  · refine congrArg _ (congrArg _ (decide_eq_true (canonD_map_iff.mpr ⟨rfl, fun κ => ?_⟩)))
    rw [lookupK_cons, lookupK_cons]
    split
    · rfl
    · rename_i hκ
      have h := hrc κ
      rw [ite_eq_right (fun h => hκ h.symm), clsE_cons, ite_eq_right hκ] at h
      unfold lookupK; rw [h]
  · intro x hx y hy
    have hin : ∀ z, z ∈ (MapEntry.MapEntry a b :: es) ++ (MapEntry.MapEntry a b :: r) →
        z ∈ (MapEntry.MapEntry a b :: es) := fun z hz =>
      (List.mem_append.mp hz).elim id (hmem z)
    exact value_eq_canonD hR hK hM.1.2 (hks x (hin x hx)) (hks y (hin y hy))
  · intro x y hx hy
    have h1 : ∀ z, (z = d ∨ ∃ e ∈ (MapEntry.MapEntry a b :: es), z = entryVal e) →
        valTy (pCs P) (pSs P) (erase V) z = true := by
      rintro z (rfl | ⟨⟨a', _⟩, hx, rfl⟩)
      · exact hval hV hdT
      · exact hval hV (hkv a' _ hx).2
    exact value_eq_canonD hR hV hM.2 (h1 x hx)
      (h1 y (hy.imp_right fun ⟨e, he, h⟩ => ⟨e, hmem e he, h⟩))

end

end Inox.Joined
