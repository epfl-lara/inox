/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLink
public import Inox.Joined.Applications.Checks
public import Inox.Joined.Applications.FunctionTypes
public import Inox.Joined.LamHasType
public import Inox.Joined.FnSorts
public import Inox.Quotient.Typed
public import Inox.Joined.HeldIn
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Captured sets, maps and datatypes next to quotients

A lambda that a link of an input with quotients names by codes may capture variables of the types of
`capColl`: sets of scalar elements, maps of scalar keys, tuples of these and plain datatypes,
whose values have no function values and no values of quotients. Such a value of its kind in the query,
whatever the function values, collections and constructions that the kinds take (`Vals`), is one of its
kind where sets and maps have elements and keys that the semantics finds distinct (`has_pd_mono`,
`dist_scK`), as the decoding takes them: so it is a value of its type, of one class with the value that
the decoding gives of its lowering (`dec_coll`), and of its erased type.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

mutual
/-- The kinds of the values that a lambda may capture next to quotients, other than those of function
values: those without function values whose sets have elements and whose maps have keys of `scK`, and
whose datatypes are of `E`. -/
def pdK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .prim | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _
  | .rm => true
  | .data s => E s
  | .mset _ e => scK e
  | .mmap _ _ k w => scK k && pdK E w
  | .tuple ks | .tupd _ ks => pdKs E ks
  | _ => false
/-- `pdK` of each kind. -/
def pdKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => pdK E k && pdKs E ks
end

theorem pdKs_all {E : Id → Bool} : ∀ ks : List LK, pdKs E ks = ks.all (pdK E)
  | [] => rfl
  | k :: ks => by rw [pdKs, pdKs_all ks]; rfl

theorem pdK_of_scK {E : Id → Bool} {k : LK} (h : scK k = true) : pdK E k = true := by
  cases k <;> simp_all [scK, pdK]

/-- The kinds of `NoCloK` are of `pdK`. -/
theorem pdK_of_noClo {S : List Id} {k : LK} (h : NoCloK (· ∈ S) k) : pdK (S.contains ·) k = true := by
  induction h with
  | int | bool | prim | real => rfl
  | data h => simpa only [pdK, List.contains_iff_mem] using h
  | tuple _ ih => simpa only [pdK, pdKs_all, List.all_eq_true] using ih

/-- **A value of a kind of `pdK` is one of the kind whatever function values the kinds take**, and
with any collections `Cd'.coll` that hold of the elements of sets and the keys of maps of `scK` that
are distinct where they are primitive, where the constructors of the sorts of `E` have fields of such
kinds. -/
theorem has_pd_mono {T : Id → List Ty → Option (Id × List LK)} {Cd Cd' : Vals} {E : Id → Bool}
    (hE : ∀ c s tps ks, T c tps = some (s, ks) → E s = true → pdKs E ks = true)
    (hdata : ∀ v, Cd.data v → Cd'.data v)
    (hcoll : ∀ e xs, scK e = true → (∀ x ∈ xs, Has T Cd e x) → prims_distinct xs = true → Cd'.coll xs)
    {k : LK} {v : Value} (h : Has T Cd k v) : pdK E k = true → Has T Cd' k v := by
  induction h with
  | int n => exact fun _ => .int n
  | prim h => exact fun _ => .prim h
  | any v => intro hk; simp [pdK] at hk
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [pdK, pdKs, Bool.and_eq_true] at hk
    exact .tupleCons (ih hk.1) (ihr (by simpa only [pdK] using hk.2))
  | data hc _ hd ih =>
    exact fun hk => .data hc (ih (by simpa only [pdK] using hE _ _ _ _ hc hk)) (hdata _ hd)
  | code h => intro hk; simp [pdK] at hk
  | wrap i => exact fun _ => .wrap i
  | bool b => exact fun _ => .bool b
  | mset hx hA hn _ ih =>
    intro hk
    simp only [pdK] at hk
    exact .mset (fun x hm => ih x hm (pdK_of_scK hk)) hA hn (hcoll _ _ hk hx hn)
  | mmap hk' _ _ hA hB hn _ ihk ihw ihd =>
    intro hk
    simp only [pdK, Bool.and_eq_true] at hk
    refine .mmap (fun a b hm => ihk a b hm (pdK_of_scK hk.1)) (fun a b hm => ihw a b hm hk.2) (ihd hk.2)
      hA hB hn (hcoll _ _ hk.1 (fun x hm => ?_) hn)
    rw [entryKeys_eq_map] at hm
    obtain ⟨e', hm', rfl⟩ := List.mem_map.mp hm
    cases e' with
    | MapEntry a b => exact hk' a b hm'
  | bv h => exact fun _ => .bv h
  | char h => exact fun _ => .char h
  | unit => exact fun _ => .unit
  | real h => exact fun _ => .real h
  | sbv h => exact fun _ => .sbv h
  | fn h => intro hk; simp [pdK] at hk
  | fp h hc => exact fun _ => .fp h hc
  | rm m => exact fun _ => .rm m
  | str h => exact fun _ => .str h
  | tupd _ ih => exact fun hk => .tupd (ih (by simpa only [pdK] using hk))
  | truth _ _ => intro hk; simp [pdK] at hk

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {L : Link}

omit [FunTyping] [ByResults] in
/-- The fields of the constructors of the plain sorts of a link are of kinds of `pdK`. -/
theorem plainSorts_kinds_pd
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ c s tps ks, (L.sig R).kinds c tps = some (s, ks) → (L.plainSorts R).contains s = true →
      pdKs ((L.plainSorts R).contains ·) ks = true := by
  intro c s0 tps ks hk hs0
  have hs0 := List.contains_iff_mem.mp hs0
  have hS' := fun x hx => List.all_eq_true.mp hS x hx
  rw [pdKs_all, List.all_eq_true]
  intro k hk'
  refine pdK_of_noClo ?_
  obtain ⟨fs, hc, hnm, rfl, rfl⟩ := link_kinds_inv hk
  obtain ⟨hmem, _⟩ := Inox.Simplified.lookup_ctor_mem hc
  obtain ⟨tparams, inv, eq, hls, -, -, hcs, -⟩ := plainSort_spec (hS' _ hs0)
  rw [instFields_eq, instFieldsA_of hls] at hk'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk'
  obtain ⟨f, T⟩ := p
  have hpf := List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hp
  rw [fieldKind_nfn L R (plainSort_rich (hS' _ hs0)) (notRich_plain hS hpf) (nfn_of_plainField hpf)]
  exact noCloK_plainField (A := L.ins R) (fun s hs =>
    (plainSort_spec (hS' s hs)).choose_spec.choose_spec.choose_spec.2.2.1) hpf

omit [FunTyping] [ByResults] in
theorem ekOf_scK {τ : List (Id × Id)} {ds : Insts} {E : Ty} (hE : capScalar E = true) {e : LK}
    (h : ekOf τ ds E = some e) : scK e = true := by
  rcases capScalar_cases hE with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩
  all_goals simp only [ekOf, Option.some.injEq] at h
  all_goals try (subst h; rfl)
  split at h
  · cases h; cases s <;> rfl
  · cases h

omit [FunTyping] [ByResults] in
mutual
/-- The kinds of the types of `capColl` and `argL` are of `pdK`, at the plain sorts. -/
theorem capColl_pd (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {fo : Ty → Bool} : ∀ {T : Ty}, capColl (L.plainSorts R) (L.ins R) T = true →
      argL (L.plainSorts R) (L.ins R) L.τ (L.ds R) fo T = true →
      pdK ((L.plainSorts R).contains ·) (valK L.τ (L.ds R) T) = true
  | .TupleType Ts, h, ha => by
    simp only [capColl] at h
    simp only [argL] at ha
    simp only [valK, pdK]
    exact capColls_pd hS h ha
  | .SetType E, h, ha => by
    simp only [capColl] at h
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at ha
    obtain ⟨⟨⟨e, he⟩, -⟩, -⟩ := ha
    simp only [valK, ekOf, he, Option.map_some, Option.getD_some, pdK]
    exact ekOf_scK h he
  | .MapType A B, h, ha => by
    simp only [capColl, Bool.and_eq_true] at h
    simp only [argL, Bool.and_eq_true, Option.isSome_iff_exists] at ha
    obtain ⟨⟨⟨⟨⟨⟨k, hk⟩, w, hw⟩, hc⟩, -⟩, -⟩, hb⟩ := ha
    have h2 := capColl_pd hS h.2 hb
    rw [valK_of_ek (dsIn_link L R).nil hw] at h2
    simp only [valK, ekOf, hk, hw, hc, Option.getD_some, pdK, ekOf_scK h.1 hk, h2, Bool.and_self]
  | .ADTType s Us, h, _ => by
    simp only [capColl, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, -⟩, h3⟩ := h
    have hU : erase_all Us = Us := by
      rw [tysEqB_eq h3]; exact plainSorts_erased hS _ h1
    simp only [valK, pdK]
    rw [(dsIn_link L R).nm, hU]
    exact h1
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .StringType, _, _ => rfl
  | .BVType sg w, _, _ => by cases sg <;> rfl
  | .UnitType, h, _ | .CharType, h, _ | .FPType _ _, h, _ | .RoundingModeType, h, _
  | .TypeParameter _, h, _ | .RefinementType _ _ _, h, _ | .BagType _, h, _ | .FunctionType _ _, h, _
  | .PropType, h, _ | .PiType _ _, h, _ | .SigmaType _ _, h, _ => by
    simp [capColl, capScalar] at h
termination_by T => sizeOf T
/-- `capColl_pd` of each type. -/
theorem capColls_pd (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {fo : Ty → Bool} : ∀ {Ts : List Ty}, capColls (L.plainSorts R) (L.ins R) Ts = true →
      argLs (L.plainSorts R) (L.ins R) L.τ (L.ds R) fo Ts = true →
      pdKs ((L.plainSorts R).contains ·) (valKs L.τ (L.ds R) Ts) = true
  | [], _, _ => rfl
  | T :: Ts, h, ha => by
    simp only [capColls, Bool.and_eq_true] at h
    simp only [argLs, Bool.and_eq_true] at ha
    simp only [valKs, pdKs, capColl_pd hS h.1 ha.1, capColls_pd hS h.2 ha.2, Bool.and_self]
termination_by Ts => sizeOf Ts
end

omit [FunTyping] [ByResults] in
/-- What a `FoV` value holds is `FoV`. -/
theorem foV_heldIn {w u : Value} (h : HeldIn w u) (hw : FoV w) : FoV u := by
  induction h with
  | refl => exact hw
  | tuple hx _ ih =>
    cases hw with
    | tuple h => exact ih (h _ hx)
    | prim h => simp [Inox.Encoded.IsPrim] at h
  | adt hx _ ih =>
    cases hw with
    | adt h => exact ih (h _ hx)
    | prim h => simp [Inox.Encoded.IsPrim] at h
  | set hx _ ih =>
    cases hw with
    | set h => exact ih (h _ hx)
    | prim h => simp [Inox.Encoded.IsPrim] at h
  | mapKey hx _ ih =>
    cases hw with
    | map _ hk _ => exact ih (hk _ _ hx)
    | prim h => simp [Inox.Encoded.IsPrim] at h
  | mapValue hx _ ih =>
    cases hw with
    | map _ _ hv => exact ih (hv _ _ hx)
    | prim h => simp [Inox.Encoded.IsPrim] at h
  | mapDefault _ ih =>
    cases hw with
    | map hd _ _ => exact ih hd
    | prim h => simp [Inox.Encoded.IsPrim] at h
  | bag => cases hw with | prim h => simp [Inox.Encoded.IsPrim] at h
  | clo => cases hw with | prim h => simp [Inox.Encoded.IsPrim] at h
  | prop => cases hw with | prim h => simp [Inox.Encoded.IsPrim] at h

omit [FunTyping] [ByResults] in
/-- `FoV` values hold no closure. -/
theorem deepBy_foV {C : List Param → Expr → Prop} {w : Value} (hw : FoV w) : DeepBy C w :=
  fun _ _ _ h => by
    cases foV_heldIn h hw with
    | prim h => simp [Inox.Encoded.IsPrim] at h

/-- **A captured value of a variable of a type of `capColl` is of one class with the value that the
decoding gives of its lowering**, and of the erased type of the variable, which is compared, without
function values, where it is of the kind of the variable whatever function values, collections and
constructions the kinds take, and lowered with codes of the classes of `codesT`, whose representatives
are those of the values of sorts without an equality. -/
theorem dec_coll [KeepsAdmitted O R.program] (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {C : Codes} (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {c x : Id} (hg : L.capG R c x = none) (hq : L.capCollQ R (L.ltTy c x) = true) {Cd : Vals} {w v : Value}
    (hw : Has (L.sig R).kinds Cd ((L.sig R).lamKind c x) w)
    (hv : VK (L.sig R).cmap C ((L.sig R).lamKind c x) w v (linkCT O (linkCd O R.program) R L)) :
    CSame O R.program (erase (L.ltTy c x)) w (L.dec O (linkCd O R.program) R c x v) ∧
      O.has_type R.program (.Env [] []) w (erase (L.ltTy c x)) = true ∧
        Inox.Quotient.cmpT (Inox.Quotient.cmpSorts R.program) false (erase (L.ltTy c x)) = true ∧ FoV w := by
  simp only [Link.capCollQ, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨ha, hcc⟩, hown⟩, hcmp⟩, htot⟩ := hq
  rw [lamKind_plain hg] at hw hv
  have hw0 := has_tdK.mp hw
  have hwC : Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) w := by
    refine has_pd_mono (plainSorts_kinds_pd hS) (fun _ _ => trivial)
      (fun e xs he hx hn => dist_scK hO L.τ (L.ds R) (L.cg R) he hx hn R.program) hw0 ?_
    rw [argL_argK ha]
    exact capColl_pd hS hcc ha
  obtain ⟨hof, htc⟩ := argP_of_has hS ha hwC
  have hfo := (argL_tcva (A' := .admitted O R.program) (P := R.program) (richIn_link L R fun _ h => h) hS
    (fun _ h => InputRead.fo_fo h) (L.ltTy c x) ha hof (hasColls_of_tcv htc)).2
  have hty : O.has_type R.program (.Env [] []) w (erase (L.ltTy c x)) = true :=
    hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr htot) (erase_erase _) [] htc)
  have hE := Inox.Quotient.hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) hty
  rw [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil, erase_erase] at hE
  have hvC := vk_codesT_of_own hrep hC hown hE hv
  refine ⟨?_, hty, hcmp, hfo⟩
  have hex : ∃ u v', Has (L.sig R).cmap.kinds (CodeTy O R L)
      (tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x))) u ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)))
        u v' (linkCT O (linkCd O R.program) R L) ∧ canonD v' = canonD v :=
    ⟨w, v, has_tdK.mpr hwC, hvC, rfl⟩
  obtain ⟨v', hd⟩ := hex.choose_spec
  simp only [Link.dec, hg, decodeK, dite_eq_left hex]
  generalize hex.choose = d at hd
  obtain ⟨hd1, hd2, hd3⟩ := hd
  have hd : Has (L.sig R).cmap.kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) d ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x))
        d (untdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) v')
        (linkCT O (linkCd O R.program) R L) ∧
      canonD (untdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) v') =
        canonD (untdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) v) :=
    ⟨has_tdK.mp hd1, vk_tdK hd2, canon_untdK hvC hd2 hd3⟩
  replace hvC := vk_tdK hvC
  clear hd1 hd2 hd3 hex
  generalize untdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) v' = v' at hd
  generalize untdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) v = v at hd hvC
  exact argP_csame hK codesT_plain hS ha ⟨hof, htc⟩ (argP_of_has hS ha hd.1) hvC hd.2.1 hd.2.2.symm
    (fun h => absurd h off) (fun h => absurd h off)

end

end Inox.Joined
