/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications
public import Inox.Lowered.Flat
public import Inox.Joined.HasTypeColls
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
# Sets and maps of quotients

A variable of the input of a set or a map of values of quotients is lowered to the set or the map of the
lowerings of the chosen members of their classes. `sm_has_typeR` says that this value is of the type of the
variable of the query: two elements that the input tells apart have members of different classes,
which are lowered to different values.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys)

variable {fe : FunctionEquality}

mutual
/-- The type has no datatypes that are lowered along the types of their fields (`Insts.rich`), and no
dependent tuples. -/
def richFree (ds : Insts) : Ty → Bool
  | .ADTType s Us => !ds.rich s Us
  | .RefinementType _ A _ | .SetType A => richFree ds A
  | .TupleType As => richFrees ds As
  | .MapType A B => richFree ds A && richFree ds B
  -- the representatives of the components of dependent tuples aren't related yet
  | .SigmaType _ _ => false
  | _ => true
/-- `richFree` of each type. -/
def richFrees (ds : Insts) : List Ty → Bool
  | [] => true
  | A :: As => richFree ds A && richFrees ds As
end

/-- Values that are related, by a relation that the equality of the semantics follows, are distinct
where these are. -/
theorem distinct_related {O : Oracle} (hO : O.Sound) {Ps P : Program} {Rr : Value → Value → Prop}
    (hq : ElRel O Ps P Rr) (hn : Inox.Lowered.NoClo Rr) {fuel : Int} :
    ∀ {xs ys : List Value}, List.Forall₂ Rr xs ys → distinct_values O Ps fuel xs = .Ok true →
      distinct_values O P fuel ys = .Ok true
  | _, _, .nil, _ => by simp only [distinct_values]
  | _, _, @List.Forall₂.cons _ _ _ x y xs ys hx hr, hd => by
    have hl : ∀ {us ws : List Value}, List.Forall₂ Rr us ws →
        (∀ u ∈ us, ∃ w ∈ ws, Rr u w) ∧ ∀ w ∈ ws, ∃ u ∈ us, Rr u w := fun h => by
      induction h with
      | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
      | cons h _ ih =>
        refine ⟨fun u hu => ?_, fun w hw => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨_, .head _, h⟩
          · obtain ⟨w, hw, r⟩ := ih.1 u hu; exact ⟨w, .tail _ hw, r⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨_, .head _, h⟩
          · obtain ⟨u, hu, r⟩ := ih.2 w hw; exact ⟨u, .tail _ hu, r⟩
    obtain ⟨l1, l2⟩ := hl hr
    simp only [distinct_values, (hn hx).1, (hn hx).2, Bool.false_eq_true, dite_false] at hd ⊢
    rw [without_functions_eq fun u hu => let ⟨_, _, r⟩ := l1 u hu; (hn r).1] at hd
    rw [without_functions_eq fun w hw => let ⟨_, _, r⟩ := l2 w hw; (hn r).2]
    split at hd
    · next b hb =>
      rw [hq.contains hO hx ⟨l1, l2⟩ hb]
      cases b
      · simp only [Bool.false_eq_true, dite_false] at hd ⊢
        exact distinct_related hO hq hn hr hd
      · simp at hd
    all_goals cases hd

section
variable {rep : Id → List Ty → List Value → List Value} {R : Value → Value → Prop} {f g : Value → Value}

theorem repVs_map : ∀ {us vs : List Value}, RepVs rep us vs →
    (∀ u ∈ us, ∀ v ∈ vs, RepV rep u v → R u (f v)) → List.Forall₂ R us (vs.map f)
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hR => .cons (hR _ (.head _) _ (.head _) h)
    (repVs_map hs fun u hu v hv => hR u (.tail _ hu) v (.tail _ hv))

theorem repVs_right : ∀ {us vs : List Value}, RepVs rep us vs → ∀ v ∈ vs, ∃ u ∈ us, RepV rep u v
  | _, _, .cons h hs, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_, .head _, h⟩
    · obtain ⟨u, hu, r⟩ := repVs_right hs v hv; exact ⟨u, .tail _ hu, r⟩

theorem repVE_keys : ∀ {xs ys : List MapEntry}, RepVE rep xs ys →
    (∀ a b a' b', MapEntry.MapEntry a b ∈ xs → MapEntry.MapEntry a' b' ∈ ys → RepV rep a a' → R a (f a')) →
      List.Forall₂ R (map_keys xs)
        (map_keys (ys.map fun e => .MapEntry (f (entryKey e)) (g (entryVal e))))
  | _, _, .nil, _ => .nil
  | _, _, .cons ha _ hs, hR => .cons (hR _ _ _ _ (.head _) (.head _) ha)
    (repVE_keys hs fun a b a' b' h h' => hR a b a' b' (.tail _ h) (.tail _ h'))

end

section
variable {cd : Ty → Value → Int} {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
  {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds : Insts} {E : Id → Bool}
  {M : List (Ty × Id)} {K : CMap} {P : Program} (hTW : O.TypingWF P)
  (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) {cs : List Constructor} {ss : List ADTSort}
  {fns : List FunDef} {I : Id → Option Id} {Cd0 Cd : Vals} {C : Codes} {CT : DCodes}
  (hM : dataMapOk cs ss K D M = true) (hRC : RefCtors fns cs ss K D Rf I M)
  (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true)
  (hD : DataHas cd Cd0 K C.flat CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
  [LowKeys K τs M] (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hDt : ∀ s Us e, ds.rich s Us = false → ekOf τ ds (.ADTType s Us) = some e →
    ekTyOk D τ τs M (.ADTType s Us) = true →
    ∀ u v, RepV C.rep u v → OfTy cs ss (.ADTType s Us) v →
      O.has_type P (.Env [] []) u (.ADTType s Us) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] [])
        (lowC cs ss cd K τ τs M (.ADTType s Us) v) (lowTy τs M (.ADTType s Us)) = true)
  (hH : ∀ k v T, O.has_type P (.Env [] []) v T = true → elK E k = true → Has K.kinds Cd0 k v →
    Has K.kinds Cd k v)
  (hQ : ∀ {e : LK}, elK E e = true →
    ElRel O P (programWithR D Rf eqs extra fe) fun a b => VH K.kinds Cd K C e a b CT)
  (hNC : ∀ {e : LK}, elK E e = true → Inox.Lowered.NoClo fun a b => VH K.kinds Cd K C e a b CT)
  (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
  (hCl : Cd0.DistColl O P)
include hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl

/-- An element of the input and the lowering of the value with its representatives are related. -/
theorem ek_vhR {A : Ty} {e : LK} (he : ekOf τ ds A = some e) {u v : Value} (hr : RepV C.rep u v)
    (hu : OfTy cs ss A u) (hv : OfTy cs ss A v) (ht : O.has_type P (.Env [] []) u A = true) :
    VH K.kinds Cd K C e u (lowC cs ss cd K τ τs M A v) CT :=
  ⟨hH _ _ _ ht (ekOf_elK hdE he) (ek_has hD he hu ((hasColls_of_has_type hO hTW.toAnswered ht).mono hCl)),
    vk_flat.mpr ⟨v, hr, ek_vk Codes.flat_plain hD hE hK he (rep_self hv)⟩⟩

mutual
/-- `ek_has_type` for the lowering of the value with its representatives: the elements of a set and the
keys of a map are distinct, since the equality of the semantics compares the elements of the input as it
compares what they are lowered to (`hQ`). -/
theorem ek_has_typeR : ∀ {A : Ty} {e : LK}, ekTyOk D τ τs M A = true → ekOf τ ds A = some e →
    richFree ds A = true → ∀ {u v : Value}, RepV C.rep u v → OfTy cs ss A u → OfTy cs ss A v →
    O.has_type P (.Env [] []) u A = true →
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowC cs ss cd K τ τs M A v)
      (lowTy τs M A) = true
  | .IntegerType, _, _, _, _, _, _, _, _, hx, _ | .BooleanType, _, _, _, _, _, _, _, _, hx, _ => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    (rw [(hTQ.so hO).has_type] <;> try twf)
    rfl
  | .RealType, _, _, _, _, _, _, hr, _, hx, ht | .StringType, _, _, _, _, _, _, hr, _, hx, ht => by
    cases hx
    cases hr
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    (rw [(hTQ.so hO).has_type] <;> try twf)
    exact ht
  | .BVType sg w, _, _, he, _, _, _, hr, _, hx, ht => by
    cases sg
    · cases hx
      cases hr
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      (rw [(hTQ.so hO).has_type] <;> try twf)
      exact ht
    · cases hx with
      | bv hb =>
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
      (rw [(hTQ.so hO).has_type] <;> try twf)
      simp
      rw [pow2_eq (by omega)]
      omega
  | .CharType, _, _, _, _, _, _, _, _, hx, _ => by
    have := conv_typed (cd := cd .CharType) hO hTQ hM hRC hx (T' := .BVType false 16) rfl
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .UnitType, _, _, _, _, _, _, _, _, hx, _ => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    up_typing
    rw [(hTQ.so hO).have_types]; twf
  | .FPType a b, _, hok, _, _, _, _, _, _, hx, _ => by
    have := conv_typed (cd := cd (.FPType a b)) hO hTQ hM hRC hx (T' := .BVType false (a + b))
      (by simpa [ekTyOk, convEq] using hok)
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .RoundingModeType, _, _, _, _, _, _, _, _, hx, _ => by
    have := conv_typed (cd := cd .RoundingModeType) hO hTQ hM hRC hx (T' := .BVType false 3) rfl
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .TypeParameter a, _, hok, _, _, _, _, _, _, hx, _ => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      cases hx with
      | tparam _ i =>
        simp only [lowC, lowerIn, wrapTy, hc, lowTy, hs]
        exact wrap_has_type hO hTQ hok.1.1 (hR a c (Inox.Lowered.mem_of_lookup hc)) i _
    · cases hok
  | .ADTType s Us, _, hok, he, hf, _, _, hr, _, hx, ht =>
    hDt s Us _ (by simpa [richFree] using hf) he hok _ _ hr hx ht
  | .RefinementType z A p, _, hok, he, hf, _, _, hr, hu, hx, ht => by
    simp only [ekTyOk] at hok
    simp only [ekOf] at he
    simp only [richFree] at hf
    simp only [lowC, lowTy]
    cases hu with
    | refine hu =>
    cases hx with
    | refine hx => exact ek_has_typeR hok he hf hr hu hx ((Inox.Lowered.has_type_ref hO hTW).mp ht).1
  | .TupleType As, _, hok, he, hf, _, _, hr, hu, hx, ht => by
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [ekOf] at he
    simp only [richFree] at hf
    obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp he
    cases hu with
    | tuple hu =>
    cases hx with
    | tuple hx =>
    cases hr with
    | leaf h => cases h
    | tuple hr =>
    simp only [lowC, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    up_typing
    exact eks_have_typesR hok.1 hes hf hr (forall_of_ofTys hu) (forall_of_ofTys hx) ht
  | .SetType A, _, hok, he, hf, _, _, hr, hu, hx, ht => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [ekTyOk] at hok
    simp only [richFree] at hf
    cases hu with
    | set hu =>
    cases hx with
    | set hx =>
    cases hr with
    | leaf h => cases h
    | set hr =>
    simp only [lowC, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
    simp only [Bool.and_eq_true] at ht ⊢
    have htm := all_have_type_mem hO hTW ht.2.1
    refine ⟨by simp [env_types, resolve_empty hO], all_have_type_of hO hTQ fun y hy => ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨u, hm, r⟩ := repVs_right hr z hz
      exact ek_has_typeR (A := A) (by simp only [Bool.and_eq_true] at hok; exact hok.1) he' hf r (hu u hm)
        (hx z hz) (htm u hm)
    · have h2 := ht.2.2
      simp only [decide_eq_true_eq] at h2 ⊢
      obtain ⟨f, hf⟩ := h2
      exact ⟨f, distinct_related hO (hQ (ekOf_elK hdE he')) (hNC (ekOf_elK hdE he'))
        (repVs_map hr fun u h v h' r => ek_vhR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl he' r
          (hu u h) (hx v h') (htm u h)) hf⟩
  | .MapType A B, _, hok, he, hf, _, _, hr, hu, hx, ht => by
    simp only [ekTyOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hA, hB⟩, -⟩ := hok
    simp only [richFree, Bool.and_eq_true] at hf
    simp only [ekOf] at he
    split at he <;> cases he
    next kk ww hka hwb _ =>
    cases hu with
    | map u1 u2 ud =>
    cases hx with
    | map h1 h2 hd =>
    cases hr with
    | leaf h => cases h
    | map hr hrd =>
    simp only [lowC, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
    simp only [Bool.and_eq_true] at ht ⊢
    obtain ⟨_, htd, htm, htk⟩ := ht
    have htm := map_has_type_mem hO hTW htm
    refine ⟨⟨by simp [env_types, resolve_empty hO], by simp [env_types, resolve_empty hO]⟩,
      ek_has_typeR hB hwb hf.2 hrd ud hd htd, map_has_type_of hO hTQ fun a b hm => ?_, ?_⟩
    · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
      cases en with
      | MapEntry a' b' =>
      simp only [entryKey, entryVal, MapEntry.MapEntry.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨a, b, hm', ra, rb⟩ := repVE_mem hr hab
      have := htm a b hm'
      exact ⟨ek_has_typeR hA hka hf.1 ra (u1 a b hm') (h1 a' b' hab) this.1,
        ek_has_typeR hB hwb hf.2 rb (u2 a b hm') (h2 a' b' hab) this.2⟩
    · simp only [decide_eq_true_eq] at htk ⊢
      obtain ⟨f, hf⟩ := htk
      exact ⟨f, distinct_related hO (hQ (ekOf_elK hdE hka)) (hNC (ekOf_elK hdE hka))
        (repVE_keys hr fun a b a' b' h h' r => ek_vhR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl hka r
          (u1 a b h) (h1 a' b' h') (htm a b h).1) hf⟩
  | .BagType _, _, _, he, _, _, _, _, _, _, _
  | .FunctionType _ _, _, _, he, _, _, _, _, _, _, _ | .PropType, _, _, he, _, _, _, _, _, _, _
  | .PiType _ _, _, _, he, _, _, _, _, _, _, _ => by
    simp [ekOf] at he
  | .SigmaType _ _, _, _, _, hf, _, _, _, _, _, _ => by
    simp [richFree] at hf
/-- `ek_has_typeR` position by position. -/
theorem eks_have_typesR : ∀ {As : List Ty} {es : List LK}, ekTysOk D τ τs M As = true →
    ekOfs τ ds As = some es → richFrees ds As = true → ∀ {us vs : List Value}, RepVs C.rep us vs →
    List.Forall₂ (fun x A => OfTy cs ss A x) us As → List.Forall₂ (fun x A => OfTy cs ss A x) vs As →
    O.have_types P (.Env [] []) us As = true →
    O.have_types (programWithR D Rf eqs extra fe) (.Env [] []) (lowCs cs ss cd K τ τs M As vs)
      (lowTys τs M As) = true
  | [], _, _, _, _, _, _, _, _, .nil, _ => by
    simp only [lowCs, lowerVs, lowTys]
    rw [(hTQ.so hO).have_types]; twf
  | A :: As, _, hok, he, hf, _, _, .cons r rs, .cons hu hus, .cons hx hr, ht => by
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [richFrees, Bool.and_eq_true] at hf
    simp only [ekOfs] at he
    split at he <;> cases he
    next h1 h2 =>
    simp only [lowCs, lowTys]
    (rw [(hTW.so hO).have_types] at ht <;> try twf)
    up_typing
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨ek_has_typeR hok.1 h1 hf.1 r hu hx ht.1, eks_have_typesR hok.2 h2 hf.2 rs hus hr ht.2⟩
end

/-- A map of a type of `tabK`, whose elements have the representatives of `C`, is lowered to one of
its lowered type in the program of Logos. -/
theorem tab_has_typeR {A B : Ty} {e : LK} (hok : tabTyOk D τ τs M (.MapType A B) = true)
    (he : tabK τ ds A B = some e) (hf : richFree ds (.MapType A B) = true) {u v : Value}
    (hr : RepV C.rep u v) (hu : OfTy cs ss (.MapType A B) u) (hx : OfTy cs ss (.MapType A B) v)
    (ht : O.has_type P (.Env [] []) u (.MapType A B) = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowC cs ss cd K τ τs M (.MapType A B) v)
      (lowTy τs M (.MapType A B)) = true := by
  simp only [tabTyOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hA, hB⟩, -⟩, -⟩, -⟩ := hok
  simp only [richFree, Bool.and_eq_true] at hf
  obtain ⟨kk, ww, hka, hwb, -, -⟩ := tabK_spec he
  cases hu with
  | map u1 u2 ud =>
  cases hx with
  | map h1 h2 hd =>
  cases hr with
  | leaf h => cases h
  | map hr hrd =>
  simp only [lowC, lowTy]
  (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
  simp only [Bool.and_eq_true] at ht ⊢
  obtain ⟨_, htd, htm, htk⟩ := ht
  have htm := map_has_type_mem hO hTW htm
  refine ⟨⟨by simp [env_types, resolve_empty hO], by simp [env_types, resolve_empty hO]⟩,
    ek_has_typeR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl hB hwb hf.2 hrd ud hd htd, map_has_type_of hO hTQ fun a b hm => ?_, ?_⟩
  · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
    cases en with
    | MapEntry a' b' =>
    simp only [entryKey, entryVal, MapEntry.MapEntry.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨a, b, hm', ra, rb⟩ := repVE_mem hr hab
    have := htm a b hm'
    exact ⟨ek_has_typeR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl hA hka hf.1 ra (u1 a b hm') (h1 a' b' hab) this.1,
      ek_has_typeR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl hB hwb hf.2 rb (u2 a b hm') (h2 a' b' hab) this.2⟩
  · simp only [decide_eq_true_eq] at htk ⊢
    obtain ⟨f, hf⟩ := htk
    exact ⟨f, distinct_related hO (hQ (ekOf_elK hdE hka)) (hNC (ekOf_elK hdE hka))
      (repVE_keys hr fun a b a' b' h h' r => ek_vhR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl hka r
        (u1 a b h) (h1 a' b' h') (htm a b h).1) hf⟩

/-- The value of the query of a variable of the input of a set or a map, whose elements have the
representatives of `C`, is of the type of the variable of the query in the program of Logos. -/
theorem sm_has_typeR {fk : Ty → Option LK} {T' T : Ty} (hT : smTyOk D τ τs ds M T' T = true)
    (hf : richFree ds T' = true) {u v : Value} (hr : RepV C.rep u v) (hu : OfTy cs ss T' u)
    (hv : OfTy cs ss T' v) (ht : O.has_type P (.Env [] []) u T' = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerQ cs ss cd K τ τs M ds fk T' v) T =
      true := by
  obtain ⟨k, hk, rfl, hok⟩ := smTyOk_spec hT
  simp only [lowerQ, hk, Option.isSome_some, ite_true]
  rcases smKind_cases hk with he | ⟨A, B, rfl, he, ht'⟩
  · rcases hok with ⟨-, hok⟩ | ⟨he', -⟩
    · exact ek_has_typeR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl hok he hf hr hu hv ht
    · rw [he] at he'; cases he'
  · rcases hok with ⟨he', -⟩ | ⟨-, hok⟩
    · rw [he] at he'; cases he'
    · exact tab_has_typeR hO hTW hTQ hM hRC hR hD hE hK hDt hH hQ hNC hdE hCl hok ht' hf hr hu hv ht

end

end Inox.Joined
