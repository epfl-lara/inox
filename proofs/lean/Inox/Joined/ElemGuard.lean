/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemLow
public import Inox.Joined.PlainSorts
public import Inox.Joined.SetGuard
public import Inox.ClosedTyping
public import Inox.MapOrder
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Typing symbols of sets, maps and tuples of any elements

Where a typing symbol of the query holds of a value `w` of its sort, `w` has the SMT value of a
value of the sort that the program of the query types, for the sorts that the types of the input
with a kind (`ekOf`) are lowered to. Every value of a type of `PlainData` is one that the program
types, up to the duplicates of sets and maps (`hasV_typed`). The elements of a set of refined
datatypes are those of the set of the input that the typing symbol speaks of (`ek_guard`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Local (tyClosed tysClosed resolve_closed)
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

/-! ## Types without refinements -/

/-- The constructors of the datatypes of `ns` have the fields of `D` in the program, without
refinements, of types without functions whose datatypes are of `ns`. -/
def PlainData (D : List Data) (ns : List Id) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c d i fs, findCtor D c = some (d, i, fs) → d.name ∈ ns →
      lookup_ctor cs c = .Ok (.Constructor c d.name (fs.map fun f => .Param f.1 f.2)) ∧
        ∀ f ∈ fs, Fo f.2 ∧ FoIn ns f.2

theorem refineParams_plain {Rf : List Refinement} {c : Id} (h : Rf.all (·.1 != c) = true)
    (fs : List (Id × Ty)) : refineParams Rf c fs = fs.map fun f => .Param f.1 f.2 := by
  refine List.map_congr_left fun f _ => ?_
  have hn : Rf.find? (fun r => r.1 == c && r.2.1 == f.1) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have := List.all_eq_true.mp h x hx
    simp_all
  simp only [refineTy, hn]

theorem plainFields_spec {D : List Data} {Rf : List Refinement} {ns : List Id} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} (h : plainFields D Rf ns = true) :
    PlainData D ns (programWithR D Rf eqs extra fe) := by
  intro c d i fs hc hn
  obtain ⟨hd, hk⟩ := findCtor_spec hc
  have h1 := List.all_eq_true.mp h d hd
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | h1
  · simp [hn] at h1
  · obtain ⟨hr, hf⟩ := h1 _ (List.mem_of_getElem? hk)
    refine ⟨?_, fun f hm => foInB_spec (hf f hm)⟩
    rw [lookup_ctor_ofR Rf hc, refineParams_plain (List.all_eq_true.mpr hr)]

mutual
/-- The types of the bridge name no type parameters. -/
theorem closed_frag {D : List Data} : ∀ {T : Ty}, FragTy D T → tyClosed T = true
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _ => rfl
  | .ADTType _ [], _ => rfl
  | .SetType A, h => closed_frag (T := A) h.1
  | .MapType A B, h => by simp only [tyClosed, closed_frag h.1, closed_frag h.2.1, Bool.and_self]
  | .FunctionType As B, h => by
    simp only [tyClosed, closed_frags h.1, closed_frag h.2, Bool.and_self]
  | .TupleType Ts, h => closed_frags (Ts := Ts) h.1
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [FragTy] at h
theorem closed_frags {D : List Data} : ∀ {Ts : List Ty}, FragTys D Ts → tysClosed Ts = true
  | [], _ => rfl
  | T :: Ts, h => by simp only [tysClosed, closed_frag h.1, closed_frags h.2, Bool.and_self]
end

variable [FunTyping] [FunCodes]

/-- `u` is a value of the type `T` with the SMT value of `w`, which `P` types at `T` in every
environment. -/
def TypedAs (D : List Data) (O : Oracle) (P : Program) (T : Ty) (w u : Value) : Prop :=
  trV D u = trV D w ∧ HasV D u T ∧ ∀ env', O.has_type P env' u T = true

section
variable {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data}
  (hD : DataOk D) (hPD : ProgData D P)
include hO hTW hD hPD

/-- A set whose elements have the SMT values of typed values has that of a typed set. -/
theorem set_typedAs {A B : Ty} {xs : List Value} (hF : FragTy D A) (hE : EqTy D A)
    (hB : erase B = A) (hxs : ∀ x ∈ xs, HasV D x A ∧ ∃ u, TypedAs D O P A x u) :
    ∃ u, TypedAs D O P (.SetType A) (.SetV B xs) u := by
  classical
  choose! f hf using fun x hx => (hxs x hx).2
  let ys := dedupTr (trV D) (xs.map f)
  have hys : ∀ y ∈ ys, ∃ x ∈ xs, f x = y := fun y hy => List.mem_map.mp (dedupTr_sub _ hy)
  have hyV : ∀ y ∈ ys, HasV D y A := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hys y hy; exact (hf x hx).2.1
  refine ⟨.SetV A ys, ?_, hasV_set_of hF (.inl hE) hyV, fun env' => ?_⟩
  · rw [trV_retag xs hB hF]
    refine (trV_set_eq hD hF hyV fun x hx => (hxs x hx).1).mpr fun s => ?_
    simp only [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hys y hy
      exact ⟨x, hx, (hf x hx).1.symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := dedupTr_cover (trV D) (List.mem_map_of_mem (f := f) hx)
      exact ⟨y, hy, he.trans (hf x hx).1⟩
  · refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨A, ys, rfl, ?_, fun y hy => ?_, 0, ?_⟩
    · rw [resolve_closed hO _ (closed_frag hF)]
    · obtain ⟨x, hx, rfl⟩ := hys y hy; exact (hf x hx).2.2 env'
    · rw [Inox.Bridge.distinct_of_eq hO (κ := trV D) (fun a ha => no_closure_hasV hE (hyV a ha))
        fun a ha b hb => value_eq_hasV hD hO P hPD hE (hyV a ha) (hyV b hb)]
      simpa using dedupTr_nodup (trV D) (xs.map f)

omit [FunTyping] hO hTW hD hPD in
/-- The lookups in a map don't change where its keys and its values are replaced by others of the
same SMT values. -/
theorem trV_getE_map {f g : Value → Value} {d d' k : Value} (hd : trV D d' = trV D d) :
    ∀ {es : List MapEntry}, (∀ e ∈ es, trV D (f (entKey e)) = trV D (entKey e) ∧
      trV D (g (entVal e)) = trV D (entVal e)) →
      trV D (getE D d' k (es.map fun e => .MapEntry (f (entKey e)) (g (entVal e)))) =
        trV D (getE D d k es)
  | [], _ => hd
  | e :: es, h => by
    obtain ⟨h1, h2⟩ := h e (.head _)
    have ih := trV_getE_map (f := f) (g := g) (k := k) hd fun e' he' => h e' (.tail _ he')
    obtain ⟨a, b⟩ := e
    simp only [entKey, entVal] at h1 h2
    by_cases hk : trV D a = trV D k
    · simp only [List.map_cons, getE, entKey, entVal, h1, hk, ↓reduceIte]
      exact h2
    · simp only [List.map_cons, getE, entKey, entVal, h1, hk, ↓reduceIte]
      exact ih

/-- A map whose keys, values and default have the SMT values of typed values has that of a typed
map. -/
theorem map_typedAs {A B A' B' : Ty} {es : List MapEntry} {d : Value}
    (hw : HasV D (.MapV A' B' es d) (.MapType A B)) (hd : ∃ u, TypedAs D O P B d u)
    (hes : ∀ e ∈ es, (∃ u, TypedAs D O P A (entKey e) u) ∧ ∃ u, TypedAs D O P B (entVal e) u) :
    ∃ u, TypedAs D O P (.MapType A B) (.MapV A' B' es d) u := by
  classical
  obtain ⟨_, _, _, _, he, hA', hB', hFA, hFB, hKI, hdV, hesV⟩ := hasV_map hw
  cases he
  obtain ⟨hEA, hEB⟩ : EqTy D A ∧ EqTy D B := by
    simp only [HasV] at hw; exact ⟨hw.2.2.2.2.1.2.1, hw.2.2.2.2.1.2.2.1⟩
  obtain ⟨d', hd1, hd2, hd3⟩ := hd
  have hK : ∀ a : Value, ∃ u, (∃ e ∈ es, entKey e = a) → TypedAs D O P A a u := fun a => by
    by_cases h : ∃ e ∈ es, entKey e = a
    · obtain ⟨e, he, rfl⟩ := h
      exact (hes e he).1.imp fun _ h _ => h
    · exact ⟨a, fun h' => absurd h' h⟩
  have hW : ∀ a : Value, ∃ u, (∃ e ∈ es, entVal e = a) → TypedAs D O P B a u := fun a => by
    by_cases h : ∃ e ∈ es, entVal e = a
    · obtain ⟨e, he, rfl⟩ := h
      exact (hes e he).2.imp fun _ h _ => h
    · exact ⟨a, fun h' => absurd h' h⟩
  choose f hf using hK
  choose g hg using hW
  let zs := es.map fun e => MapEntry.MapEntry (f (entKey e)) (g (entVal e))
  let ys := dedupTr (fun e => trV D (entKey e)) zs
  have hys : ∀ y ∈ ys, ∃ e ∈ es, MapEntry.MapEntry (f (entKey e)) (g (entVal e)) = y :=
    fun y hy => List.mem_map.mp (dedupTr_sub _ hy)
  have hyV : ∀ y ∈ ys, HasV D (entKey y) A ∧ HasV D (entVal y) B := fun y hy => by
    obtain ⟨e, he, rfl⟩ := hys y hy
    exact ⟨(hf _ ⟨e, he, rfl⟩).2.1, (hg _ ⟨e, he, rfl⟩).2.1⟩
  refine ⟨.MapV A B ys d', ?_, hasV_map_of' (erase_frag hFA) (erase_frag hFB) hFA hFB hKI hEA hEB
    (hasV_map_finFree hw) hd2 hyV, fun env' => ?_⟩
  · have h1 : trV D (.MapV A' B' es d) = trV D (.MapV A B es d) := by
      simp only [trV, hA', erase_frag hFA]
    rw [h1]
    refine trV_map_eq_of hD hFA hKI hd2 hdV hyV hesV hd1 fun k _ => ?_
    rw [getE_dedup]
    exact trV_getE_map hd1 fun e he => ⟨(hf _ ⟨e, he, rfl⟩).1, (hg _ ⟨e, he, rfl⟩).1⟩
  · refine (Inox.Lowered.has_type_map hO hTW).mpr ⟨A, B, ys, d', rfl, ?_, ?_, hd3 env',
      fun a b hab => ?_, 0, ?_⟩
    · rw [resolve_closed hO _ (closed_frag hFA)]
    · rw [resolve_closed hO _ (closed_frag hFB)]
    · obtain ⟨e, he, h⟩ := hys _ hab
      cases h
      exact ⟨(hf _ ⟨e, he, rfl⟩).2.2 env', (hg _ ⟨e, he, rfl⟩).2.2 env'⟩
    · have hks := keys_hasV hyV
      rw [Inox.Bridge.distinct_of_eq hO (κ := trV D) (fun a ha => no_closure_hasV hEA (hks a ha))
        fun a ha b hb => value_eq_hasV hD hO P hPD hEA (hks a ha) (hks b hb)]
      refine congrArg _ (decide_eq_true ?_)
      rw [Inox.Bridge.map_keys_eq, List.map_map]
      exact dedupTr_nodup (fun e => trV D (entKey e)) zs

omit [FunTyping] hO hTW hD hPD in
theorem trVs_congr {f : Smtm.SmtValue} : ∀ {us ws : List Value},
    List.Forall₂ (fun u w => trV D u = trV D w) us ws → trVs D f us = trVs D f ws
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [trVs, h]; exact trVs_congr hs

omit [FunTyping] hO hTW hD hPD in
theorem trVl_congr : ∀ {us ws : List Value},
    List.Forall₂ (fun u w => trV D u = trV D w) us ws → trVl D us = trVl D ws
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [trVl, h, trVl_congr hs]

omit hD hPD in
/-- A tuple whose components have the SMT values of typed values has that of a typed tuple. -/
theorem tuple_typedAs {Ts : List Ty} {ws us : List Value} (hF : FragTy D (.TupleType Ts))
    (h : List.Forall₂ (fun p T => TypedAs D O P T p.1 p.2) (ws.zip us) Ts)
    (hl : ws.length = us.length) : TypedAs D O P (.TupleType Ts) (.TupleV ws) (.TupleV us) := by
  have h1 : List.Forall₂ (fun u w => trV D u = trV D w) us ws ∧ List.Forall₂ (HasV D) us Ts ∧
      ∀ env', List.Forall₂ (fun v t => O.has_type P env' v t = true) us Ts := by
    clear hF
    induction ws generalizing us Ts with
    | nil => cases us <;> simp at hl; cases h; exact ⟨.nil, .nil, fun _ => .nil⟩
    | cons w ws ih =>
      cases us with
      | nil => simp at hl
      | cons u us =>
        cases h with
        | cons h hs =>
          obtain ⟨i1, i2, i3⟩ := ih hs (by simpa using hl)
          exact ⟨.cons h.1 i1, .cons h.2.1 i2, fun e => .cons (h.2.2 e) (i3 e)⟩
  refine ⟨?_, ?_, fun env' => (has_type_tuple hO hTW).mpr ⟨us, rfl, h1.2.2 env'⟩⟩
  · simp only [trV, trVl_congr h1.1]
    split
    · exact trVs_congr h1.1
    · rfl
  · simp only [HasV]; exact ⟨hF, hasVs_iff.mpr h1.2.1⟩

omit hO hTW hD hPD [FunTyping] [FunCodes] in
theorem eqTy_of_setEl {A : Ty} (h : SetEl D A) (hf : Fo A) : EqTy D A := by
  rcases h with h | h
  · exact h
  · cases A <;> simp [IsFn] at h
    simp [Fo] at hf

/-- Every value of a type whose datatypes are of `PlainData` has the SMT value of a typed one. -/
theorem hasV_typed {ns : List Id} (hP : PlainData D ns P) :
    ∀ (n : Nat) (w : Value) (T : Ty), sizeOf w < n → HasV D w T → Fo T → FoIn ns T →
      ∃ u, TypedAs D O P T w u
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, w, T, hsz, hw, hfo, hin => by
    have hlist : ∀ (ws : List Value) (Ts : List Ty), (∀ x ∈ ws, sizeOf x < n) →
        List.Forall₂ (HasV D) ws Ts → (∀ T ∈ Ts, Fo T ∧ FoIn ns T) →
        ∃ us, ws.length = us.length ∧
          List.Forall₂ (fun p T => TypedAs D O P T p.1 p.2) (ws.zip us) Ts := by
      intro ws Ts hs h hT
      induction h with
      | nil => exact ⟨[], rfl, .nil⟩
      | cons h _ ih =>
        obtain ⟨u, hu⟩ := hasV_typed hP n _ _ (hs _ (.head _)) h (hT _ (.head _)).1 (hT _ (.head _)).2
        obtain ⟨us, hl, hus⟩ := ih (fun x hx => hs x (.tail _ hx)) fun T hT' => hT T (.tail _ hT')
        exact ⟨u :: us, by simp [hl], .cons hu hus⟩
    cases T with
    | IntegerType => exact ⟨w, rfl, hw, has_type_of_hasV_prim hO (.inl rfl) hw⟩
    | BooleanType => exact ⟨w, rfl, hw, has_type_of_hasV_prim hO (.inr (.inl rfl)) hw⟩
    | BVType s k => exact ⟨w, rfl, hw, has_type_of_hasV_prim hO (.inr (.inr (.inl ⟨s, k, rfl⟩))) hw⟩
    | StringType => exact ⟨w, rfl, hw, has_type_of_hasV_prim hO (.inr (.inr (.inr rfl))) hw⟩
    | RealType => exact ⟨w, rfl, hw, fun _ => (real_has_type_iff hO).mpr hw⟩
    | SetType A =>
      obtain ⟨B, xs, rfl, hB, hF, hxs⟩ := hasV_set hw
      have hE : EqTy D A := by
        simp only [HasV] at hw; exact eqTy_of_setEl hw.2.1.2 hfo
      refine set_typedAs hO hTW hD hPD hF hE hB fun x hx => ⟨hxs x hx,
        hasV_typed hP n x A ?_ (hxs x hx) hfo hin⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | MapType A B =>
      obtain ⟨A', B', es, d, rfl, -, -, -, -, -, hd, hes⟩ := hasV_map hw
      simp only [Value.MapV.sizeOf_spec] at hsz
      refine map_typedAs hO hTW hD hPD hw (hasV_typed hP n d B (by omega) hd hfo.2 hin.2)
        fun e he => ?_
      have := sizeOf_entries he
      exact ⟨hasV_typed hP n _ A (by omega) (hes e he).1 hfo.1 hin.1,
        hasV_typed hP n _ B (by omega) (hes e he).2 hfo.2 hin.2⟩
    | TupleType Ts =>
      obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
      have hF : FragTy D (.TupleType Ts) := by simp only [HasV] at hw; exact hw.1
      obtain ⟨us, hl, hus⟩ := hlist ws Ts (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hsz
        omega) hws fun T hT => ⟨fos_iff.mp hfo T hT, foIns_iff.mp hin T hT⟩
      exact ⟨_, tuple_typedAs hO hTW hF hus hl⟩
    | ADTType s args =>
      cases args with
      | cons => cases w <;> simp [HasV] at hw
      | nil =>
      cases w <;> simp only [HasV] at hw
      rename_i c tps ws
      obtain ⟨rfl, d, i, fs, hc, rfl, hws⟩ := hw
      cases P with
      | Program fns cs ss is fe ft =>
      obtain ⟨hlc, hfs⟩ := hP c d i fs hc hin
      obtain ⟨us, hl, hus⟩ := hlist ws (fs.map Prod.snd) (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hsz
        omega) (hasVs_iff.mp hws) fun T hT => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT; exact hfs f hf
      have h1 : List.Forall₂ (fun u w => trV D u = trV D w) us ws ∧
          List.Forall₂ (HasV D) us (fs.map Prod.snd) ∧
          ∀ env', ParamsTyped O (.Program fns cs ss is fe ft) env' us
            (fs.map fun f => .Param f.1 f.2) := by
        clear hlc hfs hws hsz hc
        induction ws generalizing us fs with
        | nil =>
          cases us <;> simp at hl
          cases fs <;> cases hus
          exact ⟨.nil, .nil, fun _ => trivial⟩
        | cons w ws ih =>
          cases us with
          | nil => simp at hl
          | cons u us =>
            cases fs with
            | nil => cases hus
            | cons f fs =>
              cases hus with
              | cons h hs =>
                obtain ⟨i1, i2, i3⟩ := ih fs us (by simpa using hl) hs
                exact ⟨.cons h.1 i1, .cons h.2.1 i2, fun e => ⟨h.2.2 e, i3 _⟩⟩
      refine ⟨.ADTV c [] us, ?_, hasV_adt hc h1.2.1, fun env' => ?_⟩
      · simp only [trV, hc]; exact trVs_congr h1.1
      · exact (Inox.Lowered.has_type_adt hO hTW).mpr ⟨c, [], us, c, _, _, _, _, _, rfl, hlc,
          (hPD.1 c d i fs hc).2, by simp [hO.resolve_all], h1.2.2 _, by simp⟩
    | FunctionType => simp [Fo] at hfo
    | _ => cases w <;> simp [HasV] at hw
end

/-! ## Types with refined datatypes -/

omit [FunTyping] [FunCodes] in
theorem lowTys_length {τs : List (Id × Id)} {M : List (Ty × Id)} : ∀ As : List Ty,
    (lowTys τs M As).length = As.length
  | [] => rfl
  | _ :: As => by simp only [lowTys, List.length_cons, lowTys_length As]

omit [FunTyping] [FunCodes] in
/-- The set of a list has its elements, whatever they are. -/
theorem mem_setOf_any (A : Smtm.SmtType) (x : Smtm.SmtValue) : ∀ ws : List Smtm.SmtValue,
    Smtm.__smtx_map_lookup (Inox.Bridge.setOf A ws) x = .Boolean (decide (x ∈ ws)) := by
  have h1 : ∀ ws : List Smtm.SmtValue, Inox.Bridge.setOf A ws =
      Inox.Bridge.mapOf A (.Boolean false) (ws.map fun w => (w, .Boolean true)) := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp only [Inox.Bridge.setOf, List.map_cons, Inox.Bridge.mapOf, ih]
  intro ws
  rw [h1, mapOf_lookup_any]
  induction ws with
  | nil => simp [lookupE]
  | cons w ws ih =>
    simp only [List.map_cons, lookupE]
    by_cases h : w = x
    · simp [h]
    · simp only [h, ↓reduceIte, ih, List.mem_cons, Ne.symm h, false_or]

omit [FunTyping] [FunCodes] in
theorem applyVs_ne_notValue : ∀ (as : List Smtm.SmtValue) (f : Smtm.SmtValue), f ≠ .NotValue →
    applyVs f as ≠ .NotValue
  | [], _, h => by simpa [applyVs] using h
  | a :: as, f, _ => by
    have := applyVs_ne_notValue as (.Apply f a) (by simp)
    simpa [applyVs] using this

omit [FunTyping] [FunCodes] in
/-- `mapsPlain` of a dependent tuple is that of its components. -/
theorem mapsPlain_sigma {τs : List (Id × Id)} {M : List (Ty × Id)} {ns ms : List Id} (U : Ty) :
    ∀ ps : List Param, (mapsPlainP τs M ns ms ps && mapsPlain τs M ns ms U) =
      mapsPlains τs M ns ms (param_types ps ++ [U])
  | [] => by simp only [mapsPlainP, param_types, List.nil_append, mapsPlains, Bool.true_and, Bool.and_true]
  | .Param _ _ :: ps => by
    simp only [mapsPlainP, param_types, List.cons_append, mapsPlains, ← mapsPlain_sigma U ps, Bool.and_assoc]

omit [FunTyping] [FunCodes] in
/-- A dependent tuple has a value for each component. -/
theorem sigmaTyped_length {O : Oracle} {P : Program} {U : Ty} : ∀ {ps : List Param} {E : Env}
    {vs : List Value}, SigmaTyped O P E vs ps U → vs.length = (param_types ps ++ [U]).length
  | [], _, [_], _ => rfl
  | [], _, [], h | [], _, _ :: _ :: _, h | _ :: _, _, [], h => by simp [SigmaTyped] at h
  | .Param _ _ :: _, _, _ :: _, h => by
    simp only [SigmaTyped] at h
    simp only [param_types, List.cons_append, List.length_cons, sigmaTyped_length h.2]

section
variable {O : Oracle} (hO : O.Sound) {Ps P : Program} (hTWs : O.TypingWF Ps)
  (hTW : O.TypingWF P) {D : List Data}
  (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P) {ns : List Id} (hP : PlainData D ns P)
  {K : CMap} {C : Codes} {CT : DCodes} {τ τs : List (Id × Id)} {ds : Insts}
  {M : List (Ty × Id)}
  (hW : ∀ c s, (∃ a, τ.lookup a = some c) → wrapOk D c s = true → ∀ i env',
    O.has_type P env' (.ADTV c [] [.IntV i]) (.ADTType s []) = true)
  (hDt : ∀ s, ds s = true → ∀ vars v v' w,
    O.has_type Ps (.Env [] vars) v (.ADTType s []) = true →
    VK K C (.data s) v v' CT → trV D v' = trV D w → HasV D w (.ADTType (lowData M s []) []) →
      ∃ u, TypedAs D O P (.ADTType (lowData M s []) []) w u)
  (hRi : ∀ s Us, ds.rich s Us = true → richIn M s Us = true) {ms : List Id}
  (hRt : ∀ s Us, ds.rich s Us = true → mapFreeIn ms (lowTy τs M (.ADTType s Us)) = true →
    ekTyOk D τ τs M (.ADTType s Us) = true → ∀ vars v v' w,
    O.has_type Ps (.Env [] vars) v (.ADTType s Us) = true →
    VK K C (.data (ds.name s (erase_all Us))) v v' CT → trV D v' = trV D w →
    HasV D w (lowTy τs M (.ADTType s Us)) → ∃ u, TypedAs D O P (lowTy τs M (.ADTType s Us)) w u)
include hO hTWs hTW hD hF hPD hP hW hDt hRi hRt

mutual
/-- A value `w` of the sort that a type `A` of the input is lowered to, with the SMT value of the
lowering of a value of `A`, has the SMT value of a value that the program of the query types. -/
theorem ek_guard : ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e → ekTyOk D τ τs M A = true →
    mapsPlain τs M ns ms A = true → ∀ {vars : List Binding} {v v' w : Value},
      O.has_type Ps (.Env [] vars) v A = true →
      VK K C e v v' CT → trV D v' = trV D w → HasV D w (lowTy τs M A) →
        ∃ u, TypedAs D O P (lowTy τs M A) w u
  | .IntegerType, _, _, _, _, _, _, _, _, _, _, _, hw
  | .BooleanType, _, _, _, _, _, _, _, _, _, _, _, hw
  | .RealType, _, _, _, _, _, _, _, _, _, _, _, hw
  | .StringType, _, _, _, _, _, _, _, _, _, _, _, hw
  | .CharType, _, _, _, _, _, _, _, _, _, _, _, hw | .UnitType, _, _, _, _, _, _, _, _, _, _, _, hw
  | .RoundingModeType, _, _, _, _, _, _, _, _, _, _, _, hw
  | .BVType _ _, _, _, _, _, _, _, _, _, _, _, _, hw
  | .FPType _ _, _, _, _, _, _, _, _, _, _, _, _, hw => by
    simp only [lowTy] at hw ⊢
    exact hasV_typed hO hTW hD hPD hP _ _ _ (Nat.lt_succ_self _) hw
      (by simp [Fo, Fos]) (by simp [FoIn, FoIns])
  | .TypeParameter a, _, h, hok, _, _, v, v', w, _, hk, ht, hw => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [lowTy, hs] at hw ⊢
      obtain ⟨i, tps, rfl, rfl⟩ : ∃ i tps, v = .GenericV a i ∧ v' = .ADTV c tps [.IntV i] := by
        simp only [ekOf, hc, Option.map_some, Option.some.injEq] at h
        subst h
        simpa only [VK] using hk
      exact ⟨.ADTV c [] [.IntV i], (show trV D (.ADTV c [] [.IntV i]) =
        trV D (.ADTV c tps [.IntV i]) by simp only [trV]).trans ht, wrapOk_hasV hok.1.1 i,
        hW c s ⟨a, hc⟩ hok.1.1 i⟩
    · cases hok
  | .ADTType s Us, _, h, hok, hm, _, v, v', w, hv, hk, ht, hw => by
    simp only [ekOf] at h
    split at h
    · next hr =>
      simp only [mapsPlain, hRi s Us hr, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      swap
      · cases h
        exact hRt s Us hr hm hok _ v v' w hv hk ht hw
      have h1 := foInB_spec hm
      exact hasV_typed hO hTW hD hPD hP _ _ _ (Nat.lt_succ_self _) hw h1.1 h1.2
    · split at h <;> cases h
      next hs =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
      obtain ⟨rfl, hs⟩ := hs
      simp only [lowTy] at hw ⊢
      exact hDt s hs _ v v' w hv hk ht hw
  | .RefinementType _ T _, _, h, hok, hm, _, v, v', w, hv, hk, ht, hw =>
    ek_guard (A := T) h hok hm ((has_type_ref hO hTWs).mp hv).1 hk ht hw
  | .TupleType Ts, _, h, hok, hm, _, v, v', w, hv, hk, ht, hw => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr hw ⊢
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTWs).mp hv
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
    cases v' <;> simp only [VK] at hk
    rename_i vs'
    obtain ⟨_, d, hf, -, -, -⟩ := fragTy_tuple hfr
    have hlen : vs'.length = ws.length := by
      rw [← (vks_length hk).1, hvs.length_eq, hws.length_eq, lowTys_length]
    have he : vs'.map (trV D) = ws.map (trV D) := by
      rw [trV_tuple hD hf hws] at ht
      simp only [trV] at ht
      split at ht
      · rw [trVs_eq] at ht
        exact (applyVs_inj _ _ _ _ (by simp [hlen]) ht).2
      · exact absurd ht.symm (applyVs_ne_notValue _ _ (by simp))
    obtain ⟨us, hl, hus⟩ := ek_guards hks hok.1 hm hvs hk he hws
    exact ⟨_, tuple_typedAs hO hTW hfr hus hl⟩
  | .SigmaType ps U, _, h, hok, hm, _, v, v', w, hv, hk, ht, hw => by
    rw [ekOf_sigma] at h
    rw [ekTyOk_sigma] at hok
    rw [mapsPlain, mapsPlain_sigma] at hm
    rw [lowTy_sigma] at hw ⊢
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr hw ⊢
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTWs).mp hv
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
    cases v' <;> simp only [VK] at hk
    rename_i vs'
    obtain ⟨_, d, hf, -, -, -⟩ := fragTy_tuple hfr
    have hlen : vs'.length = ws.length := by
      rw [← (vks_length hk).1, sigmaTyped_length hvs, hws.length_eq, lowTys_length]
    have he : vs'.map (trV D) = ws.map (trV D) := by
      rw [trV_tuple hD hf hws] at ht
      simp only [trV] at ht
      split at ht
      · rw [trVs_eq] at ht
        exact (applyVs_inj _ _ _ _ (by simp [hlen]) ht).2
      · exact absurd ht.symm (applyVs_ne_notValue _ _ (by simp))
    obtain ⟨us, hl, hus⟩ := ek_guardP ps hks hok.1 hm hvs hk he hws
    exact ⟨_, tuple_typedAs hO hTW hfr hus hl⟩
  | .SetType A, _, h, hok, hm, _, v, v', w, hv, hk, ht, hw => by
    obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp h
    have hok : ekTyOk D τ τs M A = true := by simp only [ekTyOk, Bool.and_eq_true] at hok; exact hok.1
    simp only [lowTy] at hw ⊢
    obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTWs).mp hv
    obtain ⟨B, ws, rfl, hB, hFA, hws⟩ := hasV_set hw
    cases v' <;> simp only [VK] at hk
    rename_i b' ys
    refine set_typedAs hO hTW hD hPD hFA (ek_eq hF hok) hB fun x hx => ⟨hws x hx, ?_⟩
    -- the element `x` of `w` is one of the set that the value of the input is lowered to
    have hx' : ∃ y ∈ ys, trV D y = trV D x := by
      simp only [trV, Smtm.SmtValue.Set.injEq] at ht
      have h1 := mem_setOf_any (trT D (erase B)) (trV D x) (trVl D ws)
      rw [← ht, mem_setOf_any, trVl_eq, trVl_eq] at h1
      exact List.mem_map.mp ((Smtm.SmtValue.Boolean.inj h1 |> decide_eq_decide.mp).mpr
        (List.mem_map_of_mem hx))
    obtain ⟨y, hy, he⟩ := hx'
    obtain ⟨x0, hx0, hr⟩ := hk.2 y hy
    exact ek_guard hkk hok hm (hxs x0 hx0) hr he (hws x hx)
  | .MapType A B, _, _, _, hm, _, _, _, w, _, _, _, hw => by
    simp only [mapsPlain, Bool.and_eq_true] at hm
    have h1 := foInB_spec hm.1
    have h2 := foInB_spec hm.2
    simp only [lowTy] at hw ⊢
    exact hasV_typed hO hTW hD hPD hP _ _ _ (Nat.lt_succ_self _) hw ⟨h1.1, h2.1⟩ ⟨h1.2, h2.2⟩
  | .BagType _, _, h, _, _, _, _, _, _, _, _, _, _
  | .FunctionType _ _, _, h, _, _, _, _, _, _, _, _, _, _
  | .PropType, _, h, _, _, _, _, _, _, _, _, _, _
  | .PiType _ _, _, h, _, _, _, _, _, _, _, _, _, _ => by
    simp [ekOf] at h
termination_by A => sizeOf A
decreasing_by all_goals sigma_dec
/-- `ek_guard` of each value. -/
theorem ek_guards : ∀ {As : List Ty} {es : List LK}, ekOfs τ ds As = some es →
    ekTysOk D τ τs M As = true → mapsPlains τs M ns ms As = true → ∀ {vars : List Binding} {vs vs' ws : List Value},
      List.Forall₂ (fun v t => O.has_type Ps (.Env [] vars) v t = true) vs As → VKs K C es vs vs' CT →
        vs'.map (trV D) = ws.map (trV D) → List.Forall₂ (HasV D) ws (lowTys τs M As) →
          ∃ us, ws.length = us.length ∧
            List.Forall₂ (fun p T => TypedAs D O P T p.1 p.2) (ws.zip us) (lowTys τs M As)
  | [], _, _, _, _, _, _, _, _, _, _, _, hws => by
    simp only [lowTys] at hws ⊢
    cases hws
    exact ⟨[], rfl, .nil⟩
  | A :: As, _, h, hok, hm, _, v :: vs, vs', ws, hvs, hk, he, hws => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk1 hks =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [mapsPlains, Bool.and_eq_true] at hm
    simp only [lowTys] at hws ⊢
    cases hws with
    | cons hw hws =>
    cases vs' with
    | nil => simp at he
    | cons v' vs' =>
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [VKs] at hk
    cases hvs with
    | cons hv hvs =>
    obtain ⟨u, hu⟩ := ek_guard hk1 hok.1 hm.1 hv hk.1 he.1 hw
    obtain ⟨us, hl, hus⟩ := ek_guards hks hok.2 hm.2 hvs hk.2 he.2 hws
    exact ⟨u :: us, by simp [hl], .cons hu hus⟩
termination_by As => sizeOf As
decreasing_by all_goals sigma_dec
/-- `ek_guard` of each component of a dependent tuple. -/
theorem ek_guardP {U : Ty} : ∀ (ps : List Param) {es : List LK},
    ekOfs τ ds (param_types ps ++ [U]) = some es → ekTysOk D τ τs M (param_types ps ++ [U]) = true →
    mapsPlains τs M ns ms (param_types ps ++ [U]) = true →
    ∀ {vars : List Binding} {vs vs' ws : List Value}, SigmaTyped O Ps (.Env [] vars) vs ps U →
      VKs K C es vs vs' CT → vs'.map (trV D) = ws.map (trV D) →
        List.Forall₂ (HasV D) ws (lowTys τs M (param_types ps ++ [U])) →
          ∃ us, ws.length = us.length ∧ List.Forall₂ (fun p T => TypedAs D O P T p.1 p.2) (ws.zip us)
            (lowTys τs M (param_types ps ++ [U]))
  | [], _, h, hok, hm, _, [v], vs', ws, hvs, hk, he, hws => by
    simp only [param_types, List.nil_append] at h hok hm hws ⊢
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk1 hks =>
    cases hks
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [mapsPlains, Bool.and_eq_true] at hm
    simp only [lowTys] at hws ⊢
    cases hws with
    | cons hw hws =>
    cases hws
    cases vs' with
    | nil => simp at he
    | cons v' vs' =>
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [VKs] at hk
    obtain ⟨u, hu⟩ := ek_guard hk1 hok.1 hm.1 hvs hk.1 he.1 hw
    exact ⟨[u], rfl, .cons hu .nil⟩
  | [], _, _, _, _, _, [], _, _, hvs, _, _, _ | [], _, _, _, _, _, _ :: _ :: _, _, _, hvs, _, _, _
  | _ :: _, _, _, _, _, _, [], _, _, hvs, _, _, _ => by simp [SigmaTyped] at hvs
  | .Param x A :: ps, _, h, hok, hm, _, v :: vs, vs', ws, hvs, hk, he, hws => by
    simp only [param_types, List.cons_append] at h hok hm hws ⊢
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk1 hks =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [mapsPlains, Bool.and_eq_true] at hm
    simp only [lowTys] at hws ⊢
    cases hws with
    | cons hw hws =>
    cases vs' with
    | nil => simp at he
    | cons v' vs' =>
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [VKs] at hk
    simp only [SigmaTyped] at hvs
    obtain ⟨u, hu⟩ := ek_guard hk1 hok.1 hm.1 hvs.1 hk.1 he.1 hw
    obtain ⟨us, hl, hus⟩ := ek_guardP ps hks hok.2 hm.2 hvs.2 hk.2 he.2 hws
    exact ⟨u :: us, by simp [hl], .cons hu hus⟩
termination_by ps => sizeOf ps + sizeOf U
decreasing_by all_goals sigma_dec
end
end

end Inox.Joined
