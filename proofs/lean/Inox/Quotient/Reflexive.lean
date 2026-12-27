/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Derive
import all Inox.Semantics

@[expose] public section


/-!
# Typed values are related to themselves

The derivation of the assumption on reads takes values that `R` relates to themselves. A typed
value without functions is one, whatever the program (`r_refl`): its equality is reflexive. A
function value is one when it is a closure that `J` checks, that captures values related to
themselves. The semantics leaves to its users which closures are values of a function type
(`admits`), so this is asked of them: `ReadDiscipline` says it of a program with quotients, and
nothing of one without. It can't be dropped: `ReadsChosen` fails for a closure that reads a
representation and tells representations of one value apart.

A closure that captures values of quotients, reads their representations and passes them to the
functions with a law obeys it, as any closure of checked code does (`discipline_closure`).

`quotientAssumption_of` puts the derivation together. Where the program and the query apply no
function value (`Rules.Opaque`), nothing is asked of these (`quotientAssumption_of_opaque`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

section
variable (E : Bool → Id → Bool)

mutual
/-- The type of the check for the values of an erased type. -/
def stT : Ty → ST
  | .TupleType ts => if cmpA E false ts then .sh (.tuple (shapeA ts)) else .tup (stA ts)
  | .MapType u w =>
    if cmpT E false u && cmpT E false w then .sh (.map (shapeT u) (shapeT w))
    else .map (shapeT u) (stT w)
  | .ADTType s ts => if E false s && cmpA E true ts then .sh (.adt s ts) else .adt s ts
  | .FunctionType ts u => .fn (stA ts) (stT u)
  | .PropType => .prop
  | T => .sh (shapeT T)
def stA : List Ty → List ST
  | [] => []
  | t :: ts => stT t :: stA ts
end

/-- The types whose values the check accepts: sets, bags and the keys of maps are of comparable
types, and the sorts that aren't comparable are of `W`. -/
def okT (W : Id → List Ty → Prop) : Ty → Prop
  | .TupleType ts => okA ts
  | .MapType u w => (cmpT E false u = true ∧ keyT u = true) ∧ okT W w
  | .ADTType s ts => cmpT E false (.ADTType s ts) = true ∨ W s ts
  | .FunctionType _ _ => True
  | T => cmpT E false T = true
where okA : List Ty → Prop
  | [] => True
  | t :: ts => okT W t ∧ okA ts

/-- The fields of the sorts of `W` are of accepted types, and these have no equivalence. -/
def SortsOk (P : Program) (W : Id → List Ty → Prop) : Prop :=
  ∀ c s θ ts, ctorSort P c = some s → W s θ → fieldTys P c θ = some ts →
    sort_equality P c = none ∧ ∀ t ∈ ts, okT E W t

/-- In a program with quotients, the function values are closures of checked code that capture
values related to themselves: the representations that they read are only passed to functions with
a law. Nothing is asked in a program without quotients. -/
def ReadDiscipline (D : Rules) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (Te : List TypeBinding → List TypeBinding → Prop) : Prop :=
  HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u → admitted O P T v = true →
    R D O P Rep Te (.fn (stA E ts) (stT E u)) v v

/-- The value `v` is related to itself or, where `W` holds, is of the class of one that is. -/
def NearV (W : Prop) (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Te : List TypeBinding → List TypeBinding → Prop) (T : ST) (v : Value) : Prop :=
  ∃ w, Classes.Same v w ∧ (w = v ∨ W) ∧ R D O P Rep Te T w w

/-- The discipline, asked of the class of a function value where `W` holds: one that is equivalent
obeys it. The values that are equivalent to one that satisfies this do too, which `ReadDiscipline`
may not give: code that captures one value in a variable may be equivalent to code that captures
equivalent values in two, and the check may need that these are the same. It is asked of the
function values of `I`, those of the input. -/
def ClassDiscipline (W : Prop) (D : Rules) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (Te : List TypeBinding → List TypeBinding → Prop)
    (I : Value → Prop := fun _ => True) : Prop :=
  HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u → admitted O P T v = true → I v →
    NearV W D O P Rep Te (.fn (stA E ts) (stT E u)) v

end

section
variable {E : Bool → Id → Bool} {W : Id → List Ty → Prop} {D : Rules} {O : Oracle} {P : Program}
  {Te : List TypeBinding → List TypeBinding → Prop}

theorem NearV.of {V : Prop} {Rep : Id → List Ty → Value → Prop} {T : ST} {v : Value}
    (h : R D O P Rep Te T v v) : NearV V D O P Rep Te T v := ⟨v, .refl v, .inl rfl, h⟩

theorem NearV.self {Rep : Id → List Ty → Value → Prop} {T : ST} {v : Value}
    (h : NearV False D O P Rep Te T v) : R D O P Rep Te T v v :=
  let ⟨_, _, hw, h⟩ := h; hw.resolve_right id ▸ h

/-- Where nothing applies a function value, any obeys the discipline. -/
theorem discipline_of_opaque {Rep : Id → List Ty → Value → Prop} (h : D.Opaque) :
    ReadDiscipline E D O P Rep Te := fun _ _ _ _ _ _ _ => .opq (.inl h)

theorem ReadDiscipline.classes {V : Prop} {Rep : Id → List Ty → Value → Prop}
    (h : ReadDiscipline E D O P Rep Te) : ClassDiscipline E V D O P Rep Te :=
  fun hQ T v ts u hT ha _ => .of (h hQ T v ts u hT ha)

/-- Values that are of the classes of values related to themselves are, as a list. -/
theorem NearV.list {V : Prop} {Rep : Id → List Ty → Value → Prop} {f : Ty → ST} :
    ∀ {ts : List Ty} {vs : List Value}, vs.length = ts.length →
      (∀ p ∈ vs.zip ts, NearV V D O P Rep Te (f p.2) p.1) →
        ∃ ws, Classes.Sames vs ws ∧ (ws = vs ∨ V) ∧ RL D O P Rep Te (ts.map f) ws ws
  | [], [], _, _ => ⟨[], .nil, .inl rfl, .nil⟩
  | t :: ts, v :: vs, hl, h => by
    obtain ⟨w, h1, h2, h3⟩ := h (v, t) (by simp)
    obtain ⟨ws, h4, h5, h6⟩ := NearV.list (f := f) (ts := ts) (vs := vs) (by simpa using hl)
      fun p hp => h p (by simp [hp])
    refine ⟨w :: ws, .cons h1 h4, ?_, .cons h3 h6⟩
    rcases h2 with rfl | h2
    · exact h5.imp (fun h => by rw [h]) id
    · exact .inr h2
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- The discipline holds in a program without quotients. -/
theorem discipline_of_noEq (h : ¬ HasQuotients P) : ReadDiscipline E D O P Rep Te :=
  fun h' => absurd h' h

/-- A closure of checked code obeys the discipline when the variables that it was checked with have
values related to themselves, such as the values of quotients and other closures that obey it. -/
theorem discipline_closure {Rep : Id → List Ty → Value → Prop} {tys : List TypeBinding}
    {vs : List Binding} {Γ : List (Id × ST)} {ps : List Param} {b : Expr} {Ts : List ST} {U : ST}
    (hr : ∀ tys, Te tys tys) (hl : Ts.length = ps.length)
    (hj : J D O P tys ((param_ids ps).zip Ts ++ Γ) b U)
    (hΓ : ∀ x T v, look Γ x = some T → lookup_var vs x = .Ok v → R D O P Rep Te T v v) :
    R D O P Rep Te (.fn Ts U) (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys vs)) :=
  r_clo hl hj (hr tys) .refl ⟨CapR.refl (D := D) (O := O) (P := P) (Rep := Rep) (Te := Te) |>.binds,
    fun x T v w hx hv hw => by rw [hv] at hw; cases hw; exact hΓ x T v hx hv⟩

theorem stA_length : ∀ ts : List Ty, (stA E ts).length = ts.length
  | [] => rfl
  | t :: ts => by rw [stA, List.length_cons, stA_length ts, List.length_cons]

theorem stA_eq_map : ∀ ts : List Ty, stA E ts = ts.map (stT E)
  | [] => rfl
  | t :: ts => by rw [stA, stA_eq_map ts, List.map_cons]

theorem stA_get : ∀ {ts : List Ty} {i : Nat} {T : ST}, (stA E ts)[i]? = some T →
    ∃ t, ts[i]? = some t ∧ T = stT E t
  | [], _, _, h => by simp [stA] at h
  | t :: ts, 0, _, h => by simp [stA] at h; exact ⟨t, rfl, h.symm⟩
  | t :: ts, i + 1, _, h => by
    simp only [stA, List.getElem?_cons_succ] at h ⊢
    exact stA_get h

theorem okA_mem : ∀ {ts : List Ty}, okT.okA E W ts → ∀ t ∈ ts, okT E W t
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [okT.okA] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact okA_mem h.2 t ht

/-- The values of a comparable type are of its shape. -/
theorem stT_cmp {T : Ty} (h : cmpT E false T = true) : stT E T = .sh (shapeT T) := by
  cases T <;> simp only [cmpT, Bool.false_eq_true, Bool.and_eq_true] at h <;> simp [stT, shapeT, h]

/-- The bags in a typed value have positive multiplicities. -/
theorem pos_of_hasE (hC : SortsCmp E P) {T : Ty} {v : Value} (h : HasE O P T v) :
    cmpT E false T = true → Pos O P v := by
  induction h with
  | @prim T v h =>
    intro _
    cases T <;> simp only [prim_has_type] at h <;> try cases h
    all_goals split at h <;> first
      | exact .base rfl
      | cases h
  | generic => intro _; exact .base rfl
  | tuple hl _ ih =>
    intro hc
    simp only [cmpT] at hc
    refine .tuple fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm (cmpA_mem hc t ht)
  | set _ _ _ ih => intro hc; exact .set fun x hx => ih x hx hc
  | bag _ _ hp ih =>
    intro hc
    simp only [cmpT] at hc
    exact .bag (fun x n hx => ih x n hx (cmpT_weak hC.weak hc false)) hp
  | map _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro hc
    simp only [cmpT, Bool.and_eq_true] at hc
    exact .map (fun x v m => ih1 x v m hc.1.1) (fun x v m => ih2 x v m hc.1.2) (ih3 hc.1.2)
  | @adt s c tps ts vs hs hf hl _ ht ih =>
    intro hc
    simp only [cmpT, Bool.and_eq_true] at hc
    cases he : sort_equality P c with
    | some f => exact .quot he
    | none =>
      have hts := hC.fields false _ _ _ _ hs hc.1 hc.2 (.inr he) hf
      obtain ⟨env, args, ht⟩ := ht
      refine .adt (.typed ht) fun v hv => ?_
      obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
      exact ih _ hm (cmpA_mem hts t ht)
  | clo | prop => intro hc; simp [cmpT] at hc

mutual
/-- The types of values hold no representation outside closures. -/
theorem stT_plain : ∀ t : Ty, (stT E t).Plain
  | .TupleType ts => by
    simp only [stT]; split
    · exact .sh _
    · exact .tup (stA_plain ts)
  | .MapType u w => by
    simp only [stT]; split
    · exact .sh _
    · exact .map _ (stT_plain w)
  | .ADTType s ts => by
    simp only [stT]; split
    · exact .sh _
    · exact .adt _ _
  | .FunctionType ts u => .fn _ _
  | .PropType => .prop
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => .sh _
theorem stA_plain : ∀ ts : List Ty, ∀ T ∈ stA E ts, T.Plain
  | [], _, h => by cases h
  | t :: ts, T, h => by
    simp only [stA] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact stT_plain t
    · exact stA_plain ts T h
end

section
variable (hO : O.Sound) (hL : Laws O P Rep)
  (hS : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x) (hC : SortsCmp E P) (hW : SortsOk E P W)
  (hF : D.F = fieldShapes P)
  (hFT : ∀ c s θ ts, ctorSort P c = some s → W s θ → fieldTys P c θ = some ts →
    D.FT c θ = some (stA E ts))
  (hQ : HasQuotients P) {V : Prop} {I : Value → Prop} (hR : ClassDiscipline E V D O P Rep Te I)
include hO hL hS hC hW hF hFT hQ hR

/-- A typed value is related to itself, or of the class of one that is. -/
theorem r_near {T : Ty} {v : Value} (h : HasE O P T v) (hI : Within I v) :
    okT E W T → NearV V D O P Rep Te (stT E T) v := by
  have cmp : ∀ {T : Ty} {v : Value}, HasE O P T v → cmpT E false T = true →
      NearV V D O P Rep Te (stT E T) v := fun h hc => by
    rw [stT_cmp hc]
    refine .of (.sh (alike_refl hO hL ⟨?_, pos_of_hasE hC h hc⟩))
    rw [hF]; exact hasS_of_hasE hC hO hL hS h hc
  have eqs : ∀ {α : Type} {x y : α} (f : α → Value), y = x ∨ V → f y = f x ∨ V :=
    fun f h => h.imp (congrArg f) id
  induction h with
  | @prim T v h =>
    intro hk
    refine cmp (.prim h) ?_
    cases T <;> simp only [prim_has_type] at h <;> first | rfl | cases h
  | generic => intro _; exact cmp .generic rfl
  | @tuple ts vs hl h ih =>
    intro hk
    by_cases hc : cmpT E false (.TupleType ts) = true
    · exact cmp (.tuple hl h) hc
    · simp only [cmpT] at hc
      simp only [stT, hc, Bool.false_eq_true, ite_false]
      obtain ⟨ws, h1, h2, h3⟩ := NearV.list (f := stT E) hl fun p hp =>
        ih p hp (fun f hf => hI f (.tuple (List.of_mem_zip (b := p.2) hp).1 hf)) (okA_mem hk _ (List.of_mem_zip (a := p.1) hp).2)
      rw [← stA_eq_map] at h3
      exact ⟨.TupleV ws, h1.map Value.TupleV fun _ _ h => Equivalent.ev_tuple h, eqs _ h2, r_tup h3⟩
  | set hb hn h _ => intro hk; exact cmp (.set hb hn h) hk
  | bag h h1 h2 _ => intro hk; exact cmp (.bag h h1 h2) hk
  | @map u w kt vt xs d h1 h2 h3 h4 h5 h6 _ ih2 ih3 =>
    intro hk
    simp only [okT] at hk
    by_cases hc : cmpT E false w = true
    · exact cmp (.map h1 h2 h3 h4 h5 h6) (by simp [cmpT, hk.1.1, hk.1.2, hc])
    · simp only [stT, hc, hk.1.1, Bool.and_false, Bool.false_eq_true, ite_false]
      -- the same keys, with values related to themselves
      have go : ∀ xs : List MapEntry, (∀ x a, MapEntry.MapEntry x a ∈ xs → HasE O P u x) →
          (∀ x a, MapEntry.MapEntry x a ∈ xs → NearV V D O P Rep Te (stT E w) a) →
          ∃ ys, Classes.Gen Equivalent.EM xs ys ∧ (ys = xs ∨ V) ∧
            MapIn (Good O P D.F Rep (shapeT u)) (fun a => R D O P Rep Te (stT E w) a a) ys := by
        intro xs
        induction xs with
        | nil => intro _ _; exact ⟨[], .step (Equivalent.map_refl' _), .inl rfl, fun x a hx => by cases hx⟩
        | cons e xs ih =>
          obtain ⟨k, a⟩ := e
          intro g1 g2
          obtain ⟨b, e1, e2, e3⟩ := g2 k a (.head _)
          obtain ⟨ys, f1, f2, f3⟩ := ih (fun x a m => g1 x a (.tail _ m)) fun x a m => g2 x a (.tail _ m)
          refine ⟨.MapEntry k b :: ys, ?_, ?_, fun x c hx => ?_⟩
          · refine .trans (b := .MapEntry k b :: xs) (e1.map (fun a => .MapEntry k a :: xs)
              fun a b h => ?_) (f1.map (fun l => .MapEntry k b :: l) fun l l' h => ?_)
            · simp only [Equivalent.EM, Equivalent.map_cons, Bool.and_eq_true]
              exact ⟨⟨Equivalent.eqv_refl k, h⟩, Equivalent.map_refl' xs⟩
            · simp only [Equivalent.EM, Equivalent.map_cons, Bool.and_eq_true]
              exact ⟨⟨Equivalent.eqv_refl k, Equivalent.eqv_refl b⟩, h⟩
          · rcases e2 with rfl | e2
            · exact f2.imp (fun h => by rw [h]) id
            · exact .inr e2
          · rcases List.mem_cons.1 hx with e | hx
            · cases e
              have hk' := g1 k a (.head _)
              exact ⟨⟨by rw [hF]; exact hasS_of_hasE hC hO hL hS hk' hk.1.1, pos_of_hasE hC hk' hk.1.1⟩, e3⟩
            · exact f3 x c hx
      obtain ⟨ys, g1, g2, m⟩ := go xs h1 fun x a hx => ih2 x a hx
        (fun f hf => hI f (.entry hx hf)) hk.2
      obtain ⟨d', d1, d2, d3⟩ := ih3 (fun f hf => hI f (.default hf)) hk.2
      refine ⟨.MapV kt vt ys d', .trans (g1.map (fun l => Value.MapV kt vt l d) fun l l' h =>
          Equivalent.ev_map h (Equivalent.eqv_refl d)) (d1.map (fun d => Value.MapV kt vt ys d) fun a b h =>
          Equivalent.ev_map (Equivalent.map_refl' ys) h), ?_, ?_⟩
      · rcases g2 with rfl | g2
        · exact eqs _ d2
        · exact .inr g2
      · have ik : KeyCnt P (shapeT u) kt := by
          subst h4; exact keyCnt_of_keysOk (keysOk_shapeT (by rw [← keyT_erase]; exact hk.1.2))
        exact (r_map ik ik).2 ⟨fun x a hx => ⟨(m x a hx).1, a, (m x a hx).2⟩,
          fun x a hx => ⟨(m x a hx).1, a, (m x a hx).2⟩, .inl d3, ⟨_, d3⟩, ⟨_, d3⟩, fun k _ =>
            mapGetB_in (CV := fun a => R D O P Rep Te (stT E w) a a) d3 m⟩
  | @adt s c tps ts vs hs hf hl h ht ih =>
    intro hk
    by_cases hc : cmpT E false (.ADTType s tps) = true
    · exact cmp (.adt hs hf hl h ht) hc
    · have hw := hk.resolve_left hc
      obtain ⟨he, hts⟩ := hW c s tps ts hs hw hf
      simp only [cmpT] at hc
      simp only [stT, hc, Bool.false_eq_true, ite_false]
      obtain ⟨ws, h1, h2, h3⟩ := NearV.list (f := stT E) hl fun p hp =>
        ih p hp (fun f hf => hI f (.adt (List.of_mem_zip (b := p.2) hp).1 hf)) (hts _ (List.of_mem_zip (a := p.1) hp).2)
      rw [← stA_eq_map] at h3
      have v : Valid O P c tps ws := (valid_class h1).1 (let ⟨_, _, ht⟩ := ht; .typed ht)
      exact ⟨.ADTV c tps ws, h1.map (Value.ADTV c tps) fun _ _ h => Equivalent.ev_adt h, eqs _ h2,
        r_adt hs he (hFT c s tps ts hs hw hf) h3 v v⟩
  | @clo _ _ _ v e h =>
    intro _
    rw [stT]
    refine hR hQ _ _ _ _ e h ?_
    cases v with
    | ClosureV ps b env => exact hI _ (.fn ps b env)
    | _ => simp [admitted] at h
  | prop => intro hk; simp [okT, cmpT] at hk

variable {P0 : Program} (hT : O.TypingWF P0)
include hT

/-- A value of a type is related to itself, or of the class of one that is. -/
theorem r_near_type {env : Env} {T : Ty} {v : Value}
    (hk : okT E W (erase (resolveT (env_types env) T))) (h : O.has_type P env v T = true)
    (hI : Within I v) :
    NearV V D O P Rep Te (stT E (erase (resolveT (env_types env) T))) v :=
  r_near hO hL hS hC hW hF hFT hQ hR
    (hasE_of_type hT hO _ v (Nat.lt_succ_self _) _ env T (Nat.lt_succ_self _) h) hI hk

/-- Values of the types of a list are related to themselves, or of the classes of such values. -/
theorem rl_near_types {env : Env} {ts : List Ty} {vs : List Value}
    (hk : ∀ t ∈ erase_all (resolveA (env_types env) ts), okT E W t)
    (h : O.have_types P env vs ts = true) (hI : ∀ v ∈ vs, Within I v) :
    ∃ ws, Classes.Sames vs ws ∧ (ws = vs ∨ V) ∧
      RL D O P Rep Te (stA E (erase_all (resolveA (env_types env) ts))) ws ws := by
  obtain ⟨h1, h2⟩ := erased_types (H := HasE O P) hT hO rfl (fun w _ env T he h => he ▸
    hasE_of_type hT hO _ w (Nat.lt_succ_self _) _ env T (Nat.lt_succ_self _) h) h
  rw [stA_eq_map]
  exact NearV.list h1 fun p hp => r_near hO hL hS hC hW hF hFT hQ hR (h2 p hp)
    (hI _ (List.of_mem_zip (b := p.2) hp).1) (hk _ (List.of_mem_zip (a := p.1) hp).2)

/-- Values of the types of the variables of a query are related to themselves, or of the classes of
such values. -/
theorem rl_near_vars {bs : List Binding} {ts : List Ty} {vs : List Value}
    (hk : ∀ t ∈ ts, okT E W (erase (resolveT [] t)))
    (h : List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs ts)
    (hI : ∀ v ∈ vs, Within I v) :
    ∃ ws, Classes.Sames vs ws ∧ (ws = vs ∨ V) ∧
      RL D O P Rep Te (ts.map fun t => stT E (erase (resolveT [] t))) ws ws := by
  refine NearV.list (f := fun t => stT E (erase (resolveT [] t))) h.length_eq ?_
  induction h with
  | nil => intro p hp; cases hp
  | cons h _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact r_near_type hO hL hS hC hW hF hFT hQ hR hT (env := .Env [] bs)
        (hk _ List.mem_cons_self) h (hI _ List.mem_cons_self)
    · exact ih (fun t m => hk t (List.mem_cons_of_mem _ m))
        (fun v m => hI v (List.mem_cons_of_mem _ m)) p hp

end

/-- A typed value is related to itself, where the function values obey the discipline. -/
theorem r_refl {Rep : Id → List Ty → Value → Prop} (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x) (hC : SortsCmp E P)
    (hW : SortsOk E P W) (hF : D.F = fieldShapes P)
    (hFT : ∀ c s θ ts, ctorSort P c = some s → W s θ → fieldTys P c θ = some ts →
      D.FT c θ = some (stA E ts))
    (hQ : HasQuotients P) (hR : ReadDiscipline E D O P Rep Te) {T : Ty} {v : Value}
    (h : HasE O P T v) (hk : okT E W T) : R D O P Rep Te (stT E T) v v :=
  (r_near hO hL hS hC hW hF hFT hQ hR.classes h (fun _ _ => trivial) hk).self

/-- The assumption of the solver on a program with quotients, from the laws of its functions, the
check of its bodies and constraints and the discipline of its function values, up to equivalent
code where this has equivalent results. -/
theorem quotientAssumption_of_classes {P0 : Program} {A : Id → Option (List Ty)} {vars : List (Id × Ty)}
    {qs : List Expr} (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x →
      Rep f tps y → Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] =
        .Ok (.BoolV true))
    {F I : Value → Prop} (hR : ClassDiscipline E (Coded O P Rep) D O P Rep Te I)
    (hA : ¬ HasQuotients P → (A = fun _ => none) ∧ F = fun _ => False)
    (h : HasQuotients P → Checked D O P Rep Te A F)
    (hC : SortsCmp E P) (hW : SortsOk E P W) (hF : D.F = fieldShapes P)
    (hFT : ∀ c s θ ts, ctorSort P c = some s → W s θ → fieldTys P c θ = some ts →
    D.FT c θ = some (stA E ts))
    (hTe : ∀ a b, Te a b → SameTys O a b)
    (hN : ∀ c θ Ts, D.FT c θ = some Ts → ∀ T ∈ Ts, T.Plain) (hCap : ∀ T, D.Cap T → T.Plain)
    (hB : ∀ f θ, A f = some θ → ∃ g tparams params ptypes r body U,
      lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = θ.length ∧
        (∀ t ∈ erase_all (resolveA (bind_types tparams θ []) ptypes), okT E W t) ∧
        D.Body f (bind_types tparams θ [])
          (stA E (erase_all (resolveA (bind_types tparams θ []) ptypes))) U ∧ U.Plain)
    (hv : ∀ t ∈ vars.map Prod.snd, okT E W (erase (resolveT [] t)))
    (hq : ∀ q ∈ qs, ∃ T : ST, T.Truthy ∧ J D O P []
      ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t)))) q T) :
    QuotientAssumption Rep O P (fieldShapes P) A vars qs F I := by
  by_cases hQ : HasQuotients P
  case neg => rw [(hA hQ).1, (hA hQ).2]; exact assumption_of_noEq hQ
  have hch : Choice O P D.F Rep (least O P (fieldShapes P) Rep) := by
    rw [hF]; exact choice_least hO hL
  refine ⟨hL.glaws hO, fun c f tps x y hc _ hx hy => hL.boolEqvs hO c f tps x y hc hx hy,
    fun c f tps x y hc hx hy e => .inl (hE c f tps x y hc hx hy e), ?_, ?_⟩
  · rw [leastX_eq_least hO hL]
    refine bodiesChosen_of hO hL (h hQ) hch hTe hN hCap fun f θ hf => ?_
    obtain ⟨g, tparams, params, ptypes, r, body, U, h1, h2, h3, h4, h5⟩ := hB f θ hf
    refine ⟨g, tparams, params, ptypes, r, body, _, U, h1, h2, h4, h5, fun vs ht hI => ?_⟩
    cases P with
    | Program fs cs ss is eqm ft =>
    obtain ⟨g', tparams', params', ptypes', r', body', bs, e1, -, e2⟩ := ht
    simp only [funs] at h1
    rw [h1] at e1; cases e1
    exact rl_near_types hO hL hS hC hW hF hFT hQ hR hT (env := .Env (bind_types tparams θ []) _) h3 e2 hI
  · rw [leastX_eq_least hO hL]
    exact readsChosen_of hO hL (h hQ) hch
      (fun vs bs _ ht hI => rl_near_vars hO hL hS hC hW hF hFT hQ hR hT hv ht hI) hq

/-- The assumption of the solver on a program with quotients, from the laws of its functions, the
check of its bodies and constraints and the discipline of its function values. -/
theorem quotientAssumption_of {P0 : Program} {A : Id → Option (List Ty)} {vars : List (Id × Ty)}
    {qs : List Expr} (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x →
      Rep f tps y → Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] =
        .Ok (.BoolV true))
    (hR : ReadDiscipline E D O P Rep Te) (hA : ¬ HasQuotients P → A = fun _ => none)
    (h : HasQuotients P → Checked D O P Rep Te A)
    (hC : SortsCmp E P) (hW : SortsOk E P W) (hF : D.F = fieldShapes P)
    (hFT : ∀ c s θ ts, ctorSort P c = some s → W s θ → fieldTys P c θ = some ts →
    D.FT c θ = some (stA E ts))
    (hTe : ∀ a b, Te a b → SameTys O a b)
    (hN : ∀ c θ Ts, D.FT c θ = some Ts → ∀ T ∈ Ts, T.Plain) (hCap : ∀ T, D.Cap T → T.Plain)
    (hB : ∀ f θ, A f = some θ → ∃ g tparams params ptypes r body U,
      lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = θ.length ∧
        (∀ t ∈ erase_all (resolveA (bind_types tparams θ []) ptypes), okT E W t) ∧
        D.Body f (bind_types tparams θ [])
          (stA E (erase_all (resolveA (bind_types tparams θ []) ptypes))) U ∧ U.Plain)
    (hv : ∀ t ∈ vars.map Prod.snd, okT E W (erase (resolveT [] t)))
    (hq : ∀ q ∈ qs, ∃ T : ST, T.Truthy ∧ J D O P []
      ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t)))) q T) :
    QuotientAssumption Rep O P (fieldShapes P) A vars qs :=
  quotientAssumption_of_classes hO hT hL hS hE hR.classes (fun h => ⟨hA h, rfl⟩) h hC hW hF hFT hTe hN hCap hB hv hq

/-- The assumption of the solver on a program with quotients, from the laws of its functions, the
check of its bodies and constraints, where these apply no function value: nothing is asked of the
function values that they pass on. -/
theorem quotientAssumption_of_opaque {P0 : Program} {A : Id → Option (List Ty)} {vars : List (Id × Ty)}
    {qs : List Expr} (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x →
      Rep f tps y → Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] =
        .Ok (.BoolV true))
    (hR : D.Opaque) (hA : ¬ HasQuotients P → A = fun _ => none)
    (h : HasQuotients P → Checked D O P Rep Te A)
    (hC : SortsCmp E P) (hW : SortsOk E P W) (hF : D.F = fieldShapes P)
    (hFT : ∀ c s θ ts, ctorSort P c = some s → W s θ → fieldTys P c θ = some ts →
    D.FT c θ = some (stA E ts))
    (hTe : ∀ a b, Te a b → SameTys O a b)
    (hN : ∀ c θ Ts, D.FT c θ = some Ts → ∀ T ∈ Ts, T.Plain) (hCap : ∀ T, D.Cap T → T.Plain)
    (hB : ∀ f θ, A f = some θ → ∃ g tparams params ptypes r body U,
      lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = θ.length ∧
        (∀ t ∈ erase_all (resolveA (bind_types tparams θ []) ptypes), okT E W t) ∧
        D.Body f (bind_types tparams θ [])
          (stA E (erase_all (resolveA (bind_types tparams θ []) ptypes))) U ∧ U.Plain)
    (hv : ∀ t ∈ vars.map Prod.snd, okT E W (erase (resolveT [] t)))
    (hq : ∀ q ∈ qs, ∃ T : ST, T.Truthy ∧ J D O P []
      ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t)))) q T) :
    QuotientAssumption Rep O P (fieldShapes P) A vars qs :=
  quotientAssumption_of hO hT hL hS hE (discipline_of_opaque hR) hA h hC hW hF hFT hTe hN hCap hB hv hq

end

end Inox.Quotient
