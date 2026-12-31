/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffArgs
public import Inox.Joined.Domains
public import Inox.Lowered.EqKinds
public import Inox.Lowered.Mk
public import Inox.Reached.Steps
public import Inox.Joined.Names
public import Inox.Joined.Mk
public import Inox.Joined.PropLink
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
# Witnesses with failures at linked arguments

Two function values of the input that differ at some arguments (`PDiff`) are read by the query as
closures that differ at the lowerings of these arguments, as `WitVF` asks: one has a value and the
other has none, or both have values of distinct SMT values (`witF_apps`). This asks of the kinds of
the arguments only that they are those of the parameters of the functions that the closures call, and
of the kind of the results that values of one SMT value are of one class (`ResInj`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- The closure that a function value is lowered to calls the function of its kind at the code of
the function value. -/
theorem vk_fn_inv {K : CMap} {C : Codes} {CT : DCodes} {h : Id} {n : Nat}
    {ps : List Param} {b : Expr} {e : Env} {v' : Value}
    (hv : VK K C (.fn h n) (.ClosureV ps b e) v' CT) :
    ∃ j qs B, codesAt CT h C j = some B ∧ B (.ClosureV ps b e) ∧ v' = mkClo h qs j ∧
      (param_ids qs).Nodup ∧ (param_ids qs).length = n := by
  simp only [VK] at hv
  obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hv
  cases hr with
  | mk hj hb => exact ⟨j, qs, _, hj, hb, rfl, hnd, hlen⟩

/-- How the graph `G` answers the applications of the function values that the function `h` is
called for, at arguments of the kinds `ks` and with results of the kind `k`: it has a value of the
code of a function value and of the lowerings of arguments exactly where the application has one,
and its value is the lowering of that of the application. -/
def AppsBoth (G : Graph) (O : Oracle) (Ps : Program) (K : CMap)
    (T : Id → List Ty → Option (Id × List LK)) (C : Codes) (Cd : Vals) (CT : DCodes)
    (h : Id) (ks : List LK) (k : LK) : Prop :=
  ∀ w, Cd h w → ∀ j B, codesAt CT h C j = some B → B w → ∀ xs xs',
    Inox.Lowered.Has T Cd (.tuple ks) (.TupleV xs) → VKs K C ks xs xs' CT →
    ∃ gg, G h = some gg ∧
      (∀ q, gg (.IntV j :: xs') = .Ok q → ∃ n v, apply O Ps true n w xs = .Ok v) ∧
      ∀ n v, apply O Ps true n w xs = .Ok v → Inox.Lowered.Has T Cd k v ∧
        ∃ v', VK K C k v v' CT ∧ gg (.IntV j :: xs') = .Ok v'

/-- Values of type-checked closures of the type `U` that aren't of one class, of the kind `k`, are
lowered to values of distinct SMT values, where the lowerings `x` are those of `A`. -/
def NeK [ByResults] (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (K : CMap)
    (C : Codes) (CT : DCodes) (D : List Data) (k : LK) (U : Ty) (A : Value → Prop) : Prop :=
  ∀ {a c x y : Value}, Inox.Lowered.Has T Cd k a → Inox.Lowered.Has T Cd k c → VK K C k a x CT →
    VK K C k c y CT → A x → A y → TCV O Ps U a → TCV O Ps U c → ¬CSame O Ps U a c → trV D x ≠ trV D y

/-- Values of a first-order type with one normal form are of one class. -/
theorem csame_of_canonD [ByResults] {O : Oracle} {P : Program} {T : Ty} (hT : FoTy P T)
    (hk : FoKeysB P T) {a b : Value}
    (ha : TCV O P T a) (hb : TCV O P T b) (h : canonD a = canonD b) : CSame O P T a b :=
  .step ⟨selfT_of_tcv ha fun _ => perT_self_fo hT hk ha, selfT_of_tcv hb fun _ => perT_self_fo hT hk hb,
    .inl (.tr none leafOks_none (.perm hT hk.keys (tcv_valTy ha) (tcv_valTy hb) h)
      (.perm hT hk.keys (tcv_valTy hb) (tcv_valTy ha) h.symm))⟩

variable [FunTyping] in
/-- `NeK` of a kind whose equality the lowering keeps, at a first-order type whose values the query
compares. -/
theorem neK_of_eqTy [ByResults] {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {C : Codes} {Cd : Vals} {CT : DCodes}
    {D : List Data} (hD : DataOk D) (hPD : ProgData D P) {k : LK} (hEq : EqK O Ps P T Cd K C CT k)
    {U V : Ty} (hV : FoTy Ps V) (hVk : FoKeysB Ps V) (hU : EqTy D U) {A : Value → Prop} (hA : ∀ x, A x → HasV D x U) :
    NeK O Ps T Cd K C CT D k V A := by
  intro a c x y ka kc vx vy hx hy ta tc hac he
  have hf : O.value_eq Ps 0 a c = .Ok false := by
    rw [value_eq_canonD hO.toSoundRest hV hVk.keys (tcv_valTy ta) (tcv_valTy tc)]
    simp only [Result.Ok.injEq, decide_eq_false_iff_not]
    exact fun h => hac (csame_of_canonD hV hVk ta tc h)
  have h := hEq (fuel := 0) ka kc vx vy hf
  rw [value_eq_hasV hD hO P hPD hU (hA x hx) (hA y hy)] at h
  simp [he] at h

variable [FunTyping] in
/-- `NeK` of function values: those that aren't of one class have other codes, whether they are
lowered to these or to the closures that apply them. -/
theorem neK_of_fnKind [ByResults] {O : Oracle} {Ps : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {C : Codes} {Cd : Vals} {CT : DCodes}
    {D : List Data} {k : LK} (hk : fnKind k = true) {U : Ty}
    (hC : ∀ {h : Id} {n : Nat}, k = .fn h n ∨ k = .code h → ∀ {j : Int} {B : Value → Prop} {a c : Value},
      codesAt CT h C j = some B → B a → B c → TCV O Ps U a → TCV O Ps U c → CSame O Ps U a c)
    {A : Value → Prop} : NeK O Ps T Cd K C CT D k U A := by
  have key : ∀ {h : Id} {n : Nat}, k = .fn h n ∨ k = .code h → ∀ {a c : Value} {i j : Int},
      Own.CodeR (codesAt CT h C) a (.IntV i) → Own.CodeR (codesAt CT h C) c (.IntV j) →
      TCV O Ps U a → TCV O Ps U c → ¬CSame O Ps U a c → i ≠ j := by
    rintro h n hk a c i j vi vj ta tc hac rfl
    cases vi with | mk hi ha =>
    cases vj with | mk hj hc =>
    rw [hi] at hj
    cases hj
    exact hac (hC (n := n) hk hi ha hc ta tc)
  intro a c x y ka kc vx vy _ _ ta tc hac he
  cases k with
  | code h =>
    cases ka with | code ha =>
    cases kc with | code hc =>
    obtain ⟨_, _, _, i, _, rfl, rfl, -⟩ := vk_code_clo vx
    obtain ⟨_, _, _, j, _, rfl, rfl, -⟩ := vk_code_clo vy
    simp only [VK] at vx vy
    exact key (n := 0) (.inr rfl) vx vy ta tc hac (by simpa [trV] using he)
  | fn h n =>
    simp only [VK] at vx vy
    obtain ⟨i, ps, ri, rfl, -⟩ := vx
    obtain ⟨j, qs, rj, rfl, -⟩ := vy
    refine key (.inl rfl) ri rj ta tc hac ?_
    simp only [mkClo, trV, Smtm.SmtValue.Numeral.injEq] at he
    exact (mkClo_same (h := h) (h' := h) (ps := ps) (qs := qs) (funCode_eq_iff.mp he)).2
  | _ => simp [fnKind] at hk

/-- Values of the type `U` of the input that are lowered at the kind `k` to values of `Q` of one SMT
value are of one class. -/
def ResInj [ByResults] [FunCodes] (O : Oracle) (Ps : Program) (K : CMap)
    (T : Id → List Ty → Option (Id × List LK)) (C : Codes) (Cd : Vals) (CT : DCodes) (D : List Data)
    (k : LK) (U : Ty) (Q : Value → Prop) : Prop :=
  ∀ a c x y : Value, Inox.Lowered.Has T Cd k a → Inox.Lowered.Has T Cd k c →
    CVal O Ps U a → CVal O Ps U c → VK K C k a x CT → VK K C k c y CT → Q x → Q y →
    trV D x = trV D y → CSame O Ps U a c

/-- The lowering of a kind that keeps its equality is injective on the classes of a first-order type,
at a type whose values the query compares. -/
theorem resInj_eqK [ByResults] [FunCodes] [FunTyping] {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {K : CMap} {T : Id → List Ty → Option (Id × List LK)}
    {C : Codes} {Cd : Vals} {CT : DCodes} {D : List Data} (hD : DataOk D) (hPD : ProgData D P)
    {k : LK} (hEq : EqK O Ps P T Cd K C CT k) {U T' : Ty} (hU : FoTy Ps U) (hUk : FoKeysB Ps U)
    (hT' : EqTy D T') :
    ResInj O Ps K T C Cd CT D k U (HasV D · T') := by
  intro a c x y ka kc ta tc vx vy tx ty he
  refine csame_of_canonD hU hUk ta.1 tc.1 (by_contra fun hn => ?_)
  have hac : O.value_eq Ps 0 a c = .Ok false := by
    rw [value_eq_canonD hO.toSoundRest hU hUk.keys (tcv_valTy ta.1) (tcv_valTy tc.1)]
    simp [hn]
  have h := hEq (fuel := 0) ka kc vx vy hac
  rw [value_eq_hasV hD hO P hPD hT' tx ty] at h
  simp [he] at h

/-- Function values that differ at arguments (`PDiff`) are lowered to closures that differ at the
lowerings of the arguments, where both have values if both function values do. -/
theorem witF_apps [ByResults] {G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {C : Codes} {Cd : Vals} {CT : DCodes}
    {D : List Data} {ks : List LK} {k : LK} {h1 h2 : Id}
    (hA1 : AppsBoth G O Ps K T C Cd CT h1 ks k) (hA2 : AppsBoth G O Ps K T C Cd CT h2 ks k)
    {U : Ty} {Q : Value → Prop} (hinj : ResInj O Ps K T C Cd CT D k U Q)
    (hr1 : ∀ gg vs v, G h1 = some gg → gg vs = .Ok v → Q v)
    (hr2 : ∀ gg vs v, G h2 = some gg → gg vs = .Ok v → Q v)
    {fv gv fv' gv' : Value} {n1 n2 : Nat} (hn1 : n1 = ks.length) (hn2 : n2 = ks.length)
    (hfc : ∃ ps b e, fv = .ClosureV ps b e) (hgc : ∃ ps b e, gv = .ClosureV ps b e)
    (hf : Inox.Lowered.Has T Cd (.fn h1 n1) fv) (hg : Inox.Lowered.Has T Cd (.fn h2 n2) gv)
    (hfk : VK K C (.fn h1 n1) fv fv' CT) (hgk : VK K C (.fn h2 n2) gv gv' CT)
    {xs xs' : List Value} (hlen : xs'.length = ks.length)
    (hxs : Inox.Lowered.Has T Cd (.tuple ks) (.TupleV xs)) (hvk : VKs K C ks xs xs' CT)
    {tot : Bool} (hd : WDiff O Ps U tot fv gv xs) :
    ((Fails G O P fv' xs' ∧ ¬Fails G O P gv' xs') ∨ (¬Fails G O P fv' xs' ∧ Fails G O P gv' xs') ∨
      ∃ n x m y, fapply G O P n fv' xs' = .Ok x ∧ fapply G O P m gv' xs' = .Ok y ∧
        trV D x ≠ trV D y) ∧
    (tot = true → ∃ n x m y, fapply G O P n fv' xs' = .Ok x ∧ fapply G O P m gv' xs' = .Ok y ∧
      trV D x ≠ trV D y) := by
  -- each closure has a value exactly where its function value has one, the lowering of it
  have key : ∀ {h : Id} {n : Nat} {w w' : Value}, AppsBoth G O Ps K T C Cd CT h ks k →
      (∀ gg vs v, G h = some gg → gg vs = .Ok v → Q v) → n = ks.length →
      (∃ ps b e, w = .ClosureV ps b e) → Inox.Lowered.Has T Cd (.fn h n) w →
      VK K C (.fn h n) w w' CT →
      (∀ m q, fapply G O P m w' xs' = .Ok q → ∃ v, Has O Ps w xs v) ∧
      ∀ v, Has O Ps w xs v → Inox.Lowered.Has T Cd k v ∧
        ∃ v', VK K C k v v' CT ∧ fapply G O P 2 w' xs' = .Ok v' ∧ Q v' := by
    intro h n w w' hA hr hn hc hw hwk
    obtain ⟨ps, b, e, rfl⟩ := hc
    obtain ⟨j, qs, B, hj, hB, rfl, hnd, hl⟩ := vk_fn_inv hwk
    have hcd : Cd h (.ClosureV ps b e) := by cases hw; assumption
    obtain ⟨gg, hgg, hback, hfwd⟩ := hA _ hcd j B hj hB xs xs' hxs hvk
    have hl' : (param_ids qs).length = xs'.length := by omega
    refine ⟨fun m q hq => ?_, fun v ⟨m, hv⟩ => ?_⟩
    · rw [fapply_mkClo hgg hnd j hl' (fapply_mkClo_fuel hq)] at hq
      obtain ⟨m', v, hv⟩ := hback q hq
      exact ⟨v, m', hv⟩
    · obtain ⟨hk, v', hv', hq⟩ := hfwd m v hv
      exact ⟨hk, v', hv', by rw [fapply_mkClo hgg hnd j hl' (by omega)]; exact hq,
        hr gg _ v' hgg hq⟩
  obtain ⟨b1, f1⟩ := key hA1 hr1 hn1 hfc hf hfk
  obtain ⟨b2, f2⟩ := key hA2 hr2 hn2 hgc hg hgk
  have hv : (∃ a c, Has O Ps fv xs a ∧ Has O Ps gv xs c ∧ CVal O Ps U a ∧ CVal O Ps U c ∧
      ¬CSame O Ps U a c) →
      ∃ n x m y, fapply G O P n fv' xs' = .Ok x ∧ fapply G O P m gv' xs' = .Ok y ∧
        trV D x ≠ trV D y := by
    rintro ⟨a, c, ha, hc, ca, cc, hac⟩
    obtain ⟨ka, x, vx, hx, tx⟩ := f1 a ha
    obtain ⟨kc, y, vy, hy, ty⟩ := f2 c hc
    exact ⟨2, x, 2, y, hx, hy, fun he => hac (hinj _ _ _ _ ka kc ca cc vx vy tx ty he)⟩
  refine ⟨?_, fun ht => hv (hd.2 ht)⟩
  rcases hd.1 with ⟨⟨a, ha⟩, hc⟩ | ⟨ha, ⟨c, hc⟩⟩ | h
  · obtain ⟨-, x, -, hx, -⟩ := f1 a ha
    exact .inr (.inl ⟨fun hF => hF 2 x hx, fun n y hy => let ⟨c, h⟩ := b2 n y hy; hc c h⟩)
  · obtain ⟨-, y, -, hy, -⟩ := f2 c hc
    exact .inl ⟨fun n x hx => let ⟨a, h⟩ := b1 n x hx; ha a h, fun hF => hF 2 y hy⟩
  · exact .inr (.inr (hv h))

/-- Function values that differ at arguments (`PDiff`) are lowered to codes whose applications in the
graph differ at the lowerings of the arguments, where both have values if both function values do. -/
theorem witC_apps [ByResults] {G : Graph} {O : Oracle} {Ps : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {C : Codes} {Cd : Vals} {CT : DCodes}
    {D : List Data} {ks : List LK} {k : LK} {h : Id}
    (hA : AppsBoth G O Ps K T C Cd CT h ks k)
    {U : Ty} {Q : Value → Prop} (hinj : ResInj O Ps K T C Cd CT D k U Q)
    (hr : ∀ gg vs v, G h = some gg → gg vs = .Ok v → Q v)
    {fv gv fv' gv' : Value}
    (hf : Inox.Lowered.Has T Cd (.code h) fv) (hg : Inox.Lowered.Has T Cd (.code h) gv)
    (hfk : VK K C (.code h) fv fv' CT) (hgk : VK K C (.code h) gv gv' CT)
    {xs xs' : List Value}
    (hxs : Inox.Lowered.Has T Cd (.tuple ks) (.TupleV xs)) (hvk : VKs K C ks xs xs' CT)
    {tot : Bool} (hd : WDiff O Ps U tot fv gv xs) :
    ∃ gg, G h = some gg ∧
      (((¬∃ x, gg (fv' :: xs') = .Ok x) ∧ ∃ y, gg (gv' :: xs') = .Ok y) ∨
        ((∃ x, gg (fv' :: xs') = .Ok x) ∧ ¬∃ y, gg (gv' :: xs') = .Ok y) ∨
        ∃ x y, gg (fv' :: xs') = .Ok x ∧ gg (gv' :: xs') = .Ok y ∧ trV D x ≠ trV D y) ∧
      (tot = true →
        ∃ x y, gg (fv' :: xs') = .Ok x ∧ gg (gv' :: xs') = .Ok y ∧ trV D x ≠ trV D y) := by
  have key : ∀ {w w' : Value}, Inox.Lowered.Has T Cd (.code h) w → VK K C (.code h) w w' CT →
      ∃ gg, G h = some gg ∧ (∀ q, gg (w' :: xs') = .Ok q → ∃ v, Has O Ps w xs v) ∧
        ∀ v, Has O Ps w xs v → Inox.Lowered.Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧
          gg (w' :: xs') = .Ok v' ∧ Q v' := by
    intro w w' hw hwk
    obtain ⟨ps, b, e, j, B, rfl, rfl, hj, hB⟩ := vk_code_clo hwk
    have hcd : Cd h (.ClosureV ps b e) := by cases hw; assumption
    obtain ⟨gg, hgg, hback, hfwd⟩ := hA _ hcd j B hj hB xs xs' hxs hvk
    refine ⟨gg, hgg, fun q hq => ?_, fun v ⟨m, hv⟩ => ?_⟩
    · obtain ⟨m, v, hv⟩ := hback q hq
      exact ⟨v, m, hv⟩
    · obtain ⟨hk, v', hv', hq⟩ := hfwd m v hv
      exact ⟨hk, v', hv', hq, hr gg _ v' hgg hq⟩
  obtain ⟨gg, hgg, b1, f1⟩ := key hf hfk
  obtain ⟨gg', hgg', b2, f2⟩ := key hg hgk
  rw [hgg] at hgg'
  cases hgg'
  have hv : (∃ a c, Has O Ps fv xs a ∧ Has O Ps gv xs c ∧ CVal O Ps U a ∧ CVal O Ps U c ∧
      ¬CSame O Ps U a c) →
      ∃ x y, gg (fv' :: xs') = .Ok x ∧ gg (gv' :: xs') = .Ok y ∧ trV D x ≠ trV D y := by
    rintro ⟨a, c, ha, hc, ca, cc, hac⟩
    obtain ⟨ka, x, vx, hx, tx⟩ := f1 a ha
    obtain ⟨kc, y, vy, hy, ty⟩ := f2 c hc
    exact ⟨x, y, hx, hy, fun he => hac (hinj _ _ _ _ ka kc ca cc vx vy tx ty he)⟩
  refine ⟨gg, hgg, ?_, fun ht => hv (hd.2 ht)⟩
  rcases hd.1 with ⟨⟨a, ha⟩, hc⟩ | ⟨ha, ⟨c, hc⟩⟩ | h
  · obtain ⟨-, x, -, hx, -⟩ := f1 a ha
    exact .inr (.inl ⟨⟨x, hx⟩, fun ⟨y, hy⟩ => let ⟨c, h⟩ := b2 y hy; hc c h⟩)
  · obtain ⟨-, y, -, hy, -⟩ := f2 c hc
    exact .inl ⟨fun ⟨x, hx⟩ => let ⟨a, h⟩ := b1 x hx; ha a h, y, hy⟩
  · exact .inr (.inr (hv h))

/-- The type of the results of a type of functions. -/
def resultOf : Ty → Ty
  | .FunctionType _ U => U
  | T => T

/-- At the values `bs` of the variables of the input, those of the variables `p.2.2.1` are arguments
where the applications of the values of the expressions `p.1` and `p.2.1` differ, unless these two
values are of one class at the type `p.2.2.2`, if they exist (`sideGuard`); where functions are total (`tot`), or the
two have values everywhere (`hasTy`), both applications have values. -/
def DiffAt [ByResults] (O : Oracle) (P : Program) (tot : Bool) (bs : List Binding)
    (p : Expr × Expr × List Id × Ty) : Prop :=
  ∃ k b, feval noGraph O P k (.Env [] bs) (sideGuard (ctorGuard (pCs P)) p.1 p.2.1) = .Ok (.BoolV b) ∧
    (b = true → ∃ n fv gv xs, feval noGraph O P n (.Env [] bs) p.1 = .Ok fv ∧
    feval noGraph O P n (.Env [] bs) p.2.1 = .Ok gv ∧
    List.Forall₂ (fun y x => lookup_var bs y = .Ok x) p.2.2.1 xs ∧
    ((∃ Ts U, erase p.2.2.2 = .FunctionType Ts U ∧ WDiff O P U (tot || hasTy p.2.2.2) fv gv xs) ∨
      CSame O P (erase p.2.2.2) fv gv))

/-- The bindings `bs` give the variables of the definition the parts of the value `v`: the first
element of a set, or the first key of a map, its value and the default, where there are some, and `v`
itself for the rest. -/
def PartBinds (bs : List Binding) (v : Value) : PartDef → Prop
  | .set _ e rest _ => lookup_var bs rest = .Ok v ∧ ∃ B xs, v = .SetV B xs ∧
      ∀ x xs', xs = x :: xs' → lookup_var bs e = .Ok x
  | .map _ k w d rest _ _ => lookup_var bs rest = .Ok v ∧ ∃ k0 v0 es δ, v = .MapV k0 v0 es δ ∧
      lookup_var bs d = .Ok δ ∧ ∀ a b es', es = .MapEntry a b :: es' →
        lookup_var bs k = .Ok a ∧ lookup_var bs w = .Ok b

/-- Where the path of the definition `d` has a value at the values `bs` of the variables of the
input, it is of the type of the definition, and `bs` gives the variables of the definition its parts. -/
def PartAt (O : Oracle) (R : InputRead) (bs : List Binding) (d : PartDef) : Prop :=
  ∀ v, (∀ A n, fevalA A noGraph O R.program n (.Env [] bs) d.path = .Ok v) →
    Inox.Simplified.OfTy R.ctors R.sorts d.ty v ∧ PartBinds bs v d

/-- `PartAt` of an input is that of the input with other variables. -/
theorem partAt_vars {O : Oracle} {R R' : InputRead} (hP : R'.program = R.program) (hc : R'.ctors = R.ctors)
    (hs : R'.sorts = R.sorts) {bs : List Binding} {d : PartDef} (h : PartAt O R bs d) :
    PartAt O R' bs d := by
  unfold PartAt at h ⊢
  rw [hP, hc, hs]; exact h

/-- At the values `bs` of the variables of the input, the variable `p.1` has the value of the expression `p.2`. -/
def LetAt (O : Oracle) (P : Program) (bs : List Binding) (p : Id × Expr) : Prop :=
  ∃ n v, lookup_var bs p.1 = .Ok v ∧ feval noGraph O P n (.Env [] bs) p.2 = .Ok v

/-- The values `vs` of the variables of the input are as the link `L` says of the function values
of `Link.dw`, of the variables of `Link.lets` and of the parts of `Link.parts`, and the function values of the first `Link.outer` ones
have results of their types at all arguments, where functions are total (`InputRead.CallsTyped`). -/
def WitFIn [ByResults] (O : Oracle) (R : InputRead) (L : Link) (vs : List Value) : Prop :=
  ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs →
    (∀ p ∈ L.dw, DiffAt O R.program R.total bs p) ∧ (∀ d ∈ L.parts, PartAt O R bs d) ∧
      R.CallsTyped O L.outer bs ∧ ∀ p ∈ L.lets, LetAt O R.program bs p

end Inox.Joined
