/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedEval
public import Inox.Joined.HasColls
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
# The typed relation with a leaf relation relates values of type-checked closures

Without a leaf relation, `TR` also relates closures by their values, whatever their bodies. With one
that relates to values of type-checked closures, related values are such values on both sides
(`trq_tcv`), so that the leaf relation may ask of the arguments of its closures that Inox types them.
-/

namespace Inox.Joined
open Inox.Semantics

section
variable {Ws : Oracle → Prop} {O : Oracle} {A : Ask} {P : Program}

theorem tcva_unref : ∀ {T : Ty} {v : Value}, TCVA A P (unrefTy T) v → TCVA A P T v
  | .RefinementType _ T _, v, h => .refine (tcva_unref (T := T) (by simpa only [unrefTy] using h))
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType .., _, h | .FPType .., _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType .., _, h | .FunctionType .., _, h | .PropType, _, h | .PiType .., _, h
  | .SigmaType .., _, h | .ADTType .., _, h => by simpa only [unrefTy] using h

/-- `C` of the elements of a set and of the keys of a map gives what `A` asks of them. -/
class AskColl (A : Ask) (C : outParam (List Value → Prop)) : Prop where
  set : ∀ {T t : Ty} {xs : List Value}, C xs → A (.SetType T) (.SetV t xs)
  map : ∀ {K V k t : Ty} {xs : List MapEntry} {d : Value}, C (map_keys xs) →
    A (.MapType K V) (.MapV k t xs d)
  adt : ∀ {s c : Id} {tps t : List Ty} {xs : List Value}, A (.ADTType s tps) (.ADTV c t xs)

export Inox.Lowered (Dist)

instance {O : Oracle} {P : Program} : AskColl (.admitted O P) (Dist O P) := ⟨id, id, trivial⟩

theorem askColl_of_asked [∀ T v, Asked (A T v)] : AskColl A (fun _ => True) :=
  ⟨fun _ => Asked.out, fun _ => Asked.out, Asked.out⟩

/-- Values of the shape of a first-order type are values of the type whose closures, of which they
have none, are type checked, where the sets and the maps that they consist of are as `A` asks. -/
theorem tcva_of_colls {C : List Value → Prop} [hA : AskColl A C] : ∀ (s : Nat) (T : Ty) (v : Value),
    sizeOf v < s → FoTy P T → valTy (pCs P) (pSs P) T v = true → HasColls C v → TCVA A P T v := by
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs : List Value), (∀ x ∈ xs, sizeOf x < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → (∀ x ∈ xs, HasColls C x) → TCVLA A P Ts xs := by
      intro Ts
      induction Ts with
      | nil => intro xs _ _ h _; cases xs <;> simp only [valTys, Bool.false_eq_true] at h; exact .nil
      | cons U Us ihs =>
        intro xs hs hF h hC
        cases xs <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h
        simp only [foTys, Bool.and_eq_true] at hF
        exact .cons (ih U _ (hs _ List.mem_cons_self) hF.1 h.1 (hC _ List.mem_cons_self))
          (ihs _ (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF.2 h.2
            fun z hz => hC z (List.mem_cons_of_mem _ hz))
    intro T0 v hs hT0 h0 hC
    obtain ⟨hf, hv, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 v
    have hT : FoTy P (unrefTy T0) := hf.trans hT0
    have h := hv.trans h0
    refine tcva_unref ?_
    generalize unrefTy T0 = T at hT h hnr
    clear hf hv h0 hT0
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [FoTy, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tuple (hl Ts _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h hC.tuple_inv)
    case ADTType sn tps =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Value.ADTV.sizeOf_spec] at hs
      split at h
      · rename_i Fs hFs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have := fun c t xs => (⟨hA.adt⟩ : Asked (A (.ADTType sn tps) (.ADTV c t xs)))
        exact .adt hFs (hl _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (ctorTys_foTys hFs hT) h.2 hC.adt_inv) (fun hs => by simp [FoTy, foTy, hs] at hT) h.1
      · simp at h
    case SetType U =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [FoTy, foTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, hC⟩ := hC.set_inv
      have := fun t => (⟨hA.set h1⟩ : Asked (A (.SetType U) (.SetV t _)))
      exact .set (tcve_iff.2 fun x hx => ih U x (by have := List.sizeOf_lt_of_mem hx; omega) hT
        (valAll_iff.mp h.1 x hx) (hC x hx)) h.2
    case MapType K V =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [FoTy, foTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, hC, hd⟩ := hC.map_inv
      have := fun k t d => (⟨hA.map h1⟩ : Asked (A (.MapType K V) (.MapV k t _ d)))
      refine .map (tcvm_iff.2 fun a b hm => ?_) (ih V _ (by omega) hT.2 h.1.1.2 hd) ⟨h.1.2, h.2⟩
      have := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      have hv := valMap_iff.mp h.1.1.1 _ hm
      exact ⟨ih K a (by omega) hT.1 hv.1 (hC a b hm).1, ih V b (by omega) hT.2 hv.2 (hC a b hm).2⟩
    all_goals first
      | (simp [FoTy, foTy] at hT; done)
      | exact .base (by simpa only [valTy] using h)

/-- `tcva_of_colls`, where nothing more is asked of values. -/
theorem tcva_of_valTy [∀ T v, Asked (A T v)] (s : Nat) (T : Ty) (v : Value) (hs : sizeOf v < s)
    (hT : FoTy P T) (h : valTy (pCs P) (pSs P) T v = true) : TCVA A P T v :=
  have := askColl_of_asked (A := A)
  tcva_of_colls s T v hs hT h (hasColls_true v)

theorem tcvla_of_noFn : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true → contains_function x = false → TCVA A P T x) →
      valTys (pCs P) (pSs P) Ts xs = true → (∀ x ∈ xs, contains_function x = false) → TCVLA A P Ts xs
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [valTys] at h
  | T :: Ts, x :: xs, ih, h, hc => by
    simp only [valTys, Bool.and_eq_true] at h
    exact .cons (ih T (.head _) x (.head _) h.1 (hc x (.head _)))
      (tcvla_of_noFn (fun U hU y hy => ih U (.tail _ hU) y (.tail _ hy)) h.2 fun y hy => hc y (.tail _ hy))

/-- Values without functions of the shape of a type of `CmpTy` are values of type-checked closures
of the type. -/
theorem tcva_of_noFn [∀ T v, Asked (A T v)] : ∀ (T : Ty) (v : Value), CmpTy (pCs P) (pSs P) T →
    valTy (pCs P) (pSs P) T v = true → contains_function v = false → TCVA A P T v
  | .RefinementType _ T _, v, hT, h, hc => by
    have hT := hT.step
    simp only [CmpStep] at hT
    simp only [valTy] at h
    exact .refine (tcva_of_noFn T v hT h hc)
  | .TupleType Ts, v, hT, h, hc => by
    have hT := hT.step
    simp only [CmpStep] at hT
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
    simp only [contains_function, any_no_closure_iff] at hc
    exact .tuple (tcvla_of_noFn (fun T hm x hx =>
      have := List.sizeOf_lt_of_mem hx
      tcva_of_noFn T x (hT T hm)) h hc)
  | .ADTType s tps, v, hT, h, hc => by
    have hT := hT.step
    simp only [CmpStep] at hT
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
    split at h
    · rename_i Fs hFs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [contains_function, any_no_closure_iff] at hc
      exact .adt hFs (tcvla_of_noFn (fun T hm x hx =>
        have := List.sizeOf_lt_of_mem hx
        tcva_of_noFn T x (hT.2 _ _ hFs T hm)) h.2 hc) (fun hs => by simp [hT.1] at hs) h.1
    · simp at h
  | .SetType T, v, hT, h, hc => by
    have hT := hT.step
    simp only [CmpStep] at hT
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [contains_function, any_no_closure_iff] at hc
    exact .set (tcve_iff.2 fun x hx =>
      have := List.sizeOf_lt_of_mem hx
      tcva_of_noFn T x hT (valAll_iff.mp h.1 x hx) (hc x hx)) h.2
  | .MapType K V, v, hT, h, hc => by
    have hT := hT.step
    simp only [CmpStep] at hT
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [contains_function, Bool.or_eq_false_iff] at hc
    refine .map (tcvm_iff.2 fun a b hm => ?_) (tcva_of_noFn V _ hT.2.2 h.1.1.2 hc.2) ⟨h.1.2, h.2⟩
    have hs := List.sizeOf_lt_of_mem hm
    have hv := valMap_iff.mp h.1.1.1 _ hm
    have hcb : contains_function b = false := by
      rw [← Bool.not_eq_true]
      intro hb
      rw [← Bool.not_eq_true, any_contains_function_map_iff] at hc
      exact hc.1 ⟨a, b, hm, .inr hb⟩
    exact ⟨tcva_of_valTy _ _ _ (Nat.lt_succ_self _) hT.1 hv.1, tcva_of_noFn V b hT.2.2 hv.2 hcb⟩
  | .FunctionType _ _, v, hT, h, hc => by
    cases v <;> simp_all [valTy, baseV, contains_function]
  | .IntegerType, v, _, h, _ | .BooleanType, v, _, h, _ | .UnitType, v, _, h, _ | .CharType, v, _, h, _
  | .RealType, v, _, h, _ | .StringType, v, _, h, _ | .BVType _ _, v, _, h, _ | .FPType _ _, v, _, h, _
  | .RoundingModeType, v, _, h, _ | .TypeParameter _, v, _, h, _ => .base (by simpa only [valTy] using h)
  | .BagType _, _, hT, _, _ | .PropType, _, hT, _, _ | .PiType _ _, _, hT, _, _
  | .SigmaType _ _, _, hT, _, _ => by have := hT.step; simp [CmpStep] at this
termination_by T v => (sizeOf v, sizeOf T)
decreasing_by all_goals first | decreasing_tactic | (subst_vars; simp_wf; left; simp only [MapEntry.MapEntry.sizeOf_spec] at *; omega)

theorem tcv_unref {T : Ty} {v : Value} (h : TCW O P (unrefTy T) v) : TCW O P T v := tcva_unref h

/-- `tcva_of_valTy`, of `TCW`. -/
theorem tcv_of_valTy (s : Nat) (T : Ty) (v : Value) (hs : sizeOf v < s) (hT : FoTy P T)
    (h : valTy (pCs P) (pSs P) T v = true) : TCW O P T v := tcva_of_valTy s T v hs hT h

/-- `tcva_of_noFn`, of `TCW`. -/
theorem tcv_of_noFn (T : Ty) (v : Value) (hT : CmpTy (pCs P) (pSs P) T)
    (h : valTy (pCs P) (pSs P) T v = true) (hc : contains_function v = false) : TCW O P T v :=
  tcva_of_noFn T v hT h hc

theorem tcv_closure {A : Ask} {P : Program} {Ts : List Ty} {U : Ty} {v : Value}
    (h : TCVA A P (.FunctionType Ts U) v) : ∃ ps b e, v = .ClosureV ps b e := by
  cases h with
  | base h => simp [baseV] at h
  | clo => exact ⟨_, _, _, rfl⟩

/-- The parameters of a closure of `TCW` are of the types of the parameters of its type. -/
theorem tcv_params {O : Oracle} (hO : O.SoundRest) {P : Program} {Ts : List Ty} {U : Ty}
    {A : Ask}
    {ps : List Param} {b : Expr} {e : Env} (h : TCVA A P (.FunctionType Ts U) (.ClosureV ps b e)) :
    erase_all (O.resolve_all (env_types e) (param_types ps)) = Ts := by
  cases h with
  | base h => simp [baseV] at h
  | clo _ _ _ _ _ _ _ hag =>
    simp only [env_types]
    rw [Intended.soundRest_resolve_all_eq hO, tyAgree_map hag]

/-- Values of `Γ` in environments related with a leaf relation, on both sides. -/
theorem ctxV_both {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x ≠ .Stuck)
    (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck → lookup_var vs2 x = .Stuck)
    (h : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x = .Ok a' →
      TCW O P (erase T) a ∧ TCW O P (erase T) a') :
    (∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → TCW O P (erase T) a) ∧
      ∀ x T a, ibVarTy Γ x = some T → lookup_var vs2 x = .Ok a → TCW O P (erase T) a := by
  refine ⟨fun x T a hx ha => ?_, fun x T a hx ha => ?_⟩
  · rcases Inox.Canon.lookup_cases vs2 x with ⟨a', h2⟩ | h2
    · exact (h x T a a' hx ha h2).1
    · exact absurd h2 (hdom x T a hx ha)
  · rcases Inox.Canon.lookup_cases vs1 x with ⟨a', h1⟩ | h1
    · exact (h x T a' a hx h1 ha).2
    · rw [hstk x T hx h1] at ha; cases ha

/-- Function values related with a leaf relation of `askLeaf` that relates values of `TCVA A` are
such values. -/
theorem trq_fn_asks {rel : List Ty → Ty → Value → Value → Prop}
    (hrel : ∀ {Ts U b c}, rel Ts U b c → TCVA A P (.FunctionType Ts U) b ∧ TCVA A P (.FunctionType Ts U) c) :
    ∀ {l : Leaf} {T : Ty} {f g : Value}, TRq Ws P l T f g → l = some (askLeaf A P rel) →
      ∀ {Ts : List Ty} {U : Ty}, T = .FunctionType Ts U → TCVA A P T f ∧ TCVA A P T g
  | _, _, _, _, .comp h hL _ _, hl, _, _, _ => by
    have h1 := trq_fn_asks hrel h hl rfl
    cases hl
    exact ⟨h1.1, (hrel hL).2⟩
  | _, _, _, _, .sem (hs := hs) _ _ _, hl, _, _, _ => by cases hl; exact absurd trivial hs
  | _, _, _, _, .fo .., hl, _, _, _ => by cases hl
  | _, _, _, _, .clo (hsd := _) GT _ σ Γ _ _ _ _ _, hl, _, _, _ => by
    have h := ((‹SideC _ (CloSide P _ GT σ Γ _ _ _ _ _ _)›).out _ hl).2.2.2.1
    subst hl
    exact ⟨leafAsks_ask.1 h.1, leafAsks_ask.1 h.2⟩
  | _, _, _, _, .base h, _, _, _, hT => by subst hT; simp [baseV] at h
  | _, _, _, _, .perm hF _ _ _ _, _, _, _, hT | _, _, _, _, .permK hF _ _ _ _, _, _, _, hT => by
    subst hT; simp [foTy] at hF
  | _, _, _, _, .tuple _, _, _, _, hT | _, _, _, _, .adt _ _ _ _, _, _, _, hT
  | _, _, _, _, .prop (hsd := _) .., _, _, _, hT | _, _, _, _, .any, _, _, _, hT | _, _, _, _, .set _ _, _, _, _, hT
  | _, _, _, _, .bag (hsd := _) _, _, _, _, hT | _, _, _, _, .map _ _ _, _, _, _, hT
  | _, _, _, _, .refine _, _, _, _, hT | _, _, _, _, .mapS _ _ _ _ _ _, _, _, _, hT
  | _, _, _, _, .setS _ _ _ _ _ _, _, _, _, hT => by cases hT

mutual
/-- Values related with a leaf relation that relates to values of type-checked closures are such
values. -/
theorem trq_tcv : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    (∃ L, l = some L ∧ (∀ Ts U b c, L Ts U b c →
      TCW O P (.FunctionType Ts U) b ∧ TCW O P (.FunctionType Ts U) c) ∧ ¬L.props) →
    TCW O P T a ∧ TCW O P T b
  | _, _, _, _, .base h, _ => ⟨.base h, .base h⟩
  | _, _, _, _, .tuple h, hL => ⟨.tuple (trlq_tcv h hL).1, .tuple (trlq_tcv h hL).2⟩
  | _, _, _, _, .adt hF h heq hta, hL =>
    ⟨.adt hF (trlq_tcv h hL).1 heq hta, .adt hF (trlq_tcv h hL).2 heq hta⟩
  | _, _, _, _, .fo .., hL => by obtain ⟨_, h, _⟩ := hL; cases h
  | _, _, _, _, .comp h hl _ _, hL => by
    refine ⟨(trq_tcv h hL).1, ?_⟩
    obtain ⟨L, h1, h2, -⟩ := hL
    cases h1; exact (h2 _ _ _ _ hl).2
  | _, _, _, _, .sem h _ _, hL => by
    obtain ⟨L, h1, h2, -⟩ := hL
    cases h1; exact h2 _ _ _ _ h
  | _, _, _, _, .prop (hsd := _) Γ hfv hdom hval hstk, hL => by
    have hv := ctxV_both hdom hstk fun x T a a' h1 h2 h3 => trq_tcv (hval x T a a' h1 h2 h3) hL
    obtain ⟨L, h1, -⟩ := hL
    have hs := ((‹SideC _ (CtxBound Γ _ _ ∧ CtxBound Γ _ _)›).out L h1).2
    exact ⟨.prop Γ hfv hs.1 hv.1, .prop Γ hfv hs.2 hv.2⟩
  | _, _, _, _, .any (hs := hs), hL => by obtain ⟨L, h1, -, hp⟩ := hL; cases h1; exact (hp hs.2).elim
  | _, _, _, _, .set h hok, hL => ⟨.set (treq_tcv h hL).1 hok.1, .set (treq_tcv h hL).2 hok.2⟩
  | _, _, _, _, .setS hT hx hy h hm hok, hL => by
    have hv := treq_tcv h hL
    refine ⟨.set (tcve_iff.2 fun x hx' => ?_) hok.1, .set (tcve_iff.2 fun y hy' => ?_) hok.2⟩
    · obtain ⟨y, -, h | h⟩ := hm.1 x hx'
      · exact tcve_iff.1 hv.1 x (List.of_mem_zip h).1
      · exact tcva_of_noFn _ _ hT (valAll_iff.mp hx x hx') h.2.1
    · obtain ⟨x, -, h | h⟩ := hm.2 y hy'
      · exact tcve_iff.1 hv.2 y (List.of_mem_zip h).2
      · exact tcva_of_noFn _ _ hT (valAll_iff.mp hy y hy') h.2.2
  | _, _, _, _, .bag (hsd := _) h, hL => by
    have hv := trbq_tcv h hL
    obtain ⟨L, h1, -⟩ := hL
    have hs := (‹Side _ (erase _ = erase _)›).out L h1
    exact ⟨.bag hv.1 hs, .bag hv.2 hs⟩
  | _, _, _, _, .map h hd hok, hL =>
    ⟨.map (trmq_tcv h hL).1 (trq_tcv hd hL).1 ⟨hok.1, hok.2.2⟩,
      .map (trmq_tcv h hL).2 (trq_tcv hd hL).2 ⟨hok.2.1, hok.2.2⟩⟩
  | _, _, _, _, .mapS hK _ _ h hd hok, hL => by
    have hv := fun κ => trcq_tcv hK (h κ) hL
    refine ⟨.map (tcvm_iff.2 fun k w hm => ?_) (trq_tcv hd hL).1 ⟨hok.1.1, hok.2.1⟩,
      .map (tcvm_iff.2 fun k w hm => ?_) (trq_tcv hd hL).2 ⟨hok.1.2, hok.2.2⟩⟩
    · exact tcvm_iff.1 (hv _).1 k w (mem_clsE_self hm)
    · exact tcvm_iff.1 (hv _).2 k w (mem_clsE_self hm)
  | _, _, _, _, .refine h, hL => ⟨.refine (trq_tcv h hL).1, .refine (trq_tcv h hL).2⟩
  | _, _, _, _, .perm hT _ ha hb _, _ | _, _, _, _, .permK hT _ ha hb _, _ =>
    ⟨tcva_of_valTy _ _ _ (Nat.lt_succ_self _) hT ha, tcva_of_valTy _ _ _ (Nat.lt_succ_self _) hT hb⟩
  | _, _, _, _, .clo (hsd := _) GT hGT σ Γ hb hdom hval hstk hag, hL => by
    have hv := ctxV_both hdom hstk fun x T a a' h1 h2 h3 => trq_tcv (hval x T a a' h1 h2 h3) hL
    obtain ⟨L, h1, -⟩ := hL
    have hs := ((‹SideC _ (CloSide P _ GT σ Γ _ _ _ _ _ _)›).out L h1).2.1
    exact ⟨.clo GT hGT σ Γ hb hs.1 hv.1 hag,
      .clo GT hGT σ Γ hb hs.2 hv.2 hag⟩

theorem trlq_tcv : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    (∃ L, l = some L ∧ (∀ Ts U b c, L Ts U b c →
      TCW O P (.FunctionType Ts U) b ∧ TCW O P (.FunctionType Ts U) c) ∧ ¬L.props) →
    TCWL O P Ts xs ∧ TCWL O P Ts ys
  | _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, .cons h t, hL =>
    ⟨.cons (trq_tcv h hL).1 (trlq_tcv t hL).1, .cons (trq_tcv h hL).2 (trlq_tcv t hL).2⟩

theorem treq_tcv : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    (∃ L, l = some L ∧ (∀ Ts U b c, L Ts U b c →
      TCW O P (.FunctionType Ts U) b ∧ TCW O P (.FunctionType Ts U) c) ∧ ¬L.props) →
    TCWE O P T xs ∧ TCWE O P T ys
  | _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, .cons h t, hL =>
    ⟨.cons (trq_tcv h hL).1 (treq_tcv t hL).1, .cons (trq_tcv h hL).2 (treq_tcv t hL).2⟩

theorem trbq_tcv : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    (∃ L, l = some L ∧ (∀ Ts U b c, L Ts U b c →
      TCW O P (.FunctionType Ts U) b ∧ TCW O P (.FunctionType Ts U) c) ∧ ¬L.props) →
    TCWB O P T xs ∧ TCWB O P T ys
  | _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, .cons h t, hL =>
    ⟨.cons (trq_tcv h hL).1 (trbq_tcv t hL).1, .cons (trq_tcv h hL).2 (trbq_tcv t hL).2⟩

theorem trmq_tcv : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    (∃ L, l = some L ∧ (∀ Ts U b c, L Ts U b c →
      TCW O P (.FunctionType Ts U) b ∧ TCW O P (.FunctionType Ts U) c) ∧ ¬L.props) →
    TCWM O P K V xs ∧ TCWM O P K V ys
  | _, _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, _, .cons h hv t, hL =>
    ⟨.cons (trq_tcv h hL).1 (trq_tcv hv hL).1 (trmq_tcv t hL).1,
      .cons (trq_tcv h hL).2 (trq_tcv hv hL).2 (trmq_tcv t hL).2⟩

theorem trcq_tcv : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    FoTy P K → TRCq Ws P l K V d d' xs ys →
    (∃ L, l = some L ∧ (∀ Ts U b c, L Ts U b c →
      TCW O P (.FunctionType Ts U) b ∧ TCW O P (.FunctionType Ts U) c) ∧ ¬L.props) →
    TCWM O P K V xs ∧ TCWM O P K V ys
  | _, _, _, _, _, _, _, _, .same h, hL => trmq_tcv h hL
  | _, _, _, _, _, _, _, hK, .left _ hk h, hL =>
    ⟨.cons (tcva_of_valTy _ _ _ (Nat.lt_succ_self _) hK hk) (trq_tcv h hL).1 .nil, .nil⟩
  | _, _, _, _, _, _, _, hK, .right _ hk h, hL =>
    ⟨.nil, .cons (tcva_of_valTy _ _ _ (Nat.lt_succ_self _) hK hk) (trq_tcv h hL).2 .nil⟩
end

end
end Inox.Joined
