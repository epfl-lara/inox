/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotModel
public import Inox.Joined.PathTy
public import Inox.Joined.FnSorts
public import Inox.Joined.BoolInv
public import Inox.Joined.Truth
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
# The refinements that the query states of the parts of its variables

The typing that the query assumes of a variable of the type of a datatype at refined type arguments states the
refinements of the fields of its constructors at their selections from the variable (`quotRef`). A value of a
variable of the input has its type, and what it is lowered to is built from the representatives of its parts
along the types of the link (`μ`), which have their types too (`RepsTyped`): so the parts of the lowering are
lowerings of values of the types of the input at the parts (`inTyAt`), and the predicates of the refinements hold
of them (`refsHold_of_reps`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

theorem unRef_eq_stripRefs (T : Ty) : unRef T = stripRefs T := by
  fun_induction unRef T with
  | case1 x U p ih => rw [stripRefs, ih]
  | case2 T h => cases T <;> first | rfl | exact absurd rfl (h _ _ _)

section
variable {K : CMap} {C : Codes} {CT : DCodes}

/-- Integers and Booleans are lowered to themselves at any kind. -/
theorem vk_scalar_self {k : LK} {u w : Value} (h : VK K C k u w CT)
    (hu : (∃ i, u = .IntV i) ∨ ∃ b, u = .BoolV b) : w = u := by
  have hp : Inox.Encoded.IsPrim u = true := by rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  cases k
  case any => exact any_prim h hp
  case data => rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases vk_data.mp h
  case code => rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
  case fn => obtain ⟨_, _, hc, -⟩ := h; rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hc
  all_goals rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all [VK]

theorem vks_getElem : ∀ {ks : List LK} {vs vs' : List Value}, VKs K C ks vs vs' CT →
    ∀ {j : Nat} {a b : Value}, vs[j]? = some a → vs'[j]? = some b → ∃ k, VK K C k a b CT
  | [], [], [], _, _, _, _, h, _ => by simp at h
  | k :: ks, v :: vs, v' :: vs', h, j, a, b, ha, hb => by
    simp only [VKs] at h
    cases j with
    | zero => simp at ha hb; subst ha hb; exact ⟨k, h.1⟩
    | succ j => simp at ha hb; exact vks_getElem h.2 ha hb
  | [], [], _ :: _, h, _, _, _, _, _ | [], _ :: _, _, h, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _
  | _ :: _, _ :: _, [], h, _, _, _, _, _ => by simp [VKs] at h

theorem anyRs_getElem : ∀ {vs vs' : List Value}, AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs' →
    ∀ {j : Nat} {a b : Value}, vs[j]? = some a → vs'[j]? = some b → ∃ k, VK K C k a b CT
  | [], [], .nil, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, .cons h hs, j, a, b, ha, hb => by
    cases j with
    | zero => simp at ha hb; subst ha hb; exact ⟨.any, vk_any.mpr h⟩
    | succ j => simp at ha hb; exact anyRs_getElem hs ha hb

/-- What a construction is lowered to at a data kind: a construction of the constructor that `K` lowers its
constructor to, whose fields are lowerings of those of its representative. -/
theorem vk_data_fields {s : Id} {c c' : Id} {tps tps' : List Ty} {vs vs' : List Value}
    (h : VK K C (.data s) (.ADTV c tps vs) (.ADTV c' tps' vs') CT) :
    ∃ tps0, K c tps0 = some c' ∧ ∀ {j : Nat} {a b : Value}, (C.rep c tps vs)[j]? = some a → vs'[j]? = some b →
      ∃ k, VK K C k a b CT := by
  obtain ⟨_, _, _, _, _, _, _, _, h1, h2, hc, -, hs⟩ := vk_data_inv h
  cases h1; cases h2
  exact ⟨_, hc, vks_getElem hs⟩

/-- What a construction is lowered to at any kind, where it is a construction. -/
theorem vk_adt_fields {k : LK} {c c' : Id} {tps tps' : List Ty} {vs vs' : List Value}
    (h : VK K C k (.ADTV c tps vs) (.ADTV c' tps' vs') CT) :
    ∃ tps0, K c tps0 = some c' ∧ ∀ {j : Nat} {a b : Value}, (C.rep c tps vs)[j]? = some a → vs'[j]? = some b →
      ∃ k, VK K C k a b CT := by
  cases k
  case data => exact vk_data_fields h
  case any =>
    cases vk_any.mp h with
    | adt hc hs => exact ⟨_, hc, anyRs_getElem hs⟩
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | @kind k _ _ hk _ r =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      case data => exact vk_data_fields r
      all_goals simp [VK] at r
  all_goals first
    | (simp [VK, Inox.Encoded.IsPrim] at h; done)
    | exact nomatch h

/-- What a tuple is lowered to at any kind, where it is a tuple. -/
theorem vk_tuple_fields {k : LK} {vs vs' : List Value}
    (h : VK K C k (.TupleV vs) (.TupleV vs') CT) :
    ∀ {j : Nat} {a b : Value}, vs[j]? = some a → vs'[j]? = some b → ∃ k, VK K C k a b CT := by
  cases k
  case tuple => exact vks_getElem h
  case any =>
    cases vk_any.mp h with
    | tuple hs => exact anyRs_getElem hs
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | @kind k _ _ hk _ r =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      case data => cases vk_data.mp r
      all_goals simp [VK] at r
  all_goals first
    | (simp [VK, Inox.Encoded.IsPrim] at h; done)
    | cases vk_data.mp h
    | exact nomatch h
end

/-- The value of a field at a position, of fields of their types, is of the type of the field there. -/
theorem params_get_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {fs : List Param} {vs : List Value} {E : Env}, O.params_have_types P E vs fs = true →
    ∀ {j : Nat} {f : Id} {F : Ty}, fs[j]? = some (.Param f F) →
      ∃ a E', vs[j]? = some a ∧ env_types E' = env_types E ∧ O.has_type P E' a F = true
  | [], _, _, _, _, _, _, h => by simp at h
  | .Param g U :: fs, [], E, hp, _, _, _, _ => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf); simp at hp
  | .Param g U :: fs, w :: vs, E, hp, j, f, F, hf => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf)
    simp only [Bool.and_eq_true] at hp
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Param.Param.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      exact ⟨w, E, rfl, rfl, hp.1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hf
      obtain ⟨a, E', h1, h2, h3⟩ := params_get_typed hO hTW hp.2 hf
      exact ⟨a, E', by simpa using h1, by rw [h2, Inox.Simplified.env_types_bind], h3⟩

/-- A value of a type is of the type without the refinements at its top. -/
theorem has_type_unRef {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {P : Program} {E : Env} {v : Value}
    {T : Ty} (h : O.has_type P E v T = true) : O.has_type P E v (unRef T) = true := by
  rw [unRef_eq_stripRefs]; exact has_type_stripRefs hO hTW h

/-- The constructor that `ctorOfQ` gives is the only one that `κ` matches with the constructor of the query. -/
theorem ctorOfQ_spec {κ : List ((Id × Id) × Id)} {c' c : Id} (h : ctorOfQ κ c' = some c) :
    ∀ e ∈ κ, e.2 = c' → e.1.1 = c := by
  intro e he hec
  unfold ctorOfQ at h
  split at h
  · split at h
    · next hall =>
      cases h
      have := List.all_eq_true.mp hall e (List.mem_filter.mpr ⟨he, by simp [hec]⟩)
      simpa using this
    · cases h
  · cases h

/-- A predicate on one variable evaluates alike with any fuel. -/
theorem eval_pure_fuel {O : Oracle} (hO : O.Sound) {Q : Program} {x : Id} {v : Value} {p : Expr}
    (h : Inox.Typing.PureExpr x p) (fuel fuel' : Int) (t : List TypeBinding) (vs : List Binding) :
    eval O Q true fuel (.Env t (.Binding x v :: vs)) p = eval O Q true fuel' (.Env t (.Binding x v :: vs)) p := by
  induction h with
  | var => simp [eval, env_vars, lookup_var]
  | int n => simp [eval]
  | bool b => simp [eval]
  | plus _ _ iha ihb => simp only [eval, iha, ihb]
  | minus _ _ iha ihb => simp only [eval, iha, ihb]
  | times _ _ iha ihb => simp only [eval, iha, ihb]
  | lt _ _ iha ihb => simp only [eval, iha, ihb]
  | gt _ _ iha ihb => simp only [eval, iha, ihb]
  | le _ _ iha ihb => simp only [eval, iha, ihb]
  | ge _ _ iha ihb => simp only [eval, iha, ihb]
  | not _ iha => simp only [eval, eval_bool, iha]
  | implies _ _ iha ihb => simp only [eval, eval_bool, iha, ihb]
  | assume _ _ iha ihb => simp only [eval, eval_bool, iha, ihb]
  | @eq a b _ _ hs iha ihb =>
    simp only [eval, ← iha, ← ihb]
    cases ha : eval O Q true fuel (.Env t (.Binding x v :: vs)) a with
    | Ok wa =>
      cases hb : eval O Q true fuel (.Env t (.Binding x v :: vs)) b with
      | Ok wb =>
        simp only
        rw [hO.value_eq, hO.value_eq]
        rcases hs with hs | hs
        · have := Inox.Typing.eval_scalarOut hs ha
          cases wa <;> cases wb <;> simp_all [Inox.Typing.ScalarV]
        · have := Inox.Typing.eval_scalarOut hs hb
          cases wa <;> cases wb <;> simp_all [Inox.Typing.ScalarV]
      | _ => rfl
    | _ => rfl

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {eqs : FunctionEquality} {ft : FunctionTypes} {D : List Data} {κ : List ((Id × Id) × Id)} {ok : Ty → Bool}
  {pk : Id → Bool} {M : List (Ty × Id)} {K : CMap} {C : Codes} {CT : DCodes}

/-- **The parts of what a value is lowered to are lowerings of values of the types of the input at the parts**
(`inTyAt`), where the representatives of the values of the datatypes of `ok` have their types, and the lowering
lowers the constructors of the input to those that `κ` matches them with. -/
theorem partV_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (hpk : Inox.Local.PlainSorts O (.Program fns cs ss is eqs ft) pk)
    (hRT : RepsTyped O (.Program fns cs ss is eqs ft) M C.rep)
    (hok : ∀ U, ok U = true → ∃ s', (U, s') ∈ M)
    (hK : ∀ c tps0 c', K c tps0 = some c' → ∃ i, ((c, i), c') ∈ κ)
    {T : Ty} {E0 : Env} {v v' : Value} {k : LK} (hE0 : env_types E0 = [])
    (hv : O.has_type (.Program fns cs ss is eqs ft) E0 v T = true) (hvk : VK K C k v v' CT) :
    ∀ (a : Expr) {U : Ty} {w : Value}, inTyAt cs ss κ ok pk D T a = some U →
      partVc D (fun _ => .Ok v') a = .Ok w →
      ∃ u k' E, env_types E = [] ∧ O.has_type (.Program fns cs ss is eqs ft) E u U = true ∧
        VK K C k' u w CT := by
  intro a
  fun_induction partRoot a with
  | case1 y =>
    intro U w hU hw
    simp only [inTyAt, Option.some.injEq] at hU
    simp only [partVc, Result.Ok.injEq] at hw
    subst hU hw
    exact ⟨v, k, E0, hE0, hv, hvk⟩
  | case2 a x ih =>
    intro U w hU hw
    rw [inTyAt] at hU
    split at hU
    · next U0 d i j T0 hUa hx =>
      split at hU
      · cases hU
      · next hokU =>
        split at hU
        · next s tps c' fs' hun hdi =>
          split at hU
          · next c hq =>
            split at hU
            · next c0 s' fs s3 ps inv eq hlc hls =>
              split at hU
              · rw [partVc] at hw
                split at hw
                · next c'' tps'' vs'' d' i' j' T' hpa hx' =>
                  rw [hx] at hx'
                  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hx'
                  split at hw
                  · next hfc =>
                    obtain ⟨wj, hwj⟩ : ∃ wj, vs''[j]? = some wj := by
                      cases h : vs''[j]? with
                      | none => rw [h] at hw; cases hw
                      | some wj => exact ⟨wj, rfl⟩
                    rw [hwj] at hw
                    cases hw
                    -- the part selected from is a lowering of a value of its type
                    obtain ⟨u, k1, E, hE, hu, hvk1⟩ := ih hUa hpa
                    have hu' := has_type_unRef hO hTW.toAnswered hu
                    rw [hun] at hu'
                    obtain ⟨c1, vtps, us, fs1, s4, tparams, inv1, eq1, rfl, -, hlc1, hls1, -⟩ :=
                      has_type_adt_lk hO hTW hu'
                    obtain ⟨s', hm⟩ := hok _ (by simpa using hokU)
                    rw [hun] at hm
                    have hrep := hRT c1 vtps us s tps E s'
                      (by rw [hE, resolve_empty hO]; exact hm) hu'
                    obtain ⟨c2, vtps2, us2, fs2, s5, tparams2, inv2, eq2, he2, -, hlc2, hls2, hp2⟩ :=
                      has_type_adt_lk hO hTW hrep
                    simp only [Value.ADTV.injEq] at he2
                    obtain ⟨rfl, rfl, rfl⟩ := he2
                    rw [hlc1] at hlc2
                    simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hlc2
                    obtain ⟨-, -, rfl⟩ := hlc2
                    rw [hls1] at hls2
                    simp only [Result.Ok.injEq, ADTSort.Sort.injEq] at hls2
                    obtain ⟨-, rfl, -, -⟩ := hls2
                    obtain ⟨tps0, hc1, hfields⟩ := vk_adt_fields hvk1
                    -- the constructor of the value is the one of the selector
                    rw [hdi] at hfc
                    simp only [Option.any_some, beq_iff_eq] at hfc
                    subst hfc
                    obtain ⟨i0, hi0⟩ := hK _ _ _ hc1
                    have hcc : c1 = c := ctorOfQ_spec hq _ hi0 rfl
                    subst hcc
                    rw [hlc1] at hlc
                    simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hlc
                    obtain ⟨-, -, rfl⟩ := hlc
                    rw [hls1] at hls
                    simp only [Result.Ok.injEq, ADTSort.Sort.injEq] at hls
                    obtain ⟨-, rfl, -, -⟩ := hls
                    obtain ⟨pf, hpf, hfT⟩ := Option.bind_eq_some_iff.mp hU
                    obtain ⟨f, F⟩ := pf
                    obtain ⟨a1, E1, ha1, hE1, ht1⟩ := params_get_typed hO hTW hp2 hpf
                    have hE1' : env_types E1 = bind_types tparams tps [] := by
                      rw [hE1, ← hE]; rfl
                    obtain ⟨E2, hE2, ht2⟩ := fieldTyAt_typed hO hTW.toAnswered hpk hE1' hfT ht1
                    obtain ⟨k2, hk2⟩ := hfields ha1 hwj
                    exact ⟨a1, k2, E2, hE2, ht2, hk2⟩
                  · cases hw
                · cases hw
              · cases hU
            · cases hU
          · cases hU
        · cases hU
    · cases hU
  | case3 a i ih =>
    intro U w hU hw
    rw [inTyAt] at hU
    split at hU
    · next U0 hUa =>
      split at hU
      · next Ts hun =>
        split at hU
        · next hi =>
          rw [partVc] at hw
          split at hw
          · next vs'' hpa =>
            obtain ⟨wj, hwj⟩ : ∃ wj, vs''[(i - 1).toNat]? = some wj := by
              cases h : vs''[(i - 1).toNat]? with
              | none => rw [h] at hw; cases hw
              | some wj => exact ⟨wj, rfl⟩
            rw [hwj] at hw
            cases hw
            obtain ⟨u, k1, E, hE, hu, hvk1⟩ := ih hUa hpa
            have hu' := has_type_unRef hO hTW.toAnswered hu
            rw [hun] at hu'
            obtain ⟨us, rfl, hus⟩ := (Inox.Lowered.has_type_tuple hO hTW.toAnswered).mp hu'
            obtain ⟨a1, ha1⟩ : ∃ a1, us[(i - 1).toNat]? = some a1 := by
              have hl := hus.length_eq
              have := (List.getElem?_eq_some_iff.mp hU).1
              exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
            exact ⟨a1, _, E, hE, Inox.Bridge.forall₂_getElem?
              (R := fun v t => O.has_type (.Program fns cs ss is eqs ft) E v t = true) hus ha1 hU,
              (vk_tuple_fields hvk1 ha1 hwj).choose_spec⟩
          · cases hw
        · cases hU
      · cases hU
    · cases hU
  | case4 e h1 h2 h3 =>
    intro U w hU _
    cases e <;> first
      | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _)
      | simp [inTyAt] at hU
end

/-- The pair that `lookup` finds is in the list. -/
theorem lookup_mem_pair {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    rw [List.lookup_cons] at h
    split at h
    · next he =>
      cases h
      obtain rfl := eq_of_beq he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem_pair h)

/-- The link lowers the constructors of the input to those that `κ` matches them with. -/
theorem cmap_κ {L : Link} {R : InputRead} {c c' : Id} {tps0 : List Ty}
    (h : (L.sig R).cmap c tps0 = some c') : ∃ i, ((c, i), c') ∈ L.κ := by
  change L.ctorAt R c tps0 = some c' at h
  unfold Link.ctorAt at h
  split at h
  · exact ⟨_, lookup_mem_pair h⟩
  · cases h


/-- The value at a position that `nth` selects is the element there. -/
theorem nth_some_getElem : ∀ {vs : List Value} {i : Int} {u : Value}, nth vs i = .Ok u →
    vs[(i - 1).toNat]? = some u
  | [], _, _, h => by rw [nth] at h; cases h
  | w :: vs, i, u, h => by
    rw [nth] at h
    split at h
    · next hi => cases h; subst hi; rfl
    · next hi =>
      have ih := nth_some_getElem h
      by_cases h1 : i ≤ 1
      · -- below the first position, `nth` never finds an element
        exfalso
        have : ∀ (vs : List Value) (j : Int), j < 1 → nth vs j ≠ .Ok u := by
          intro vs
          induction vs with
          | nil => intro j _ h; rw [nth] at h; cases h
          | cons x xs ihx =>
            intro j hj h
            rw [nth] at h
            split at h
            · omega
            · exact ihx (j - 1) (by omega) h
        exact this vs (i - 1) (by omega) h
      · have e : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
        rw [e, List.getElem?_cons_succ]
        exact ih

/-- **The parts of a value that the input selects from a variable, by the components of tuples that a part
of a variable of the query selects** (`selPart`), are lowered to the parts that the query selects, and are of
the types of the input at the parts. -/
theorem selPart_lowered {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {cs : List Constructor} {ss : List ADTSort} {κ : List ((Id × Id) × Id)} {ok : Ty → Bool} {pk : Id → Bool}
    {D : List Data} {x : Id} {bs : List Binding} {f : Int} {v v' : Value} {T : Ty} {k : LK} {E0 : Env}
    {K : CMap} {C : Codes} {CT : DCodes} (hE0 : env_types E0 = []) (hx : lookup_var bs x = .Ok v) (hv : O.has_type P E0 v T = true)
    (hvk : VK K C k v v' CT) :
    ∀ (a0 a : Expr) {u w : Value} {U : Ty}, selPart x a0 a = true →
      fevalA A G O P f (.Env [] bs) a0 = .Ok u → partVc D (fun _ => .Ok v') a = .Ok w →
      inTyAt cs ss κ ok pk D T a = some U →
      ∃ k' E, env_types E = [] ∧ O.has_type P E u U = true ∧ VK K C k' u w CT := by
  intro a0 a
  fun_induction selPart x a0 a with
  | case1 x' y =>
    intro u w U hs hu hw hU
    simp only [beq_iff_eq] at hs
    subst hs
    simp only [fevalA, env_vars, hx, Result.Ok.injEq] at hu
    simp only [partVc, Result.Ok.injEq] at hw
    simp only [inTyAt, Option.some.injEq] at hU
    subst hu hw hU
    exact ⟨k, E0, hE0, hv, hvk⟩
  | case2 b i a j ih =>
    intro u w U hs hu hw hU
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hs⟩ := hs
    rw [fevalA] at hu
    rw [inTyAt] at hU
    rw [partVc] at hw
    cases hb : fevalA A G O P f (.Env [] bs) b with
    | Ok ub =>
      rw [hb] at hu
      split at hU
      · next U1 hU1 =>
        split at hU
        · next Ts hun =>
          split at hU
          · next hi =>
            split at hw
            · next ws hpa =>
              obtain ⟨k1, E, hE, hub, hvk1⟩ := ih hs hb hpa hU1
              have hub' := has_type_unRef hO hTW.toAnswered hub
              rw [hun] at hub'
              obtain ⟨us, rfl, hus⟩ := (Inox.Lowered.has_type_tuple hO hTW.toAnswered).mp hub'
              simp only at hu
              have hui := nth_some_getElem hu
              obtain ⟨wj, hwj⟩ : ∃ wj, ws[(i - 1).toNat]? = some wj := by
                cases h : ws[(i - 1).toNat]? with
                | none => rw [h] at hw; cases hw
                | some wj => exact ⟨wj, rfl⟩
              rw [hwj] at hw
              cases hw
              exact ⟨_, E, hE, Inox.Bridge.forall₂_getElem?
                (R := fun v t => O.has_type P E v t = true) hus hui hU,
                (vk_tuple_fields hvk1 hui hwj).choose_spec⟩
            · cases hw
          · cases hU
        · cases hU
      · cases hU
    | Stuck => rw [hb] at hu; cases hu
    | OutOfFuel => rw [hb] at hu; cases hu
  | case3 => intro _ _ _ h; cases h

section
variable [FunTyping] [ByResults] {E : Bool → Id → Bool} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
  {Q : Quots} {es : List Id} {F : Value → Prop}

/-- **The predicates that the constraints of the input state of parts of its variables hold** of the parts of what
the values of a solution are lowered to, where these are integers or Booleans. -/
theorem consHold_of_sol (hO : O.Sound) (hTW : O.TypingWF R.program) {vs : List Value}
    (hSol : InputSolution O R vs) :
    ∀ x Tx y k v v' a U z p w, R.vars.lookup x = some Tx → L.ctx R x = some (.Variable y, k) →
    lookup_var (R.bindsOf vs) x = .Ok v → Has (L.sig R).kinds (quotVals E O R L es F) k v →
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) →
    inTyAt R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (R.tyOf x Tx) a = some U →
    refBase (unRef U) = true → (z, p) ∈ consPreds R.query x a → pureB z p = true →
    partRoot a = some y → partVc (dataOf r) (fun _ => .Ok v') a = .Ok w →
    ∃ M : Int, ∀ m, M ≤ m → eval O R.program true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true) := by
  intro x Tx y k v v' a U z p w hx _ hv _ hvk hT hB hq hpu _ hw
  obtain ⟨hvsT, bs, hbs, hQ⟩ := hSol
  rw [bindsOf_eq hbs] at hv
  obtain ⟨v0, hv0, hQv⟩ := bind_lookup_typedF (fun x T => R.tyOf x T) R.vars vs bs hbs hvsT x Tx hx
  rw [hv] at hv0
  cases hv0
  have hty : O.has_type R.program (.Env [] (R.bindsOf vs)) v (R.tyOf x Tx) = true := by
    rcases hQv with h | h
    · exact h.2.1
    · exact h.1
  -- the constraint that states the predicate
  obtain ⟨q, hqm, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨z0, a0, ps, rfl, hsel, hp⟩ : ∃ z0 a0 ps, q = .Let z0 a0 (.And ps) ∧ selPart x a0 a = true ∧
      (z, p) ∈ ps.map (z0, ·) := by
    split at hq
    · next z0 a0 ps =>
      split at hq
      · next hs => exact ⟨z0, a0, ps, rfl, hs, hq⟩
      · cases hq
    · cases hq
  obtain ⟨p', hp', he⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  subst z0 p'
  obtain ⟨n, hn⟩ := hQ _ hqm
  obtain ⟨u, hu, hbody⟩ := ftruth_let hO Inox.FLocal.asmC_local hn
  have hpt := ftruth_and_conjs hbody p hp'
  -- the part of the value is lowered to the part of what it is lowered to, and is an integer or a Boolean
  obtain ⟨k', E1, hE1, hu1, hvk'⟩ := selPart_lowered (cs := R.ctors) (ss := R.sorts) (κ := L.κ)
    (ok := refOk L) (pk := plainOk R) (D := dataOf r) hO hTW (E0 := .Env [] (R.bindsOf vs)) rfl hv hty hvk a0 a hsel hu
    hw hT
  have h1 := has_type_unRef hO hTW.toAnswered hu1
  have hsc : (∃ i, u = .IntV i) ∨ ∃ b, u = .BoolV b := by
    revert h1 hB
    generalize unRef U = B
    intro hB h1
    cases B <;> simp only [refBase, Bool.false_eq_true] at hB
    all_goals
      (rw [(hTW.so hO).has_type] at h1 <;> try twf)
      cases u <;> simp_all
  have hwu := vk_scalar_self hvk' hsc
  -- the predicate holds of it
  have hpe := pureB_spec hpu
  have hz : fevalA (asmC noGraph O R.program) noGraph O R.program n (env_bind (.Env [] bs) z u) (.Variable z) =
      .Ok u := by
    simp [fevalA, env_bind, env_vars, lookup_var]
  have h3 := feval_substVar hO (Q' := R.program) hz hpe [] []
  rw [substVar_self hpe, hpt] at h3
  have h4 := eval_pure_alike_true hO (Q' := R.program) (t' := []) (vs' := []) hpe (.inl hwu.symm) h3.symm
  exact ⟨n, fun m _ => by rw [eval_pure_fuel hO hpe m n]; exact h4⟩

/-- **The refinements that the query states of the parts of its variables hold** of the lowerings of the values
of a solution of the input, where the representatives of the values of the types of the link have their types. -/
theorem refsHold_of_reps (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hRT : RepsTyped O R.program (L.μ.map fun p => (unRich p.1, p.2))
      (linkCodes E O R.program (linkCd O R.program)).rep)
    {vs : List Value} (hSol : InputSolution O R vs) (_H : QuotBase E O R r L Q es F) :
    RefsHold E O R r L es F vs := by
  refine ⟨?_, consHold_of_sol hO hTW hSol⟩
  intro x Tx y k v v' a z B p w hx _ hv _ hvk hT hB hpu _ hw
  obtain ⟨hvsT, bs, hbs, -⟩ := hSol
  rw [bindsOf_eq hbs] at hv
  obtain ⟨v0, hv0, hQ⟩ := bind_lookup_typedF (fun x T => R.tyOf x T) R.vars vs bs hbs hvsT x Tx hx
  rw [hv] at hv0
  cases hv0
  have hty : O.has_type R.program (.Env [] (R.bindsOf vs)) v (R.tyOf x Tx) = true := by
    rcases hQ with h | h
    exacts [h.2.1, h.1]
  have hok : ∀ U, refOk L U = true → ∃ s', (U, s') ∈ L.μ.map fun p => (unRich p.1, p.2) := by
    intro U hU
    obtain ⟨q, hq, he⟩ := List.any_eq_true.mp hU
    exact ⟨q.2, List.mem_map.mpr ⟨q, hq, by rw [Inox.Lowered.tyEq_eq _ _ _ he]⟩⟩
  obtain ⟨u, k', E1, hE1, hu, hvk'⟩ := partV_typed (fns := R.funs) hO hTW (plainOk_plain O R) hRT hok
    (fun _ _ _ h => cmap_κ h) rfl hty hvk a hT hw
  -- the value is an integer or a Boolean, which the lowering keeps
  have hb := (Inox.Lowered.has_type_ref hO hTW.toAnswered).1 hu
  have hsc : (∃ i, u = .IntV i) ∨ ∃ b, u = .BoolV b := by
    have h1 := hb.1
    cases B <;> simp only [refBase, Bool.false_eq_true] at hB
    all_goals
      (rw [(hTW.so hO).has_type] at h1 <;> try twf)
      cases u <;> simp_all
  have hwu := vk_scalar_self hvk' hsc
  -- the predicate holds of it
  have hpe := pureB_spec hpu
  obtain ⟨E2, hwf, hh⟩ := has_type_refined hO hTW.toAnswered _ _ E1 u (Nat.lt_succ_self _) hu
    (by rw [hE1, resolve_empty hO])
  rw [(hTW.so hO).holds _ _ _ hwf] at hh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
  obtain ⟨f2, r0, hf, hr2⟩ := hh
  cases E2 with
  | Env t0 vs0 =>
  simp only [env_bind] at hf
  have hnp : ∀ a b, u ≠ .PropV a b := by
    rcases hsc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ h <;> cases h
  have := holds_true (eval_pure_noprop hpe hnp hf) hr2
  subst this
  have h3 := eval_pure_alike_true hO (Q' := R.program) (t' := []) (vs' := []) hpe (.inl hwu.symm) hf
  exact ⟨f2, fun m _ => by rw [eval_pure_fuel hO hpe m f2]; exact h3⟩

end
end Inox.Joined
