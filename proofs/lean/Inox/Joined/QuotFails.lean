/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Refined
public import Inox.Joined.QuotSyms
public import Inox.Lowered.QuotientApps
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The failures of the applications of function values, next to quotients

Where functions may have no value, the query has functions that say where the applications that a dispatcher makes
fail (`Link.nf`). The graph `failsBy` answers them so, from the answers to the dispatchers (`appsBy`). The answers are
the same for arguments that are the same SMT value (`graphTy_fails`), where the types of the arguments have no maps, as
the same values of the input are lowered to these (`appBy_mapFree`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Classical

/-- The graph that answers the first function of each pair of `ps` by whether the answer of `A` for the second has no
value, and the other functions as `G`. -/
noncomputable def failsBy (ps : List (Id × Id)) (A G : Graph) : Graph where
  call f := match ps.find? (·.1 == f) with
    | some (_, g) => (A g).map fun gg vs => .Ok (.BoolV (decide ¬ ∃ a, gg vs = .Ok a))
    | none => G f
  app := G.app
  sel := G.sel

section
variable {ps : List (Id × Id)} {A G : Graph}

instance [h : G.Unfolds] : (failsBy ps A G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (failsBy ps A G).Reads := ⟨h.sel⟩

theorem failsBy_none {f : Id} (h : ∀ p ∈ ps, p.1 ≠ f) : failsBy ps A G f = G f := by
  show (match ps.find? (·.1 == f) with | some (_, g) => _ | none => G f) = G f
  rw [List.find?_eq_none.mpr fun p hp => by simpa using h p hp]

theorem failsBy_mem (hn : (ps.map Prod.fst).Nodup) {f g : Id} (h : (f, g) ∈ ps) {gg : List Value → Result Value}
    (hg : A g = some gg) : failsBy ps A G f = some fun vs => .Ok (.BoolV (decide ¬ ∃ a, gg vs = .Ok a)) := by
  show (match ps.find? (·.1 == f) with | some (_, g) => (A g).map _ | none => G f) = _
  cases hf : ps.find? (·.1 == f) with
  | none => exact absurd (List.find?_eq_none.mp hf _ h) (by simp)
  | some p =>
    have h2 : p.1 = f := by simpa using List.find?_some hf
    obtain rfl := List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hf) h h2
    simp only [hg, Option.map_some]

end

/-- A graph that answers `f` as `failsBy` does says with it where `g` has no answer. -/
theorem noAnswer_fails {G : Graph} {f g : Id} {gg : List Value → Result Value} (hg : G g = some gg)
    (hf : G f = some fun vs => .Ok (.BoolV (decide ¬ ∃ a, gg vs = .Ok a))) : NoAnswer G f g :=
  ⟨gg, _, hg, hf, fun _ => ⟨_, rfl, by simp⟩⟩

/-- A function that says where another has no answer doesn't hold where this has one. -/
theorem NoAnswer.failsOf {G : Graph} {f g : Id} (h : NoAnswer G f g) : Inox.Lowered.Evaluated.FailsOf G f g := by
  obtain ⟨gg, ff, h1, h2, h3⟩ := h
  refine ⟨gg, ff, h1, h2, fun vs v hv => ?_⟩
  obtain ⟨b, hb, hbi⟩ := h3 vs
  cases b with
  | false => exact hb
  | true => exact absurd ⟨v, hv⟩ (hbi.mp rfl)

section
variable {Gs G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {N : LK → Value → Prop}

/-- Values are lowered to each values of types without maps that are the SMT values of ones that they are lowered to. -/
theorem vks_right_mapFree [FunTyping] {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns) {K : CMap} :
    ∀ {ks : List LK} {xs as bs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, mapFreeIn ns T = true) →
      List.Forall₂ (HasV D) as Ts → List.Forall₂ (HasV D) bs Ts → as.map (trV D) = bs.map (trV D) →
      VKs K C ks xs as CT → VKs K C ks xs bs CT
  | [], [], [], _, _, _, _, _, he, _ => by
    obtain rfl := List.map_eq_nil_iff.mp he.symm
    trivial
  | k :: ks, x :: xs, a :: as, _, _, hT, .cons ha has, .cons hb hbs, he, h => by
    simp only [List.map_cons, List.cons.injEq] at he
    exact ⟨vk_right_mapFree hD hM (hT _ (.head _)) ha hb h.1 he.1,
      vks_right_mapFree hD hM (fun T hT' => hT T (.tail _ hT')) has hbs he.2 h.2⟩
  | [], [], _ :: _, _, _, _, _, _, _, h => by cases h
  | [], _ :: _, _, _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, _, _, h => by cases h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h => by cases h

/-- A dispatcher has one answer for arguments of types without maps that are the same SMT values. -/
theorem appBy_mapFree [FunTyping] {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, mapFreeIn ns T = true) {g : Id} {ks : List LK} {k : LK} {vs vs' : List Value}
    (hvs : List.Forall₂ (HasV D) vs (.IntegerType :: Ts)) (hvs' : List.Forall₂ (HasV D) vs' (.IntegerType :: Ts))
    (he : vs.map (trV D) = vs'.map (trV D)) :
    appBy Gs O Ps S C Cd CT N g ks k vs = appBy Gs O Ps S C Cd CT N g ks k vs' := by
  cases hvs with | @cons v _ us _ hv hus =>
  cases hvs' with | @cons v' _ us' _ hv' hus' =>
  simp only [List.map_cons, List.cons.injEq] at he
  obtain ⟨j, rfl⟩ := hasV_int hv
  obtain ⟨j', rfl⟩ := hasV_int hv'
  obtain rfl : j = j' := by simpa [trV] using he.1
  have hK : ∀ xs, VKs S.cmap C ks xs us CT ↔ VKs S.cmap C ks xs us' CT := fun xs =>
    ⟨vks_right_mapFree hD hM hT hus hus' he.2, vks_right_mapFree hD hM hT hus' hus he.2.symm⟩
  have hA : AppTo Gs O Ps S C Cd CT N g ks k j us = AppTo Gs O Ps S C Cd CT N g ks k j us' :=
    funext fun r => by simp only [AppTo, AppAt, hK]
  have hS : AppStuck Gs O Ps S C Cd CT g ks j us = AppStuck Gs O Ps S C Cd CT g ks j us' := by
    simp only [AppStuck, hK]
  simp only [appBy, hS, hA]

/-- The answers to the function of the failures of a dispatcher are Booleans, the same for arguments that are the same
SMT values, where their types have no maps. -/
theorem graphTy_fails [FunTyping] {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns) {s : Sig}
    {g : Id} {ks : List LK} {k : LK} {Ts : List Ty}
    (hG : G s.name = some fun vs => .Ok (.BoolV (decide ¬ ∃ a, appBy Gs O Ps S C Cd CT N g ks k vs = .Ok a)))
    (hp : s.params.map Prod.snd = .IntegerType :: Ts) (hr : s.ret = .BooleanType)
    (hT : ∀ T ∈ Ts, mapFreeIn ns T = true) : GraphTy G D s := by
  refine ⟨_, hG, ?_⟩
  rw [hp, hr]
  intro vs v hvs hv
  cases hv
  refine ⟨trivial, fun vs' v' hvs' he hv' => ?_⟩
  cases hv'
  rw [appBy_mapFree hD hM hT hvs hvs' he]

end
end Inox.Joined
