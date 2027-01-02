/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotModel
public import Inox.Joined.SameFns
import all Inox.FEval
import all Inox.Semantics
import all Inox.Joined.SameCalls

@[expose] public section


/-!
# The functions of a query with quotients that answer arguments of the same SMT values alike

The graph of the query of an input with quotients answers a dispatcher with the results of the applications to the
values that are lowered to its arguments, and a typing symbol by whether a value is lowered to its argument. Where
the arguments have no maps, a value that is lowered to one of them is lowered to each that is the same SMT value, as
sets that list their elements in another order (`vk_right_mapFree`), so that these functions have values at all values
of the same SMT values, where they have one at some (`sameAnswers_ok`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Rules

/-- The dispatchers and the typing symbols (`Link.typSyms`) of the query whose arguments have no maps. -/
def sameAnswers (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  let ns := mapFreeNames (dataOf r)
  if mapFreeD (dataOf r) ns then
    ((sigsR r).filter fun s => !s.prop && !s.app && s.params.all (fun p => mapFreeIn ns p.2) &&
      (L.typSyms.any (·.2.2.1 == s.name) || ((L.sig R).apps s.name).isSome)).map (·.name)
  else []

theorem sameAnswers_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    sameAnswers { R with interps := is } r L = sameAnswers R r L := rfl

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {N : LK → Value → Prop}

section
variable [FunTyping] {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns)
include hD hM

/-- A dispatcher answers arguments without maps of the same SMT values alike. -/
theorem appBy_right {g : Id} {ks : List LK} {k : LK} {j : Int} {as bs : List Value} {Ts : List Ty}
    (hT : ∀ T ∈ Ts, mapFreeIn ns T = true) (ha : List.Forall₂ (HasV D) as Ts) (hb : List.Forall₂ (HasV D) bs Ts)
    (he : as.map (trV D) = bs.map (trV D)) :
    appBy Gs O Ps S C Cd CT N g ks k (.IntV j :: as) = appBy Gs O Ps S C Cd CT N g ks k (.IntV j :: bs) := by
  have hv : ∀ xs, VKs S.cmap C ks xs as CT ↔ VKs S.cmap C ks xs bs CT := fun xs =>
    ⟨fun h => vks_right_mapFree hD hM hT ha hb he h, fun h => vks_right_mapFree hD hM hT hb ha he.symm h⟩
  have hs : AppStuck Gs O Ps S C Cd CT g ks j as ↔ AppStuck Gs O Ps S C Cd CT g ks j bs := by
    simp only [AppStuck, hv]
  have hA : AppAt Gs O Ps S C Cd CT g ks j as = AppAt Gs O Ps S C Cd CT g ks j bs := by
    funext r; simp only [AppAt, hv]
  have hN : AppTo Gs O Ps S C Cd CT N g ks k j as = AppTo Gs O Ps S C Cd CT N g ks k j bs := by
    funext r; simp only [AppTo, hA]
  simp only [appBy, hN]
  by_cases h : AppStuck Gs O Ps S C Cd CT g ks j as
  · rw [ite_eq_left h, ite_eq_left (hs.mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hs.mpr h')]

end

/-- The functions of `sameAnswers` have values at all values of the same SMT values, where they have one at some. -/
theorem sameAnswers_ok [FunTyping] {R : InputRead} {r : TermSteps} {L : Link} (hD : DataOk (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r))
    (hg : ∀ T k g A, (T, k, g, A) ∈ L.typSyms → G g = some (symG O Ps (L.sig R) C Cd CT T k))
    (ha : ∀ g ks k, (L.sig R).apps g = some (ks, k) → G g = some (appBy Gs O Ps (L.sig R) C Cd CT N g ks k)) :
    RespOk G O P (dataOf r) (sigsR r) (sameAnswers R r L) := by
  intro s hs hn n vs vs' v hvs hvs' he hv
  unfold sameAnswers at hn
  dsimp only at hn
  split at hn
  case isFalse => cases hn
  next hM =>
  have hM := mapFreeD_spec hM
  obtain ⟨s', hs', hnm⟩ := List.mem_map.mp hn
  obtain ⟨hs', hc⟩ := List.mem_filter.mp hs'
  obtain rfl := sig_eq_of_name hS.nodup hs' hs hnm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨hpr, hap⟩, hm⟩, hc⟩ := hc
  rcases hv with ⟨-, hv⟩ | ⟨ha', -⟩
  swap
  · rw [hap] at ha'; cases ha'
  have hn : ¬ n ≤ 0 := fun h => by rw [fcall_zero h] at hv; cases hv
  suffices h : ∃ f, G s'.name = some f ∧ ∀ v, f vs = .Ok v → ∃ v', f vs' = .Ok v' by
    obtain ⟨f, hf, h⟩ := h
    rw [fcall_graph hf hn] at hv
    obtain ⟨v', hv'⟩ := h v hv
    exact ⟨n, v', .inl ⟨hpr, by rw [fcall_graph hf hn]; exact hv'⟩⟩
  rcases hc with ⟨⟨T, k, g, A⟩, hc, rfl⟩ | hc
  · refine ⟨_, hg _ _ _ _ hc, fun v h => ?_⟩
    have hl := congrArg List.length he
    match vs, vs', h, hl with
    | [w], [w'], h, _ => exact ⟨_, rfl⟩
    | [_], [], _, hl => simp at hl
    | [_], _ :: _ :: _, _, hl => simp at hl
  · obtain ⟨⟨ks, k⟩, hc⟩ := Option.isSome_iff_exists.mp hc
    refine ⟨_, ha _ _ _ hc, fun v h => ?_⟩
    obtain ⟨-, j, as, -, rfl, -⟩ := appBy_some h
    have hm' : ∀ T ∈ s'.params.map Prod.snd, mapFreeIn (mapFreeNames (dataOf r)) T = true := fun T h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact hm p hp
    generalize s'.params.map Prod.snd = Ts at hvs hvs' hm'
    cases hvs with
    | @cons _ T _ _ h1 as1 => cases hvs' with
      | @cons w _ bs _ h2 as2 =>
        simp only [List.map_cons, List.cons.injEq] at he
        have hT : T = .IntegerType := by cases T <;> simp [HasV] at h1 ⊢
        subst hT
        obtain rfl := scal_inj rfl h1 h2 he.1
        exact ⟨v, (appBy_right hD hM (fun T h => hm' T (.tail _ h)) as1 as2 he.2).symm.trans h⟩

end Inox.Joined
