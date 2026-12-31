/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications
public import Inox.Lowered.QuotientConsts
import all Inox.Semantics

@[expose] public section


/-!
# The constant maps of the query

A free function of the query that constant maps are lowered to calls of (`Link.cs`) has, on a graph
that answers it with `constG`, values of its type, the same SMT value on arguments with the same SMT
values (`graphTy_constG`).

The functions that merges of maps are lowered to calls of (`Link.mg`) call free functions of the query:
`mergesBy` answers these with the merge and a code, and the functions then evaluate to the merges of
their arguments on any graph that answers them so (`mergeOk_link`). The keys of these merges are scalars
(`LK.key`), so that this holds next to quotients too.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge

/-- **The graph of a function that constant maps are lowered to has values of its type**, the same SMT
values on arguments with the same SMT values. -/
theorem graphTy_constG [FunTyping] {G : Graph} {D : List Data} {s : Sig} {K V : Ty} (hF : FoData D)
    (hk : (kind D (.MapType K V)).isSome = true) (hp : s.params.map Prod.snd = [V])
    (hr : s.ret = .MapType K V) (hG : G s.name = some (Inox.Lowered.constG K V)) :
    GraphTy G D s := by
  refine ⟨_, hG, ?_⟩
  rw [hp, hr]
  intro vs v hvs hv
  match vs, hvs with
  | [v0], .cons h0 .nil =>
    simp only [Inox.Lowered.constG] at hv
    cases hv
    have hfr := fragTy_of_kind hF hk
    refine ⟨⟨erase_frag hfr.1, erase_frag hfr.2.1, hfr.1, hfr.2.1, hfr.2.2, h0, by simp [HasEs]⟩,
      fun vs' v' hvs' heq hv' => ?_⟩
    match vs', hvs' with
    | [v1], .cons _ .nil =>
      simp only [Inox.Lowered.constG] at hv'
      cases hv'
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      simp only [trV, trEs, heq]

/-- The graph that answers the free functions that the functions of `mg` that merge maps call, the merge
and a code, and the other functions as `G`. -/
noncomputable def mergesBy (mg : List MergeEntry) (G : Graph) : Graph where
  call g := if mg.any (·.h == g) then some Inox.MergeFn.mergeG
    else if mg.any (·.c == g) then some fun _ => .Ok (.IntV 0) else G g
  app := G.app
  sel := G.sel

section
variable {mg : List MergeEntry} {G : Graph}

instance [h : G.Unfolds] : (mergesBy mg G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (mergesBy mg G).Reads := ⟨h.sel⟩

theorem mergesBy_none {g : Id} (h : ∀ m ∈ mg, m.h ≠ g ∧ m.c ≠ g) : mergesBy mg G g = G g := by
  have h1 : mg.any (·.h == g) = false :=
    List.any_eq_false.mpr fun m hm he => (h m hm).1 (by simpa using he)
  have h2 : mg.any (·.c == g) = false :=
    List.any_eq_false.mpr fun m hm he => (h m hm).2 (by simpa using he)
  show (if mg.any (·.h == g) then _ else if mg.any (·.c == g) then _ else G g) = G g
  rw [h1, h2]
  rfl

theorem mergesBy_h {m : MergeEntry} (hm : m ∈ mg) : mergesBy mg G m.h = some Inox.MergeFn.mergeG := by
  show (if mg.any (·.h == m.h) then _ else _) = _
  rw [List.any_eq_true.mpr ⟨m, hm, by simp⟩]
  rfl

theorem mergesBy_c {m : MergeEntry} (hm : m ∈ mg) (hc : ∀ m' ∈ mg, m'.h ≠ m.c) :
    mergesBy mg G m.c = some fun _ => .Ok (.IntV 0) := by
  have h1 : mg.any (·.h == m.c) = false :=
    List.any_eq_false.mpr fun m' hm' he => hc m' hm' (by simpa using he)
  show (if mg.any (·.h == m.c) then _ else if mg.any (·.c == m.c) then _ else _) = _
  rw [h1, List.any_eq_true.mpr ⟨m, hm, by simp⟩]
  rfl

end

/-- **The functions that merges of maps are lowered to calls of evaluate to the merges of their
arguments**, on a graph that answers none of them, where the typing symbols hold of every value, and the free functions that they call with the merge
and a code. -/
theorem mergeOk_link [ByResults] {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {R : InputRead}
    {r : TermSteps} {L : Link} (hne : ∀ c, sort_equality (linkProgram R r L) c = none)
    (hmgc : ∀ m ∈ L.mg, mergeCheck R r L m = true) (htys : L.tys = []) {G : Graph}
    (hts : ∀ t ∈ typingSyms r L, ∀ (n : Int) tys v, 1 ≤ n →
      fcall G O (linkProgram R r L) n t [] tys [v] = .Ok (.BoolV true))
    (hG : ∀ m ∈ L.mg, G m.g = none ∧ G m.h = some Inox.MergeFn.mergeG ∧
      G m.c = some fun _ => .Ok (.IntV 0)) :
    ∀ g kk, (L.sig R).merges g kk = true → Inox.Lowered.MergeOk G O (linkProgram R r L) g kk := by
  intro g kk h
  simp only [Link.sig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨m, hm, hg, hkm⟩ := h
  subst hg
  obtain ⟨-, ⟨p1, p2, p3, b, hfun, hbo, -, hcs, -⟩, -⟩ := mergeCheck_spec (hmgc _ hm)
  have hmk := Inox.MergeFn.mergeKeyP_of_match hkm hcs
  obtain ⟨hGg, hGh, hGc⟩ := hG m hm
  -- the typing symbols hold of every value, the code included
  exact Inox.MergeFn.merge_ok hO hTW hne hfun hbo hGg hGh hGc rfl
    (fun t ht n tys hn => hts t (by
      rcases Bool.or_eq_true_iff.mp ht with h | h
      · simp [Link.mergeTyped, htys] at h
      · exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).2) n tys _ hn)
    (fun env w hw => by
      unfold linkProgram programWithR at hw
      exact Inox.MergeFn.keyV_of_has_type_mergeKey hO hmk
        (fun t x h => lookup_sort_noEq h) env w hw)
    (fun env w => by
      unfold linkProgram programWithR
      exact Inox.MergeFn.wf_mergeKey hO hmk (fun t x h => lookup_sort_noEq h) env w)

end Inox.Joined
