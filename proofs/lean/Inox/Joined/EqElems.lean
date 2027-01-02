/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CmpSet
public import Inox.Joined.LamTROracle
public import Inox.Unguarded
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
# Values of types with an equality

Values related at a type with an equality (`eqTy` with sets and maps) hold no closures
(`tr_eqTy_cf`), so the equality of values keeps their relation where it keeps it for values
without closures (`tr_hv_eqTy`), given that the custom equalities do (`EqResp`).
-/

namespace Inox.Joined
open Inox.Semantics

section
variable {Ws : Oracle → Prop} {P : Program}

theorem baseV_cf : ∀ {T : Ty} {v : Value}, baseV T v = true → contains_function v = false
  | T, v, h => by cases T <;> cases v <;> simp_all [baseV, contains_function]

mutual
/-- Values related at a type with an equality hold no closures. -/
theorem tr_eqTy_cf : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T = true → contains_function a = false
  | _, _, _, _, .base h, _ => baseV_cf h
  | _, _, _, _, .tuple h, hT => by
    simp only [contains_function]
    exact any_no_closure_iff.mpr (trl_eqTy_cf h (by simpa only [eqTy] using hT))
  | _, _, _, _, .adt hF h heq _, hT => by
    simp only [contains_function]
    refine any_no_closure_iff.mpr (trl_eqTy_cf h ?_)
    simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and] at hT
    rcases hT with hs | ⟨⟨hE, ha⟩, ht⟩
    · exact (heq hs).1
    · exact eqTys_erase (ctorTys_eqTys hF hE ha ht)
  | _, _, _, _, .set h _, hT => by
    simp only [eqTy, Bool.true_and] at hT
    simp only [contains_function]
    exact any_no_closure_iff.mpr (tre_eqTy_cf h hT)
  | _, _, _, _, .setS _ _ _ h hm _, hT => by
    simp only [eqTy, Bool.true_and] at hT
    simp only [contains_function]
    have he := tre_eqTy_cf h hT
    refine any_no_closure_iff.mpr fun x hx => ?_
    obtain ⟨y, -, hp | hp⟩ := hm.1 x hx
    · exact he x (List.of_mem_zip hp).1
    · exact hp.2.1
  | _, _, _, _, .bag (hsd := _) h, hT => by
    simp only [eqTy] at hT
    simp only [contains_function]
    exact any_no_closure_bag_iff.mpr (trb_eqTy_cf h hT)
  | _, _, _, _, .map h hd _, hT => by
    simp only [eqTy, Bool.true_and, Bool.and_eq_true] at hT
    simp only [contains_function, Bool.or_eq_false_iff]
    exact ⟨any_no_closure_map_iff.mpr (trm_eqTy_cf h hT.1 hT.2), tr_eqTy_cf hd hT.2⟩
  | _, _, _, _, .mapS (xs := xs) hKf _ _ h hd _, hT => by
    simp only [eqTy, Bool.true_and, Bool.and_eq_true] at hT
    simp only [contains_function, Bool.or_eq_false_iff]
    refine ⟨any_no_closure_map_iff.mpr fun k v hm => ?_, tr_eqTy_cf hd hT.2⟩
    have hm' : MapEntry.MapEntry k v ∈ clsE (eqKey k) xs :=
      List.mem_filter.mpr ⟨hm, by simp [entryKey]⟩
    exact trc_eqTy_cf (h (eqKey k)) hKf hT.1 hT.2 k v hm'
  | _, _, _, _, .perm hf _ ha _ _, _ | _, _, _, _, .permK hf _ ha _ _, _ => fo_no_closure hf ha
  | _, _, _, _, .fo .., hT | _, _, _, _, .clo (hsd := _) .., hT => by simp [eqTy] at hT
  | _, _, _, _, .prop (hsd := _) .., hT | _, _, _, _, .any, hT => by simp [eqTy] at hT
  | _, _, _, _, .refine _, hT => by simp [eqTy] at hT
  | _, _, _, _, .comp .., hT | _, _, _, _, .sem .., hT => by simp [eqTy] at hT

theorem trl_eqTy_cf : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    eqTys (pSs P) (eqSorts (pCs P) (pSs P) true) true Ts = true → ∀ x ∈ xs, contains_function x = false
  | _, _, _, _, .nil, _ => fun _ hx => by cases hx
  | _, _, _, _, .cons h t, hT => by
    simp only [eqTys, Bool.and_eq_true] at hT
    exact List.forall_mem_cons.mpr ⟨tr_eqTy_cf h hT.1, trl_eqTy_cf t hT.2⟩

theorem tre_eqTy_cf : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T = true → ∀ x ∈ xs, contains_function x = false
  | _, _, _, _, .nil, _ => fun _ hx => by cases hx
  | _, _, _, _, .cons h t, hT => List.forall_mem_cons.mpr ⟨tr_eqTy_cf h hT, tre_eqTy_cf t hT⟩

theorem trb_eqTy_cf : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T = true →
    ∀ x k, BagEntry.BagEntry x k ∈ xs → contains_function x = false
  | _, _, _, _, .nil, _ => fun _ _ hx => by cases hx
  | _, _, _, _, .cons h t, hT => by
    intro x k hx
    rcases List.mem_cons.mp hx with he | hx
    · rw [BagEntry.BagEntry.injEq] at he; rw [he.1]; exact tr_eqTy_cf h hT
    · exact trb_eqTy_cf t hT x k hx

theorem trm_eqTy_cf : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true K = true →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true V = true →
    ∀ k v, MapEntry.MapEntry k v ∈ xs → contains_function k = false ∧ contains_function v = false
  | _, _, _, _, _, .nil, _, _ => fun _ _ hx => by cases hx
  | _, _, _, _, _, .cons h hv t, hK, hV => by
    intro k v hx
    rcases List.mem_cons.mp hx with he | hx
    · rw [MapEntry.MapEntry.injEq] at he; rw [he.1, he.2]; exact ⟨tr_eqTy_cf h hK, tr_eqTy_cf hv hV⟩
    · exact trm_eqTy_cf t hK hV k v hx

theorem trc_eqTy_cf : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true K = true →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true V = true →
    ∀ k v, MapEntry.MapEntry k v ∈ xs → contains_function k = false ∧ contains_function v = false
  | _, _, _, _, _, _, _, .same h, _, hK, hV => trm_eqTy_cf h hK hV
  | _, _, _, _, _, _, _, .left _ hk h, hKf, _, hV => by
    intro k' v' hx
    simp only [List.mem_singleton, MapEntry.MapEntry.injEq] at hx
    rw [hx.1, hx.2]
    exact ⟨fo_no_closure hKf hk, tr_eqTy_cf h hV⟩
  | _, _, _, _, _, _, _, .right .., _, _, _ => fun _ _ hx => by cases hx
end

end

section
variable {Ws Ws' : Oracle → Prop} {P : Program}

mutual
/-- Values related at a type with an equality are related with any oracles, without a leaf
relation: they hold no closures. -/
theorem tr_eqTy_move : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T = true → TRq Ws' P none T a b
  | _, _, _, _, .base h, _ => .base h
  | _, _, _, _, .tuple h, hT => .tuple (trl_eqTy_move h (by simpa only [eqTy] using hT))
  | _, _, _, _, .adt hF h heq hta, hT => by
    refine .adt hF (trl_eqTy_move h ?_) heq hta
    simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and] at hT
    rcases hT with hs | ⟨⟨hE, ha⟩, ht⟩
    · exact (heq hs).1
    · exact eqTys_erase (ctorTys_eqTys hF hE ha ht)
  | _, _, _, _, .set h hok, hT => by
    simp only [eqTy, Bool.true_and] at hT
    exact .set (tre_eqTy_move h hT) hok
  | _, _, _, _, .setS hC hx hy h hm hok, hT => by
    simp only [eqTy, Bool.true_and] at hT
    exact .setS hC hx hy (tre_eqTy_move h hT) hm hok
  | _, _, _, _, .bag (hsd := _) h, hT => by
    simp only [eqTy] at hT
    exact .bag (hsd := ⟨fun _ h => by cases h⟩) (trb_eqTy_move h hT)
  | _, _, _, _, .map h hd hok, hT => by
    simp only [eqTy, Bool.true_and, Bool.and_eq_true] at hT
    exact .map (trm_eqTy_move h hT.1 hT.2) (tr_eqTy_move hd hT.2) hok
  | _, _, _, _, .mapS hK hKc hcov h hd hok, hT => by
    simp only [eqTy, Bool.true_and, Bool.and_eq_true] at hT
    exact .mapS hK hKc hcov (fun κ => trc_eqTy_move (h κ) hT.1 hT.2) (tr_eqTy_move hd hT.2) hok
  | _, _, _, _, .perm hf hKc ha hb h, _ => .perm hf hKc ha hb h
  | _, _, _, _, .permK hf hKc ha hb h, _ => .permK hf hKc ha hb h
  | _, _, _, _, .fo .., hT | _, _, _, _, .clo (hsd := _) .., hT => by simp [eqTy] at hT
  | _, _, _, _, .prop (hsd := _) .., hT | _, _, _, _, .any, hT => by simp [eqTy] at hT
  | _, _, _, _, .refine _, hT => by simp [eqTy] at hT
  | _, _, _, _, .comp .., hT | _, _, _, _, .sem .., hT => by simp [eqTy] at hT

theorem trl_eqTy_move : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    eqTys (pSs P) (eqSorts (pCs P) (pSs P) true) true Ts = true → TRLq Ws' P none Ts xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hT => by
    simp only [eqTys, Bool.and_eq_true] at hT
    exact .cons (tr_eqTy_move h hT.1) (trl_eqTy_move t hT.2)

theorem tre_eqTy_move : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T = true → TREq Ws' P none T xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hT => .cons (tr_eqTy_move h hT) (tre_eqTy_move t hT)

theorem trb_eqTy_move : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T = true → TRBq Ws' P none T xs ys
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons h t, hT => .cons (tr_eqTy_move h hT) (trb_eqTy_move t hT)

theorem trm_eqTy_move : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true K = true →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true V = true → TRMq Ws' P none K V xs ys
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons h hv t, hK, hV =>
    .cons (tr_eqTy_move h hK) (tr_eqTy_move hv hV) (trm_eqTy_move t hK hV)

theorem trc_eqTy_move : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true K = true →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true V = true → TRCq Ws' P none K V d d' xs ys
  | _, _, _, _, _, _, _, .same h, hK, hV => .same (trm_eqTy_move h hK hV)
  | _, _, _, _, _, _, _, .left hc hk h, _, hV => .left hc hk (tr_eqTy_move h hV)
  | _, _, _, _, _, _, _, .right hc hk h, _, hV => .right hc hk (tr_eqTy_move h hV)
end

end

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) {n : Int}
include hO

/-- The equality of values keeps the typed relation at the types with an equality, given that the
custom equalities keep it. -/
theorem tr_hv_eqTy (hM : CallMono O P) (hC : EqResp O P n) {T : Ty}
    (hT : eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true T = true) :
    ∀ s, HVr O P (TRq Ws P l T) n s := fun s a b a' b' hsa hsb ha hb =>
  sr_hv hO hM hC T s a b a' b' hsa hsb ⟨ha, tr_eqTy_cf ha hT⟩ ⟨hb, tr_eqTy_cf hb hT⟩

end

/-- The oracle by which every assumption holds calls monotonically in the fuel, as `O` does. -/
theorem callMono_unguarded {O : Oracle} {P : Program} (hM : CallMono O P) :
    CallMono O.unguarded P := fun g n m hnm f tps tenv vs => by
  cases g
  · rw [call_unguarded_false, call_unguarded_false]; exact hM false n m hnm f tps tenv vs
  · rw [← call_false_unguarded, ← call_false_unguarded]; exact hM false n m hnm f tps tenv vs

theorem eqOk_erase {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)} {s : Id}
    {tps Fs Fs' : List Ty} (h : erase_all Fs = erase_all Fs') : eqOk ss GT s tps Fs = eqOk ss GT s tps Fs' := by
  unfold eqOk; rw [h]

theorem eqEv_erase {P : Program} {s : Id} {tps Fs Fs' : List Ty} (h : erase_all Fs = erase_all Fs') :
    EqEv P s tps Fs ↔ EqEv P s tps Fs' := by
  unfold EqEv; rw [h]; simp only [eqOk_erase h]

theorem erase_all_esubst_zip (tparams : List Id) (Us : List Ty) : ∀ Ts : List Ty,
    erase_all (Ts.map (esubst fun x => (tparams.zip Us).lookup x)) =
      erase_all (Ts.map (esubst fun x => (tparams.zip (erase_all Us)).lookup x))
  | [] => rfl
  | T :: Ts => by
    simp only [List.map, erase_all]
    congr 1
    · exact erase_tsubst_zip tparams Us (erase T)
    · exact erase_all_esubst_zip tparams Us Ts

theorem findInst_some' {GT : List (Callee × List Ty × List Ty × Ty)} {g : Id} {tps Ts : List Ty} {U : Ty}
    (h : findInst GT g tps = some (Ts, U)) :
    ∃ q ∈ GT, q.1 = .DefinedFun g ∧ erase_all q.2.1 = tps ∧ q.2.2 = (Ts, U) := by
  unfold findInst findK at h
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨q, List.mem_of_find?_eq_some hq, hp.1, ebeqs_sound hp.2, he⟩

/-- Instances, in instances whose bodies type check, of a function at the same type arguments
have the same types of parameters up to erasure. -/
theorem findInst_params {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    (hGT' : GTOk P GT') {g : Id} {tps Ts Ts' : List Ty} {U U' : Ty}
    (h : findInst GT g tps = some (Ts, U)) (h' : findInst GT' g tps = some (Ts', U')) :
    erase_all Ts = erase_all Ts' := by
  obtain ⟨q, hq, hq1, e1, e2⟩ := findInst_some' h
  obtain ⟨q', hq', e3, e1', e2'⟩ := findInst_some' h'
  obtain ⟨nm, tparams, ids, pts, r, body, hl, -, ⟨ht, -⟩, -⟩ := hGT.fn hq hq1
  obtain ⟨nm', tparams', ids', pts', r', body', hl', -, ⟨ht', -⟩, -⟩ := hGT'.fn hq' e3
  rw [hl] at hl'
  cases hl'
  rw [e2] at ht; rw [e2'] at ht'
  simp only at ht ht'
  rw [ht, ht', erase_all_esubst_zip, erase_all_esubst_zip tparams q'.2.1, e1, e1']

theorem append_self_inj {α : Type} : ∀ {xs ys : List α}, xs ++ xs = ys ++ ys → xs = ys := by
  intro xs ys h
  have hl : xs.length = ys.length := by
    have := congrArg List.length h; simp only [List.length_append] at this; omega
  exact (List.append_inj h hl).1

theorem sortFn_of_ctorTys {P : Program} {s : Id} {tps : List Ty} {c f : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hf : sort_equality P c = some f) :
    ∃ nm tparams inv, lookup_sort (pSs P) s = .Ok (.Sort nm tparams inv (some f)) := by
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [pCs, pSs] at hF ⊢
    simp only [sort_equality] at hf
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      simp only [ctorTys, hk, hsr] at hF
      split at hF
      · rename_i hss
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        replace hss := hss.1
        simp only [hk, hss, hsr] at hf
        exact ⟨nm, tparams, inv, by rw [hf]⟩
      · cases hF
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

theorem trl_single {Ws : Oracle → Prop} {P : Program} {l : Leaf} {Ts : List Ty} {x : Value}
    {xs' : List Value} (h : TRLq Ws P l Ts [x] xs') : ∃ F x', Ts = [F] ∧ xs' = [x'] ∧ TRq Ws P l F x x' := by
  rcases h with _ | ⟨h, t⟩
  rcases t with _ | _
  exact ⟨_, _, rfl, rfl, h⟩

theorem erase_all_esubst_nil : ∀ Ts : List Ty,
    erase_all (Ts.map (esubst fun y => ([] : List (Id × Ty)).lookup y)) = erase_all Ts
  | [] => rfl
  | T :: Ts => by
    simp only [List.map, erase_all]
    rw [show esubst (fun y => ([] : List (Id × Ty)).lookup y) T = erase T from Inox.Local.tsubst_noS _,
      erase_erase, erase_all_esubst_nil Ts]

/-- The custom equality keeps the typed relation at the fuel `n` where, one fuel lower, evaluation
with the oracle by which every assumption holds keeps it: unguarded calls are guarded calls with
that oracle, and the arguments, of types with an equality, are related with it. -/
theorem eqResp_of {O : Oracle} {P : Program} {n : Int} (hO : O.SoundRest)
    (hU : 0 < n → TvHq (· = O.unguarded) O.unguarded P none (n - 1)) : EqResp O P n := by
  intro Ws l s tps c d f t t2 xs xs' ys ys' Fc Fd hf ht hFc hxc hEc hFd hyd hEd v hv
  obtain ⟨hcE, GT, hGT, hok⟩ := hEc
  obtain ⟨-, GT', hGT', hok'⟩ := hEd
  obtain ⟨nm, tparams, inv, hsr⟩ := sortFn_of_ctorTys hFc hf
  simp only [eqOk, hsr] at hok hok'
  rcases hfi : findInst GT f tps with _ | ⟨Ts, B⟩ <;>
    simp only [hfi, Bool.false_eq_true, Bool.and_eq_true, tysSame] at hok
  rcases hfi' : findInst GT' f tps with _ | ⟨Ts', B'⟩ <;>
    simp only [hfi', Bool.false_eq_true, Bool.and_eq_true, tysSame] at hok'
  have hB := ebeq_sound hok.1
  have hTs := ebeqs_sound hok.2
  have hFcd : erase_all Fc = erase_all Fd :=
    append_self_inj (hTs.symm.trans ((findInst_params hGT hGT' hfi hfi').trans (ebeqs_sound hok'.2)))
  rw [hO.value_eq] at hv
  simp only [hf] at hv
  rcases xs with _ | ⟨x, _ | ⟨x2, xs⟩⟩ <;> (try (simp at hv; done))
  rcases ys with _ | ⟨y, _ | ⟨y2, ys⟩⟩ <;> (try (simp at hv; done))
  obtain ⟨F, x', hF1, rfl, hx⟩ := trl_single hxc
  obtain ⟨G, y', hG1, rfl, hy⟩ := trl_single hyd
  rw [hF1, hG1] at hFcd
  cases hFcd
  rw [hF1] at hcE
  have hFe : eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true F = true := by
    simp only [eqTys, Bool.and_eq_true] at hcE; exact hcE.1
  have htps : erase_all tps = tps := by
    obtain ⟨q, -, -, e, -⟩ := findInst_some' hfi; rw [← e, erase_all_erase_all]
  have hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams t []) := fun tparams => by
    have := tyAgree_bind tyAgree_nil tparams t
    rw [erase_all_esubst_nil, show erase_all t = tps by rw [ht, htps]] at this
    exact this
  have hargs : TRLq (· = O.unguarded) P none (erase_all Ts) [x, y] [x', y'] := by
    rw [hTs, hF1]
    exact .cons (tr_eqTy_move hx hFe) (.cons (tr_eqTy_move hy hFe) .nil)
  dsimp only at hv
  rw [call_false_unguarded] at hv
  split at hv
  · rename_i r hr
    split at hv
    · cases hv
      obtain ⟨N, r', hrr, hN⟩ := tr_call (Ws := (· = O.unguarded)) (Os := O.unguarded) (Ot := O.unguarded) (l := none) hU leafOk_none hGT
        hfi t [] hargs (asksL_none hargs).1 (asksL_none hargs).2 hag _ hr
      rw [hB] at hrr
      have := tr_eq hrr (by simp [eqTy])
      subst this
      refine ⟨N, fun m hm => ?_⟩
      rw [hO.value_eq]
      simp only [hf]
      rw [call_false_unguarded, show call O.unguarded P true m f t [] [x', y'] = _ from hN m hm]
    · cases hv
  · cases hv
  · cases hv

end Inox.Joined
