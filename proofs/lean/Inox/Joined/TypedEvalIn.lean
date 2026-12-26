/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedEval
public import Inox.Joined.InterpAgree
public import Inox.Joined.ScalarShapes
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
# Evaluation in one program gives values of type-checked closures of another

`tcva_eval_at` with the values typed in a program `P` and evaluation in a program `Pe` that differs
from `P` only in its interpretations (`AlikeBut P Pe`): the closures of `TCVA A P` have bodies that
type check with the instances of `P` (`GTOk P`), whose uninterpreted functions have
interpretations whose bodies type check in `P`, while those of `Pe` needn't. What evaluation needs
of the interpretations of `Pe` is that their results, at arguments of the types of the instances,
are such values (`InterpsTypedAt`), up to the fuel of the evaluation, so that it may be proved by
induction on the fuel from `tcvIn_eval_at` itself, for interpretations whose bodies type check
with other instances.
-/

namespace Inox.Joined
open Inox.Semantics

/-- Evaluation in `Pe` with the fuel `n` gives type-checked expressions of `P`, in environments of
values of type-checked closures of `P`, such values of their types. -/
def TcvIn (A : Ask) (O : Oracle) (P Pe : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs Γ0 vs0, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys →
    ∀ v, eval O Pe true n (.Env tys vs) e = .Ok v → TCVA A P (erase T) v

/-- The interpretations of `Pe`, called up to the fuel `n` at arguments of values of type-checked
closures of `P` of the types of an instance of an uninterpreted function of `GT`, have such values
of its result type. -/
def InterpsTypedAt (A : Ask) (P : Program) (O : Oracle) (Pe : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) → ∀ tps0 tenv xs,
    erase_all (O.resolve_all tenv tps0) = tps → TCVLA A P (erase_all Ts) xs →
    ∀ m, m ≤ n → ∀ r, callInterp O Pe true m f tps0 tenv xs = .Ok r → TCVA A P (erase U) r

section
variable {A : Ask} {O : Oracle} {P Pe : Program}

/-- What `A` asks holds of the data values that evaluation makes, whose invariants it checks, of the
empty collections, and of the results of each operation on collections of which it holds. -/
class CollsIn (A : Ask) (O : Oracle) (P Pe : Program) : Prop where
  adt : ∀ {s : Id} {tps : List Ty} {c : Id} {xs : List Value} {Fs : List Ty},
    (∃ n E us, construct O Pe true n E c us xs = .Ok (.ADTV c tps xs)) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs → TCVLA A P (erase_all Fs) xs →
    (sortEq (pSs P) s = true → EqEv P s tps Fs) → A (.ADTType s tps) (.ADTV c tps xs)
  setNil : ∀ T t, A (.SetType T) (.SetV t [])
  setInsert : ∀ {T t : Ty} {n : Int} {xs ys : List Value} {v : Value}, (∀ x ∈ xs, TCVA A P T x) →
    A (.SetType T) (.SetV t xs) → TCVA A P T v → set_insert O Pe n xs v = .Ok ys →
      A (.SetType T) (.SetV t ys)
  setFilter : ∀ {T t : Ty} {n : Int} {xs ws ys : List Value} {keep : Bool}, (∀ x ∈ xs, TCVA A P T x) →
    A (.SetType T) (.SetV t xs) → set_filter O Pe n xs ws keep = .Ok ys → A (.SetType T) (.SetV t ys)
  bagNil : ∀ {T t : Ty}, eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true →
    A (.BagType T) (.BagV t [])
  bagSet : ∀ {T t : Ty} {n k : Int} {xs ys : List BagEntry} {v : Value},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) → A (.BagType T) (.BagV t xs) →
      TCVA A P T v → bag_set O Pe n xs v k = .Ok ys → A (.BagType T) (.BagV t ys)
  mapNil : ∀ K V k t d, A (.MapType K V) (.MapV k t [] d)
  mapPut : ∀ {K V k t : Ty} {n : Int} {xs ys : List MapEntry} {d x w : Value},
    (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x ∧ TCVA A P V w) →
      A (.MapType K V) (.MapV k t xs d) → TCVA A P K x → TCVA A P V w →
        map_put O Pe n xs x w = .Ok ys → A (.MapType K V) (.MapV k t ys d)
  mapWithout : ∀ {K V k t : Ty} {n : Int} {xs ys : List MapEntry} {ks : List Value} {d : Value},
    (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x ∧ TCVA A P V w) →
      A (.MapType K V) (.MapV k t xs d) → map_without O Pe n xs ks = .Ok ys →
        A (.MapType K V) (.MapV k t ys d)

section
variable [CollsIn A O P Pe] {n : Int}

theorem askIn_insert_all {T t : Ty} : ∀ {vs xs ys : List Value}, set_insert_all O Pe n xs vs = .Ok ys →
    (∀ x ∈ xs, TCVA A P T x) → A (.SetType T) (.SetV t xs) → (∀ v ∈ vs, TCVA A P T v) →
      A (.SetType T) (.SetV t ys)
  | [], _, _, h, _, ha, _ => by rw [set_insert_all] at h; cases h; exact ha
  | v :: vs, xs, ys, h, hx, ha, hv => by
    rw [set_insert_all] at h
    split at h
    · rename_i zs hz
      exact askIn_insert_all h (all_set_insert hz hx (hv v (.head _)))
        (CollsIn.setInsert hx ha (hv v (.head _)) hz) fun w hw => hv w (.tail _ hw)
    all_goals cases h

theorem askIn_bag_add_all {T t : Ty} : ∀ {xs acc ys : List BagEntry}, bag_add_all O Pe n acc xs = .Ok ys →
    (∀ v k, BagEntry.BagEntry v k ∈ acc → TCVA A P T v) → A (.BagType T) (.BagV t acc) →
    (∀ v k, BagEntry.BagEntry v k ∈ xs → TCVA A P T v) → A (.BagType T) (.BagV t ys)
  | [], _, _, h, _, ha, _ => by rw [bag_add_all] at h; cases h; exact ha
  | .BagEntry x k :: xs, acc, ys, h, hc, ha, hx => by
    rw [bag_add_all] at h
    split at h
    · split at h
      · rename_i zs hz
        exact askIn_bag_add_all h (all_bag_set_elems hz hc (hx x k (.head _)))
          (CollsIn.bagSet hc ha (hx x k (.head _)) hz) fun v j hm => hx v j (.tail _ hm)
      all_goals cases h
    all_goals cases h

theorem askIn_bag_merge {T t : Ty} {op : BagOp} {ws : List BagEntry} : ∀ {xs acc ys : List BagEntry},
    bag_merge O Pe n op acc xs ws = .Ok ys →
    (∀ v k, BagEntry.BagEntry v k ∈ acc → TCVA A P T v) → A (.BagType T) (.BagV t acc) →
    (∀ v k, BagEntry.BagEntry v k ∈ xs → TCVA A P T v) → A (.BagType T) (.BagV t ys)
  | [], _, _, h, _, ha, _ => by rw [bag_merge] at h; cases h; exact ha
  | .BagEntry x k :: xs, acc, ys, h, hc, ha, hx => by
    rw [bag_merge] at h
    split at h
    · split at h
      · rename_i zs hz
        exact askIn_bag_merge h (all_bag_set_elems hz hc (hx x k (.head _)))
          (CollsIn.bagSet hc ha (hx x k (.head _)) hz) fun v j hm => hx v j (.tail _ hm)
      all_goals cases h
    all_goals cases h

theorem askIn_map_take (hO : O.SoundRest) {K V k t : Ty} {d d' : Value} (hd : TCVA A P V d)
    {xs : List MapEntry} (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P V w) :
    ∀ {ks : List Value} {acc ys : List MapEntry}, map_take O Pe n acc ks xs d = .Ok ys →
      (∀ k ∈ ks, TCVA A P K k) →
      (∀ k w, MapEntry.MapEntry k w ∈ acc → TCVA A P K k ∧ TCVA A P V w) →
      A (.MapType K V) (.MapV k t acc d') → A (.MapType K V) (.MapV k t ys d')
  | [], _, _, h, _, _, ha => by rw [map_take] at h; cases h; exact ha
  | j :: ks, acc, ys, h, hk, hc, ha => by
    rw [map_take] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i zs hz
        have hw := all_map_get hO hd hv hx
        exact askIn_map_take hO hd hx h (fun j hj => hk j (.tail _ hj))
          (all_map_put_kv (p := fun k w => TCVA A P K k ∧ TCVA A P V w) hz hc ⟨hk j (.head _), hw⟩)
          (CollsIn.mapPut hc ha (hk j (.head _)) hw hz)
      all_goals cases h
    all_goals cases h

end

section
variable [EvalAdmits A P] {n : Int} (hpred : 0 < n → TcvIn A O P Pe (n - 1))
include hpred

/-- A closure of a type-checked body, applied to such values of the types of its parameters, has
such values of its result type. -/
theorem tcvIn_apply {Ts : List Ty} {U : Ty} {f : Value} (hf : TCVA A P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVLA A P Ts xs) {r : Value} (hr : apply O Pe true n f xs = .Ok r) :
    TCVA A P U r := by
  cases hf with
  | base h => simp [baseV] at h
  | clo GT hGT σ Γ hb hbd hval hag =>
    rename_i ps b tys vs _ hA
    have hA' := hA.out
    rw [apply] at hr
    split at hr
    · cases hr
    · split at hr
      · rename_i bs hbs
        exact hpred (by omega) GT hGT σ _ _ _ _ _ _ _ hb (EvalLams.apply hGT hb hbd hval hag hA')
          (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ (by simp [erase_all_len, Inox.Typing.param_ids_length',
              Inox.QEquiv.param_types_length]) hbs)
          (ctxV_bind (Ts := erase_all _) hval (by rwa [erase_all_erase_all]) hbs)
          (.bind (by simp [erase_all_len, Inox.Typing.param_ids_length',
              Inox.QEquiv.param_types_length]) hbs fun x hx hxb =>
            hbd x (by simp [occurs_free, hx, hxb])) hag r hr
      all_goals cases hr

/-- A call of an instance of `GT` on values of type-checked closures has such values. -/
theorem tcvIn_call (hAl : AlikeBut P Pe) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs : List Value}
    (hx : TCVLA A P (erase_all Ts) xs)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv))
    (htd : erase_all (Intended.resolveA tenv tps0) = tps)
    {r : Value} (hr : call O Pe true n g tps0 tenv xs = .Ok r) : TCVA A P (erase U) r := by
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [call] at hr
  split at hr
  · cases hr
  · obtain ⟨fs, cs, ss, is, is', eqs, x, rfl, rfl⟩ := alikeBut_cases hAl
    dsimp only at hr
    split at hr
    · rename_i fd hfd
      cases fd with
      | FunDef nm tparams params _ _ body =>
        dsimp only at hr
        split at hr
        · rename_i bs hbs
          obtain ⟨_, _, _, _, _, _, hl, hlen, ⟨-, -, hd, hlt⟩, hok⟩ := hGT.fn hmem hq1
          have hL := EvalLams.call (A := A) hGT q hmem _ hq1 _ _ _ _ _ _ hl
          cases hfd.symm.trans hl
          rw [hqe] at hok hlen hL
          have hE := ctxV_bind (ctxV_nil (vs := [])) hx hbs
          have hB := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
            fun x _ _ => by simp [ibVarTy, lookup_var]
          simp only [append_env_nil, List.append_nil] at hE hB
          have := hpred (by omega) GT hGT _ _ _ (erase U) _ _ [] _ hok (hL.root (.inr (tysOk_bind hlt (by rw [hq2]; exact htd) hd))) rooted_self hE hB
            (tyAgree_zip_erase (by rw [hq2]; exact hag tparams)) r hr
          rwa [erase_erase] at this
        all_goals cases hr
    all_goals cases hr


end

theorem tcvIn_list {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {env : Env}
    {n : Int} : ∀ {es : List Expr} {Ts : List Ty}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T → ∀ v, eval O Pe true n env a = .Ok v →
      TCVA A P (erase T) v) →
    ∀ {vs : List Value}, eval_list O Pe true n env es = .Ok vs → TCVLA A P (erase_all Ts) vs
  | [], Ts, h, _, v, hv => by
    rw [tcL] at h; cases h
    rw [eval_list] at hv; cases hv
    exact .nil
  | a :: rest, Ts, h, IH, v, hv => by
    rw [tcL] at h
    split at h
    · rename_i T Us hT hUs
      cases h
      rw [eval_list] at hv
      split at hv
      · rename_i w hw
        split at hv
        · rename_i ws hws
          cases hv
          exact .cons (IH a (.head _) T hT w hw) (tcvIn_list hUs (fun b hb => IH b (.tail _ hb)) hws)
        all_goals cases hv
      all_goals cases hv
    · cases h

theorem tcvIn_bag_entries [CollsIn A O P Pe] {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {env : Env} {n : Int} {T t : Ty} : ∀ {es : List ExprPair} {acc ys : List BagEntry},
    eval_bag_entries O Pe true n env acc es = .Ok ys →
    (∀ x k, BagEntry.BagEntry x k ∈ acc → TCVA A P (erase T) x) →
    A (.BagType (erase T)) (.BagV t acc) →
    tcP (pCs P) (pSs P) GT σ Γ T .IntegerType es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O Pe true n env a = .Ok v →
        TCVA A P (erase U) v) →
    (∀ x k, BagEntry.BagEntry x k ∈ ys → TCVA A P (erase T) x) ∧
      A (.BagType (erase T)) (.BagV t ys)
  | [], _, _, hv, ha, hA, _, _ => by rw [eval_bag_entries] at hv; cases hv; exact ⟨ha, hA⟩
  | .ExprPair k c :: rest, acc, ys, hv, ha, hA, hP, h => by
    obtain ⟨hk, -, hr⟩ := tcP_cons hP
    rw [eval_bag_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · split at hv
        · rename_i acc2 hacc
          have hw := h k c (.head _) k (.head _) _ hk w hw
          exact tcvIn_bag_entries hv (all_bag_set_elems hacc ha hw) (CollsIn.bagSet ha hA hw hacc) hr
            fun k' c' hm => h k' c' (.tail _ hm)
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

theorem tcvIn_map_entries [CollsIn A O P Pe] {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {env : Env} {n : Int} {K V kt vt : Ty} {d : Value} : ∀ {es : List ExprPair} {acc ys : List MapEntry},
    eval_map_entries O Pe true n env acc es = .Ok ys →
    (∀ k w, MapEntry.MapEntry k w ∈ acc → TCVA A P (erase K) k ∧ TCVA A P (erase V) w) →
    A (.MapType (erase K) (erase V)) (.MapV kt vt acc d) →
    tcP (pCs P) (pSs P) GT σ Γ K V es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U → ∀ v, eval O Pe true n env a = .Ok v →
        TCVA A P (erase U) v) →
    (∀ k w, MapEntry.MapEntry k w ∈ ys → TCVA A P (erase K) k ∧ TCVA A P (erase V) w) ∧
      A (.MapType (erase K) (erase V)) (.MapV kt vt ys d)
  | [], _, _, hv, ha, hA, _, _ => by rw [eval_map_entries] at hv; cases hv; exact ⟨ha, hA⟩
  | .ExprPair k c :: rest, acc, ys, hv, ha, hA, hP, h => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_map_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i u hu
        split at hv
        · rename_i acc2 hacc
          have hw := h k c (.head _) k (.head _) _ hk w hw
          have hu := h k c (.head _) c (.tail _ (.head _)) _ hc u hu
          exact tcvIn_map_entries hv (all_map_put_kv
              (p := fun k w => TCVA A P (erase K) k ∧ TCVA A P (erase V) w) hacc ha ⟨hw, hu⟩)
            (CollsIn.mapPut ha hA hw hu hacc) hr fun k' c' hm => h k' c' (.tail _ hm)
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

section
variable [EvalAdmits A P] [CollsIn A O P Pe] (hO : O.SoundRest) (hAl : AlikeBut P Pe)
  {n : Int} (hI : InterpsTypedAt A P O Pe n)
  (hpred : 0 < n → TcvIn A O P Pe (n - 1))
  {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hO hAl hI hpred hGT

theorem tcvIn_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ σ Γ T tys vs Γ0 vs0,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs →
    CtxVA A P Γ vs → CtxBound Γ vs e →
    TyAgree σ tys →
    ∀ v, eval O Pe true n (.Env tys vs) e = .Ok v → TCVA A P (erase T) v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs σ Γ T tys vs Γ0 vs0 hok hL hR hE hB hag v hv
    have hok0 := hok
    have hsz0 := hs
    have IH : ∀ a U, sizeOf a < s → tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O Pe true n (.Env tys vs) a = .Ok v →
        (_ : ∀ x, occurs_free x a = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → (_ : a ∈ valKids e := by simp [valKids]) →
          TCVA A P (erase U) v :=
      fun a U ha hoka v hv hf hk => ih a ha σ Γ U tys vs Γ0 vs0 hoka (hL.kid hk) hR hE (fun x hx => hB x (hf x hx)) hag v hv
    have IHL : ∀ es : List Expr, sizeOf es < s →
        (_ : ∀ x, occurs_free_exprs x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) →
        (_ : ∀ a ∈ es, a ∈ valKids e := by intro a ha; simp [valKids, ha]) → ∀ a ∈ es, ∀ U,
        tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O Pe true n (.Env tys vs) a = .Ok v → TCVA A P (erase U) v :=
      fun es hes hf hk a ha U hU v hv => IH a U (by have := List.sizeOf_lt_of_mem ha; omega) hU v hv
        (fun x hx => hf x (occurs_free_exprs_of_mem hx ha)) (hk a ha)
    have IHP : ∀ es : List ExprPair, sizeOf es < s →
        (_ : ∀ x, occurs_free_entries x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) →
        (_ : ∀ a ∈ es.flatMap (fun | .ExprPair a b => [a, b]), a ∈ valKids e := by
          intro a ha; simp only [valKids]; first | exact ha | exact .tail _ ha) →
        ∀ k c, ExprPair.ExprPair k c ∈ es →
        ∀ a ∈ [k, c], ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ∀ v, eval O Pe true n (.Env tys vs) a = .Ok v → TCVA A P (erase U) v := by
      intro es hes hf hk k c hm a ha U hU v hv
      have hk := hk a (mem_pairs hm ha)
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact IH _ U (by omega) hU v hv (fun x hx => hf x (occurs_free_entries_of_mem (.inl hx) hm)) hk
      · exact IH _ U (by omega) hU v hv (fun x hx => hf x (occurs_free_entries_of_mem (.inr hx) hm)) hk
    cases e <;> (simp at hs) <;> simp only [tcE] at hok
    case Variable x =>
      obtain ⟨T, hok', rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [erase_erase]
      rw [eval] at hv
      exact hE x T v hok' hv
    case Let y a b =>
      split at hok
      · rename_i U hU
        rw [eval] at hv
        split at hv
        · rename_i w hw
          simp only [env_bind] at hv
          have hw' := ih a (by omega) σ Γ U tys vs Γ0 vs0 hU (fun Δ ps b hm => hL Δ ps b (.letA hm)) hR hE
              (fun x hx => hB x (by simp [occurs_free, hx])) hag w hw
          exact ih b (by omega) σ _ T tys _ Γ0 vs0 hok (fun Δ ps b hm => hL Δ ps b (.letV hU hm))
            (hR.cons y U w) (ctxV_cons hE y hw')
            (.cons (fun x hxy hx => hB x (by simp [occurs_free, hxy, hx])) U w) hag v hv
        all_goals cases hv
      · cases hok
    case IfExpr c t f =>
      split at hok
      · rw [eval] at hv
        have errv : ∀ x, isError x = true → eval O Pe true n (.Env tys vs) x = .Ok v → False :=
          fun x hx h => by cases x <;> simp [isError] at hx; rw [eval] at h; cases h
        split at hv
        · rename_i b hb
          split at hok
          · rename_i hte
            split at hv
            · exact (errv t hte hv).elim
            · exact IH f T (by omega) hok v hv
          · split at hok
            · rename_i hfe
              split at hv
              · exact IH t T (by omega) hok v hv
              · exact (errv f hfe hv).elim
            · split at hok
              · rename_i T1 U1 ht hf
                split at hok
                · rename_i hTU
                  cases hok
                  have hUT := ebeq_sound hTU
                  subst hUT
                  split at hv
                  · exact IH t _ (by omega) ht v hv
                  · exact IH f _ (by omega) hf v hv
                · cases hok
              · cases hok
        all_goals cases hv
      · cases hok
    case Assume a b =>
      split at hok
      · rw [eval] at hv
        split at hv
        · split at hv
          · exact IH b _ (by omega) hok v hv
          · cases hv
        all_goals cases hv
      · cases hok
    case PropAssume p b =>
      split at hok
      · rw [eval] at hv
        simp only [dite_true] at hv
        split at hv
        · exact IH b _ (by omega) hok v hv
        · split at hv <;> cases hv
      · cases hok
    case ADTSelector a sel =>
      split at hok
      · rename_i s0 tps0 hT
        rw [eval] at hv
        split at hv
        · rename_i w hw
          obtain ⟨c0, xs, Fs, rfl, hF, hx⟩ := tcv_adt (IH a _ (by omega) hT w hw)
          obtain ⟨fs, cs, ss, is, is', eqs, x, rfl, rfl⟩ := alikeBut_cases hAl
          simp only [ctorTys, pCs, pSs] at hF
          dsimp only at hv
          split at hv
          · rename_i k hk
            cases k with
            | Constructor a' s' fl =>
              dsimp only at hv
              rw [hk] at hF
              cases hsrt : lookup_sort ss s0 with
              | Ok srt =>
                obtain ⟨nm, tparams, inv, eqf⟩ := srt
                simp only [hsrt] at hF
                split at hF
                · rename_i hss
                  simp only [Bool.and_eq_true, beq_iff_eq] at hss
                  replace hss := hss.1
                  cases hF
                  have hk' := hk
                  rw [hss] at hk'
                  simp only [pCs, pSs] at hok
                  obtain ⟨T0, hp, huv⟩ := tcv_select (fs := fl) hx (erase_all_map _ _) hv
                  obtain ⟨nm', tparams', inv', eqf', hs', hT0⟩ :=
                    selTy_ctor hok (lookup_ctor_mem' hk') hp
                  rw [hsrt] at hs'
                  cases hs'
                  rw [← erase_esubst_zip] at huv
                  rw [← hT0, erase_erase]
                  exact huv
                · cases hF
              | Stuck => simp [hsrt] at hF
              | OutOfFuel => simp [hsrt] at hF
          all_goals cases hv
        all_goals cases hv
      · cases hok
    case Tuple es =>
      obtain ⟨Ts, hTs, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv
      split at hv
      · rename_i xs hxs
        cases hv
        exact .tuple (tcvIn_list hTs (IHL es (by omega)) hxs)
      all_goals cases hv
    case TupleSelect t i =>
      split at hok
      · rename_i Ts hT
        split at hok
        · rename_i hi
          rw [eval] at hv
          split at hv
          · rename_i w hw
            obtain ⟨xs, rfl, hx⟩ := tcv_tuple (IH t _ (by omega) hT w hw)
            exact tcvl_nth hx hi (by rw [erase_all_getElem?, hok]; rfl) hv
          all_goals cases hv
        · cases hok
      · cases hok
    case Lambda ps b =>
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv; cases hv
      simp only [capture, erase, erase_all_erase_all]
      have h := hL.at .lam hU hag hB.trim (ctxV_trim hE (.Lambda ps b))
        (hR.at fun x hx => Inox.Canon.lookup_sort_trim hx vs)
      exact .clo (hA := ⟨h⟩) GT hGT σ Γ hU
        hB.trim (ctxV_trim hE (.Lambda ps b)) hag

    case Application f args =>
      split at hok
      · rename_i Ts U As hf hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [eval] at hv
          split at hv
          · rename_i fv hfv
            split at hv
            · rename_i xs hxs
              exact tcvIn_apply hpred (IH f _ (by omega) hf fv hfv)
                (tcvIn_list hAs (IHL args (by omega)) hxs) hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case FunctionInvocation g tps args =>
      split at hok
      · rename_i Ts U As hg hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [erase_erase]
          rw [eval] at hv
          split at hv
          · rename_i xs hxs
            have hx := tcvIn_list hAs (IHL args (by omega)) hxs
            rw [erase_all_erase_all] at hx
            simp only [env_types] at hv
            exact tcvIn_call hpred hAl hGT hg tps tys hx (fun tparams => tyAgree_bind hag tparams tps)
              (tyAgree_map hag tps) hv
          all_goals cases hv
        · cases hok
      · cases hok
    case UninterpretedCall f tps args =>
      split at hok
      · rename_i Ts U As hg hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := ebeqs_sound hsame
          subst hAT
          rw [erase_erase]
          rw [eval_uninterpreted] at hv
          split at hv
          · rename_i xs hxs
            have hx := tcvIn_list hAs (IHL args (by omega)) hxs
            rw [erase_all_erase_all] at hx
            simp only [env_types] at hv
            exact hI GT hGT _ _ _ _ hg tps tys _
              (by rw [construct_tags hO hag, erase_all_erase_all]) hx n (Int.le_refl n) _ hv
          all_goals cases hv
        · cases hok
      · cases hok
    case ADT c tps args =>
      split at hok
      · rename_i s0 hs0
        split at hok
        · rename_i Fs As hF hAs
          split at hok
          · rename_i hc
            cases hok
            simp only [Bool.and_eq_true] at hc
            have hAF := ebeqs_sound hc.1.2
            subst hAF
            rw [eval] at hv
            split at hv
            · rename_i xs hxs
              have hx := tcvIn_list hAs (IHL args (by omega)) hxs
              rw [erase_all_erase_all] at hx
              have hval : v = .ADTV c (erase_all (O.resolve_all tys tps)) xs := by
                obtain ⟨fs, cs, ss, is, is', eqs, x, rfl, rfl⟩ := alikeBut_cases hAl
                rw [construct] at hv
                simp only [env_types] at hv
                repeat' split at hv
                all_goals first | (cases hv; done) | (cases hv; rfl)
              subst hval
              have hmk : ∃ n E us, construct O Pe true n E c us xs =
                  .Ok (.ADTV c (erase_all (O.resolve_all tys tps)) xs) := ⟨n, _, tps, hv⟩
              rw [construct_tags hO hag tps, erase_all_erase_all] at hmk
              obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
              rw [erase]
              have heq : sortEq (pSs P) s0 = true → EqEv P s0 _ Fs' := fun hs => by
                have hce := hc.2
                simp only [Bool.or_eq_true, Bool.not_eq_true'] at hce
                exact (eqEv_erase he.symm).mp ⟨hce.resolve_left (by simp [hs]), GT, hGT, hc.1.1.2⟩
              rw [construct_tags hO hag tps, erase_all_erase_all]
              rw [erase_all_erase_all] at hF'
              exact .adt (hA := ⟨CollsIn.adt hmk hF' (he ▸ hx) heq⟩) hF' (he ▸ hx) heq rfl
            all_goals cases hv
          · cases hok
        · cases hok
      · cases hok
    case FiniteSet es base =>
      split at hok
      · rename_i As hAs
        split at hok
        · rename_i hall
          cases hok
          rw [eval] at hv
          split at hv
          · rename_i xs hxs
            split at hv
            · rename_i zs hzs
              cases hv
              have hx := tcvl_all (tcvIn_list hAs (IHL es (by omega)) hxs) hall
              exact .set (hA := ⟨askIn_insert_all hzs (fun _ h => by cases h) (CollsIn.setNil O P Pe _ _) hx⟩)
                (tcve_iff.2 (all_set_insert_all hzs (fun _ h => by cases h) hx))
                (storedOk_iff.2 ⟨resolve_tag hO hag _, set_insert_all_pd hO rfl hzs⟩)
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case SetAdd a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, hok, hA⟩ := tcva_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i w hw
              split at hv
              · rename_i zs hzs
                cases hv
                have hw := IH b _ (by omega) hb w hw
                exact .set (hA := ⟨CollsIn.setInsert hx hA hw hzs⟩) (tcve_iff.2 (all_set_insert hzs hx hw))
                  (storedOk_of hok (set_insert_pd hO (storedOk_iff.1 hok).2 hzs))
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case SetUnion a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, hok, hA⟩ := tcva_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i w hw
              obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set (IH b _ (by omega) hb w (eval_set_ok hw))
              split at hv
              · rename_i zs hzs
                cases hv
                exact .set (hA := ⟨askIn_insert_all hzs hx hA hy⟩) (tcve_iff.2 (all_set_insert_all hzs hx hy))
                  (storedOk_of hok (set_insert_all_pd hO (storedOk_iff.1 hok).2 hzs))
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case SetIntersection a b | SetDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · cases hok
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, hok, hA⟩ := tcva_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · split at hv
              · rename_i zs hzs
                cases hv
                exact .set (hA := ⟨CollsIn.setFilter hx hA hzs⟩) (tcve_iff.2 (all_set_filter hzs hx))
                  (storedOk_of hok (set_filter_pd (storedOk_iff.1 hok).2 hzs))
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case FiniteBag es base =>
      split at hok
      · rename_i hP
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i zs hzs
          cases hv
          have h := tcvIn_bag_entries (t := O.resolve tys base) hzs (fun _ _ h => by cases h)
            (CollsIn.bagNil O Pe (by simpa only [erase_erase] using (Bool.and_eq_true _ _ ▸ hP).1))
            (Bool.and_eq_true _ _ ▸ hP).2 (IHP es (by omega))
          exact .bag (hA := ⟨h.2⟩) (tcvba_iff.2 h.1) (resolve_tag hO hag _)
        all_goals cases hv
      · cases hok
    case BagAdd a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound (Bool.and_eq_true _ _ ▸ hUT).1; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, ht, hA⟩ := tcva_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · rename_i w hw
              split at hv
              · split at hv
                · rename_i zs hzs
                  cases hv
                  have hw := IH b _ (by omega) hb w hw
                  exact .bag (hA := ⟨CollsIn.bagSet hx hA hw hzs⟩) (tcvba_iff.2 (all_bag_set_elems hzs hx hw)) ht
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case BagUnion a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := ebeq_sound (Bool.and_eq_true _ _ ▸ hUT).1; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, ht, hA⟩ := tcva_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · rename_i w hw
              obtain ⟨t', ys, rfl, hy, -⟩ := tcva_bag (IH b _ (by omega) hb w (eval_bag_ok hw))
              split at hv
              · rename_i zs hzs
                cases hv
                exact .bag (hA := ⟨askIn_bag_add_all hzs hx hA hy⟩) (tcvba_iff.2 (all_bag_add_all hzs hx hy)) ht
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case BagIntersection a b | BagDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          have hT := eqTy_erase (Bool.and_eq_true _ _ ▸ hUT).2
          cases hok
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, xs, rfl, hx, ht, hA⟩ := tcva_bag (IH a _ (by omega) ha u (eval_bag_ok hu))
            split at hv
            · split at hv
              · rename_i zs hzs
                cases hv
                exact .bag (hA := ⟨askIn_bag_merge hzs (fun _ _ h => by cases h) (CollsIn.bagNil O Pe (by rwa [erase_erase])) hx⟩)
                  (tcvba_iff.2 (all_bag_merge hzs (fun _ _ h => by cases h) hx)) ht
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case FiniteMap es d kt vt =>
      split at hok
      · rename_i V' hd
        split at hok
        · rename_i hP
          cases hok
          simp only [Bool.and_eq_true] at hP
          have := ebeq_sound hP.1.2; subst this
          rw [eval] at hv
          split at hv
          · rename_i zs hzs
            split at hv
            · rename_i w hw
              cases hv
              have h := tcvIn_map_entries (kt := O.resolve tys kt) (vt := O.resolve tys vt) (d := w) hzs
                (fun _ _ h => by cases h) (CollsIn.mapNil O P Pe _ _ _ _ _) hP.1.1
                (IHP es (by omega))
              exact .map (hA := ⟨h.2⟩) (tcvm_iff.2 h.1) (IH d _ (by omega) hd w hw)
                ⟨storedOk_iff.2 ⟨resolve_tag hO hag _, eval_map_entries_pd hO rfl hzs⟩,
                  resolve_tag hO hag _⟩
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapApply a b =>
      split at hok
      · rename_i K V K' ha hb
        split at hok
        · cases hok
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨k, t, xs, d, rfl, hx, hd, hok⟩ := tcv_map (IH a _ (by omega) ha u hu)
            split at hv
            · exact all_map_get hO hd hv fun k w hm => (hx k w hm).2
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapUpdated a b c =>
      split at hok
      · rename_i K V K' V' ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          have h1 := ebeq_sound hKV.1.1; subst h1
          have h2 := ebeq_sound hKV.1.2; subst h2
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨k, t, xs, d, rfl, hx, hd, hok, hA⟩ := tcva_map (IH a _ (by omega) ha u hu)
            split at hv
            · rename_i k' hk'
              split at hv
              · rename_i w hw
                dsimp only at hv
                split at hv
                · rename_i zs hzs
                  cases hv
                  have hk' := IH b _ (by omega) hb k' hk'
                  have hw := IH c _ (by omega) hc w hw
                  exact .map (hA := ⟨CollsIn.mapPut hx hA hk' hw hzs⟩) (tcvm_iff.2 (all_map_put_kv
                    (p := fun k w => TCVA A P _ k ∧ TCVA A P _ w) hzs hx ⟨hk', hw⟩)) hd
                    ⟨storedOk_of hok.1 (map_put_pd hO (storedOk_iff.1 hok.1).2 hzs), hok.2⟩
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapMerge a b c =>
      split at hok
      · rename_i K0 K V K2 V2 ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          obtain ⟨⟨⟨hK0, hK2⟩, hV2⟩, -⟩ := hKV
          have h1 := ebeq_sound hK0; subst h1
          have h2 := ebeq_sound hK2; subst h2
          have h3 := ebeq_sound hV2; subst h3
          rw [eval] at hv
          split at hv
          · rename_i u hu
            obtain ⟨t, ks, rfl, hks, -⟩ := tcv_set (IH a _ (by omega) ha u (eval_set_ok hu))
            split at hv
            · rename_i m1 hm1
              obtain ⟨_, _, xs, d1, rfl, hx, hd1, -⟩ := tcv_map (IH b _ (by omega) hb m1 hm1)
              split at hv
              · rename_i m2 hm2
                obtain ⟨_, _, ys, d2, rfl, hy, hd2, hok, hA⟩ := tcva_map (IH c _ (by omega) hc m2 hm2)
                dsimp only at hv
                split at hv
                · rename_i rest hrest
                  split at hv
                  · rename_i zs hzs
                    cases hv
                    have hr := all_map_without_kv (p := fun k w => TCVA A P _ k ∧ TCVA A P _ w) hrest hy
                    exact .map (hA := ⟨askIn_map_take hO hd1 (fun k w hm => (hx k w hm).2) hzs hks hr
                        (CollsIn.mapWithout hy hA hrest)⟩)
                      (tcvm_iff.2 (all_map_take hO hd1 (fun k w hm => (hx k w hm).2) hzs hks hr)) hd2
                      ⟨storedOk_of hok.1 (map_take_pd hO (map_without_pd (storedOk_iff.1 hok.1).2 hrest) hzs),
                        hok.2⟩
                  all_goals cases hv
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case PropAnd | PropOr | PropImplies | PropNot | PropEquals | PropIf | Forall | ExtEquals |
        ExtElementOfSet | ExtSubsetOf =>
      split at hok
      · rename_i he
        cases hok; rw [eval] at hv; cases hv
        exact tcv_prop hE hB he tys
      · cases hok
    all_goals exact scalarStepIn hO GT σ Γ _ T tys vs n v hok0 rfl (fun a ha U w hU hw =>
      IH a U (by have := sizeOf_valKid ha; omega) hU w hw (fun x hx => kid_occurs ha hx) ha) hv
end

theorem InterpsTypedAt.mono {A : Ask} {P : Program} {O : Oracle} {Pe : Program} {m n : Int}
    (h : InterpsTypedAt A P O Pe n) (hmn : m ≤ n) : InterpsTypedAt A P O Pe m :=
  fun GT hGT f tps Ts U hg tps0 tenv xs ht hx k hk r hr =>
    h GT hGT f tps Ts U hg tps0 tenv xs ht hx k (Int.le_trans hk hmn) r hr

theorem tcvIn_eval_k [EvalAdmits A P] [CollsIn A O P Pe] (hO : O.SoundRest) (hAl : AlikeBut P Pe)
    :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → InterpsTypedAt A P O Pe n → TcvIn A O P Pe n
  | 0, _, _, hI => fun _ hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag =>
      tcvIn_step_s hO hAl hI (fun h => absurd h (by omega))
        hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs Γ0 vs0 hok hL hR hE hB hag
  | k + 1, n, _, hI => fun _ hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag =>
      tcvIn_step_s hO hAl hI
        (fun _ => tcvIn_eval_k hO hAl k (n - 1) (by omega) (hI.mono (by omega)))
        hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs Γ0 vs0 hok hL hR hE hB hag

/-- **Evaluation in `Pe` gives values of type-checked closures of `P`.** A type-checked expression
of `P`, in an environment of such values, has, where evaluation in `Pe` with the fuel `n` gives it
a value, such a value of its type, where the interpretations of `Pe` have such values up to the
fuel `n`. -/
theorem tcvIn_eval_at [EvalAdmits A P] [CollsIn A O P Pe] (hO : O.SoundRest) (hAl : AlikeBut P Pe)
    (n : Int) (hI : InterpsTypedAt A P O Pe n) : TcvIn A O P Pe n :=
  tcvIn_eval_k hO hAl _ n (Nat.le_refl _) hI

/-- `InterpsTypedAt` at every fuel, where the bodies of the interpretations of `Pe` that the
instances of uninterpreted functions call type check, with other instances, at the types of these
instances, by induction on the fuel. -/
theorem interpsTypedAt_of_bodies [EvalAdmits A P] [CollsIn A O P Pe] (hO : O.SoundRest)
    (hAl : AlikeBut P Pe) 
    (hB : ∀ GT, GTOk P GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
      ∀ f' us ps pts r body, lookup_interpretation (pIs Pe) f tps =
        .Ok (.Interpretation f' us ps pts r body) →
      ∃ GT', GTOk P GT' ∧ ps.length = Ts.length ∧
        tcE (pCs P) (pSs P) GT' [] (ps.zip (erase_all Ts)) body = some (erase U) ∧
        LamsOk A P GT' [] (ps.zip (erase_all Ts)) body) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → InterpsTypedAt A P O Pe n := by
  intro k
  induction k with
  | zero =>
    intro n hn GT hGT f tps Ts U hg tps0 tenv xs ht hx m hm r hr
    rw [callInterp] at hr
    split at hr
    · cases hr
    · omega
  | succ k ih =>
    intro n hn GT hGT f tps Ts U hg tps0 tenv xs ht hx m hm r hr
    rw [callInterp] at hr
    split at hr
    · cases hr
    · obtain ⟨fs, cs, ss, is, is', eqs, x, rfl, rfl⟩ := alikeBut_cases hAl
      dsimp only at hr
      split at hr
      · rename_i f' us params pts r0 body hfd
        split at hr
        · rename_i bs hbs
          rw [ht] at hfd
          obtain ⟨GT', hGT', hlen, hok, hL⟩ := hB GT hGT f tps Ts U hg _ _ _ _ _ _ hfd
          have hE := ctxV_bind (Ts := erase_all Ts) (ctxV_nil (vs := [])) (by rwa [erase_all_erase_all]) hbs
          have hBd := CtxBound.bind (Γ := []) (vs := []) (b := body) (Ts := erase_all Ts)
            (by rw [erase_all_len]; exact hlen) hbs
            fun x _ _ => by simp [ibVarTy, lookup_var]
          simp only [append_env_nil, List.append_nil] at hE hBd
          have := tcvIn_eval_at hO hAl (m - 1)
            (ih (m - 1) (by omega)) GT' hGT' _ _ _ (erase U) _ _ [] _ hok
            (hL.root (.inr tysOk_nil)) rooted_self hE hBd tyAgree_nil r hr
          rwa [erase_erase] at this
        all_goals cases hr
      all_goals cases hr

/-- What `A` asks of data and collections holds where it asks nothing. -/
instance {O' : Oracle} : CollsIn (.none O') O P Pe where
  adt _ _ _ _ := trivial
  setNil _ _ := trivial
  setInsert _ _ _ _ := trivial
  setFilter _ _ _ := trivial
  bagNil _ := trivial
  bagSet _ _ _ _ := trivial
  mapNil _ _ _ _ _ := trivial
  mapPut _ _ _ _ _ := trivial
  mapWithout _ _ _ := trivial

/-- `CollsOk` is `CollsIn` in one program. -/
instance [h : CollsOk A O P] : CollsIn A O P P :=
  ⟨h.adt, h.setNil, h.setInsert, h.setFilter, h.bagNil, h.bagSet, h.mapNil, h.mapPut, h.mapWithout⟩

end

section
variable {A : Ask} {Q : Expr → Prop} {O O' : Oracle} {P0 P P' : Program}

/-- What evaluation in `P` gives is typed in `P0`. -/
theorem typedBy_in [EvalAdmits A P0] [CollsIn A O P0 P] (hO : O.SoundRest) (hP : AlikeBut P0 P)
    (hIT : ∀ n, InterpsTypedAt A P0 O P n) :
    TypedBy A P0 O P O' P' :=
  fun n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv _ =>
    tcvIn_eval_at hO hP n (hIT n) GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv

/-- What evaluation in `P'` gives, where evaluation in `P` eventually gives it too, is typed in
`P0`. -/
theorem typedBy_back [EvalAdmits A P0] [CollsIn A O P0 P] (hO : O.SoundRest) (hP : AlikeBut P0 P)
    (hIT : ∀ n, InterpsTypedAt A P0 O P n) :
    TypedBy A P0 O' P' O P :=
  fun _ GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v _ hv =>
    let ⟨N, hN⟩ := hv
    tcvIn_eval_at hO hP N (hIT N) GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v
      (hN N (Int.le_refl _))

/-- **Evaluation agrees across interpretations, with values typed in a third program.**
`eval_interps_iff` where the values are typed in `P0`, whose interpretations' bodies type check,
and evaluation is in `P` and `P'`, which differ from `P0` only in their interpretations, whose
results in `P` are typed in `P0` (`InterpsTypedAt`). -/
theorem eval_interps_iff_in [EvalAdmits A P0] [DataFree A] [CollsIn A O P0 P] (hO : O.SoundRest)
    (hO' : O'.SoundRest) (hP : AlikeBut P0 P) (hP' : AlikeBut P0 P') 
    (hIT : ∀ n, InterpsTypedAt A P0 O P n) (hops : OpsAgree A P0 Q O P O' P')
    (hops' : OpsAgree A P0 Q O' P' O P) (hI : InterpsAgree A P0 O P O' P')
    (hI' : InterpsAgree A P0 O' P' O P) (hQ : AsmsIn A P0 Q)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) {σ Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} {tys : List TypeBinding} {vs vs0 : List Binding} {Γ0 : List (Id × Ty)}
    (hok : tcE (pCs P0) (pSs P0) GT σ Γ e = some T) (hL : LamsAt A P0 GT σ Γ0 tys vs0 Γ e)
    (hR : Rooted Γ0 vs0 Γ vs) (hE : CtxVA A P0 Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) (he : AsmsOk Q e) (r : Result Value) (hr : r ≠ .OutOfFuel) :
    (∃ n, eval O P true n (.Env tys vs) e = r) ↔ ∃ n, eval O' P' true n (.Env tys vs) e = r := by
  constructor
  · rintro ⟨n, rfl⟩
    exact (evAgree hO hP hP' hops hI hQ (typedBy_in hO hP hIT) n GT hGT σ Γ e T tys vs Γ0 vs0
      hok hL hR hE hB hag he hr).exists
  · rintro ⟨n, rfl⟩
    exact (evAgree hO' hP' hP hops' hI' hQ (typedBy_back hO hP hIT) n GT hGT σ Γ e T tys vs
      Γ0 vs0 hok hL hR hE hB hag he hr).exists

/-- **Evaluation agrees across interpretations, with values typed in a third program, where the
questions and the interpretations agree from agreement below.** `eval_interps_iff_in` where the
comparisons of values, as the equalities of sorts call functions without the guard, agree by the
agreement of unguarded evaluation below their fuel, with values typed in `Pu` (`AgreeSteps`). -/
theorem eval_interps_iff_steps {Pu : Program} [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    [CollsIn A O P0 P] [CollsIn A O.unguarded Pu P] (hO : O.SoundRest) (hO' : O'.SoundRest)
    (hP : AlikeBut P0 P) (hP' : AlikeBut P0 P') (hu : AlikeBut Pu P) (hu' : AlikeBut Pu P')
    
    (hIT : ∀ n, InterpsTypedAt A P0 O P n) (hITU : ∀ n, InterpsTypedAt A Pu O.unguarded P n)
    (H : AgreeSteps A P0 Pu Q O P O' P') (H' : AgreeSteps A P0 Pu Q O' P' O P) (hQ : AsmsIn A P0 Q)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) {σ Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} {tys : List TypeBinding} {vs vs0 : List Binding} {Γ0 : List (Id × Ty)}
    (hok : tcE (pCs P0) (pSs P0) GT σ Γ e = some T) (hL : LamsAt A P0 GT σ Γ0 tys vs0 Γ e)
    (hR : Rooted Γ0 vs0 Γ vs) (hE : CtxVA A P0 Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) (he : AsmsOk Q e) (r : Result Value) (hr : r ≠ .OutOfFuel) :
    (∃ n, eval O P true n (.Env tys vs) e = r) ↔ ∃ n, eval O' P' true n (.Env tys vs) e = r := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ((evAgree_steps hO hP hP' hu hu' H hQ (typedBy_in hO hP hIT)
      (typedBy_in hO.unguarded hu hITU) n).1 GT hGT σ Γ e T tys vs Γ0 vs0
      hok hL hR hE hB hag he hr).exists
  · rintro ⟨n, rfl⟩
    exact ((evAgree_steps hO' hP' hP hu' hu H' hQ (typedBy_back hO hP hIT)
      (typedBy_back hO.unguarded hu hITU) n).1 GT hGT σ Γ e T tys vs
      Γ0 vs0 hok hL hR hE hB hag he hr).exists

end

end Inox.Joined
