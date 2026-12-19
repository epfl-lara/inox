/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Sound
import Inox.FSound
import Inox.Truth

/-!
# The functions whose calls give values

The calls of the functions that `totalFns` accepts, such as the typing functions of the datatypes
with refined type arguments, give values at every value of the type of their parameter
(`total_call`): their bodies give values wherever their parameter has one (`totR_eval`), given
that the calls at the fields of the parameter do, by induction on the size of the value. Their
calls are then among those whose guards imply that they give values (`inv_totalCalls`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Total

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem noRealB_sound {T : Ty} (h : noRealB T = true) : NoReal T := by
  cases T <;> simp_all [noRealB, NoReal]

theorem realFree_of {D : List Data} (h : realFreeB D = true) : RealFree D := by
  intro d hd c hc f hf
  simp only [realFreeB, List.all_eq_true] at h
  exact noRealB_sound (h d hd c hc f hf)

theorem ev_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {r : Value}
    (h : feval G O P n env e = .Ok r) : feval G O P m env e = .Ok r :=
  (feval_mono_all hO hnm e env).ok h

theorem select_field_get : ∀ (fs : List (Id × Ty)) (vs : List Value) (j : Nat) (x : Id) (T : Ty)
    (w : Value), (fs.map Prod.fst).Nodup → fs.length = vs.length → fs[j]? = some (x, T) →
    vs[j]? = some w → select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok w
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | (y, U) :: fs, v :: vs, 0, x, T, w, _, _, hf, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf hv
    obtain ⟨rfl, rfl⟩ := hf
    subst hv
    simp [select_field]
  | (y, U) :: fs, v :: vs, j + 1, x, T, w, hnd, hl, hf, hv => by
    simp only [List.getElem?_cons_succ] at hf hv
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hxy : y ≠ x := by
      intro hyx
      subst hyx
      exact hnd.1 (List.mem_map.mpr ⟨(y, T), List.mem_of_getElem? hf, rfl⟩)
    simp only [List.map_cons, select_field]
    rw [dite_eq_right_iff.mpr (fun h => absurd h hxy)]
    exact select_field_get fs vs j x T w hnd.2 (by simpa using hl) hf hv

theorem intLit_ty {Γ : List (Id × Ty)} {b : Expr} {T : Ty} (hb : isIntLit b = true)
    (h : HasTy D S Γ b T) : T = .IntegerType := by
  cases b <;> simp [isIntLit] at hb
  cases h; rfl

/-- The selection of a field of the value `v` of `x`, of the constructor of the field, is the
value of the field, of its type. -/
theorem sel_eval (hS : SigOk D S) (hPD : ProgData D P) {x s : Id} {env : Env} {v : Value}
    {k : Id} {vs : List Value} (hx : lookup_var (env_vars env) x = .Ok v)
    (hvk : v = .ADTV k [] vs) {dn : Id} (hv : HasV D v (.ADTType dn []))
    (hks : selOfCtor D k s = true) {T : Ty} {d : Data} {i j : Nat}
    (hfs : findSel D s = some (d, i, j, T)) :
    ∃ w ∈ vs, (∀ (G : Graph) n, feval G O P n env (.ADTSelector (.Variable x) s) = .Ok w) ∧
      HasV D w T := by
  subst hvk
  obtain ⟨c', vs', d', i', fs', hv', hc', hname, hvs⟩ := hasV_data hv
  cases hv'
  simp only [selOfCtor, hc', hfs, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨hdn, rfl⟩ := hks
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hfs
  have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hdn
  subst hdd
  rw [hi'] at hi
  cases hi
  have hlen : fs'.length = vs.length := by simpa using hvs.length_eq.symm
  obtain ⟨w, hw⟩ : ∃ w, vs[j]? = some w := by
    have hjl : j < fs'.length := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨vs[j]'(hlen ▸ hjl), List.getElem?_eq_getElem _⟩
  have hnd : (fs'.map Prod.fst).Nodup := by
    have := sels_nodup hS.data hd'
    exact (List.nodup_flatMap.mp this).1 _ (List.mem_of_getElem? hi')
  have hwT : HasV D w T := by
    have h1 := List.forall₂_iff_get.mp hvs
    have hjv : j < vs.length := (List.getElem?_eq_some_iff.mp hw).1
    have := h1.2 j hjv (by simpa [hlen] using hjv)
    simp only [List.get_eq_getElem, List.getElem_map] at this
    rw [(List.getElem?_eq_some_iff.mp hw).2, (List.getElem?_eq_some_iff.mp hj).2] at this
    exact this
  refine ⟨w, List.mem_of_getElem? hw, fun G n => ?_, hwT⟩
  cases P with
  | Program fns cs ss is eqs ft =>
  obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 k d' i' fs' hc'
  rw [fevalA]
  simp only [fevalA, hx, hlc]
  rw [select_field_params hps]
  exact select_field_get fs' vs j s T w hnd hlen hj hw


theorem totR_intLit {fs : List Id} {x : Id} {c : Option Id} {b : Expr} (hb : isIntLit b = true) :
    totR D fs x c b = true := by
  cases b <;> simp_all [isIntLit, totR]

theorem isVarOf_eq {x : Id} {a : Expr} (h : isVarOf x a = true) : a = .Variable x := by
  cases a <;> simp_all [isVarOf]

theorem ctorTest_eq {g a : Expr} {k : Id} (h : ctorTest g = some (a, k)) :
    g = .IsConstructor a k := by
  cases g <;> simp_all [ctorTest]

theorem oneArg_eq {args : List Expr} {a : Expr} (h : oneArg args = some a) : args = [a] := by
  match args, h with
  | [_], h => simp_all [oneArg]

theorem andA_eval (hO : O.Sound) {Gs : Graph → Prop} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ n b, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV b)) →
      ∃ n b, ∀ G, Gs G → feval_andA (asmC G O P) G O P n env es = .Ok (.BoolV b)
  | [], _ => ⟨0, true, fun _ _ => by rw [feval_andA]⟩
  | e :: es, h => by
    obtain ⟨n0, b, he⟩ := h e (List.Mem.head _)
    obtain ⟨n1, b', hr⟩ := andA_eval hO (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max n0 n1, b && b', fun G hG => ?_⟩
    rw [feval_andA]
    simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (he G hG)]
    cases b
    · rfl
    · simpa using (andA_mono hO (le_max_right n0 n1) (hr G hG))
where
  andA_mono {G : Graph} (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {es : List Expr} {r : Value}
      (h : feval_andA (asmC G O P) G O P n env es = .Ok r) :
      feval_andA (asmC G O P) G O P m env es = .Ok r := by
    have := ev_mono (G := G) (O := O) (P := P) hO hnm (env := env) (e := .And es) (r := r)
      (by rw [fevalA]; exact h)
    rw [fevalA] at this
    exact this

theorem orA_eval (hO : O.Sound) {Gs : Graph → Prop} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ n b, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV b)) →
      ∃ n b, ∀ G, Gs G → feval_orA (asmC G O P) G O P n env es = .Ok (.BoolV b)
  | [], _ => ⟨0, false, fun _ _ => by rw [feval_orA]⟩
  | e :: es, h => by
    obtain ⟨n0, b, he⟩ := h e (List.Mem.head _)
    obtain ⟨n1, b', hr⟩ := orA_eval hO (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max n0 n1, b || b', fun G hG => ?_⟩
    rw [feval_orA]
    simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (he G hG)]
    cases b
    · have := ev_mono (G := G) (O := O) (P := P) hO (le_max_right n0 n1) (env := env)
        (e := .Or es) (r := .BoolV b') (by rw [fevalA]; exact hr G hG)
      rw [fevalA] at this
      simpa using this
    · rfl

set_option maxHeartbeats 2000000 in
theorem andCtx_eq {x : Id} {es : List Expr} {k : Id} (h : andCtx x es = some k) :
    ∃ rest, es = .IsConstructor (.Variable x) k :: rest := by
  unfold andCtx at h
  split at h
  · next y k' _ =>
    split at h
    · next hy => cases h; simp only [beq_iff_eq] at hy; subst hy; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem orCtx_eq {x : Id} {es : List Expr} {k : Id} (h : orCtx x es = some k) :
    ∃ rest, es = .Not (.IsConstructor (.Variable x) k) :: rest := by
  unfold orCtx at h
  split at h
  · next y k' _ =>
    split at h
    · next hy => cases h; simp only [beq_iff_eq] at hy; subst hy; exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- The test of a constructor on the variable `x`, of the value `v` of its type. -/
theorem isCons_var_eval {x : Id} {A : Ty} {env : Env} {v : Value}
    (hx : lookup_var (env_vars env) x = .Ok v) (hv : HasV D v A) {k : Id}
    (h : HasTy D S [(x, A)] (.IsConstructor (.Variable x) k) .BooleanType) :
    ∃ k' vs, v = .ADTV k' [] vs ∧ ∀ (G : Graph) n,
      feval G O P n env (.IsConstructor (.Variable x) k) = .Ok (.BoolV (decide (k = k'))) := by
  cases h with
  | isCons hck hxT =>
    cases hxT with
    | var hl _ =>
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data hv
      exact ⟨k', vs, rfl, fun G n => by rw [fevalA]; simp only [fevalA, hx]⟩

/-- A body that `totR` accepts gives a value of its type, where its parameter has a value of its
type, of the constructor that `c` names, if it names one, and where the calls of the functions
`fs` at the fields of that value give values. -/
theorem totR_eval (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {Gs : Graph → Prop}
    {fs : List Id} {x : Id}
    {A : Ty} {env : Env} {v : Value} (hx : lookup_var (env_vars env) x = .Ok v) (hv : HasV D v A)
    (hcall : ∀ s ∈ S, s.name ∈ fs → ∀ k vs, v = .ADTV k [] vs → ∀ w ∈ vs, ∀ B,
      s.params.map Prod.snd = [B] → HasV D w B →
      ∃ n r, (∀ G, Gs G → fcall G O P n s.name [] (env_types env) [w] = .Ok r) ∧
        HasV D r s.ret)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Γ = [(x, A)] → ∀ c, totR D fs x c e = true → (∀ k, c = some k → ∃ vs, v = .ADTV k [] vs) →
      ∃ n r, (∀ G, Gs G → feval G O P n env e = .Ok r) ∧ HasV D r T := by
  induction h
  case var Γ y T hl _ =>
    intro hΓ c ht _
    simp only [totR, beq_iff_eq] at ht
    subst ht hΓ
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
    subst hl
    exact ⟨0, v, fun _ _ => by rw [fevalA]; exact hx, hv⟩
  case int Γ i => intro _ _ _ _; exact ⟨0, .IntV i, fun _ _ => by rw [fevalA], trivial⟩
  case bool Γ b => intro _ _ _ _; exact ⟨0, .BoolV b, fun _ _ => by rw [fevalA], trivial⟩
  case ite Γ g a b T hg _ _ ihg iha ihb =>
    intro hΓ c ht hc
    simp only [totR] at ht
    cases hct : ctorTest g with
    | some p =>
      obtain ⟨a', k⟩ := p
      rw [hct] at ht
      simp only [Bool.and_eq_true] at ht
      obtain ⟨⟨hxa, hta⟩, htb⟩ := ht
      have hg' := ctorTest_eq hct
      subst hg'
      have ha' := isVarOf_eq hxa
      subst ha'
      -- the value of `x` is of a constructor
      cases hg with
      | isCons hck hxT =>
        cases hxT with
        | var hl _ =>
          subst hΓ
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
          subst hl
          obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data hv
          by_cases hk : k = k'
          · subst hk
            obtain ⟨n, r, he, hr⟩ := iha rfl (some k) hta (fun k0 h0 => by
              cases h0; exact ⟨vs, rfl⟩)
            refine ⟨n, r, fun G hG => ?_, hr⟩
            rw [fevalA]
            simp only [feval_boolA, fevalA, hx, decide_true, dite_true]
            exact he G hG
          · obtain ⟨n, r, he, hr⟩ := ihb rfl c htb hc
            refine ⟨n, r, fun G hG => ?_, hr⟩
            rw [fevalA]
            simp only [feval_boolA, fevalA, hx, hk, decide_false]
            exact he G hG
    | none =>
      rw [hct] at ht
      simp only [Bool.and_eq_true] at ht
      obtain ⟨⟨htg, hta⟩, htb⟩ := ht
      obtain ⟨n0, rg, hge, hgr⟩ := ihg hΓ c htg hc
      obtain ⟨bg, rfl⟩ : ∃ bg, rg = .BoolV bg := by
        cases rg <;> first | exact ⟨_, rfl⟩ | exact hgr.elim
      cases bg
      · obtain ⟨n1, r, he, hr⟩ := ihb hΓ c htb hc
        refine ⟨max n0 n1, r, fun G hG => ?_, hr⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G hG)]
        exact ev_mono hO (le_max_right n0 n1) (he G hG)
      · obtain ⟨n1, r, he, hr⟩ := iha hΓ c hta hc
        refine ⟨max n0 n1, r, fun G hG => ?_, hr⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G hG), dite_true]
        exact ev_mono hO (le_max_right n0 n1) (he G hG)
  case and Γ es hes ih =>
    intro hΓ c ht hc
    simp only [totR, Bool.or_eq_true, List.all_eq_true] at ht
    rcases ht with ht | ht
    swap
    · split at ht
      · next k hct =>
          obtain ⟨rest, rfl⟩ := andCtx_eq hct
          subst hΓ
          obtain ⟨k', vs, hvk, hge⟩ := isCons_var_eval (O := O) (P := P) hx hv
            (hes _ (List.Mem.head _))
          by_cases hk : k = k'
          · subst hk
            obtain ⟨n, b, hb⟩ := andA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO
              (es := rest) fun e he => by
                have hm : e ∈ Expr.IsConstructor (.Variable x) k :: rest :=
                  List.mem_cons_of_mem _ he
                obtain ⟨n, r, hr, hrT⟩ := ih e hm rfl (some k)
                  (List.all_eq_true.mp ht ⟨e, hm⟩ (List.mem_attach _ _))
                  (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
                obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
                  cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
                exact ⟨n, b, hr⟩
            refine ⟨n, .BoolV b, fun G hG => ?_, trivial⟩
            rw [fevalA, feval_andA]
            simp only [feval_boolA, hge G, decide_true, dite_true]
            exact hb G hG
          · refine ⟨0, .BoolV false, fun G _ => ?_, trivial⟩
            rw [fevalA, feval_andA]
            simp only [feval_boolA, hge G, hk, decide_false]
            rfl
      · cases ht
    obtain ⟨n, b, hb⟩ := andA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO (es := es)
      fun e he => by
        obtain ⟨n, r, hr, hrT⟩ := ih e he hΓ c (ht ⟨e, he⟩ (List.mem_attach _ _)) hc
        obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
          cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
        exact ⟨n, b, hr⟩
    exact ⟨n, .BoolV b, fun G hG => by rw [fevalA]; exact hb G hG, trivial⟩
  case or Γ es hes ih =>
    intro hΓ c ht hc
    simp only [totR, Bool.or_eq_true, List.all_eq_true] at ht
    rcases ht with ht | ht
    swap
    · split at ht
      · next k hct =>
          obtain ⟨rest, rfl⟩ := orCtx_eq hct
          subst hΓ
          have hgT := hes _ (List.Mem.head _)
          cases hgT with
          | not hgT =>
          obtain ⟨k', vs, hvk, hge⟩ := isCons_var_eval (O := O) (P := P) hx hv hgT
          by_cases hk : k = k'
          · subst hk
            obtain ⟨n, b, hb⟩ := orA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO
              (es := rest) fun e he => by
                have hm : e ∈ Expr.Not (.IsConstructor (.Variable x) k) :: rest :=
                  List.mem_cons_of_mem _ he
                obtain ⟨n, r, hr, hrT⟩ := ih e hm rfl (some k)
                  (List.all_eq_true.mp ht ⟨e, hm⟩ (List.mem_attach _ _))
                  (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
                obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
                  cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
                exact ⟨n, b, hr⟩
            refine ⟨n, .BoolV b, fun G hG => ?_, trivial⟩
            rw [fevalA, feval_orA]
            simp only [feval_boolA, fevalA, hge G, decide_true]
            exact hb G hG
          · refine ⟨0, .BoolV true, fun G _ => ?_, trivial⟩
            rw [fevalA, feval_orA]
            simp only [feval_boolA, fevalA, hge G, hk, decide_false]
            rfl
      · cases ht
    obtain ⟨n, b, hb⟩ := orA_eval (O := O) (P := P) (Gs := Gs) (env := env) hO (es := es)
      fun e he => by
        obtain ⟨n, r, hr, hrT⟩ := ih e he hΓ c (ht ⟨e, he⟩ (List.mem_attach _ _)) hc
        obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
          cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
        exact ⟨n, b, hr⟩
    exact ⟨n, .BoolV b, fun G hG => by rw [fevalA]; exact hb G hG, trivial⟩
  case not Γ a _ iha =>
    intro hΓ c ht hc
    simp only [totR] at ht
    obtain ⟨n, r, hr, hrT⟩ := iha hΓ c ht hc
    obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
      cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
    exact ⟨n, .BoolV !b, fun G hG => by rw [fevalA]; simp only [feval_boolA, hr G hG], trivial⟩
  case lt Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (decide (i < j)), fun G hG => by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G hG), ev_mono hO (le_max_right n0 n1) (hb G hG)]
      rfl,
      trivial⟩
  case gt Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (decide (j < i)), fun G hG => by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G hG), ev_mono hO (le_max_right n0 n1) (hb G hG)]
      rfl,
      trivial⟩
  case le Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (!decide (j < i)), fun G hG => by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G hG), ev_mono hO (le_max_right n0 n1) (hb G hG)]
      rfl,
      trivial⟩
  case ge Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (!decide (i < j)), fun G hG => by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G hG), ev_mono hO (le_max_right n0 n1) (hb G hG)]
      rfl,
      trivial⟩
  case isCons Γ a k d i fs' _ ha iha =>
    intro hΓ c ht hc
    simp only [totR] at ht
    obtain ⟨n, r, hr, hrT⟩ := iha hΓ c (by rw [isVarOf_eq ht]; simp [totR]) hc
    obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data hrT
    exact ⟨n, .BoolV (decide (k = k')), fun G hG => by rw [fevalA]; simp only [hr G hG], trivial⟩
  case sel Γ a s d i j T hs ha _ =>
    intro hΓ c ht hc
    simp only [totR, selOfVar, Bool.and_eq_true] at ht
    obtain ⟨hxa, hck⟩ := ht
    have ha' := isVarOf_eq hxa
    subst ha'
    cases hcc : c with
    | none => rw [hcc] at hck; cases hck
    | some k =>
      rw [hcc] at hck
      obtain ⟨vs, hvk⟩ := hc k hcc
      cases ha with
      | var hl _ =>
        subst hΓ
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        obtain ⟨w, _, he, hw⟩ := sel_eval (O := O) hS hPD hx hvk hv hck hs
        exact ⟨0, w, fun G _ => he G 0, hw⟩
  case invoke Γ s args hfind hlen hargs hprop _ =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true, List.isEmpty_nil, true_and, List.contains_iff_mem] at ht
    obtain ⟨hfs, ho⟩ := ht
    cases hoa : oneArg args with
    | none => rw [hoa] at ho; cases ho
    | some a =>
      rw [hoa] at ho
      have hargs' := oneArg_eq hoa
      subst hargs'
      simp only [selOfVar] at ho
      cases a with
      | ADTSelector a0 sl =>
        simp only [Bool.and_eq_true] at ho
        obtain ⟨hxa, hck⟩ := ho
        have ha' := isVarOf_eq hxa
        subst ha'
        cases hcc : c with
        | none => rw [hcc] at hck; cases hck
        | some k =>
          rw [hcc] at hck
          obtain ⟨vs, hvk⟩ := hc k hcc
          obtain ⟨B, hB⟩ : ∃ B, s.params.map Prod.snd = [B] := by
            match hps : s.params.map Prod.snd, hlen with
            | [B], _ => exact ⟨B, rfl⟩
            | [], h => simp [← List.length_map (f := Prod.snd), hps] at h
            | _ :: _ :: _, h => simp [← List.length_map (f := Prod.snd), hps] at h
          have harg := hargs (.ADTSelector (.Variable x) sl, B) (by rw [hB]; simp)
          cases harg with
          | sel hs hxT =>
            cases hxT with
            | var hl _ =>
              subst hΓ
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
              subst hl
              obtain ⟨w, hwm, he, hwB⟩ := sel_eval (O := O) hS hPD hx hvk hv hck hs
              obtain ⟨n, r, hr, hrT⟩ := hcall s (findSig_spec hfind).1 hfs k vs hvk w hwm B hB hwB
              refine ⟨n, r, fun G hG => ?_, hrT⟩
              rw [fevalA]
              simp only [feval_listA, he G n]
              exact hr G hG
      | _ => simp at ho
  all_goals
    intro _ _ ht _
    first
      | (simp only [totR, Bool.and_eq_true] at ht; cases intLit_ty ht.1 (by assumption); done)
      | (simp [totR] at ht; done)


theorem totalFns_spec {eqs : List Equation} {f : Id} (h : f ∈ totalFns D eqs) :
    ∃ e ∈ eqs, (sigOf e).name = f ∧ totEq D (totalFns D eqs) e = true := by
  simp only [totalFns] at h ⊢
  generalize List.foldl _ _ _ = fs at h ⊢
  split at h
  · next hall =>
    rw [if_pos hall]
    obtain ⟨e, he, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall f h)
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨e, he, hb.1, hb.2⟩
  · cases h

theorem sizeOf_field {v w : Value} {k : Id} {vs : List Value} (hv : v = .ADTV k [] vs)
    (hw : w ∈ vs) : sizeOf w < sizeOf v := by
  subst hv
  have := List.sizeOf_lt_of_mem hw
  simp only [Value.ADTV.sizeOf_spec]
  omega

/-- The calls of the functions that `totalFns` accepts give values of their types at the values
of the types of their parameters. -/
theorem total_call (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, EqBody G P D S e) {fs : List Id}
    (hfs : ∀ f ∈ fs, ∃ e ∈ eqs, (sigOf e).name = f ∧ totEq D fs e = true) :
    ∀ (N : Nat) (v : Value), sizeOf v < N → ∀ s ∈ S, s.name ∈ fs → ∀ B,
      s.params.map Prod.snd = [B] → HasV D v B → ∀ tenv,
      ∃ n r, (∀ G', (∀ f ∈ fs, G' f = none) → fcall G' O P n s.name [] tenv [v] = .Ok r) ∧
        HasV D r s.ret
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, v, hN, s, hs, hfn, B, hB, hv, tenv => by
    obtain ⟨e, he, hname, htot⟩ := hfs s.name hfn
    obtain ⟨hes, hbody, hty, -, -, -⟩ := hE e he
    have hse : sigOf e = s := sig_eq_of_name hS.nodup hes hs hname
    subst hse
    simp only [totEq] at htot
    split at htot
    · next x A hps =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at htot
      rw [hps] at hB
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hB
      subst hB
      have hx : lookup_var (env_vars (Env.Env (bind_types [] [] tenv) [.Binding x v])) x =
          .Ok v := by
        simp [lookup_var, env_vars]
      obtain ⟨n0, r, hr, hrT⟩ := totR_eval (O := O) (P := P)
        (Gs := fun G' => ∀ f ∈ fs, G' f = none) hO hS hPD hx hv
        (fun s' hs' hfn' k vs hvk w hw B' hB' hwB' =>
          total_call hO hS hPD hE hfs N w (by have := sizeOf_field hvk hw; omega) s' hs' hfn' B'
            hB' hwB' _)
        hty (by rw [hps]) none htot.2 (fun _ h => by cases h)
      refine ⟨max n0 0 + 1, r, fun G' hG' => ?_, hrT⟩
      have hb' : HasBody G' P (sigOf e) (bodyOf e) := ⟨hG' _ hfn, hbody.2⟩
      rw [fcall_body hb' (by omega), hps]
      simp only [List.map_cons, List.map_nil, bind_all]
      exact ev_mono hO (by omega) (hr G' hG')
    · cases htot

/-- The calls of `totalCall` give values, whatever their guards. -/
theorem inv_totalCall (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) (hR : realFreeB D = true)
    {M : SmtModel} (hw : model_wf M) {q : SmtTerm × SmtTerm}
    (hq : totalCall D S (totalFns D eqs) q = true) : Called G O P D S M q.2 := by
  obtain ⟨g, c⟩ := q
  simp only [totalCall, Bool.and_eq_true] at hq
  obtain ⟨-, hq⟩ := hq
  split at hq
  · next h u =>
    obtain ⟨s, hs, hq1⟩ := List.any_eq_true.mp hq
    clear hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hq1
    obtain ⟨⟨hfn, rfl⟩, hq2⟩ := hq1
    split at hq2
    · next x A hps =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
      obtain ⟨⟨hnr, hut⟩, hne⟩ := hq2
      have hfA : FragTy D A := hS.params s hs (x, A) (by rw [hps]; exact .head _)
      have hT := hty.1 M u hw hne
      rw [hut] at hT
      obtain ⟨v, hv, hvu⟩ := typed_inv1 hS.data (realFree_of hR) hfA (noRealB_sound hnr) hT.1 hT.2
      obtain ⟨e, he, hname, htot⟩ := totalFns_spec hfn
      obtain ⟨hes, -, -, -, -, -⟩ := hE e he
      have hse : sigOf e = s := sig_eq_of_name hS.nodup hes hs hname
      have hprop : s.prop = false := by
        subst hse
        simp only [totEq] at htot
        split at htot
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at htot
          exact htot.1
        · cases htot
      obtain ⟨n, r, hr, -⟩ := total_call hO hS hP.2.1 hE (fun f hf => totalFns_spec hf)
        (sizeOf v + 1) v (Nat.lt_succ_self _) s hs hfn A (by rw [hps]; rfl) hv []
      replace hr := hr G fun f hf => by
        obtain ⟨e', he', hname', -⟩ := totalFns_spec hf
        exact hname' ▸ (hE e' he').2.1.1
      refine ⟨s, hs, [u], [v], rfl, by simp [hvu], ?_, n, r, .inl ⟨hprop, hr⟩⟩
      rw [hps]
      exact .cons hv .nil
    · simp at hq2
  · simp at hq

/-- The calls of `totalCalls` give values, whatever their guards. -/
theorem inv_totalCalls {r : TermSteps} (hO : O.Sound) (hty : LogosTyping) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hS : SigOk (dataOf r) (sigsR r)) (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e)
    {M : SmtModel} (hw : model_wf M) (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P (dataOf r) (sigsR r) M (totalCalls r cands) := by
  intro q hq _
  unfold totalCalls at hq
  split at hq
  · next hR => exact inv_totalCall hO hty hS hP hE hR hw (List.mem_filter.mp hq).2
  · cases hq

theorem flatParam_sound {T : Ty} (h : flatParam T = true) : NoReal T := by
  unfold flatParam at h
  split at h
  · simp [NoReal]
  · exact noRealB_sound h

/-- An integer is or isn't among integers. -/
theorem set_contains_ints (hO : O.Sound) {Q : Program} {f : Int} (n : Int) :
    ∀ (xs : List Value), (∀ x ∈ xs, ∃ m, x = .IntV m) →
      ∃ b, O.set_contains Q f xs (.IntV n) = .Ok b
  | [], _ => by rw [hO.set_contains]; exact ⟨_, rfl⟩
  | x :: xs, h => by
    obtain ⟨m, rfl⟩ := h x List.mem_cons_self
    obtain ⟨b, hb⟩ := set_contains_ints hO (Q := Q) (f := f) n xs (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [hO.set_contains]
    simp only [hO.value_eq, hb]
    split <;> simp

/-- An expression of `intE` is of the type of the integers. -/
theorem intE_ty {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    intE Γ e = true → T = .IntegerType := by
  induction h
  case var hl _ =>
    intro ht
    simp only [intE] at ht
    rw [hl] at ht
    unfold isIntTy at ht
    split at ht <;> simp_all
  all_goals first
    | (intro; rfl)
    | (intro ht; simp [intE] at ht; done)
    | (intro ht
       simp only [intE, Bool.and_eq_true] at ht
       rename_i iha _
       cases iha ht.1)

/-- A body that `flatB` accepts gives a value of its type, where the variables of its context
have values of their types. -/
theorem flat_eval (hO : O.Sound) {Γ : List (Id × Ty)} {env : Env}
    (hE : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    {Δ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Δ e T) :
    Δ = Γ → flatB Γ e = true → ∃ n r, (∀ G, feval G O P n env e = .Ok r) ∧ HasV D r T := by
  induction h
  case var Δ y T hl _ =>
    intro hΔ _
    subst hΔ
    obtain ⟨v, hv, hvT⟩ := hE y T hl
    exact ⟨0, v, fun _ => by rw [fevalA]; exact hv, hvT⟩
  case int Δ i => intro _ _; exact ⟨0, .IntV i, fun _ => by rw [fevalA], trivial⟩
  case bool Δ b => intro _ _; exact ⟨0, .BoolV b, fun _ => by rw [fevalA], trivial⟩
  case ite Δ g a b T _ _ _ ihg iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨⟨htg, hta⟩, htb⟩ := ht
    obtain ⟨n0, rg, hge, hgr⟩ := ihg hΔ htg
    obtain ⟨bg, rfl⟩ : ∃ bg, rg = .BoolV bg := by
      cases rg <;> first | exact ⟨_, rfl⟩ | exact hgr.elim
    cases bg
    · obtain ⟨n1, r, he, hr⟩ := ihb hΔ htb
      refine ⟨max n0 n1, r, fun G => ?_, hr⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G)]
      exact ev_mono hO (le_max_right n0 n1) (he G)
    · obtain ⟨n1, r, he, hr⟩ := iha hΔ hta
      refine ⟨max n0 n1, r, fun G => ?_, hr⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (hge G), dite_true]
      exact ev_mono hO (le_max_right n0 n1) (he G)
  case and Δ es _ ih =>
    intro hΔ ht
    simp only [flatB, List.all_eq_true] at ht
    obtain ⟨n, b, hb⟩ := andA_eval (O := O) (P := P) (Gs := fun _ => True) (env := env) hO
      (es := es) fun e he => by
        obtain ⟨n, r, hr, hrT⟩ := ih e he hΔ (ht ⟨e, he⟩ (List.mem_attach _ _))
        obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
          cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
        exact ⟨n, b, fun G _ => hr G⟩
    exact ⟨n, .BoolV b, fun G => by rw [fevalA]; exact hb G trivial, trivial⟩
  case or Δ es _ ih =>
    intro hΔ ht
    simp only [flatB, List.all_eq_true] at ht
    obtain ⟨n, b, hb⟩ := orA_eval (O := O) (P := P) (Gs := fun _ => True) (env := env) hO
      (es := es) fun e he => by
        obtain ⟨n, r, hr, hrT⟩ := ih e he hΔ (ht ⟨e, he⟩ (List.mem_attach _ _))
        obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
          cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
        exact ⟨n, b, fun G _ => hr G⟩
    exact ⟨n, .BoolV b, fun G => by rw [fevalA]; exact hb G trivial, trivial⟩
  case not Δ a _ iha =>
    intro hΔ ht
    simp only [flatB] at ht
    obtain ⟨n, r, hr, hrT⟩ := iha hΔ ht
    obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
      cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
    exact ⟨n, .BoolV !b, fun G => by rw [fevalA]; simp only [feval_boolA, hr G], trivial⟩
  case elementOf Δ a s A _ hs _ iha ihs =>
    intro hΔ ht
    cases s <;> simp [flatB] at ht
    rename_i y
    obtain ⟨hta, hy'⟩ := ht
    have hy : Γ.lookup y = some (.SetType .IntegerType) := by
      unfold isIntSet at hy'; split at hy' <;> simp_all
    subst hΔ
    cases hs with
    | var hl _ =>
      rw [hy] at hl
      cases hl
      obtain ⟨n0, ra, ha, hra⟩ := iha rfl hta
      obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
        cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
      obtain ⟨sv, hsv, hsT⟩ := hE y _ hy
      obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set hsT
      obtain ⟨b, hb⟩ := set_contains_ints hO (Q := P) (f := n0) i xs fun x hx => by
        have := hxs x hx
        cases x <;> first | exact ⟨_, rfl⟩ | exact this.elim
      refine ⟨n0, .BoolV b, fun G => ?_, trivial⟩
      rw [fevalA]
      simp only [ha G]
      unfold feval_setA
      rw [fevalA]
      simp only [hsv, set_elems, hb]
  case plus Δ a b _ _ iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΔ ht.1.2
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΔ ht.2
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    refine ⟨max n0 n1, .IntV (i + j), fun G => ?_, trivial⟩
    rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G), ev_mono hO (le_max_right n0 n1) (hb G)]
    rfl
  case minus Δ a b _ _ iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΔ ht.1.2
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΔ ht.2
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    refine ⟨max n0 n1, .IntV (i - j), fun G => ?_, trivial⟩
    rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G), ev_mono hO (le_max_right n0 n1) (hb G)]
    rfl
  case times Δ a b _ _ iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΔ ht.1.2
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΔ ht.2
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    refine ⟨max n0 n1, .IntV (i * j), fun G => ?_, trivial⟩
    rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G), ev_mono hO (le_max_right n0 n1) (hb G)]
    rfl
  case lt Δ a b _ _ iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΔ ht.1.2
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΔ ht.2
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    refine ⟨max n0 n1, .BoolV (decide (i < j)), fun G => ?_, trivial⟩
    rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G), ev_mono hO (le_max_right n0 n1) (hb G)]
    rfl
  case gt Δ a b _ _ iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΔ ht.1.2
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΔ ht.2
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    refine ⟨max n0 n1, .BoolV (decide (j < i)), fun G => ?_, trivial⟩
    rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G), ev_mono hO (le_max_right n0 n1) (hb G)]
    rfl
  case le Δ a b _ _ iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΔ ht.1.2
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΔ ht.2
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    refine ⟨max n0 n1, .BoolV (!decide (j < i)), fun G => ?_, trivial⟩
    rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G), ev_mono hO (le_max_right n0 n1) (hb G)]
    rfl
  case ge Δ a b _ _ iha ihb =>
    intro hΔ ht
    simp only [flatB, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΔ ht.1.2
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΔ ht.2
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    refine ⟨max n0 n1, .BoolV (!decide (i < j)), fun G => ?_, trivial⟩
    rw [fevalA, ev_mono hO (le_max_left n0 n1) (ha G), ev_mono hO (le_max_right n0 n1) (hb G)]
    rfl
  all_goals first
    | (intro _ ht; simp [flatB] at ht; done)
    | (intro hΔ ht
       subst hΔ
       simp only [flatB, Bool.and_eq_true] at ht
       obtain ⟨⟨⟨h1, -⟩, -⟩, -⟩ := ht
       exact absurd (intE_ty (by assumption) h1) (by simp))

/-- The calls of the functions of `flatFns` give values at the values of the types of their
parameters. -/
theorem flat_call (hO : O.Sound) (hS : SigOk D S) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, EqBody G P D S e) {s : Sig} (hs : s ∈ S) (hfn : s.name ∈ flatFns eqs)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) :
    s.prop = false ∧ ∃ n r, fcall G O P n s.name [] [] vs = .Ok r := by
  obtain ⟨e, he, hname⟩ := List.mem_map.mp hfn
  obtain ⟨he', hfl⟩ := List.mem_filter.mp he
  have hb := hE e he'
  obtain ⟨hes, hbody, hty, -, -, -⟩ := hb
  have hse : sigOf e = s := sig_eq_of_name hS.nodup hes hs hname
  subst hse
  refine ⟨(hE e he').prop, ?_⟩
  simp only [Bool.and_eq_true] at hfl
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := vs)
    (by rw [List.length_map, hvs.length_eq, List.length_map])
  have hE' : ∀ x T, (sigOf e).params.lookup x = some T →
      ∃ v, lookup_var (env_vars (Env.Env (bind_types [] [] []) bs)) x = .Ok v ∧ HasV D v T :=
    fun x T hx => bind_lookup _ vs bs hbs hvs x T hx
  obtain ⟨n0, r, hr, -⟩ := flat_eval (O := O) (P := P) hO hE' hty rfl hfl.2
  refine ⟨max n0 0 + 1, r, ?_⟩
  rw [fcall_body hbody (by omega), hbs]
  exact ev_mono hO (by omega) (hr G)

/-- The arguments of a call that `flatCall` accepts have values of the types of the
parameters. -/
theorem flat_args (hty : LogosTyping) (hD : DataOk D) (hR : RealFree D) {M : SmtModel}
    (hw : model_wf M) : ∀ (us : List SmtTerm) (ps : List (Id × Ty)), us.length = ps.length →
      ((us.zip ps).all fun (u, (_, A)) => flatParam A &&
        decide (__smtx_typeof u = trT D A) && decide (__smtx_typeof u ≠ .None)) = true →
      (∀ p ∈ ps, FragTy D p.2) →
      ∃ vs, us.map (__smtx_model_eval M) = vs.map (trV D) ∧
        List.Forall₂ (HasV D) vs (ps.map Prod.snd)
  | [], [], _, _, _ => ⟨[], rfl, .nil⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | u :: us, (x, A) :: ps, h, hall, hF => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨⟨⟨hfA, hut⟩, hne⟩, hrest⟩ := hall
    have hT := hty.1 M u hw hne
    rw [hut] at hT
    obtain ⟨v, hv, hvu⟩ := typed_inv1 hD hR (hF (x, A) List.mem_cons_self)
      (flatParam_sound hfA) hT.1 hT.2
    obtain ⟨vs, hvs, hF2⟩ := flat_args hty hD hR hw us ps (by simpa using h) hrest
      (fun p hp => hF p (List.mem_cons_of_mem _ hp))
    exact ⟨v :: vs, by simp [hvu, hvs], .cons hv hF2⟩

/-- The calls of `flatCall` give values, whatever their guards. -/
theorem inv_flatCall (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) (hR : realFreeB D = true)
    {M : SmtModel} (hw : model_wf M) {q : SmtTerm × SmtTerm}
    (hq : flatCall D S (flatFns eqs) q = true) : Called G O P D S M q.2 := by
  obtain ⟨g, c⟩ := q
  obtain ⟨s, hs, hq1⟩ := List.any_eq_true.mp hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at hq1
  obtain ⟨⟨⟨hfn, hc⟩, hlen⟩, hargs⟩ := hq1
  obtain ⟨vs, hvs, hF2⟩ := flat_args hty hS.data (realFree_of hR) hw _ s.params hlen hargs
    (hS.params s hs)
  obtain ⟨hprop, n, r, hr⟩ := flat_call hO hS hE hs hfn hF2
  exact ⟨s, hs, smtArgs c, vs, hc, hvs, hF2, n, r, .inl ⟨hprop, hr⟩⟩

/-- The calls of `flatCalls` give values, whatever their guards. -/
theorem inv_flatCalls {r : TermSteps} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e)
    {M : SmtModel} (hw : model_wf M) (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P (dataOf r) (sigsR r) M (flatCalls r cands) := by
  intro q hq _
  unfold flatCalls at hq
  split at hq
  · next hR => exact inv_flatCall hO hty hS hE hR hw (List.mem_filter.mp hq).2
  · cases hq

theorem inv_append {J K : List (SmtTerm × SmtTerm)} {M : SmtModel}
    (hJ : Inv G O P D S M J) (hK : Inv G O P D S M K) : Inv G O P D S M (J ++ K) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact hJ q h
  · exact hK q h

/-- What `foldLook` finds in a `foldTable` is what `foldOf` gives. -/
theorem foldOf_of_foldLook {eqs : List Equation} {hs : List (Term × SmtTerm)} {D : List Data}
    {S : List Sig} {fs : List Id} {ds : List Term} {d : Term}
    {b : (native_String × SmtType × SmtTerm) × (Term × Term)}
    (h : foldLook (foldTable eqs hs D S fs ds) d = some b) : foldOf eqs hs D S fs d = some b := by
  unfold foldLook at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have hd := List.find?_some hq
  simp only [decide_eq_true_eq] at hd
  obtain ⟨d', -, hd'⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hq)
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hd'
  subst hd
  exact hb'

/-- The binding of `foldOf` holds. -/
theorem foldOf_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) (hR : realFreeB D = true)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {hs : List (Term × SmtTerm)} {d : Term} {b : (native_String × SmtType × SmtTerm) × (Term × Term)}
    (h : foldOf p.eqs hs D S (totalFns D eqs) d = some b)
    (hd : __smtx_model_eval M (__eo_to_smt d) = SmtValue.Boolean true) :
    (Unreserved b.1.1 ∧ plainHead b.1.2.2 = true) ∧
      M.values (model_key b.1.1 b.1.2.1) = __smtx_model_eval M b.1.2.2 := by
  unfold foldOf at h
  split at h
  · next v rhsE =>
    split at h
    · next s T rhsS hdb =>
      obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨⟨hE', hh⟩, -, he⟩ := List.exists_of_findSome?_eq_some ha
      dsimp only at he
      split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨_, hne⟩, hrl⟩, htot⟩, hg⟩ := hc
        have hdef := defBinding_sound hty hM.wf hdb hd
        have hJ : Inv G O P D S M [(SmtTerm.Boolean true, .Apply hh (__eo_to_smt a))] := by
          intro q hq _
          cases List.mem_singleton.mp hq
          exact inv_totalCall hO hty hS hP hE hR hM.wf htot
        have heq := guardedEq0_sound hO hty hS hP hM hJ hg
        simp only [__smtx_model_eval, __smtx_model_eval_imp] at heq
        rw [eval_eq_veq (by rw [(hty.1 M _ hM.wf hne).1]; exact hrl)] at heq
        simp [native_veq, __smtx_model_eval_not, __smtx_model_eval_or, native_or, native_not] at heq
        refine ⟨⟨hdef.1.1, rfl⟩, ?_⟩
        rw [hdef.2]
        exact heq.symm
      · cases he
    · cases h
  · cases h

/-- A clause of `foldedE` has the value of the clause with the definitions in place. -/
theorem eval_of_foldedE {r : TermSteps} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsOf r) M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm × Term} (hq : q ∈ foldedE r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
  unfold foldedE at hq
  dsimp only at hq
  split at hq
  · cases hq
  · next hc =>
    have hR : realFreeB (dataOf r) = true := by
      cases h : realFreeB (dataOf r) <;> simp_all
    simp only [List.mem_flatMap] at hq
    obtain ⟨⟨defs, cs⟩, _, hq⟩ := hq
    dsimp only at hq
    split at hq
    · cases hq
    · simp only [List.mem_map, List.mem_filter] at hq
      obtain ⟨c', ⟨_, hnb⟩, rfl⟩ := hq
      refine (eval_subst2 ?_ hnb).symm
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
        obtain ⟨d, hd, hf⟩ := List.mem_filterMap.mp hf
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact foldOf_sound hO hty hS hP hE hR hM (foldOf_of_foldLook hf) (hsat.2 d (hsub hd.2))
      · obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp hb
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))

set_option linter.internalConstructors false in
/-- The refinement of a field by the call of a total Boolean function, such as the invariant of
the sort of the field, holds in the models where the calls agree: the call evaluates to `true` in
the semantics, and the evaluator of the proofs gives it the same value with or without the graph,
since the calls of total functions go through no function of the graph. -/
theorem invRef_key (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} (hE : EnvTy D Γ env) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧
        O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) env w A) true)
    {Teqs : List Equation} (hEq : ∀ e ∈ Teqs, EqBody G (programWithR D R eqs extra fe) D S e)
    (hC : ∀ m, CallsOk G O (programWithR D R eqs extra fe) D S m M)
    {s : native_String} {dd : SmtDatatypeDecl} {d : Data} {i j : Nat} {t : SmtTerm}
    {gs : List SmtTerm} {c f c0 f0 y g a : Id} {fs : List (Id × Ty)} {sg : Sig}
    (hp : pathOf D Γ 32 t = some gs) (hds : dataOfSort D s dd = some d)
    (hci : d.ctors[i]? = some (c, fs)) (hfj : fs[j]? = some (f, .ADTType a []))
    (hR : R.find? (fun r => r.1 == c && r.2.1 == f) =
      some (c0, f0, y, .FunctionInvocation g [] [.Variable y]))
    (hsg : S.find? (fun sg => sg.name == g) = some sg) (hT : g ∈ totalFns D Teqs)
    (hps : sg.params.map Prod.snd = [.ADTType a []]) (hret : sg.ret = .BooleanType) :
    __smtx_model_eval M (andAll (gs ++ [SmtTerm.Apply (SmtTerm.DtTester s dd i) t])) =
        SmtValue.Boolean true →
      __smtx_model_eval M (.Apply (.UConst (nm sg.name) (sg.toDef D).ty)
        (.Apply (.DtSel s dd i j) t)) = SmtValue.Boolean true := by
  intro hA
  have hg := andAll_true hA
  obtain ⟨v, a', E, hv, hvT, hvt⟩ := pathOf_sound hO hTW hD hE hV hTy 32 t gs hp
    (fun g hg' => hg g (List.mem_append_left _ hg'))
  obtain ⟨vj, E', h1, h2, h3⟩ := sel_sound hO hTW hD hv hvT hvt hds hci hfj
    (hg _ (List.mem_append_right _ (List.mem_singleton_self _)))
  unfold refineTy at h3
  rw [hR] at h3
  simp only at h3
  have h3e : O.has_type _ _ _ _ = true := hTW.detC _ _ h3
  have hwh := hTW.wf_refinement_holds hO h3e
  rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h3e)] at h3e
  simp only [Bool.and_eq_true] at h3e
  have h3h := h3e.2
  rw [(hTW.so hO).holds _ _ _ hwh] at h3h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3h
  obtain ⟨fuel, w, hfuel, hwh⟩ := h3h
  -- the function of the refinement
  have hsgS : sg ∈ S := List.mem_of_find?_eq_some hsg
  have hsgn : sg.name = g := by simpa using List.find?_some hsg
  obtain ⟨e, he, hname, htot⟩ := totalFns_spec hT
  have hse : sigOf e = sg := sig_eq_of_name hS.nodup (hEq e he).1 hsgS (hname.trans hsgn.symm)
  have hprop : sg.prop = false := by
    subst hse
    simp only [totEq] at htot
    split at htot
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at htot
      exact htot.1
    · cases htot
  obtain ⟨n, r, hr, hrT⟩ := total_call hO hS (progData_programWithR D R eqs extra fe) hEq
    (fun f hf => totalFns_spec hf) (sizeOf vj + 1) vj (Nat.lt_succ_self _) sg hsgS
    (hsgn ▸ hT) _ hps h2 (env_types (env_bind E' y vj))
  have hfree : ∀ f ∈ totalFns D Teqs, G f = none := fun f hf => by
    obtain ⟨e', he', hname', -⟩ := totalFns_spec hf
    exact hname' ▸ (hEq e' he').2.1.1
  have hrG := hr G hfree
  have hrN := hr noGraph fun _ _ => rfl
  -- the evaluator of the proofs without the graph gives the call the value of the semantics
  have hfe : feval noGraph O (programWithR D R eqs extra fe) n (env_bind E' y vj)
      (.FunctionInvocation g [] [.Variable y]) = .Ok r := by
    rw [fevalA]
    cases E'
    simp only [feval_listA, fevalA, env_bind, env_vars, lookup_var, ↓reduceIte, ← hsgn]
    exact hrN
  have hev := Inox.Truth.feval_sound_guarded hO hTW hfe
  have hrw : r = w := by
    have := eval_det hO (by rw [hev]; simp) (by rw [hfuel]; simp)
    rw [hev, hfuel] at this
    cases this; rfl
  subst hrw
  rw [hret] at hrT
  obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
    cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
  simp only [value_holds] at hwh
  subst hwh
  have hcall := (hC n).1 sg hsgS hprop _ [vj] _ (by rw [hps]; exact .cons h2 .nil) hrG
  have := eval_spine M (.UConst (nm sg.name) (sg.toDef D).ty) [.Apply (.DtSel s dd i j) t] rfl
  simp only [spine, List.map_cons, List.map_nil] at this
  rw [this, h1]
  simpa [trV] using hcall

set_option linter.internalConstructors false in
/-- A clause of `fieldRefClause` is true where the variables of the query have their values, of
their types in the program with the refinements, and the calls agree: if its testers hold, the
selector reads the field of the value of its term, whose refinement holds, as `peval` evaluates
it, or as the call of the total function of the refinement does. -/
theorem fieldRefClause_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hD : DataOk D) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hwf : model_wf M) (hE : EnvTy D Γ env)
    (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧
        O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) env w A) true)
    {Teqs : List Equation} (hEq : ∀ e ∈ Teqs, EqBody G (programWithR D R eqs extra fe) D S e)
    (hC : ∀ m, CallsOk G O (programWithR D R eqs extra fe) D S m M)
    {u φ : SmtTerm} (h : fieldRefClause D S (totalFns D Teqs) Γ R u = some φ) :
    __smtx_model_eval M φ = .Boolean true := by
  cases u with
  | Apply f t =>
    cases f with
    | DtSel s dd i j =>
      simp only [fieldRefClause] at h
      split at h
      · next gs d hp hds =>
        split at h
        · next c fs hci =>
          split at h
          · next f hfj =>
            split at h
            · next c0 f0 y p hR =>
              split at h
              · next hk =>
                cases h
                obtain ⟨hk, hT⟩ := hk
                have key := fieldRef_key hO hTW hD hE hV hTy hp hds hci hfj hR hk
                obtain ⟨b, hb⟩ := eval_bool hty hwf hT
                rw [hb]
                cases b
                · exfalso
                  simp only [__smtx_model_eval, __smtx_model_eval_imp] at hb
                  revert hb key
                  generalize __smtx_model_eval M (andAll _) = va
                  generalize __smtx_model_eval M (trP _ p) = vb
                  intro key hb
                  obtain ⟨x, rfl⟩ : ∃ x, va = .Boolean x := by
                    cases va <;> simp [__smtx_model_eval_or, __smtx_model_eval_not] at hb ⊢
                  obtain ⟨y, rfl⟩ : ∃ y, vb = .Boolean y := by
                    cases vb <;> simp [__smtx_model_eval_or, __smtx_model_eval_not] at hb ⊢
                  cases x <;> cases y <;>
                    simp_all [__smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
                · rfl
              · cases h
            · cases h
          · next f a hfj =>
            split at h
            · next c0 f0 y g y' hR =>
              split at h
              · next sg hsg =>
                split at h
                · next a' hps hret =>
                  split at h
                  · next hk =>
                    cases h
                    obtain ⟨rfl, hT, rfl, hTy'⟩ := hk
                    have key := invRef_key hO hTW hD hS hE hV hTy hEq hC hp hds hci hfj hR hsg hT hps hret
                    obtain ⟨b, hb⟩ := eval_bool hty hwf hTy'
                    rw [hb]
                    cases b
                    · exfalso
                      change __smtx_model_eval_imp (__smtx_model_eval M (andAll _))
                        (__smtx_model_eval M (.Apply (.UConst _ _) _)) = _ at hb
                      revert hb key
                      generalize __smtx_model_eval M (andAll _) = va
                      generalize __smtx_model_eval M (.Apply (.UConst _ _) _) = vb
                      intro key hb
                      simp only [__smtx_model_eval_imp] at hb
                      obtain ⟨x, rfl⟩ : ∃ x, va = .Boolean x := by
                        cases va <;> simp [__smtx_model_eval_or, __smtx_model_eval_not] at hb ⊢
                      obtain ⟨y, rfl⟩ : ∃ y, vb = .Boolean y := by
                        cases vb <;> simp [__smtx_model_eval_or, __smtx_model_eval_not] at hb ⊢
                      cases x <;> cases y <;>
                        simp_all [__smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
                    · rfl
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    | _ => simp [fieldRefClause] at h
  | _ => simp [fieldRefClause] at h

end Total

end Inox.Bridge
