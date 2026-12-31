/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameTrV
public import Inox.TypedTerms.ElemWitness
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The keys where a map is not of its type

A map that isn't of a type of maps, of keys that have no refinement, has a key whose value isn't of the
type of the values: where the default isn't, one that has no entry. Inox names it: a constant `c`
that is true where the typing of the map fails, and a constant `key`. These constants occur in no
assumption, so a model of the query can choose their values so (`choose_key`, `choose_keys`).

In the model so chosen the map is of its type unless `c`, and unless its value at the key isn't of
the type of the values, as the conditions of `build` say it (`keyRefs_hold`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-! ## Keys -/

/-- Infinitely many values of the type `A` of the query, which are all the lowerings of values of the
type `U` of the input, where these have no refinement. -/
def keyVal (D : List Data) (U A : Ty) : Option (Nat → Value) :=
  match U, A with
  | .IntegerType, .IntegerType => some fun n => .IntV n
  | .RealType, .RealType => some fun n => .RealV n 1
  | .StringType, .StringType => some fun n => .StringV (List.replicate n 97)
  | .TypeParameter _, .ADTType s [] => match (findData D s).map (·.ctors) with
    | some [(c, [(_, Ty.IntegerType)])] => some fun n => .ADTV c [] [.IntV n]
    | _ => none
  | _, _ => none

/-- The values of `keyVal` are of the type of the query, and different SMT values. -/
theorem keyVal_ok [FunTyping] [FunCodes] {D : List Data} (hD : DataOk D) {U A : Ty} {f : Nat → Value}
    (h : keyVal D U A = some f) :
    (∀ n, HasV D (f n) A) ∧ Function.Injective fun n => trV D (f n) := by
  unfold keyVal at h
  split at h
  · cases h
    exact ⟨fun n => by simp [HasV], fun m n h => by simpa [trV] using h⟩
  · cases h
    refine ⟨fun n => ?_, fun m n h => ?_⟩
    · simp only [HasV]
      exact ⟨(n : ℚ), by simp, by simp⟩
    · simpa [trV, ratOf, native_rat_to_real] using h
  · cases h
    refine ⟨fun n => ?_, fun m n h => ?_⟩
    · simp only [HasV]
      intro c hc
      rw [List.eq_of_mem_replicate hc]
      decide
    · simp only [trV, SmtValue.Seq.injEq] at h
      have h97 : ∀ n, ∀ c ∈ List.replicate n (97 : Int), 0 ≤ c := fun n c hc => by
        rw [List.eq_of_mem_replicate hc]; decide
      simpa using congrArg List.length (pack_string_inj (h97 m) (h97 n) h)
  · next x s =>
    split at h
    swap
    · cases h
    next c a hfd =>
    cases h
    obtain ⟨d, hd, hc⟩ := Option.map_eq_some_iff.mp hfd
    obtain ⟨hdm, hdn⟩ := findData_spec hd
    have hf : findCtor D c = some (d, 0, [(a, Ty.IntegerType)]) :=
      findCtor_of hD hdm (by rw [hc]; rfl)
    refine ⟨fun n => ?_, fun m n h => ?_⟩
    · simp only [HasV]
      exact ⟨trivial, d, 0, _, hf, hdn, by simp [HasVs, HasV]⟩
    · simp only [trV, hf] at h
      simpa [trVs, trV] using h
  · cases h

/-- One of the values of `keyVal` is none of those of a list. -/
theorem keyVal_fresh [FunTyping] [FunCodes] {D : List Data} (hD : DataOk D) {U A : Ty} {f : Nat → Value}
    (h : keyVal D U A = some f) (l : List SmtValue) : ∃ v, HasV D v A ∧ trV D v ∉ l := by
  obtain ⟨n, hn⟩ := exists_inj_not_mem (keyVal_ok hD h).2 l
  exact ⟨f n, (keyVal_ok hD h).1 n, hn⟩

/-! ## A map of typed values -/

section Selects
variable [FunTyping] [FunCodes]
variable {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {full : Bool}

omit [FunTyping] in
/-- The lookups of the entries that are found. -/
theorem trV_getE_found {d : Value} {xs : List MapEntry} (k : Value) : ∀ l : List MapEntry,
    (∃ e ∈ l, trV D (entKey e) = trV D k) →
    trV D (getE D d k (l.map fun e => .MapEntry (entKey e) (getE D d (entKey e) xs))) =
      trV D (getE D d k xs)
  | [], h => by obtain ⟨_, h, _⟩ := h; cases h
  | e :: l, h => by
    rw [List.map_cons, getE]
    by_cases hk : trV D (entKey e) = trV D k
    · rw [ite_eq_left (show trV D (entKey (.MapEntry (entKey e) _)) = _ from hk)]
      show trV D (getE D d (entKey e) xs) = _
      rw [trV_getE, trV_getE, hk]
    · rw [ite_eq_right (show ¬trV D (entKey (.MapEntry (entKey e) _)) = _ from hk)]
      obtain ⟨e', he, hk'⟩ := h
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd hk' hk
      · exact trV_getE_found k l ⟨e', he, hk'⟩

/-- A map of typed entries is of a type of maps. -/
theorem mapIs_entries (hD : DataOk D) {tenv : List TypeBinding} {bs : List Binding} {a b : LK}
    {U W A B : Ty} {key : KeyChk} (hrp : C.Plain) (hkey : KeyOk O P K C key)
    (hU : key tenv U a = true) (hT : FragTy D (.MapType A B)) {d : Value} (hdB : HasV D d B)
    (hd : ElemTyped D O P K C CT full (.Env tenv bs) b W B (trV D d)) :
    ∀ (l : List MapEntry), (∀ e ∈ l, ElemTyped D O P K C CT full (.Env tenv bs) a U A (trV D (entKey e)) ∧
      ElemTyped D O P K C CT full (.Env tenv bs) b W B (trV D (entVal e))) →
    ∀ (M : SmtModel) (z : SmtTerm), __smtx_model_eval M z = trV D (.MapV A B l d) →
      MapIs D O P K C CT full M (.Env tenv bs) a b z U W A B
  | [], _, M, z, hz => by
    refine mapIs_const hD hT (fun v hv hs => ?_) hd
    rw [hz]
    simp only [trV, trEs, hs]
  | .MapEntry x y :: l, h, M, z, hz => by
    obtain ⟨hx, hy⟩ := h _ List.mem_cons_self
    let c : native_String := []
    let M1 := setConst c .Int (setConst c .Real (setConst c .Bool M (trV D (.MapV A B l d)))
      (trV D y)) (trV D x)
    have e1 : __smtx_model_eval M1 (.UConst c .Bool) = trV D (.MapV A B l d) := by
      simp only [M1]
      rw [eval_uconst_setConst _ _ (by simp), eval_uconst_setConst _ _ (by simp), eval_setConst_self]
    have e2 : __smtx_model_eval M1 (.UConst c .Int) = trV D x := eval_setConst_self _ _
    have e3 : __smtx_model_eval M1 (.UConst c .Real) = trV D y := by
      simp only [M1]
      rw [eval_uconst_setConst _ _ (by simp), eval_setConst_self]
    have hm := mapIs_entries hD hrp hkey hU hT hdB hd l (fun e he => h e (List.mem_cons_of_mem _ he))
      M1 _ e1
    have hs := mapIs_store hrp hD (k := .UConst c .Int) (v := .UConst c .Real) hkey hU hm
      (e2.symm ▸ hx) (e3.symm ▸ hy)
    have e4 : __smtx_model_eval M1 (.store (.UConst c .Bool) (.UConst c .Int)
        (.UConst c .Real)) = __smtx_model_eval M z := by
      rw [__smtx_model_eval.eq_def]
      simp only
      have hA := erase_frag hT.1
      obtain ⟨⟨u, hu, hux⟩, -⟩ := hx
      obtain ⟨⟨u', hu', huy⟩, -⟩ := hy
      simp only [entKey, entVal] at hux huy
      have hc := mapV_canonical_of hD hT.2.2.1 (es := trEs D l) ⟨d, hdB, rfl⟩ fun p hp => by
        rw [trEs_eq] at hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        exact (h e (List.mem_cons_of_mem _ he)).2.1
      rw [← hA] at hc
      rw [e1, e2, e3, hz, trV, store_mapV default hc (fun hf => by
          rw [hA] at hf ⊢; rw [← hux]; exact mem_keysOf hf (agrees_trV hD default u A hu).1)
        (fun _ => by rw [← huy]; exact (agrees_trV hD default u' B hu').2), trV, trEs]
    unfold MapIs at hs ⊢
    rwa [e4] at hs

/-- A map whose values at all keys are typed is of a type of maps, where its keys all are. -/
theorem mapIs_selects (hrp : C.Plain) (hD : DataOk D) {tenv : List TypeBinding} {bs : List Binding} {a b : LK}
    {U W A B : Ty} {key : KeyChk} (hkey : KeyOk O P K C key)
    (hU : key tenv U a = true) {f : Nat → Value} (hf : keyVal D U A = some f) {xs : List MapEntry}
    {d : Value} (hw : HasV D (.MapV A B xs d) (.MapType A B))
    (hka : ∀ y, HasV D y A → ElemTyped D O P K C CT full (.Env tenv bs) a U A (trV D y))
    (h : ∀ y, HasV D y A →
      ElemTyped D O P K C CT full (.Env tenv bs) b W B (trV D (getE D d y xs)))
    {M : SmtModel} {z : SmtTerm} (hz : __smtx_model_eval M z = trV D (.MapV A B xs d)) :
    MapIs D O P K C CT full M (.Env tenv bs) a b z U W A B := by
  have hT := hasV_fragTy hw
  obtain ⟨_, _, _, _, h1, -, -, hA, -, hki, hd, hes⟩ := hasV_map hw
  cases h1
  have hdt : ElemTyped D O P K C CT full (.Env tenv bs) b W B (trV D d) := by
    obtain ⟨y, hy, hn⟩ := keyVal_fresh hD hf ((trEs D xs).map Prod.fst)
    have h1 := h y hy
    have h2 : lookupE (trV D d) (trV D y) (trEs D xs) = trV D d :=
      Bridge.lookupE_of_not_mem _ _ _ fun p hp he => hn (List.mem_map.mpr ⟨p, hp, he⟩)
    rw [trV_getE] at h1
    exact h2 ▸ h1
  refine mapIs_entries hD hrp hkey hU hT hd hdt
    (xs.map fun e => .MapEntry (entKey e) (getE D d (entKey e) xs)) (fun e he => ?_) M z ?_
  · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
    exact ⟨hka _ (hes e he').1, h _ (hes e he').1⟩
  · rw [hz]
    refine trV_map_eq_of hD hA hki hd hd hes (fun e he => ?_) rfl fun k hk => ?_
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact ⟨(hes e he').1, (getE_props hd hes A B).1⟩
    · refine (trV_getE_found _ xs ?_).symm
      rcases List.mem_append.mp hk with hk | hk
      · exact ⟨k, hk, rfl⟩
      · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hk
        exact ⟨e, he', rfl⟩

end Selects

/-- The key that Inox names of the map of the term `z`, of the type `MapType A B` of the query, where `c`
says that it isn't at the kind `k` one of keys of the type `U` and values of the type `W`. -/
structure KeyWit where
  c : native_String
  n : native_String
  z : SmtTerm
  k : LK
  U : Ty
  W : Ty
  A : Ty
  B : Ty

/-- The term of the constant that says that the map of `w` isn't of its type. -/
def KeyWit.con (w : KeyWit) : SmtTerm := .UConst w.c .Bool

/-- The term of the key of `w`. -/
def KeyWit.key (D : List Data) (w : KeyWit) : SmtTerm := .UConst w.n (trT D w.A)

/-- The kind of the keys of `w`. -/
def KeyWit.a (w : KeyWit) : LK := elemKind w.A (((mapKinds w.k).map (·.1)).getD .int)

/-- The kind of the values of `w`. -/
def KeyWit.b (w : KeyWit) : LK := ((mapKinds w.k).map (·.2)).getD .int

/-- The constants of `w`, with their sorts. -/
def KeyWit.consts (D : List Data) (w : KeyWit) : List (native_String × SmtType) :=
  [(w.c, .Bool), (w.n, trT D w.A)]

/-- The constant `s` of the sort `S` is none of those of `w`, and the map of `w` doesn't mention it. -/
def KeyWit.free (w : KeyWit) (s : native_String) (S : SmtType) : Bool :=
  decide (Unreserved s) && !mentions s S w.z && decide (s ≠ w.c) && decide (s ≠ w.n)

/-- The constants of `w` are of different names, and its map doesn't mention them; the values of the type of
the keys are infinitely many, and all lowerings (`keyVal`). -/
def KeyWit.ok (D : List Data) (key : KeyChk) (w : KeyWit) : Bool :=
  decide (w.c ≠ w.n) && ((w.consts D).all fun p => decide (Unreserved p.1) && !mentions p.1 p.2 w.z) &&
    ((mapKinds w.k).any fun p => !tabAtB (mapTag w.k) p.1) && (key [] w.U w.a && key.tag (mapTag w.k) w.A) && (keyVal D w.U w.A).isSome &&
    ((tyBeq w.U .IntegerType && Sub .int w.a) || (leafAlts D (w.key D) w.a w.U w.A).contains [])

/-- The typings that the constants of `w` give of its map: it is of its type unless `c`, and where its
value at the key is of the type of the values. -/
def keyRefs (c : BuildSig) (w : KeyWit) : List (List SmtTerm × TRef) :=
  match c.vals (.MapType w.A w.B) w.z with
  | some V => ([w.con] :: build c 12 true [] [] (.select w.z (w.key c.data)) w.b w.W w.B).map
      fun G => (V ++ G, ⟨[], [], w.z, w.k, .MapType w.U w.W, .MapType w.A w.B⟩)
  | none => []

section Sound
variable [FunTyping] [FunCodes]
variable {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- The constants of `w` are a key of its map whose value isn't of the type of the values, where there
is one, and the first says so. -/
def KeyOkM (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (w : KeyWit) : Prop :=
  AtTy D M w.z (.MapType w.A w.B) →
    MapIs D O Ps K C CT true M (.Env [] []) w.a w.b w.z w.U w.W w.A w.B ∨
      (__smtx_model_eval M w.con = .Boolean true ∧ AtTy D M (w.key D) w.A ∧
        ¬ElemTyped D O Ps K C CT true (.Env [] []) w.b w.W w.B
          (__smtx_model_eval M (.select w.z (w.key D))))

/-- `w` is kept by the constants that it doesn't mention. -/
theorem KeyOkM.keeps {w : KeyWit} {s : native_String} {S : SmtType} (hf : w.free s S = true) :
    Keeps (KeyOkM D O Ps K C CT · w) s S := by
  simp only [KeyWit.free, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨hs, hz⟩, hc⟩, hn⟩ := hf
  intro M u h hat
  have hk : mentions s S (w.key D) = false := mentions_other hn _ _
  have e1 := eval_setConst hs M u _ hz
  have e2 := eval_setConst hs M u w.con (mentions_other hc S _)
  have e3 := eval_setConst hs M u _ hk
  have e4 : __smtx_model_eval (setConst s S M u) (.select w.z (w.key D)) =
      __smtx_model_eval M (.select w.z (w.key D)) :=
    eval_setConst hs M u _ (by simp only [mentions, hk, hz, Bool.or_false])
  unfold AtTy at hat
  rw [e1] at hat
  unfold MapIs AtTy
  rw [e1, e2, e3, e4]
  exact h hat

/-- The value of the selection of a typed key from a map of the type. -/
theorem eval_select_getE (hD : DataOk D) {A B : Ty} {xs : List MapEntry} {d y : Value}
    (hv : HasV D (.MapV A B xs d) (.MapType A B)) (hy : HasV D y A) {z k : SmtTerm}
    (hz : __smtx_model_eval M z = trV D (.MapV A B xs d)) (hk : __smtx_model_eval M k = trV D y) :
    __smtx_model_eval M (.select z k) = trV D (getE D d y xs) := by
  obtain ⟨_, _, _, _, h, -, -, hA, -, hki, hd, hes⟩ := hasV_map hv
  cases h
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hz, hk, trV_select_ok hD hA hki hd hes hy]

/-- A map of the type of maps, with this type. -/
theorem hasV_map_at {A B : Ty} {v : Value} (h : HasV D v (.MapType A B)) :
    ∃ xs d, trV D v = trV D (.MapV A B xs d) ∧ HasV D (.MapV A B xs d) (.MapType A B) := by
  have hF := hasV_fragTy h
  obtain ⟨A', B', xs, d, rfl, hA', -, hA, -, -, hd, hes⟩ := hasV_map h
  simp only [FragTy] at hF
  exact ⟨xs, d, trV_map_retag xs d hA' hA,
    hasV_map_of hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2 hd hes⟩

/-- A model takes a key of the map of `w` whose value isn't of the type of the values, where there is
one, and what its other constants say (`Good`) stays. -/
theorem choose_key (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hrp : C.Plain)
    (hD : DataOk D)
    {key : KeyChk} (hkey : KeyOk O Ps K C key) {w : KeyWit}
    (hok : w.ok D key = true) {Good : SmtModel → Prop}
    (hkeep : ∀ p ∈ w.consts D, Keeps Good p.1 p.2) (hw : model_wf M) (hg : Good M) :
    ∃ M', Good M' ∧ model_wf M' ∧ KeyOkM D O Ps K C CT M' w := by
  classical
  simp only [KeyWit.ok, KeyWit.consts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨hcn, ⟨hsc, hzc⟩, hsn, hzn⟩, -⟩, hU⟩, hf⟩, hl⟩ := hok
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hf
  -- the keys are all typed
  have hka : ∀ y, HasV D y w.A →
      ElemTyped D O Ps K C CT true (.Env [] []) w.a w.U w.A (trV D y) := by
    intro y hy
    rw [Bool.or_eq_true, Bool.and_eq_true] at hl
    rcases hl with ⟨hI, hs⟩ | hl
    · have hI := tyBeq_eq _ _ hI
      have hAI : w.A = .IntegerType := by
        rw [hI] at hf
        unfold keyVal at hf
        split at hf <;> first | assumption | (next h _ => cases h) | cases hf
      rw [hAI] at hy ⊢
      rw [hI]
      cases y <;> try no_hasV hy
      exact ⟨⟨_, hy, rfl⟩, _, _, rfl, fun _ => ⟨hy, vk_sub hs ⟨⟨_, rfl⟩, rfl⟩⟩,
        (has_type_prim hO hTW (by simp)).mpr rfl, vk_sub hs ⟨⟨_, rfl⟩, rfl⟩⟩
    · rw [List.contains_iff_mem] at hl
      rcases leafAlts_ok (M := setConst w.n (trT D w.A) M (trV D y)) (tenv := []) (bs := []) (K := K)
          (C := C) (P := Ps) hD hO hTW (fun _ _ => rfl) hy (eval_setConst_self M _) hl with
        ⟨_, h, _⟩ | ⟨v, h1, h2⟩
      · cases h
      · exact ⟨⟨y, hy, rfl⟩, v, y, rfl, fun _ => ⟨hy, h2 _⟩, h1, h2 _⟩
  have hkc := hkeep _ (List.mem_cons_self (a := (w.c, SmtType.Bool)))
  have hkn := hkeep (w.n, trT D w.A) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  by_cases hbad : ∃ xs d, __smtx_model_eval M w.z = trV D (.MapV w.A w.B xs d) ∧
      HasV D (.MapV w.A w.B xs d) (.MapType w.A w.B) ∧
      ∃ y, HasV D y w.A ∧ ¬ElemTyped D O Ps K C CT true (.Env [] []) w.b w.W w.B (trV D (getE D d y xs))
  · obtain ⟨xs, d, he, hv, y, hy, hno⟩ := hbad
    have hval := agrees_trV hD M.usortDom y w.A hy
    let M1 := setConst w.n (trT D w.A) M (trV D y)
    have hw1 : model_wf M1 := wf_setConst hw hval.1 hval.2
    have hk : __smtx_model_eval (setConst w.c .Bool M1 (.Boolean true)) (w.key D) = trV D y := by
      show __smtx_model_eval _ (.UConst w.n (trT D w.A)) = _
      rw [eval_setConst hsc M1 _ _ (mentions_other hcn _ _)]
      exact eval_setConst_self M _
    have hz : __smtx_model_eval (setConst w.c .Bool M1 (.Boolean true)) w.z =
        trV D (.MapV w.A w.B xs d) := by
      rw [eval_setConst hsc M1 _ _ hzc, eval_setConst hsn M _ _ hzn, he]
    refine ⟨setConst w.c .Bool M1 (.Boolean true), hkc _ _ (hkn _ _ hg), wf_setConst_bool hw1 true,
      fun _ => .inr ⟨eval_setConst_self _ _, ⟨y, hy, hk⟩, ?_⟩⟩
    rw [eval_select_getE hD hv hy hz hk]
    exact hno
  · refine ⟨M, hg, hw, fun ⟨v, hv, he⟩ => .inl ?_⟩
    obtain ⟨xs, d, h1, h2⟩ := hasV_map_at hv
    refine mapIs_selects hrp hD hkey hU.1 hf h2 hka (fun y hy => ?_) (he.trans h1)
    by_contra hno
    exact hbad ⟨xs, d, he.trans h1, h2, y, hy, hno⟩

/-- A model takes such a key for each of `ws`, and what `Good` says stays. -/
theorem choose_keys (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hrp : C.Plain)
    (hD : DataOk D)
    {key : KeyChk} (hkey : KeyOk O Ps K C key) {Good : SmtModel → Prop} :
    ∀ {ws : List KeyWit}, (∀ w ∈ ws, w.ok D key = true) →
      ws.Pairwise (fun w w' => (w.consts D).all (fun p => w'.free p.1 p.2) = true) →
      (∀ w ∈ ws, ∀ p ∈ w.consts D, Keeps Good p.1 p.2) → ∀ {M : SmtModel}, model_wf M → Good M →
      ∃ M', Good M' ∧ model_wf M' ∧ ∀ w ∈ ws, KeyOkM D O Ps K C CT M' w
  | [], _, _, _, M, hw, hg => ⟨M, hg, hw, fun _ h => absurd h List.not_mem_nil⟩
  | w :: ws, hok, hp, hk, M, hw, hg => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    obtain ⟨M1, h1, h2, h3⟩ := choose_keys hO hTW hrp hD hkey (Good := Good)
      (fun w h => hok w (List.mem_cons_of_mem _ h)) hp2
      (fun w h => hk w (List.mem_cons_of_mem _ h)) hw hg
    obtain ⟨M2, ⟨h4, h5⟩, h6, h7⟩ := choose_key hO hTW hrp hD hkey (hok w List.mem_cons_self)
      (Good := fun M => Good M ∧ ∀ w ∈ ws, KeyOkM D O Ps K C CT M w)
      (fun p hpm M v ⟨h1, h2⟩ => ⟨hk w List.mem_cons_self p hpm M v h1, fun w' hw' =>
        KeyOkM.keeps (List.all_eq_true.mp (hp1 w' hw') p hpm) M v (h2 w' hw')⟩) h2 ⟨h1, h3⟩
    exact ⟨M2, h4, h6, fun w' hw' => (List.mem_cons.mp hw').elim (fun h => h ▸ h7) (h5 w')⟩

/-- The typings that the constants of `w` give of its map hold in the models that take them. -/
theorem keyRefs_hold (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hrp : C.Plain)
    {c : BuildSig} (hD : DataOk c.data) (hvals : ValsOk c.data M c.vals)
    {key : KeyChk} (hkey : KeyOk O Ps K C key)
    (hb : RecOk c.data O Ps K C CT M (build c 12)) {w : KeyWit} (hok : w.ok c.data key = true)
    (h : KeyOkM c.data O Ps K C CT M w) : GHold c.data O Ps K C CT M (keyRefs c w) := by
  intro G r hr
  unfold keyRefs at hr
  split at hr
  swap
  · cases hr
  next V hV =>
  obtain ⟨G, hG, he⟩ := List.mem_map.mp hr
  cases he
  rcases hvals _ _ _ hV with ⟨g, hg, hgt⟩ | hat
  · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
  simp only [KeyWit.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hmk⟩, hU⟩, -⟩, -⟩ := hok
  obtain ⟨⟨a0, b0⟩, hmk, hnt⟩ := (Option.any_eq_true _ _).mp hmk
  simp only [Bool.not_eq_true'] at hnt
  have ha : w.a = elemKind w.A a0 := by simp [KeyWit.a, hmk]
  have hbk : w.b = b0 := by simp [KeyWit.b, hmk]
  rcases h hat with h | ⟨hc, hak, hno⟩
  · right
    obtain ⟨xs, d, ys, e, he, hx, hd, hn, hr, hf, hcn⟩ := h
    rw [ha, hbk] at hr hf
    obtain ⟨v, u, h1, h2, h3, h4⟩ := mapIs_typed (z := w.z) (K := K) (C := C) (CT := CT) (full := true)
      hO hTW hrp hmk hkey hU.1 (hkey.1 _ _ hU.2) hnt ⟨xs, d, ys, e, he, hx, hd, hn,
        lookRel_mono (fun _ _ => vk_elemKind) (fun _ _ h => h) hr, fun h => ⟨(hf h).1,
          lookRel_mono (fun _ _ => vk_elemKind) (fun _ _ h => h) (hf h).2⟩, hcn⟩
    exact ⟨[], trivial, v, u, h1, (h2 rfl).1, ⟨h3, h4⟩, (h2 rfl).2⟩
  rcases List.mem_cons.mp hG with rfl | hG
  · exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hc⟩
  obtain ⟨v, hv, hev⟩ := hat
  obtain ⟨y, hy, hey⟩ := hak
  obtain ⟨xs, d, e1, h2⟩ := hasV_map_at hv
  have hsel := eval_select_getE hD h2 hy (hev.trans e1) hey
  have hB : HasV c.data (getE c.data d y xs) w.B := by
    obtain ⟨_, _, _, _, h, -, -, -, -, -, hd, hes⟩ := hasV_map h2
    cases h
    exact (getE_props hd hes w.A w.B).1
  rcases hb true [] [] [] _ _ _ _ _ trivial ⟨_, hB, hsel⟩ hG with
    ⟨g, hg, hgt⟩ | ⟨v, w', he, hf, hT, hr⟩
  · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
  · exact absurd ⟨⟨_, hB, hsel.symm⟩, v, w', he.symm, hf, hT, hr⟩ hno

end Sound

end Inox.TypedTerms
