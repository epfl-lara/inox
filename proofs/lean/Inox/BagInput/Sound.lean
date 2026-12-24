/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Check
public import Inox.BagValues
public import Inox.Merged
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
# The input with bags and its encoding: soundness

Where `check` holds, a solution of the input `R0`, with its bags, gives one of the encoded input
`Re` (`solution_encoded`): its bags are canonical, as they are of their types (`canon_of_typed`),
and their encodings (`encVal`) are values of the encoder's bags, of their type
(`has_type_bag`, `ofTy_bag`), that relate to them (`rel_entries`). The constraints of
`Re` are then true of them, as `Coverage.encoded` shows of the encoded terms of the constraints
of `R0`, with the names of the encoder that `bagsCheck` checks, so that nothing of the encoder
is trusted (`Base`). Where `Re` has no solution, neither has `R0`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.Lowered Inox.Bridge

/-- The integers, which the elements of the bags are. -/
def IsInt (v : Value) : Prop := ∃ n, v = .IntV n

open Classical in
/-- The equality of the elements. -/
noncomputable def valEq (a b : Value) : Bool := decide (a = b)

section
variable {O : Oracle}

theorem keyEq_int (hO : O.Sound) (P : Program) : KeyEq O P IsInt valEq where
  eq fuel a b ha hb := by
    obtain ⟨n, rfl⟩ := ha
    obtain ⟨m, rfl⟩ := hb
    rw [hO.value_eq]
    rfl
  refl a _ := by simp [valEq]
  symm a b _ _ h := by simp only [valEq, decide_eq_true_eq] at h ⊢; exact h.symm
  trans a b c _ _ _ h1 h2 := by
    simp only [valEq, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2

theorem keyEq_none (P : Program) : KeyEq O P (fun _ => False) valEq where
  eq _ _ _ h _ := h.elim
  refl _ h := h.elim
  symm _ _ h _ _ := h.elim
  trans _ _ _ h _ _ _ _ := h.elim

theorem has_type_int (hO : O.Sound) (P : Program) (env : Env) (v : Value) :
    O.has_type P env v .IntegerType = true ↔ IsInt v := by
  rw [hO.has_type _ _ _ _ (by wf_leaf)]
  cases v <;> simp [IsInt]

theorem has_type_int_env (hO : O.Sound) (P : Program) (bs : List Binding) (v : Value) :
    O.has_type P (.Env [] bs) v .IntegerType = O.has_type P (.Env [] []) v .IntegerType :=
  Inox.Merged.has_type_ext hO .IntegerType rfl _ _ v

theorem resolve_int (hO : O.Sound) : O.resolve_all [] [.IntegerType] = [.IntegerType] := by
  rw [hO.resolve_all]
  dsimp only
  rw [hO.resolve_all, hO.resolve]

theorem erase_int (hO : O.Sound) :
    erase_all (O.resolve_all [] [.IntegerType]) = [.IntegerType] := by
  rw [resolve_int hO]
  rfl

end

/-- The encoding of a value: that of a bag is its encoding as a value of the encoder's bags of
integers (`encodeBag`), and other values are their own. -/
def encVal (N : Inox.Bags.Names) : Value → Value
  | .BagV _ xs => encodeBag N .IntegerType xs
  | v => v

/-- The bindings of the encodings of the values. -/
def encBinds (N : Inox.Bags.Names) (bs : List Binding) : List Binding :=
  bs.map fun | .Binding x v => .Binding x (encVal N v)

theorem bind_all_enc (N : Inox.Bags.Names) :
    ∀ (xs : List Id) (vs : List Value) (bs : List Binding), bind_all xs vs = .Ok bs →
      bind_all xs (vs.map (encVal N)) = .Ok (encBinds N bs)
  | [], [], bs, h => by
    simp only [bind_all] at h
    cases h
    rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | x :: xs, v :: vs, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs0 h0 =>
      cases h
      simp only [List.map, bind_all, bind_all_enc N xs vs bs0 h0]
      rfl
    · cases h
    · cases h

/-- What a value of a variable of the type `T` of the input with bags is, of the types that
`varOk` takes. -/
def Good (v : Value) : Ty → Prop
  | .IntegerType => IsInt v
  | .BooleanType => ∃ b, v = .BoolV b
  | .BagType .IntegerType => ∃ t xs, v = .BagV t xs ∧ erase t = .IntegerType ∧ Canon valEq IsInt xs
  | _ => True

section
variable {O : Oracle}

theorem good_of_typed (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : (Inox.Simplified.OfTy cs ss (sigPlain T) v ∧ O.has_type P env v T = true ∧ isFnTy T = false) ∨
      (O.has_type P env v T = true ∧ isFnTy T = true)) :
    Good v T := by
  have ht : O.has_type P env v T = true := by
    rcases h with h | h
    · exact h.2.1
    · exact h.1
  unfold Good
  split
  · exact (has_type_int hO P env v).1 ht
  · (rw [(hTW.so hO).has_type] at ht <;> try twf)
    cases v <;> first | exact ⟨_, rfl⟩ | simp at ht
  · (rw [(hTW.so hO).has_type] at ht <;> try twf)
    cases v <;> simp at ht
    rename_i t xs
    refine ⟨t, xs, rfl, by simpa [hO.resolve, erase] using ht.1, ?_⟩
    obtain ⟨f, hf⟩ := ht.2.2
    exact canon_of_typed hO hTW (keyEq_int hO P) (fun w hw => (has_type_int hO P env w).1 hw)
      (fun w ⟨n, hn⟩ => by subst hn; rfl) ht.2.1 hf
  · trivial

/-- A value of a variable of the input with bags relates to its encoding. -/
theorem rel_of_good (hO : O.Sound) {N : Inox.Bags.Names} {P : Program} {S : Inox.Encoded.Sig} {T U : Ty}
    {k : Kind} (hk : varOk N T U k = true) {v : Value} (hv : Good v T) :
    Rel O P N IsInt valEq .IntegerType (fun _ => False) S k v (encVal N v) := by
  unfold varOk at hk
  split at hk
  · obtain ⟨n, rfl⟩ := hv
    exact .int n
  · obtain ⟨b, rfl⟩ := hv
    exact .bool b
  · obtain ⟨t, xs, rfl, ht, hxs⟩ := hv
    exact Inox.Encoded.rel_entries (keyEq_int hO P) t (by rw [ht]; rfl) hxs
  · cases hk

/-- The values of the variables of the input with bags relate to their encodings, in the
bindings of the solution and of its encoding. -/
theorem vars_rel (hO : O.Sound) {N : Inox.Bags.Names} {P : Program} {S : Inox.Encoded.Sig} :
    ∀ (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) (vs : List Value) (bs : List Binding),
      varsOk N r0 re rc = true → bind_all (r0.map Prod.fst) vs = .Ok bs →
      List.Forall₂ (fun v T => Good v T) vs (r0.map Prod.snd) →
      ∀ x k, rc.lookup x = some k → ∃ v v', lookup_var bs x = .Ok v ∧
        lookup_var (encBinds N bs) x = .Ok v' ∧
        Rel O P N IsInt valEq .IntegerType (fun _ => False) S k v v'
  | [], [], [], _, _, _, _, _, x, k, hl => by simp at hl
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc, v :: vs, bs, h, hb, hg, x', k', hl => by
    simp only [varsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hr⟩ := h
    simp only [List.map, bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      cases hg with
      | cons hv hrest =>
      by_cases hx : x' = x
      · subst hx
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        refine ⟨v, encVal N v, ?_, ?_, rel_of_good hO hk hv⟩
        · simp [lookup_var]
        · simp [encBinds, lookup_var]
      · have hne : (x' == x) = false := by simp [hx]
        have hl' : rc.lookup x' = some k' := by
          rw [List.lookup, hne] at hl
          exact hl
        obtain ⟨w, w', h1, h2, h3⟩ := vars_rel hO r0 re rc vs bs0 hr hb0 hrest x' k' hl'
        refine ⟨w, w', ?_, ?_, h3⟩
        · simp [lookup_var, hx, h1]
        · simpa [encBinds, lookup_var, hx] using h2
    · cases hb
    · cases hb
  | [], [], _ :: _, _, _, h, _, _, _, _, _ => by simp [varsOk] at h
  | [], _ :: _, _, _, _, h, _, _, _, _, _ => by simp [varsOk] at h
  | _ :: _, [], _, _, _, h, _, _, _, _, _ => by simp [varsOk] at h
  | _ :: _, _ :: _, [], _, _, h, _, _, _, _, _ => by simp [varsOk] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, hb, _, _, _, _ => by simp [bind_all] at hb

/-- The encoding of a value of a variable of the input with bags is a value of its type in the
encoded input. -/
theorem enc_typed (hO : O.Sound) {N : Inox.Bags.Names} {inv bi eq : Id} {Re : InputRead}
    (hN : N.Distinct) (hP : HasBags N Re.program) (hS : HasSort N inv bi Re.program)
    (hW : HasWrap N eq Re.program)
    {T U : Ty} {k : Kind} (hk : varOk N T U k = true) {v : Value} (hv : Good v T)
    (B : List Binding) :
    Inox.Simplified.OfTy Re.ctors Re.sorts U (encVal N v) ∧
      O.has_type Re.program (.Env [] B) (encVal N v) U = true ∧ isFnTy U = false := by
  unfold varOk at hk
  split at hk
  · obtain ⟨n, rfl⟩ := hv
    exact ⟨.int n, (has_type_int hO _ _ _).2 ⟨n, rfl⟩, rfl⟩
  · obtain ⟨b, rfl⟩ := hv
    refine ⟨.bool b, ?_, rfl⟩
    rw [hO.has_type]
    · rfl
    · twf
  · rename_i b
    simp only [beq_iff_eq] at hk
    subst hk
    obtain ⟨t, xs, rfl, _, hxs⟩ := hv
    have hP' : HasBags N (.Program Re.funs Re.ctors Re.sorts Re.interps
        (if Re.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (if Re.total then .TotalFunctions else .PartialFunctions)) := hP
    have hS' : HasSort N inv bi (.Program Re.funs Re.ctors Re.sorts Re.interps
        (if Re.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (if Re.total then .TotalFunctions else .PartialFunctions)) := hS
    have hW' : HasWrap N eq (.Program Re.funs Re.ctors Re.sorts Re.interps
        (if Re.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (if Re.total then .TotalFunctions else .PartialFunctions)) := hW
    exact ⟨ofTy_bag hP' hS' hW' rfl (fun w hw => by obtain ⟨n, rfl⟩ := hw; exact .int n) hxs,
      hO.det (has_type_bag hO hN hP hS hW (erase_int hO) hxs
        (fun w _ hm => by obtain ⟨n, rfl⟩ := canon_keys hxs w _ hm; exact Oracle.Det.int) B), rfl⟩
  · cases hk

/-- The encodings of the values of the variables of the input with bags are values of their
types in the encoded input. -/
theorem vars_typed (hO : O.Sound) {N : Inox.Bags.Names} {inv bi eq : Id} {Re : InputRead}
    (hTW : O.TypingWF Re.program)
    (hN : N.Distinct) (hP : HasBags N Re.program) (hS : HasSort N inv bi Re.program)
    (hW : HasWrap N eq Re.program) (B : List Binding) :
    ∀ (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) (vs : List Value),
      varsOk N r0 re rc = true → List.Forall₂ (fun v T => Good v T) vs (r0.map Prod.snd) →
      List.Forall₂ (fun v T => (Inox.Simplified.OfTy Re.ctors Re.sorts T v ∧
          O.has_type Re.program (.Env [] B) v T = true ∧ isFnTy T = false) ∨
        (O.has_type Re.program (.Env [] B) v T = true ∧ isFnTy T = true))
        (vs.map (encVal N)) (re.map Prod.snd)
  | [], [], [], [], _, _ => .nil
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc, v :: vs, h, hg => by
    simp only [varsOk, Bool.and_eq_true] at h
    cases hg with
    | cons hv hrest =>
    exact .cons (.inl (enc_typed hO hN hP hS hW h.1.2 hv B))
      (vars_typed hO hTW hN hP hS hW B r0 re rc vs h.2 hrest)
  | [], [], _ :: _, _, h, _ => by simp [varsOk] at h
  | [], _ :: _, _, _, h, _ => by simp [varsOk] at h
  | _ :: _, [], _, _, h, _ => by simp [varsOk] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [varsOk] at h
  | [], [], [], _ :: _, _, hg => by cases hg
  | _ :: _, _ :: _, _ :: _, [], _, hg => by cases hg

theorem varsOk_names {N : Inox.Bags.Names} :
    ∀ (r0 re : List (Id × Ty)) (rc : List (Id × Kind)), varsOk N r0 re rc = true →
      re.map Prod.fst = r0.map Prod.fst
  | [], [], [], _ => rfl
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc, h => by
    simp only [varsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, _⟩, _⟩, hr⟩ := h
    simp [varsOk_names r0 re rc hr]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [varsOk] at h

theorem queries_fst : ∀ (r0 re : List Expr) (rc : List (Expr × Expr)),
    queriesOk r0 re rc = true → ∀ p ∈ rc, p.1 ∈ r0
  | q :: r0, q' :: re, p :: rc, h, p', hp => by
    simp only [queriesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [exprEq_eq _ _ _ h.1.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (queries_fst r0 re rc h.2 p' hp)
  | [], [], [], _, _, hp => by cases hp
  | [], [], _ :: _, h, _, _ | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => by simp [queriesOk] at h

theorem queries_snd : ∀ (r0 re : List Expr) (rc : List (Expr × Expr)),
    queriesOk r0 re rc = true → ∀ q ∈ re, ∃ p ∈ rc, p.2 = q
  | q :: r0, q' :: re, p :: rc, h, q'', hq => by
    simp only [queriesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨p, List.mem_cons_self, exprEq_eq _ _ _ h.1.2⟩
    · obtain ⟨p', hp', he⟩ := queries_snd r0 re rc h.2 q'' hq
      exact ⟨p', List.mem_cons_of_mem _ hp', he⟩
  | [], [], [], _, _, hq => by cases hq
  | [], [], _ :: _, h, _, _ | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => by simp [queriesOk] at h

theorem elem_int {t : Ty} (h : (match t with | .IntegerType => true | _ => false) = true) :
    t = .IntegerType := by
  cases t <;> simp_all

/-- What `Coverage.encoded` assumes of the programs, where the check holds. -/
theorem base_of (hO : O.Sound) {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (hTW : O.TypingWF Re.program) (htot : R0.total = Re.total)
    (hnames : C.names = L.N)
    (hb : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hsig : sigEmpty C = true) (hext : (C.sig.extEq || !R0.extEq) = true) :
    Base O R0.program Re.program C.names IsInt valEq .IntegerType (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 := by
  rw [hnames]
  obtain ⟨hN, hP, hS, hQ, h1, h2, h12, hW, hoT, hoW⟩ := bagsCheck_sound hb
  simp only [sigEmpty, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, _⟩, _⟩, hs⟩, _⟩, hpc⟩, hm⟩, _⟩, hk⟩ := hsig
  have hk : C.sig.sig.elemKind = .elem ∨ C.sig.sig.elemKind = .int :=
    (Bool.or_eq_true_iff.1 hk).imp kindEq_eq kindEq_eq
  exact {
    sound := hO, typing := hTW, names := hN, bags := hP, sort := hS, wrap := hW, onlyTrees := hoT,
    onlyWrap := hoW, equals := hQ,
    h12 := h12, keyS := keyEq_int hO _, key := keyEq_int hO _, keyOS := keyEq_none _,
    keyO := keyEq_none _
    elems := fun v h => (has_type_int hO _ _ v).1 h
    ctorS := fun c s fs h => by simp [CSig.sig, hc] at h
    ctor := fun c s fs h => by simp [CSig.sig, hc] at h
    pctorS := fun c s fs h => by simp [CSig.sig, hpc] at h
    pctor := fun c s fs h => by simp [CSig.sig, hpc] at h
    merge := fun f g h => by simp [CSig.sig, hm] at h
    elemTyS := .of_simple trivial (fun _ h => by cases h)
    elemTy := .of_simple trivial (fun _ h => by cases h)
    adtK := fun _ h => by cases h
    noClosure := fun v ⟨n, hn⟩ => by subst hn; rfl
    elemsS := fun v => Bool.eq_iff_iff.2
      ((has_type_int hO _ _ v).trans (has_type_int hO _ _ v).symm)
    kindK := fun hne v h => by
      have hk' : C.sig.sig.elemKind = .int := hk.resolve_left hne
      rw [hk'] at h
      cases h with
      | int n => exact ⟨n, rfl⟩
    noFunEq := fun h => by
      have h' : C.sig.extEq = false := h
      rw [h'] at hext
      simp only [Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true] at hext
      exact ⟨R0.funs, R0.ctors, R0.sorts, R0.interps,
        (if R0.total then .TotalFunctions else .PartialFunctions),
        by simp [InputRead.program, hext]⟩
    sortsS := by
      simp only [InputRead.program, Inox.Typing.SortsIn]
      intro s tps ctors h
      simp [CSig.sig, hs] at h
    sortsP := by
      simp only [InputRead.program, Inox.Typing.SortsIn]
      intro s tps ctors h
      simp [CSig.sig, hs] at h
    partialP := by simp only [InputRead.program, partialFns, htot]; cases Re.total <;> rfl }

/-- A solution of the input with bags gives one of the encoded input, where the check holds. -/
theorem solution_encoded (hO : O.Sound) {certificate : Logos.Sexp} {R0 Re : InputRead}
    (hTW0 : O.TypingWF R0.program) (hTW : O.TypingWF Re.program)
    (h : check certificate R0 Re = true) {vs : List Value} (hs : InputSolution O R0 vs) :
    ∃ vs', InputSolution O Re vs' := by
  unfold check at h
  split at h
  · next L _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨htot, hnames⟩, hb⟩, hsig⟩, hext⟩, hft0⟩, hftE⟩, huE⟩, hvars⟩, hqs⟩ := h
    have hB := base_of (O := O) hO hTW htot hnames hb hsig hext
    obtain ⟨hN, hP, hS, -, -, -, -, hW, -, -⟩ := bagsCheck_sound hb
    have hsig' := hsig
    simp only [sigEmpty, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hsig'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hf⟩, hu⟩, _⟩, hfa⟩, _⟩, _⟩, hel⟩, _⟩ := hsig'
    have hel := elem_int hel
    obtain ⟨hty, bs, hbind, hq⟩ := hs
    have htyOf0 : R0.vars.map (fun p => R0.tyOf p.1 p.2) = R0.vars.map Prod.snd := by
      simp [InputRead.tyOf, hft0]
    have htyOfE : Re.vars.map (fun p => Re.tyOf p.1 p.2) = Re.vars.map Prod.snd := by
      simp [InputRead.tyOf, hftE]
    rw [htyOf0] at hty
    have hgood : List.Forall₂ (fun v T => Good v T) vs (R0.vars.map Prod.snd) :=
      hty.imp fun _ _ h => good_of_typed hO hTW0 h
    have hbind' : bind_all (Re.vars.map Prod.fst) (vs.map (encVal L.N)) =
        .Ok (encBinds L.N bs) := by
      rw [varsOk_names _ _ _ hvars]
      exact bind_all_enc _ _ _ _ hbind
    have henc := Coverage.encoded (coversAt_ok certificate "Int" (some L.N)) hB
      (fun f _ _ _ _ _ _ _ hl _ => by simp [hf] at hl)
      (fun f _ _ _ hl => by simp [hu] at hl)
      (fun f tps _ _ _ _ _ _ hl _ => by
        have hm := inst_mem hl
        rw [hfa] at hm
        cases hm)
      (env := .Env [] bs) (env' := .Env [] (encBinds L.N bs))
      ⟨by rw [hel]; exact resolve_int hO, by rw [hel]; exact resolve_int hO, TysRel.nil _⟩
      (fun x k hk => by rw [hnames]; exact vars_rel hO _ _ _ vs bs hvars hbind hgood x k hk)
      (fun p hp => hq p.1 (queries_fst _ _ _ hqs p hp))
    have hvt := vars_typed (O := O) hO hTW hN hP hS hW (encBinds L.N bs) _ _ _ vs hvars hgood
    refine ⟨vs.map (encVal L.N), ?_, encBinds L.N bs, hbind', ?_⟩
    · rw [htyOfE, bindsOf_eq hbind']
      exact hvt.imp fun _ _ h => h.imp_left fun h => ⟨ofTy_sigPlain h.1, h.2⟩
    · intro q hq'
      obtain ⟨p, hp, rfl⟩ := queries_snd _ _ _ hqs q hq'
      exact henc p hp
  · cases h

end

section
-- the typing of function values that the theorems on the encoded input are of: without it, `hinst`
-- would be of the instance `FunTyping.any`
variable [FunTyping]

omit [FunTyping] in
theorem unintTys_of_check {certificate : Logos.Sexp} {R0 Re : InputRead}
    (h : check certificate R0 Re = true) : Re.unintTys = [] := by
  unfold check at h
  split at h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.1.1.2
  · cases h

end

end Inox.BagInput
