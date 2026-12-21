/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Check
import Inox.BagValues
import Inox.Merged

/-!
# The input with bags and its encoding: soundness

Where `check` holds, a solution of the input `R0`, with its bags, gives one of the encoded input
`Re` (`solution_encoded`): its bags are canonical, as they are of their types (`canon_of_typed`),
and their encodings (`encVal`) are values of the encoder's datatype, of its type
(`has_type_entries`, `ofTy_entries`), that relate to them (`rel_entries`). The constraints of
`Re` are then true of them, as `Coverage.encoded` shows of the encoded terms of the constraints
of `R0`, with the names of the encoder that `bagsCheck` checks, so that nothing of the encoder
is trusted (`Base`). Where `Re` has no solution, neither has `R0` (`no_input_solution_bags`).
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

/-- The encoding of a value: that of a bag is its encoding as a value of the encoder's datatype
of integers (`encodeEntries`), and other values are their own. -/
def encVal (N : Inox.Bags.Names) : Value → Value
  | .BagV _ xs => encodeEntries N .IntegerType xs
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
  | .BagType .IntegerType => ∃ t xs, v = .BagV t xs ∧ Canon valEq IsInt xs
  | _ => True

section
variable {O : Oracle}

theorem good_of_typed (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : (Inox.Simplified.OfTy cs ss T v ∧ O.has_type P env v T = true ∧ isFnTy T = false) ∨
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
    refine ⟨t, xs, rfl, ?_⟩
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
  · obtain ⟨t, xs, rfl, hxs⟩ := hv
    exact rel_entries (keyEq_int hO P) t hxs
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
    (hN : N.Distinct) (hP : HasBags N Re.program) (hS : HasSort N inv bi eq Re.program)
    {T U : Ty} {k : Kind} (hk : varOk N T U k = true) {v : Value} (hv : Good v T)
    (B : List Binding) :
    (Inox.Simplified.OfTy Re.ctors Re.sorts U (encVal N v) ∧
      O.has_type Re.program (.Env [] B) (encVal N v) U = true ∧ isFnTy U = false) ∧
    FieldFns O Re U (encVal N v) := by
  unfold varOk at hk
  split at hk
  · obtain ⟨n, rfl⟩ := hv
    exact ⟨⟨.int n, (has_type_int hO _ _ _).2 ⟨n, rfl⟩, rfl⟩, trivial⟩
  · obtain ⟨b, rfl⟩ := hv
    refine ⟨⟨.bool b, ?_, rfl⟩, trivial⟩
    rw [hO.has_type]
    · rfl
    · twf
  · rename_i b
    simp only [beq_iff_eq] at hk
    subst hk
    obtain ⟨t, xs, rfl, hxs⟩ := hv
    have hP' : HasBags N (.Program Re.funs Re.ctors Re.sorts Re.interps
        (if Re.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (if Re.total then .TotalFunctions else .PartialFunctions)) := hP
    have hS' : HasSort N inv bi eq (.Program Re.funs Re.ctors Re.sorts Re.interps
        (if Re.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (if Re.total then .TotalFunctions else .PartialFunctions)) := hS
    refine ⟨⟨ofTy_entries hP' hS' rfl (fun w hw => by obtain ⟨n, rfl⟩ := hw; exact .int n) hxs,
      hO.det (has_type_entries hO hN hP hS (erase_int hO)
        (fun w hw _ => by obtain ⟨n, rfl⟩ := hw; exact Oracle.Det.int) hxs .base B), rfl⟩, ?_⟩
    obtain ⟨_, hnode, _⟩ := hP'
    obtain ⟨_, _, hleaf⟩ := hS'
    cases xs with
    | nil =>
      intro fs tparams inv' eq' hc _
      rw [hleaf] at hc
      cases hc
      exact .nil
    | cons e rest =>
      cases e
      intro fs tparams inv' eq' hc _
      rw [hnode] at hc
      cases hc
      exact .cons (fun h => by simp [isArrow] at h) (.cons (fun h => by simp [isArrow] at h)
        (.cons (fun h => by simp [isArrow] at h) .nil))
  · cases hk

/-- The encodings of the values of the variables of the input with bags are values of their
types in the encoded input. -/
theorem vars_typed (hO : O.Sound) {N : Inox.Bags.Names} {inv bi eq : Id} {Re : InputRead}
    (hTW : O.TypingWF Re.program)
    (hN : N.Distinct) (hP : HasBags N Re.program) (hS : HasSort N inv bi eq Re.program)
    (B : List Binding) :
    ∀ (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) (vs : List Value),
      varsOk N r0 re rc = true → List.Forall₂ (fun v T => Good v T) vs (r0.map Prod.snd) →
      List.Forall₂ (fun v T => (Inox.Simplified.OfTy Re.ctors Re.sorts T v ∧
          O.has_type Re.program (.Env [] B) v T = true ∧ isFnTy T = false) ∨
        (O.has_type Re.program (.Env [] B) v T = true ∧ isFnTy T = true))
        (vs.map (encVal N)) (re.map Prod.snd) ∧
      List.Forall₂ (fun v T => FieldFns O Re T v) (vs.map (encVal N)) (re.map Prod.snd)
  | [], [], [], [], _, _ => ⟨.nil, .nil⟩
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc, v :: vs, h, hg => by
    simp only [varsOk, Bool.and_eq_true] at h
    cases hg with
    | cons hv hrest =>
    obtain ⟨h1, h2⟩ := enc_typed hO hN hP hS h.1.2 hv B
    obtain ⟨r1, r2⟩ := vars_typed hO hTW hN hP hS B r0 re rc vs h.2 hrest
    exact ⟨.cons (.inl h1) r1, .cons h2 r2⟩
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

theorem elems_int (hO : O.Sound) {N : Inox.Bags.Names} {P : Program} (hTW : O.TypingWF P) (bs : List Binding)
    (vs : List Value) :
    O.params_have_types P (Env.Env (bind_types [N.T] [.IntegerType] []) bs) vs
      [.Param N.x (.TypeParameter N.T)] = true ↔ ∃ v, vs = [v] ∧ IsInt v := by
  have hw : O.WF (.params_have_types P (Env.Env (bind_types [N.T] [.IntegerType] []) bs) vs
      [.Param N.x (.TypeParameter N.T)]) := by
    cases vs with
    | nil => wf_leaf
    | cons v rest =>
      refine Oracle.WF.params_cons ⟨_, Oracle.Det.tparam (u := .IntegerType) (uenv := [])
        (y := N.T) (by simp [bind_types, env_types, lookup_type])
        (Oracle.Det.leaf (β := prim_has_type v .IntegerType) fun _ _ => rfl)⟩ ?_
      cases rest <;> wf_leaf
  rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wfc hw)]
  cases vs with
  | nil => simp
  | cons v rest =>
    simp only []
    rw [chain_has_type hO (fun _ _ => by wf_leaf) (has_type_int_env hO P) (.step (N := N) .base) bs v]
    cases rest with
    | nil =>
      (rw [(hTW.so hO).params_have_types] <;> try (first | twf))
      simp only [Bool.and_true]
      constructor
      · intro h
        exact ⟨v, rfl, (has_type_int hO P _ v).1 h⟩
      · rintro ⟨w, hw, hi⟩
        cases hw
        exact (has_type_int hO P _ v).2 hi
    | cons w rest =>
      (rw [(hTW.so hO).params_have_types] <;> try (first | twf))
      simp

theorem elem_int {t : Ty} (h : (match t with | .IntegerType => true | _ => false) = true) :
    t = .IntegerType := by
  cases t <;> simp_all

/-- What `Coverage.encoded` assumes of the programs, where the check holds. -/
theorem base_of (hO : O.Sound) {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (hTW : O.TypingWF Re.program)
    (hnames : C.names = L.N)
    (hb : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hsig : sigEmpty C = true) (hext : (C.sig.extEq || !R0.extEq) = true) :
    Base O R0.program Re.program C.names IsInt valEq .IntegerType (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 := by
  rw [hnames]
  obtain ⟨hN, hP, hS, hQ, h1, h2, h12⟩ := bagsCheck_sound hb
  simp only [sigEmpty, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, _⟩, _⟩, hs⟩, _⟩, hpc⟩, hm⟩, _⟩ := hsig
  exact {
    sound := hO, typing := hTW, names := hN, bags := hP, sort := hS, equals := hQ,
    h12 := h12, keyS := keyEq_int hO _, key := keyEq_int hO _, keyOS := keyEq_none _,
    keyO := keyEq_none _
    elems := elems_int hO hTW
    ctorS := fun c s fs h => by simp [CSig.sig, hc] at h
    ctor := fun c s fs h => by simp [CSig.sig, hc] at h
    pctorS := fun c s fs h => by simp [CSig.sig, hpc] at h
    pctor := fun c s fs h => by simp [CSig.sig, hpc] at h
    merge := fun f g h => by simp [CSig.sig, hm] at h
    simple := trivial
    elemsS := fun v => has_type_int hO _ _ v
    ints := fun _ => rfl
    sortK := fun s _ v h => by
      cases h with
      | adt h' _ => simp [CSig.sig, hc] at h'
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
      simp [CSig.sig, hs] at h }

/-- A solution of the input with bags gives one of the encoded input, where the check holds. -/
theorem solution_encoded (hO : O.Sound) {certificate : Logos.Sexp} {R0 Re : InputRead}
    (hTW0 : O.TypingWF R0.program) (hTW : O.TypingWF Re.program)
    (h : check certificate R0 Re = true) {vs : List Value} (hs : InputSolution O R0 vs) :
    ∃ vs', InputSolution O Re vs' := by
  unfold check at h
  split at h
  · next L _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnames, hb⟩, hsig⟩, hext⟩, hft0⟩, hftE⟩, huE⟩, hvars⟩, hqs⟩ := h
    have hB := base_of (O := O) hO hTW hnames hb hsig hext
    obtain ⟨hN, hP, hS, _⟩ := bagsCheck_sound hb
    have hsig' := hsig
    simp only [sigEmpty, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hsig'
    obtain ⟨⟨⟨⟨⟨⟨⟨_, hf⟩, hu⟩, _⟩, hfa⟩, _⟩, _⟩, hel⟩ := hsig'
    have hel := elem_int hel
    obtain ⟨hty, _, bs, hbind, hq⟩ := hs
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
    have hvt := vars_typed (O := O) hO hTW hN hP hS (encBinds L.N bs) _ _ _ vs hvars hgood
    refine ⟨vs.map (encVal L.N), ?_, hvt.2, encBinds L.N bs, hbind', ?_⟩
    · rw [htyOfE, bindsOf_eq hbind']
      exact hvt.1
    · intro q hq'
      obtain ⟨p, hp, rfl⟩ := queries_snd _ _ _ hqs q hq'
      exact henc p hp
  · cases h

end

section
-- the typing of function values that the theorems on the encoded input are of: without it, `hinst`
-- would be of the instance `FunTyping.any`
variable [FunTyping]

/-- The input with bags has no solution, whatever the interpretations of its uninterpreted
functions, where its encoding `Re` has none (`no_input_solution_at`) and the check holds. -/
theorem no_input_solution_bags {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R0 Re : InputRead} {L0 : Link}
    (hreached : reachedCheckU r (L0.refinements Re) (resultRefsOf Re r L0) L0.fnT.isEmpty
      (appRefsOf Re r L0) [] [] (witFlag Re r L0) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR0 : readInput certificate sk ms gd ps = .ok R0)
    (_hRe : readInput (encodedInput certificate) sk ms true ps = .ok Re)
    (hlink : linkCheck Re r L0 = true) (htyped : typedCheck Re r L0 = true)
    (hft : Re.funTysOk = true) (hfnT : fnTCheck Re r L0 = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs Re r L0)) (hbags : check certificate R0 Re = true)
    (hTW : O.TypingWF Re.program) (hTQ : O.TypingWF (linkProgram Re r L0)) :
    ∀ (is : List Interpretation), O.TypingWF { R0 with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hTW0 vs hs
  have hu : Re.unintTys = [] := by
    unfold check at hbags
    split at hbags
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hbags
      exact hbags.1.1.2
    · cases hbags
  have hit : Re.InterpsTyped O :=
    ⟨fun f T h => by simp [hu] at h, fun f tparams T h => by simp [hu] at h⟩
  obtain ⟨vs', hs'⟩ := solution_encoded hO (R0 := { R0 with interps := is }) hTW0 hTW hbags hs
  exact no_input_solution_at sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc hreached hplain hlink htyped hft
    hfnT hinst hit hTW hTQ vs' hs'

omit [FunTyping] in
theorem unintTys_of_check {certificate : Logos.Sexp} {R0 Re : InputRead}
    (h : check certificate R0 Re = true) : Re.unintTys = [] := by
  unfold check at h
  split at h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.1.1.2
  · cases h

/-- `no_input_solution_bags`, where the facts that the check doesn't cover are trusted, of the
encoded input (`InputTrusted`). -/
theorem no_input_solution_bagsTr {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R0 Re : InputRead} {L0 : Link}
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (htrustF : InputTrusted O Re r L0)
    {sk ms gd ps : Bool} (_hR0 : readInput certificate sk ms gd ps = .ok R0)
    (_hRe : readInput (encodedInput certificate) sk ms true ps = .ok Re)
    (hlink : linkCheck Re r L0 = true) (htyped : typedCheck Re r L0 = true)
    (hft : Re.funTysOk = true) (hfnT : fnTCheck Re r L0 = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs Re r L0)) (hbags : check certificate R0 Re = true)
    (hTW : O.TypingWF Re.program) (hTQ : O.TypingWF (linkProgram Re r L0)) :
    ∀ (is : List Interpretation), O.TypingWF { R0 with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hTW0 vs hs
  have hu := unintTys_of_check hbags
  have hit : Re.InterpsTyped O :=
    ⟨fun f T h => by simp [hu] at h, fun f tparams T h => by simp [hu] at h⟩
  obtain ⟨vs', hs'⟩ := solution_encoded hO (R0 := { R0 with interps := is }) hTW0 hTW hbags hs
  exact no_input_solution_atTr sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc hapart hplain htrustF (List.Subset.refl _) hlink
    htyped hft hfnT hinst hit hTW hTQ (guards_sub_steps hr _) vs' hs'

end

end Inox.BagInput
