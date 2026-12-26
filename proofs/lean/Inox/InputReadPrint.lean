module
public import Inox.InputRoundTrip
public import Inox.InputSums
import all Inox.InputRoundTrip
import all Inox.InputPrint
import all Inox.Reading
import all Logos.Sexp
@[expose] public section

/-! # The round trip of the expressions

`read_print`: the reader reads the print of an expression that meets `ExprOk` back as `readBack` of
it, at any fuel above its size; `read_prints` and `read_stores` are the same for lists of
expressions and the updates of a map. -/

namespace Inox.InputPrint
open Inox.Semantics Inox.Input Logos

/-! ## The unions of a bag -/

/-- Two lists whose elements are related one by one. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem Forall2.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {as : List α} {bs : List β}, Forall2 R as bs → Forall2 S as bs
  | _, _, .nil => .nil
  | _, _, .cons r rs => .cons (h _ _ r) (rs.imp h)

/-- The prints of the key and the value of a pair read back as `r` at any fuel from `K`. -/
def PairReads (c : Ctx) (K : Nat) (q : Sexp × Sexp) (r : Expr × Expr) : Prop :=
  ∀ j, K ≤ j → readExpr c j q.1 = .ok r.1 ∧ readExpr c j q.2 = .ok r.2

theorem forall₂_zip {α β γ : Type} {R : α → β → Prop} (ms : List γ) :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys →
      Forall2 (fun x y => x.1 = y.1 ∧ R x.2 y.2) (ms.zip xs) (ms.zip ys)
  | _, _, .nil => by cases ms <;> exact .nil
  | _, _, .cons h hs => by
    cases ms with
    | nil => exact .nil
    | cons m ms => exact .cons ⟨rfl, h⟩ (forall₂_zip ms hs)

theorem forall₂_map_fst {α β γ : Type} {R : α → β → Prop} :
    ∀ {xs : List (γ × α × α)} {ys : List (γ × β × β)},
      Forall2 (fun x y => x.1 = y.1 ∧ R x.2.1 y.2.1) xs ys →
      Forall2 R (xs.map (·.2.1)) (ys.map (·.2.1))
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.2 (forall₂_map_fst hs)

theorem forall₂_select {α β : Type} {R : α → β → Prop} :
    ∀ (m : List Bool) {xs : List α} {ys : List β}, Forall2 R xs ys →
      Forall2 R (select m xs) (select m ys)
  | [], _, _, _ => by simp only [select]; exact .nil
  | _ :: _, _, _, .nil => by simp only [select]; exact .nil
  | true :: m, _, _, .cons h hs => .cons h (forall₂_select m hs)
  | false :: m, _, _, .cons _ hs => forall₂_select m hs

mutual
theorem sexpEq_eq : ∀ (a b : Sexp), sexpEq a b = true → a = b
  | .atom x, .atom y, h => by simp only [sexpEq, beq_iff_eq] at h; rw [h]
  | .expr xs, .expr ys, h => by simp only [sexpEq] at h; rw [sexpsEq_eq xs ys h]
  | .atom _, .expr _, h => by simp [sexpEq] at h
  | .expr _, .atom _, h => by simp [sexpEq] at h
theorem sexpsEq_eq : ∀ (xs ys : List Sexp), sexpsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [sexpsEq, Bool.and_eq_true] at h
    rw [sexpEq_eq x y h.1, sexpsEq_eq xs ys h.2]
  | [], _ :: _, h => by simp [sexpsEq] at h
  | _ :: _, [], h => by simp [sexpsEq] at h
end

/-- The pairs of the unions of `xs`, each with the later keys that its mask selects, as
`bagSteps` reads them. -/
def stepsOf : List (List Bool × Sexp × Sexp) → List (List Sexp × Sexp × Sexp)
  | [] => []
  | (m, k, v) :: ps => (select m (ps.map (·.2.1)), k, v) :: stepsOf ps

theorem stepsOf_map_snd : ∀ (xs : List (List Bool × Sexp × Sexp)),
    (stepsOf xs).map (·.2) = xs.map (·.2)
  | [] => rfl
  | (_, _, _) :: xs => by simp only [stepsOf, List.map_cons, stepsOf_map_snd xs]

theorem stepsOf_map_key : ∀ (xs : List (List Bool × Sexp × Sexp)),
    (stepsOf xs).map (·.2.1) = xs.map (·.2.1)
  | [] => rfl
  | (_, _, _) :: xs => by simp only [stepsOf, List.map_cons, stepsOf_map_key xs]

theorem stepsOf_length : ∀ (xs : List (List Bool × Sexp × Sexp)), (stepsOf xs).length = xs.length
  | [] => rfl
  | (_, _, _) :: xs => by simp only [stepsOf, List.length_cons, stepsOf_length xs]

theorem mapM_eqs (k : Sexp) (f : Sexp → Option Sexp) (hf : ∀ a, f (.expr [.atom "=", a, k]) = some a) :
    ∀ (ss : List Sexp), (ss.map (fun a => Sexp.expr [.atom "=", a, k])).mapM f = some ss
  | [] => rfl
  | x :: ss => by
    rw [List.map_cons, List.mapM_cons, mapM_eqs k f hf ss, hf]
    rfl

theorem bagCompares_or (k x y : Sexp) (ss : List Sexp) :
    bagCompares k (.expr (.atom "or" :: (x :: y :: ss).map (fun a => Sexp.expr [.atom "=", a, k]))) =
      some (x :: y :: ss) := by
  simp only [bagCompares, List.map_cons]
  rw [List.mapM_cons, List.mapM_cons, mapM_eqs k _ (fun a => by simp [sexpEq_refl]) ss]
  simp [sexpEq_refl]

/-- The unions of the pairs `xs` from unions `b` that `bagSteps` reads, as `bagSteps` reads them. -/
theorem bagSteps_unionsFrom : ∀ (xs : List (List Bool × Sexp × Sexp)) (b t : Sexp)
    (ps0 : List (List Sexp × Sexp × Sexp)), bagSteps b = some (t, ps0) →
    bagSteps (unionsFrom printOps b xs) = some (t, ps0 ++ stepsOf xs)
  | [], b, t, ps0, h => by simpa [unionsFrom, stepsOf] using h
  | (m, k, v) :: xs, b, t, ps0, h => by
    simp only [unionsFrom, stepsOf]
    rw [bagSteps_unionsFrom xs _ t (ps0 ++ [(select m (xs.map (·.2.1)), k, v)]) ?_,
      List.append_assoc]
    · rfl
    generalize select m (xs.map (·.2.1)) = ss
    rcases ss with _ | ⟨x, _ | ⟨y, ss⟩⟩
    · simp [printOps, bagSteps, h]
    · simp [printOps, bagSteps, h, bagCompares, sexpEq_refl]
    · have := bagCompares_or k x y ss
      simp only [List.map_cons] at this
      simp [printOps, bagSteps, sexpEq_refl, this, h]

theorem forall2_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Forall2 R as bs → ∀ b ∈ bs, ∃ a, (a, b) ∈ as.zip bs ∧ R a b
  | _, _, .nil, _, hb => by simp at hb
  | a :: _, b :: _, .cons h hs, b', hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, by simp, h⟩
    · obtain ⟨a', ha', h'⟩ := forall2_mem_right hs b' hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem forall2_of_mem_zip {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Forall2 R as bs → ∀ a b, (a, b) ∈ as.zip bs → R a b
  | _, _, .nil, _, _, hb => by simp at hb
  | _ :: _, _ :: _, .cons h hs, a', b', hb => by
    rcases List.mem_cons.1 hb with e | hb
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact h
    · exact forall2_of_mem_zip hs a' b' hb

theorem select_sub {α : Type} : ∀ (m : List Bool) (xs : List α), ∀ x ∈ select m xs, x ∈ xs
  | true :: m, y :: xs, x, hx => by
    simp only [select, List.mem_cons] at hx ⊢
    rcases hx with h | h
    · exact .inl h
    · exact .inr (select_sub m xs x h)
  | false :: m, _ :: xs, x, hx => by
    simp only [select] at hx; exact List.mem_cons_of_mem _ (select_sub m xs x hx)
  | [], _, x, hx => by simp [select] at hx
  | _ :: _, [], x, hx => by simp [select] at hx

/-- A later key that the key `key` isn't compared with is a literal other than `key`, or equals one
it is compared with. -/
theorem bagCompared_covers (N : Names) (key : Expr) : ∀ (seen ks : List Expr) (qs : List Sexp),
    Forall2 (fun k q => printExpr N k = some q) ks qs → ∀ k q, (k, q) ∈ ks.zip qs →
      (∃ s ∈ seen, exprBeq s k = true) ∨ (∃ x ∈ select (bagCompared key seen ks) qs, sexpEq q x = true) ∨
      (isBagLit k = true ∧ isBagLit key = true ∧ exprBeq k key = false)
  | _, _, _, .nil, _, _, hk => by simp at hk
  | seen, k0 :: ks, q0 :: qs, .cons h0 hs, k, q, hk => by
    simp only [bagCompared]
    by_cases hc : ((isBagLit k0 && isBagLit key && !exprBeq k0 key) || seen.any (exprBeq · k0)) = true
    · simp only [hc, ↓reduceIte, select]
      rcases List.mem_cons.1 hk with e | hk
      · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hc
        rcases hc with ⟨⟨h1, h2⟩, h3⟩ | ⟨s, hs, he⟩
        · exact .inr (.inr ⟨h1, h2, h3⟩)
        · exact .inl ⟨s, hs, he⟩
      · exact bagCompared_covers N key seen ks qs hs k q hk
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, select]
      rcases List.mem_cons.1 hk with e | hk
      · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact .inr (.inl ⟨q, List.mem_cons_self, sexpEq_refl q⟩)
      · rcases bagCompared_covers N key (k0 :: seen) ks qs hs k q hk with ⟨s, hs', he⟩ | ⟨x, hx, he⟩ | h
        · rcases List.mem_cons.1 hs' with rfl | hs'
          · have := exprBeq_eq _ _ he; subst this
            have hq := forall2_of_mem_zip hs _ _ ‹(_, q) ∈ ks.zip qs›
            rw [h0] at hq; cases hq
            exact .inr (.inl ⟨q0, List.mem_cons_self, sexpEq_refl q0⟩)
          · exact .inl ⟨s, hs', he⟩
        · exact .inr (.inl ⟨x, List.mem_cons_of_mem _ hx, he⟩)
        · exact .inr (.inr h)

theorem bagCompared_length (key : Expr) : ∀ (seen ks : List Expr), (bagCompared key seen ks).length = ks.length
  | _, [] => rfl
  | seen, k :: ks => by
    simp only [bagCompared]; split <;> simp [bagCompared_length]

theorem bagMasks_length : ∀ (ks : List Expr), (bagMasks ks).length = ks.length
  | [] => rfl
  | _ :: ks => by simp [bagMasks, bagMasks_length ks]

theorem forall2_length {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Forall2 R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [forall2_length hs]

theorem map_zip_snd_fst {γ : Type} : ∀ (ms : List γ) (qs : List (Sexp × Sexp)),
    ms.length = qs.length → (ms.zip qs).map (·.2.1) = qs.map (·.1)
  | [], [], _ => rfl
  | _ :: ms, _ :: qs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.map_cons, map_zip_snd_fst ms qs h]

theorem forall2_map_right {α β γ : Type} {R : α → γ → Prop} {f : β → γ} :
    ∀ {as : List α} {bs : List β}, Forall2 (fun a b => R a (f b)) as bs → Forall2 R as (bs.map f)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (forall2_map_right hs)

/-- The unions of the pairs of a bag that Inox prints pass the check of the reader, where its
literal keys print as literals and different literal keys differently. -/
theorem bagStepsOk_print (N : Names) : ∀ (ks : List Expr) (qs : List (Sexp × Sexp)),
    Forall2 (fun k q => printExpr N k = some q.1) ks qs →
    (∀ a ∈ ks, isBagLit a = true → ∀ s, printExpr N a = some s → bagLitS s = true) →
    (∀ a ∈ ks, ∀ b ∈ ks, isBagLit a = true → isBagLit b = true → exprBeq a b = false →
      printExpr N a ≠ printExpr N b) →
    bagStepsOk (stepsOf ((bagMasks ks).zip qs)) = true
  | _, _, .nil, _, _ => rfl
  | k :: ks, q :: qs, .cons h0 hs, hlit, hne => by
    have hl := forall2_length hs
    have hmap := map_zip_snd_fst (bagMasks ks) qs (by rw [bagMasks_length, hl])
    have hs1 : Forall2 (fun k q => printExpr N k = some q) ks (qs.map (·.1)) :=
      forall2_map_right hs
    simp only [bagMasks, List.zip_cons_cons, stepsOf, bagStepsOk, stepsOf_map_key, hmap, Bool.and_eq_true,
      List.all_eq_true, List.any_eq_true]
    refine ⟨⟨fun x hx => ⟨x, select_sub _ _ x hx, sexpEq_refl x⟩, fun k' hk' => ?_⟩,
      bagStepsOk_print N ks qs hs (fun a ha => hlit a (List.mem_cons_of_mem _ ha))
        (fun a ha b hb => hne a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    obtain ⟨kk, hz, hkk⟩ := forall2_mem_right hs1 k' hk'
    rcases bagCompared_covers N k [] ks _ hs1 kk k' hz with ⟨_, hs', _⟩ | ⟨x, hx, he⟩ | ⟨h1, h2, h3⟩
    · simp at hs'
    · simp only [Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨x, hx, he⟩
    · have hkm : kk ∈ ks := List.of_mem_zip hz |>.1
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine .inr ⟨⟨hlit kk (List.mem_cons_of_mem _ hkm) h1 k' hkk, hlit k List.mem_cons_self h2 _ h0⟩, ?_⟩
      cases he : sexpEq k' q.1
      · rfl
      · exact absurd (by rw [hkk, h0, sexpEq_eq _ _ he]) (hne kk (List.mem_cons_of_mem _ hkm) k
          List.mem_cons_self h1 h2 h3)

/-- What a bag literal prints as is a literal for the reader's check of the unions. -/
theorem bagLitS_print (N : Names) (c : Ctx) (e : Expr) (he : isBagLit e = true) (hok : ExprOk N c e)
    (s : Sexp) (hp : printExpr N e = some s) : bagLitS s = true := by
  cases e <;> simp only [isBagLit, reduceCtorEq] at he <;>
    simp only [printExpr, Option.some.injEq] at hp <;> subst hp
  case IntegerLiteral i =>
    unfold intLit; split
    · simp only [num, bagLitS, litAtom, repr_isEmpty, repr_all_isDigit, Bool.not_false,
        Bool.and_self, Bool.true_or]
    · simp only [num, bagLitS, repr_isEmpty, repr_all_isDigit, Bool.not_false, Bool.and_self]
  case BVLiteral sg w v =>
    unfold bvLit bitsLit; split
    · simp [bagLitS, litAtom, binOf_toList]
    · simp [bagLitS, binOf_toList]
  case BooleanLiteral b => cases b <;> simp [bagLitS, litAtom]
  case CharLiteral => rfl
  case StringLiteral cs =>
    simp only [ExprOk] at hok
    simp only [strLit, bagLitS, litAtom, strChars_strLit cs hok, Option.isSome_some, Bool.or_true]
  case UnitLiteral => simp [bagLitS, litAtom]

theorem expr_sizeOf_pos (e : Expr) : 1 ≤ sizeOf e := by
  cases e <;> simp <;> omega

/-- The size of a list of pairs bounds those of its pairs, with two for each pair to spare. -/
theorem pair_sizeOf_le : ∀ (ps : List ExprPair), (1 + 3 * ps.length ≤ sizeOf ps) ∧
    ∀ p ∈ ps, sizeOf p + 2 * ps.length ≤ sizeOf ps
  | [] => by simp
  | .ExprPair a b :: ps => by
    have ih := pair_sizeOf_le ps
    have := expr_sizeOf_pos a
    have := expr_sizeOf_pos b
    simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec, List.length_cons,
      List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, by omega, fun p hp => ?_⟩
    have := ih.2 p hp
    omega

theorem printPairs_length {N : Names} : ∀ {ps : List ExprPair} {qs : List (Sexp × Sexp)},
    printPairs N ps = some qs → qs.length = ps.length
  | [], qs, h => by simp [printPairs] at h; subst h; rfl
  | .ExprPair a b :: ps, qs, h => by
    rcases ha : printExpr N a with _ | sa <;> rcases hb : printExpr N b with _ | sb <;>
      rcases hr : printPairs N ps with _ | r <;> simp [printPairs, ha, hb, hr] at h
    subst h
    simp [printPairs_length hr]

theorem readBackPairs_length (N : Names) (c : Ctx) :
    ∀ (ps : List ExprPair), (readBackPairs N c ps).length = ps.length
  | [] => by simp [readBackPairs]
  | .ExprPair _ _ :: ps => by simp [readBackPairs, readBackPairs_length N c ps]

theorem printPairs_keys (N : Names) : ∀ {ps : List ExprPair} {qs : List (Sexp × Sexp)},
    printPairs N ps = some qs → Forall2 (fun k q => printExpr N k = some q.1) (ps.map pairKey) qs
  | [], qs, h => by simp [printPairs] at h; subst h; exact .nil
  | .ExprPair a b :: ps, qs, h => by
    rcases ha : printExpr N a with _ | sa <;> rcases hb : printExpr N b with _ | sb <;>
      rcases hr : printPairs N ps with _ | r <;> simp [printPairs, ha, hb, hr] at h
    subst h
    exact .cons ha (printPairs_keys N hr)

theorem pairsOk_keys (N : Names) (c : Ctx) : ∀ {ps : List ExprPair}, PairsOk N c ps →
    ∀ a ∈ ps.map pairKey, ExprOk N c a
  | [], _, a, ha => by simp at ha
  | .ExprPair x y :: ps, h, a, ha => by
    simp only [PairsOk] at h
    simp only [List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact pairsOk_keys N c h.2.2 a ha

theorem bagSteps_shape {s t : Sexp} {p : List Sexp × Sexp × Sexp} {ps : List (List Sexp × Sexp × Sexp)}
    (h : bagSteps s = some (t, p :: ps)) :
    (∃ a b, s = .expr [.atom "bag.union", a, b]) ∨ ∃ i a b, s = .expr [.atom "ite", i, a, b] := by
  unfold bagSteps at h; split at h
  · simp at h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩
  · simp at h

/-- The unions of a bag of several pairs that the reader reads back as a bag, read back. -/
theorem read_chain (c : Ctx) (m : Nat) {s t : Sexp} {ps : List (Sexp × Sexp)}
    (h : bagChain s = some (t, ps)) :
    readExpr c (m + 1) s = (do
      let qs ← ps.mapM fun (k, v) => do pure (ExprPair.ExprPair (← readExpr c m k) (← readExpr c m v))
      pure (.FiniteBag qs (← tyRead c t))) := by
  have h0 := h
  unfold bagChain at h0; split at h0
  · rename_i hs
    rcases bagSteps_shape hs with ⟨a, b, rfl⟩ | ⟨i, a, b, rfl⟩
    · exact read_bagChain c m a b h
    · exact read_iteChain c m i a b h
  · simp at h0

theorem read_pairsM (c : Ctx) (K m : Nat) (hK : K ≤ m) : ∀ (rs : List ExprPair) (qs : List (Sexp × Sexp)),
    Forall2 (PairReads c K) qs (rs.map pairPair) →
    qs.mapM (fun (k, v) => do pure (ExprPair.ExprPair (← readExpr c m k) (← readExpr c m v))) =
      .ok rs
  | [], _, h => by cases h; rfl
  | .ExprPair a b :: rs, (sk, sv) :: qs, h => by
    cases h with
    | cons h hs =>
      obtain ⟨h1, h2⟩ := h m hK
      rw [List.mapM_cons, read_pairsM c K m hK rs qs hs]
      simp only [pairPair] at h1 h2
      simp only [h1, h2]; rfl

/-- A literal of a bag reads back from its print. -/
theorem read_lit (N : Names) (c : Ctx) (e : Expr) (s : Sexp) (n : Nat) (he : isBagLit e = true)
    (hok : ExprOk N c e) (hp : printExpr N e = some s) (hn : sizeOf e < n) :
    readExpr c n s = .ok (readBack N c e) := by
  cases e <;> simp only [isBagLit, Bool.false_eq_true] at he
  case UnitLiteral =>
      obtain ⟨m, rfl⟩ := fuel_succ hn
      simp [printExpr] at hp; subst hp
      rw [read_atom]; simp [String.all_bool_eq, readBack]
  case IntegerLiteral i =>
      simp [printExpr] at hp; subst hp
      have := int_sizeOf_pos i
      simp only [Expr.IntegerLiteral.sizeOf_spec] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [read_intLit]
      simp only [readBack]
  case BVLiteral sg w v =>
      simp [printExpr] at hp; subst hp
      simp only [ExprOk] at hok
      obtain ⟨hw, h0, h1⟩ := hok
      have hw' : ((w.toNat : Nat) : Int) = w := by omega
      simp only [Expr.BVLiteral.sizeOf_spec] at hn
      have := int_sizeOf_pos w
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      cases sg
      · simp only [bvLit, Bool.false_eq_true, ite_false, bitsLit]
        rw [read_unsigned, read_binOf c m w.toNat v h0 h1, hw']
        rfl
      · simp only [bvLit, ite_true, bitsLit]
        rw [read_binOf c (m + 1) w.toNat v h0 h1, hw']
        rfl
  case BooleanLiteral b =>
      obtain ⟨m, rfl⟩ := fuel_succ hn
      simp [printExpr] at hp; subst hp
      cases b <;> (rw [read_atom]; simp [String.all_bool_eq, readBack])
  case CharLiteral k =>
      obtain ⟨m, rfl⟩ := fuel_succ hn
      simp [printExpr] at hp; subst hp
      simp only [ExprOk] at hok
      rw [read_char c m k.toNat (by omega)]
      show Except.ok (Expr.CharLiteral _) = _
      simp only [readBack]
      congr 2; omega
  case StringLiteral cs =>
      obtain ⟨m, rfl⟩ := fuel_succ hn
      simp only [printExpr, Option.some.injEq] at hp; subst hp
      simp only [ExprOk] at hok
      have hl : (String.ofList ('"' :: cs.flatMap strChar ++ ['"'])).toList =
          '"' :: (cs.flatMap strChar ++ ['"']) := by simp
      have hd : (String.ofList ('"' :: cs.flatMap strChar ++ ['"'])).all Char.isDigit = false := by
        rw [String.all_bool_eq, hl]; simp
      have hne : ∀ t : String, '"' ∉ t.toList →
          String.ofList ('"' :: cs.flatMap strChar ++ ['"']) ≠ t := by
        intro t ht e; rw [← e, hl] at ht; simp at ht
      rw [strLit, read_atom]
      simp only [hd, Bool.and_false, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by simpa using hne "true" (by simp)), ite_eq_right (by simpa using hne "false" (by simp)),
        ite_eq_right (by simpa using hne "tuple.unit" (by simp)), strChars_strLit cs hok]
      rfl

/-- Different literals of a bag read back as different expressions. -/
theorem readBack_lit_inj (N : Names) (c : Ctx) (a b : Expr) (ha : isBagLit a = true)
    (hb : isBagLit b = true) (h : readBack N c a = readBack N c b) : a = b := by
  cases a <;> simp only [isBagLit, Bool.false_eq_true] at ha <;>
    cases b <;> simp only [isBagLit, Bool.false_eq_true] at hb <;>
    simp only [readBack] at h <;> (repeat' split at h) <;> simp_all

/-- Different literal keys of a bag print differently. -/
theorem print_lit_ne (N : Names) (c : Ctx) (a b : Expr) (ha : isBagLit a = true)
    (hb : isBagLit b = true) (hoka : ExprOk N c a) (hokb : ExprOk N c b) (hab : exprBeq a b = false) :
    printExpr N a ≠ printExpr N b := by
  intro e
  rcases hs : printExpr N a with _ | s
  · cases a <;> simp [isBagLit, printExpr] at ha hs
  · have r1 := read_lit N c a s (sizeOf a + sizeOf b + 1) ha hoka hs (by omega)
    have r2 := read_lit N c b s (sizeOf a + sizeOf b + 1) hb hokb (e ▸ hs) (by omega)
    rw [r1] at r2
    have := readBack_lit_inj N c a b ha hb (by injection r2)
    subst this; rw [exprBeq_refl] at hab; cases hab

/-! ### The unions of a bag, read back part by part

Where the reader reads the unions of a bag of several pairs as the bag of the pairs, it reads each
pair at the fuel of the unions. Where it reads unions whose print isn't of a bag that it reads as
such (`bagChain`), it reads them as the unions and conditionals that they are, and the bag of the
pairs is then found in what it reads (`rbPairs`). -/

/-- The reading of a pair of the unions of a bag. -/
def pairRd (c : Ctx) (n : Nat) : Sexp × Sexp → Except String ExprPair :=
  fun (k, v) => do pure (ExprPair.ExprPair (← readExpr c n k) (← readExpr c n v))

theorem mapM_snoc_ok {f : Sexp × Sexp → Except String ExprPair} :
    ∀ {l : List (Sexp × Sexp)} {x : Sexp × Sexp} {ps : List ExprPair} {p : ExprPair},
    l.mapM f = .ok ps → f x = .ok p → (l ++ [x]).mapM f = .ok (ps ++ [p])
  | [], x, ps, p, h, hx => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [List.nil_append, List.mapM_cons, List.mapM_nil, hx]
    rfl
  | y :: l, x, ps, p, h, hx => by
    rw [List.mapM_cons] at h
    rcases hy : f y with _ | q <;> rw [hy] at h
    · cases h
    rcases hl : l.mapM f with _ | qs <;> simp only [hl, bind, Except.bind] at h
    · cases h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [List.cons_append, List.mapM_cons, hy, mapM_snoc_ok hl hx]
    rfl

theorem bagChain_steps {s st t : Sexp} {steps : List (List Sexp × Sexp × Sexp)}
    {qs : List (Sexp × Sexp)} (hs : bagSteps s = some (st, steps)) (h : bagChain s = some (t, qs)) :
    t = st ∧ qs = steps.map (·.2) := by
  unfold bagChain at h
  rw [hs] at h
  split at h
  · rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · cases h
  · cases h

/-- What the reader reads the unions of a bag as, where it reads them as the bag of their pairs. -/
theorem read_chain_all (c : Ctx) {s st : Sexp} {steps : List (List Sexp × Sexp × Sexp)} {r : Expr}
    {K : Nat} {t : Sexp} {qs : List (Sexp × Sexp)} (hs : bagSteps s = some (st, steps))
    (hch : bagChain s = some (t, qs)) (hr : ∀ n, K ≤ n → readExpr c (n + 1) s = .ok r) :
    ∃ T ps, r = .FiniteBag ps T ∧ tyRead c st = .ok T ∧
      ∀ n, K ≤ n → (steps.map (·.2)).mapM (pairRd c n) = .ok ps := by
  obtain ⟨rfl, rfl⟩ := bagChain_steps hs hch
  have read_at : ∀ n, K ≤ n → ∃ ps T, (steps.map (·.2)).mapM (pairRd c n) = .ok ps ∧
      tyRead c t = .ok T ∧ r = .FiniteBag ps T := by
    intro n hn
    have h0 := hr n hn
    rw [read_chain c n hch] at h0
    change ((steps.map (·.2)).mapM (pairRd c n) >>= fun qs =>
      tyRead c t >>= fun T => pure (Expr.FiniteBag qs T)) = _ at h0
    rcases e1 : (steps.map (·.2)).mapM (pairRd c n) with _ | ps <;> rw [e1] at h0
    · cases h0
    rcases e2 : tyRead c t with _ | T <;> rw [e2] at h0
    · cases h0
    cases h0
    exact ⟨ps, T, e1, rfl, rfl⟩
  obtain ⟨ps, T, -, e2, rfl⟩ := read_at K (Nat.le_refl K)
  refine ⟨T, ps, rfl, e2, fun n hn => ?_⟩
  obtain ⟨ps', T', e1', -, he⟩ := read_at n hn
  cases he
  exact e1'

/-- The last pair of unions with a singleton, which the reader reads as a bag or as a union. -/
theorem read_last (c : Ctx) {b k v : Sexp} {r : Expr} {K : Nat}
    (hr : ∀ n, K ≤ n → readExpr c (n + 1)
      (.expr [.atom "bag.union", b, .expr [.atom "bag.singleton", k, v]]) = .ok r) :
    ∃ rk rv, lastPair r = some (.ExprPair rk rv) ∧
      ∀ n, K ≤ n → readExpr c n k = .ok rk ∧ readExpr c n v = .ok rv := by
  rcases hch : bagChain (.expr [.atom "bag.union", b, .expr [.atom "bag.singleton", k, v]])
    with _ | ⟨t, qs⟩
  · -- read as a union with the singleton
    have read_at : ∀ n, K ≤ n → ∃ rb rk rv, readExpr c n k = .ok rk ∧ readExpr c n v = .ok rv ∧
        r = .BagUnion rb (.FiniteBag [.ExprPair rk rv]
          (bagElemTy c)) := by
      intro n hn
      have h0 := hr (n + 1) (by omega)
      rw [read_BagUnion c (n + 1) _ _ hch, read_singleton] at h0
      rcases hel : c.elem with _ | T0 <;> simp only [hel] at h0
      · rcases e0 : readExpr c (n + 1) b with _ | _ <;> rw [e0] at h0 <;> cases h0
      simp only [bagElemTy, hel, Option.getD_some]
      rcases e0 : readExpr c (n + 1) b with _ | rb <;> rw [e0] at h0
      · cases h0
      rcases e1 : readExpr c n k with _ | rk <;> rw [e1] at h0
      · cases h0
      rcases e2 : readExpr c n v with _ | rv <;> rw [e2] at h0
      · cases h0
      cases h0
      exact ⟨rb, rk, rv, rfl, rfl, rfl⟩
    obtain ⟨rb, rk, rv, -, -, rfl⟩ := read_at K (Nat.le_refl K)
    refine ⟨rk, rv, rfl, fun n hn => ?_⟩
    obtain ⟨_, rk', rv', e1, e2, he⟩ := read_at n hn
    simp only [Expr.BagUnion.injEq, Expr.FiniteBag.injEq, List.cons.injEq, ExprPair.ExprPair.injEq,
      and_true] at he
    obtain ⟨-, rfl, rfl⟩ := he
    exact ⟨e1, e2⟩
  · -- read as the bag of the pairs, the last of which is the singleton's
    have hs : ∃ st steps, bagSteps (.expr [.atom "bag.union", b, .expr [.atom "bag.singleton", k, v]]) =
        some (st, steps ++ [([], k, v)]) := by
      unfold bagChain at hch
      split at hch
      · rename_i st ps heq
        rw [bagSteps] at heq
        rcases e : bagSteps b with _ | ⟨st', steps⟩ <;> rw [e] at heq
        · cases heq
        exact ⟨st', steps, by rw [bagSteps, e]; rfl⟩
      · cases hch
    obtain ⟨st, steps, hs⟩ := hs
    obtain ⟨T, ps, rfl, -, hp⟩ := read_chain_all c hs hch hr
    have hp0 := hp K (Nat.le_refl K)
    rw [List.map_append, List.mapM_append] at hp0
    rcases e1 : (steps.map (·.2)).mapM (pairRd c K) with _ | ps1 <;>
      simp only [e1, bind, Except.bind] at hp0
    · cases hp0
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil] at hp0
    rcases e2 : pairRd c K (k, v) with _ | p <;> simp only [e2, bind, Except.bind] at hp0
    · cases hp0
    simp only [pure, Except.pure, Except.ok.injEq] at hp0
    subst hp0
    have hpk : ∀ n, K ≤ n → pairRd c n (k, v) = .ok p := by
      intro n hn
      have h1 := hp n hn
      rw [List.map_append, List.mapM_append] at h1
      rcases e3 : (steps.map (·.2)).mapM (pairRd c n) with _ | ps2 <;>
        simp only [e3, bind, Except.bind] at h1
      · cases h1
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil] at h1
      rcases e4 : pairRd c n (k, v) with _ | p' <;> simp only [e4, bind, Except.bind] at h1
      · cases h1
      simp only [pure, Except.pure, Except.ok.injEq] at h1
      have := List.append_inj_right' h1 rfl
      simp only [List.cons.injEq, and_true] at this
      rw [this]
    have hk : ∀ n, K ≤ n → ∃ rk rv, readExpr c n k = .ok rk ∧ readExpr c n v = .ok rv ∧
        p = .ExprPair rk rv := by
      intro n hn
      have h1 := hpk n hn
      simp only [pairRd] at h1
      rcases e5 : readExpr c n k with _ | rk <;> rw [e5] at h1
      · cases h1
      rcases e6 : readExpr c n v with _ | rv <;> rw [e6] at h1
      · cases h1
      cases h1
      exact ⟨rk, rv, rfl, rfl, rfl⟩
    obtain ⟨rk, rv, -, -, rfl⟩ := hk K (Nat.le_refl K)
    refine ⟨rk, rv, by simp [lastPair], fun n hn => ?_⟩
    obtain ⟨rk', rv', e1, e2, he⟩ := hk n hn
    cases he
    exact ⟨e1, e2⟩

theorem bagCompares_shape {k i : Sexp} {ss : List Sexp} (h : bagCompares k i = some ss) :
    (∀ x, i ≠ .expr [.atom "fp.isNaN", x]) ∧ (∀ x z, i ≠ .expr [.atom "bvslt", x, .atom z]) := by
  constructor
  · intro x hx; subst hx; simp [bagCompares] at h
  · intro x z hx; subst hx; simp [bagCompares] at h

/-- **The unions of a bag, read part by part**: where the reader reads `s`, the unions of a bag
with the pairs of `steps`, as `r` at each fuel from `K + 1`, the bag of the pairs is found in `r`,
and the reader reads each pair at each fuel from `K`. -/
theorem read_steps_d (c : Ctx) : ∀ (d : Nat) (s : Sexp) {st : Sexp}
    {steps : List (List Sexp × Sexp × Sexp)} {r : Expr} {K : Nat}, sizeOf s < d →
    bagSteps s = some (st, steps) → (∀ n, K ≤ n → readExpr c (n + 1) s = .ok r) →
    ∃ T ps, rbPairs r = some (T, ps) ∧ tyRead c st = .ok T ∧
      ∀ n, K ≤ n → (steps.map (·.2)).mapM (pairRd c n) = .ok ps
  | 0, _, _, _, _, _, hd, _, _ => absurd hd (Nat.not_lt_zero _)
  | d + 1, s, st, steps, r, K, hd, hs, hr => by
    rcases hch : bagChain s with _ | ⟨t, qs⟩
    · unfold bagSteps at hs
      split at hs
      · -- the empty bag
        rename_i t0
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have h0 := hr K (Nat.le_refl K)
        rw [read_bagempty] at h0
        rcases e : tyRead c t0 with _ | T <;> rw [e] at h0
        · cases h0
        cases h0
        exact ⟨T, [], rfl, rfl, fun _ _ => rfl⟩
      · -- a union with a singleton
        rename_i b k v
        rcases e : bagSteps b with _ | ⟨st', steps'⟩ <;> rw [e] at hs
        · cases hs
        simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have read_at : ∀ n, K ≤ n → ∃ rb rk rv, readExpr c (n + 1) b = .ok rb ∧
            readExpr c n k = .ok rk ∧ readExpr c n v = .ok rv ∧
            r = .BagUnion rb (.FiniteBag [.ExprPair rk rv]
              (bagElemTy c)) := by
          intro n hn
          have h0 := hr (n + 1) (by omega)
          rw [read_BagUnion c (n + 1) _ _ hch, read_singleton] at h0
          rcases hel : c.elem with _ | T0 <;> simp only [hel] at h0
          · rcases e0 : readExpr c (n + 1) b with _ | _ <;> rw [e0] at h0 <;> cases h0
          simp only [bagElemTy, hel, Option.getD_some]
          rcases e0 : readExpr c (n + 1) b with _ | rb <;> rw [e0] at h0
          · cases h0
          rcases e1 : readExpr c n k with _ | rk <;> rw [e1] at h0
          · cases h0
          rcases e2 : readExpr c n v with _ | rv <;> rw [e2] at h0
          · cases h0
          cases h0
          exact ⟨rb, rk, rv, rfl, rfl, rfl, rfl⟩
        obtain ⟨rb, rk, rv, -, -, -, rfl⟩ := read_at K (Nat.le_refl K)
        have hb : ∀ n, K ≤ n → readExpr c (n + 1) b = .ok rb := by
          intro n hn
          obtain ⟨rb', _, _, e0, -, -, he⟩ := read_at n hn
          simp only [Expr.BagUnion.injEq] at he
          rw [e0, he.1]
        obtain ⟨T, ps, hp, ht, hm⟩ := read_steps_d c d b
          (by simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at hd; omega) e hb
        refine ⟨T, ps ++ [.ExprPair rk rv], by simp [rbPairs, hp], ht, fun n hn => ?_⟩
        obtain ⟨_, rk', rv', -, e1, e2, he⟩ := read_at n hn
        simp only [Expr.BagUnion.injEq, Expr.FiniteBag.injEq, List.cons.injEq,
          ExprPair.ExprPair.injEq, and_true] at he
        obtain ⟨-, rfl, rfl⟩ := he
        rw [List.map_append]
        exact mapM_snoc_ok (hm n hn) (by simp only [pairRd, e1, e2]; rfl)
      · -- a conditional, whose other branch is a union with a singleton
        rename_i i b b' k v
        split at hs
        · rename_i hbb
          rcases ec : bagCompares k i with _ | ss <;> rw [ec] at hs
          · cases hs
          rcases e : bagSteps b with _ | ⟨st', steps'⟩ <;> simp only [e] at hs
          · cases hs
          simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have hb' := sexpEq_eq _ _ hbb
          subst hb'
          obtain ⟨hi1, hi2⟩ := bagCompares_shape ec
          have read_at : ∀ n, K ≤ n → ∃ ri rb ru, readExpr c (n + 1) b = .ok rb ∧
              readExpr c (n + 1)
                (.expr [.atom "bag.union", b, .expr [.atom "bag.singleton", k, v]]) = .ok ru ∧
              r = Inox.Input.mkIte ri rb ru := by
            intro n hn
            have h0 := hr (n + 1) (by omega)
            rw [read_ite c (n + 1) _ _ _ hch,
              readIte_plain _ _ _ _ _ (fun x hx => absurd hx (hi1 x))
                (fun x z hx => absurd hx (hi2 x z))] at h0
            rcases e0 : readExpr c (n + 1) i with _ | ri <;> rw [e0] at h0
            · cases h0
            rcases e1 : readExpr c (n + 1) b with _ | rb <;> rw [e1] at h0
            · cases h0
            rcases e2 : readExpr c (n + 1)
                (.expr [.atom "bag.union", b, .expr [.atom "bag.singleton", k, v]]) with _ | ru <;>
              rw [e2] at h0
            · cases h0
            cases h0
            exact ⟨ri, rb, ru, rfl, rfl, rfl⟩
          obtain ⟨ri, rb, ru, -, -, hrr⟩ := read_at K (Nat.le_refl K)
          have hb : ∀ n, K ≤ n → readExpr c (n + 1) b = .ok rb ∧ readExpr c (n + 1)
              (.expr [.atom "bag.union", b, .expr [.atom "bag.singleton", k, v]]) = .ok ru := by
            intro n hn
            obtain ⟨ri', rb', ru', e0, e1, he⟩ := read_at n hn
            rw [hrr] at he
            unfold Inox.Input.mkIte at he
            split at he <;> split at he <;> simp only [Expr.IfExpr.injEq, Expr.PropIf.injEq,
              reduceCtorEq] at he <;> rw [e0, e1, he.2.1, he.2.2] <;> exact ⟨rfl, rfl⟩
          have hbd : sizeOf b < d := by
            simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at hd; omega
          obtain ⟨T, ps, hp, ht, hm⟩ := read_steps_d c d b hbd e fun n hn => (hb n hn).1
          obtain ⟨rk, rv, hl, hkv⟩ := read_last c fun n hn => (hb n hn).2
          refine ⟨T, ps ++ [.ExprPair rk rv], by rw [hrr, rbPairs_mkIte]; simp [hp, hl], ht,
            fun n hn => ?_⟩
          rw [List.map_append]
          exact mapM_snoc_ok (hm n hn) (by simp only [pairRd, (hkv n hn).1, (hkv n hn).2]; rfl)
        · cases hs
      · cases hs
    · obtain ⟨T, ps, rfl, ht, hm⟩ := read_chain_all c hs hch hr
      exact ⟨T, ps, rfl, ht, hm⟩

/-- **The unions of a bag, read part by part**: where the reader reads `s`, the unions of a bag
with the pairs of `steps`, as `r` at each fuel from `K + 1`, the bag of the pairs is found in `r`,
and the reader reads each pair at each fuel from `K`. -/
theorem read_steps (c : Ctx) (s : Sexp) {st : Sexp} {steps : List (List Sexp × Sexp × Sexp)}
    {r : Expr} {K : Nat} (hs : bagSteps s = some (st, steps))
    (hr : ∀ n, K ≤ n → readExpr c (n + 1) s = .ok r) :
    ∃ T ps, rbPairs r = some (T, ps) ∧ tyRead c st = .ok T ∧
      ∀ n, K ≤ n → (steps.map (·.2)).mapM (pairRd c n) = .ok ps :=
  read_steps_d c (sizeOf s + 1) s (Nat.lt_succ_self _) hs hr

theorem bagSteps_of_chain {s : Sexp} {x : Sexp × List (Sexp × Sexp)} (h : bagChain s = some x) :
    ∃ st steps, bagSteps s = some (st, steps) := by
  unfold bagChain at h
  split at h
  · rename_i heq
    exact ⟨_, _, heq⟩
  · cases h

theorem bagSteps_union {s sa sb st : Sexp} {steps : List (List Sexp × Sexp × Sexp)}
    (hs : s = .expr [.atom "bag.union", sa, sb]) (h : bagSteps s = some (st, steps)) :
    ∃ k v steps0, sb = .expr [.atom "bag.singleton", k, v] ∧ bagSteps sa = some (st, steps0) ∧
      steps = steps0 ++ [([], k, v)] := by
  unfold bagSteps at h
  split at h
  · simp at hs
  · rename_i b k v
    simp only [Sexp.expr.injEq, List.cons.injEq, and_true, true_and] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rcases e : bagSteps b with _ | ⟨st', steps'⟩ <;> rw [e] at h
    · cases h
    simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k, v, steps', rfl, rfl, rfl⟩
  · simp at hs
  · cases h

theorem bagSteps_ite {s si sa sb st : Sexp} {steps : List (List Sexp × Sexp × Sexp)}
    (hs : s = .expr [.atom "ite", si, sa, sb]) (h : bagSteps s = some (st, steps)) :
    ∃ k v ss steps0, sb = .expr [.atom "bag.union", sa, .expr [.atom "bag.singleton", k, v]] ∧
      bagSteps sa = some (st, steps0) ∧ steps = steps0 ++ [(ss, k, v)] := by
  unfold bagSteps at h
  split at h
  · simp at hs
  · simp at hs
  · rename_i i b b' k v
    simp only [Sexp.expr.injEq, List.cons.injEq, and_true, true_and] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    split at h
    · rename_i hbb
      have hb' := sexpEq_eq _ _ hbb
      subst hb'
      rcases ec : bagCompares k i with _ | ss <;> rw [ec] at h
      · cases h
      rcases e : bagSteps b with _ | ⟨st', steps'⟩ <;> simp only [e] at h
      · cases h
      simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k, v, ss, steps', rfl, rfl, rfl⟩
    · cases h
  · cases h

mutual
theorem read_print (N : Names) (c : Ctx) : ∀ (e : Expr) (s : Sexp) (n : Nat), ExprOk N c e →
    printExpr N e = some s → sizeOf e < n → readExpr c n s = .ok (readBack N c e)
  | .StringLength a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.StringLength.sizeOf_spec] at hn
    rw [read_StringLength, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .BVNot a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVNot.sizeOf_spec] at hn
    rw [read_BVNot, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPUMinus a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPUMinus.sizeOf_spec] at hn
    rw [read_FPUMinus, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPAbs a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPAbs.sizeOf_spec] at hn
    rw [read_FPAbs, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPToReal a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPToReal.sizeOf_spec] at hn
    rw [read_FPToReal, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsZero a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsZero.sizeOf_spec] at hn
    rw [read_FPIsZero, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsInfinite a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsInfinite.sizeOf_spec] at hn
    rw [read_FPIsInfinite, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsNaN a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsNaN.sizeOf_spec] at hn
    rw [read_FPIsNaN, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsNegative a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsNegative.sizeOf_spec] at hn
    rw [read_FPIsNegative, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsPositive a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsPositive.sizeOf_spec] at hn
    rw [read_FPIsPositive, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsNormal a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsNormal.sizeOf_spec] at hn
    rw [read_FPIsNormal, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsSubnormal a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsSubnormal.sizeOf_spec] at hn
    rw [read_FPIsSubnormal, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .BVUnsignedToSigned a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVUnsignedToSigned.sizeOf_spec] at hn
    rw [read_BVUnsignedToSigned, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .BVSignedToUnsigned a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVSignedToUnsigned.sizeOf_spec] at hn
    rw [read_BVSignedToUnsigned, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .StringConcat a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.StringConcat.sizeOf_spec] at hn
    rw [read_StringConcat, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVAnd a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVAnd.sizeOf_spec] at hn
    rw [read_BVAnd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVOr a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVOr.sizeOf_spec] at hn
    rw [read_BVOr, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVXor a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVXor.sizeOf_spec] at hn
    rw [read_BVXor, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVShiftLeft a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVShiftLeft.sizeOf_spec] at hn
    rw [read_BVShiftLeft, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVAShiftRight a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVAShiftRight.sizeOf_spec] at hn
    rw [read_BVAShiftRight, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVLShiftRight a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVLShiftRight.sizeOf_spec] at hn
    rw [read_BVLShiftRight, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPEquals.sizeOf_spec] at hn
    rw [read_FPEquals, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPLessThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPLessThan.sizeOf_spec] at hn
    rw [read_FPLessThan, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPGreaterThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPGreaterThan.sizeOf_spec] at hn
    rw [read_FPGreaterThan, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPLessEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPLessEquals.sizeOf_spec] at hn
    rw [read_FPLessEquals, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPGreaterEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPGreaterEquals.sizeOf_spec] at hn
    rw [read_FPGreaterEquals, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPMax a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPMax.sizeOf_spec] at hn
    rw [read_FPMax, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPMin a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPMin.sizeOf_spec] at hn
    rw [read_FPMin, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPRound a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPRound.sizeOf_spec] at hn
    rw [read_FPRound, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Sqrt a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Sqrt.sizeOf_spec] at hn
    rw [read_Sqrt, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .MapApply a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MapApply.sizeOf_spec] at hn
    rw [read_MapApply, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetAdd a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetAdd.sizeOf_spec] at hn
    rw [read_SetAdd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .ElementOfSet a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ElementOfSet.sizeOf_spec] at hn
    rw [read_ElementOfSet, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SubsetOf a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SubsetOf.sizeOf_spec] at hn
    rw [read_SubsetOf, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetUnion a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetUnion.sizeOf_spec] at hn
    rw [read_SetUnion, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetIntersection a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetIntersection.sizeOf_spec] at hn
    rw [read_SetIntersection, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetDifference a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetDifference.sizeOf_spec] at hn
    rw [read_SetDifference, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BagAdd a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagAdd.sizeOf_spec] at hn
    rw [read_BagAdd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .MultiplicityInBag a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MultiplicityInBag.sizeOf_spec] at hn
    rw [read_MultiplicityInBag, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BagUnion a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagUnion.sizeOf_spec] at hn
    have hpe : printExpr N (.BagUnion a b) = some (.expr [.atom "bag.union", sa, sb]) := by
      simp [printExpr, hsa, hsb]
    rcases hch : bagChain (.expr [.atom "bag.union", sa, sb]) with _ | ⟨t, qs⟩
    · have hrb : readBack N c (.BagUnion a b) = .BagUnion (readBack N c a) (readBack N c b) :=
        flatBag_none (N := N) (e := .BagUnion a b) _ hpe hch
      rw [hrb, read_BagUnion _ _ _ _ hch, read_print N c a sa m hok.1 hsa (by omega),
        read_print N c b sb m hok.2 hsb (by omega)]
      rfl
    · -- the unions of a bag of several pairs, which the reader reads as the bag of the pairs
      obtain ⟨st, steps, hst⟩ := bagSteps_of_chain hch
      obtain ⟨k, v, steps0, rfl, hsa', rfl⟩ := bagSteps_union rfl hst
      obtain ⟨T, ps, hpa, ht, hm⟩ := read_steps c sa (K := sizeOf a) hsa'
        fun n _ => read_print N c a sa (n + 1) hok.1 hsa (by omega)
      have hkv : ∀ n, sizeOf b ≤ n → ∃ rk rv, readExpr c n k = .ok rk ∧ readExpr c n v = .ok rv ∧
          readBack N c b = .FiniteBag [.ExprPair rk rv]
            (bagElemTy c) := by
        intro n hn'
        have h0 := read_print N c b _ (n + 1) hok.2 hsb (by omega)
        rw [read_singleton] at h0
        rcases hel : c.elem with _ | T0 <;> simp only [hel] at h0
        · cases h0
        simp only [bagElemTy, hel, Option.getD_some]
        rcases e1 : readExpr c n k with _ | rk <;> rw [e1] at h0
        · cases h0
        rcases e2 : readExpr c n v with _ | rv <;> rw [e2] at h0
        · cases h0
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
        exact ⟨rk, rv, rfl, rfl, h0.symm⟩
      obtain ⟨rk, rv, ek, ev, hbq⟩ := hkv m (by omega)
      have hrb : readBack N c (.BagUnion a b) = .FiniteBag (ps ++ [.ExprPair rk rv]) T :=
        flatBag_some (N := N) (e := .BagUnion a b) hpe hch (by simp [rbPairs, hbq, hpa])
      obtain ⟨rfl, rfl⟩ := bagChain_steps hst hch
      rw [read_bagChain c m _ _ hch, hrb]
      change ((steps0 ++ [([], k, v)]).map (fun x : List Sexp × Sexp × Sexp => x.2)).mapM (pairRd c m) >>= (fun qs =>
        tyRead c t >>= fun T => pure (Expr.FiniteBag qs T)) = _
      rw [List.map_append, List.map_cons, List.map_nil, mapM_snoc_ok (hm m (by omega)) (by simp only [pairRd, ek, ev]; rfl), ht]
      rfl
  | .BagIntersection a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagIntersection.sizeOf_spec] at hn
    rw [read_BagIntersection, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BagDifference a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagDifference.sizeOf_spec] at hn
    rw [read_BagDifference, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SubString a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SubString.sizeOf_spec] at hn
    rw [read_SubString, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPAdd a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPAdd.sizeOf_spec] at hn
    rw [read_FPAdd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPSub a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPSub.sizeOf_spec] at hn
    rw [read_FPSub, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPMul a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPMul.sizeOf_spec] at hn
    rw [read_FPMul, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPDiv a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPDiv.sizeOf_spec] at hn
    rw [read_FPDiv, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .MapUpdated a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MapUpdated.sizeOf_spec] at hn
    rw [read_MapUpdated, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .MapMerge a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MapMerge.sizeOf_spec] at hn
    rw [read_MapMerge, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPFMA a b d f, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> rcases hsf : printExpr N f with _ | sf <;> simp [printExpr, hsa, hsb, hsd, hsf] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPFMA.sizeOf_spec] at hn
    rw [read_FPFMA, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2.1 hsd (by omega), read_print N c f sf m hok.2.2.2 hsf (by omega)]
    rfl
  | .ExtElementOfSet a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ExtElementOfSet.sizeOf_spec] at hn
    rw [read_ElementOfSet, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .ExtSubsetOf a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ExtSubsetOf.sizeOf_spec] at hn
    rw [read_SubsetOf, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Minus a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Minus.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_minus, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsub, ia, ib]; simp only [readBack, *]; rfl)
  | .UMinus a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.UMinus.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    have ia := read_print N c a sa m hok hsa (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_neg, ia]; simp only [readBack, *]; rfl) | (rw [read_op_bvneg, ia]; simp only [readBack, *]; rfl)
  | .Division a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Division.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2.1 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_slash, readDivision_none (hok.2.2 _ _ hsa hsb), ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_div, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsdiv, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvudiv, ia, ib]; simp only [readBack, *]; rfl)
  | .Remainder a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Remainder.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_mod, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsrem, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvurem, ia, ib]; simp only [readBack, *]; rfl)
  | .Modulo a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Modulo.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_mod, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsmod, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvurem, ia, ib]; simp only [readBack, *]; rfl)
  | .LessThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.LessThan.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_lt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvslt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvult, ia, ib]; simp only [readBack, *]; rfl)
  | .GreaterThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.GreaterThan.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_gt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsgt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvugt, ia, ib]; simp only [readBack, *]; rfl)
  | .LessEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.LessEquals.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_le, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsle, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvule, ia, ib]; simp only [readBack, *]; rfl)
  | .GreaterEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.GreaterEquals.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_ge, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsge, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvuge, ia, ib]; simp only [readBack, *]; rfl)
  | .Assume a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Assume.sizeOf_spec] at hn
    rw [read_assume, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .PropAssume a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropAssume.sizeOf_spec] at hn
    rw [read_assume, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Equals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Equals.sizeOf_spec] at hn
    rw [read_eq, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .PropEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropEquals.sizeOf_spec] at hn
    rw [read_eq, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .ExtEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ExtEquals.sizeOf_spec] at hn
    rw [read_eq, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Implies a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Implies.sizeOf_spec] at hn
    rw [read_implies, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .PropImplies a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropImplies.sizeOf_spec] at hn
    rw [read_implies, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Not a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Not.sizeOf_spec] at hn
    rw [read_not, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .PropNot a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropNot.sizeOf_spec] at hn
    rw [read_not, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .And es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.And.sizeOf_spec] at hn
    rw [read_and, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .PropAnd es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropAnd.sizeOf_spec] at hn
    rw [read_and, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .Or es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Or.sizeOf_spec] at hn
    rw [read_or, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .PropOr es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropOr.sizeOf_spec] at hn
    rw [read_or, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .Error, s, n, _, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_error]; rfl
  | .BVNarrowingCast a w, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVNarrowingCast.sizeOf_spec] at hn
    rw [num, num, repr_zero, read_extract, numeral_repr]
    simp only
    rw [read_print N c a sa m hok.1 hsa (by omega)]
    show Except.ok (Expr.BVNarrowingCast _ _) = _
    simp only [readBack]
    congr 2; omega
  | .IntToBV w sg a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.IntToBV.sizeOf_spec] at hn
    have hw : ((w.toNat : Nat) : Int) = w := by omega
    cases sg
    · have h1 : sizeOf false = 1 := rfl
      obtain ⟨m', rfl⟩ := fuel_succ (show 0 < m by omega)
      simp only [Bool.false_eq_true, ite_false]
      rw [read_unsigned, num, read_int2bv, numeral_repr]
      simp only
      rw [read_print N c a sa m' hok.1 hsa (by omega), hw]
      rfl
    · simp only [ite_true]
      rw [num, read_int2bv, numeral_repr]
      simp only
      rw [read_print N c a sa m hok.1 hsa (by omega), hw]
      rfl
  | .FPFromBinary ne ns a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPFromBinary.sizeOf_spec] at hn
    rw [num, num, read_to_fp1, numeral_repr, numeral_repr]
    simp only
    rw [read_print N c a sa m hok.1 hsa (by omega), Int.toNat_of_nonneg hok.2.1,
      Int.toNat_of_nonneg hok.2.2]
    rfl
  | .FPCast ne ns r a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsr : printExpr N r with _ | sr <;> rcases hsa : printExpr N a with _ | sa <;>
      simp [printExpr, hsr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPCast.sizeOf_spec] at hn
    have ir := read_print N c r sr m hok.1 hsr (by omega)
    have ia := read_print N c a sa m hok.2.1 hsa (by omega)
    split
    · rw [num, num, read_to_fp_unsigned, numeral_repr, numeral_repr]
      simp only
      rw [ir, ia, Int.toNat_of_nonneg hok.2.2.1, Int.toNat_of_nonneg hok.2.2.2]
      rfl
    · rw [num, num, read_to_fp2, numeral_repr, numeral_repr]
      simp only
      rw [ir, ia, Int.toNat_of_nonneg hok.2.2.1, Int.toNat_of_nonneg hok.2.2.2]
      rfl
  | .Tuple es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Tuple.sizeOf_spec] at hn
    rw [read_tuple, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .TupleSelect t i, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hst : printExpr N t with _ | st <;> simp [printExpr, hst] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.TupleSelect.sizeOf_spec] at hn
    rw [num, read_tuple_select, toNat!_repr, read_print N c t st m hok.1 hst (by omega)]
    show Except.ok (Expr.TupleSelect _ _) = _
    simp only [readBack]
    congr 2; omega
  | .IsConstructor e k, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hse : printExpr N e with _ | se <;> simp [printExpr, hse] at hp
    simp only [ExprOk] at hok
    simp only [Expr.IsConstructor.sizeOf_spec] at hn
    have ie := read_print N c e se m hok.1 hse (by omega)
    split at hp <;> (simp at hp; subst hp)
    · rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_is_keyed, ie, hok.2]; rfl
    · rw [read_is, ie, hok.2]; rfl
  | .Application f as, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsf : printExpr N f with _ | sf <;> rcases hss : printExprs N as with _ | ss <;>
      simp [printExpr, hsf, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Application.sizeOf_spec] at hn
    rw [read_app, read_print N c f sf m hok.1 hsf (by omega),
      read_prints N c as ss m hok.2 hss (by omega)]
    rfl
  | .Let x v b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsv : printExpr N v with _ | sv <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsv, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Let.sizeOf_spec] at hn
    rw [read_let, hok.2.2 sb hsb]
    simp only
    rw [read_print N c v sv m hok.1 hsv (by omega), read_print N c b sb m hok.2.1 hsb (by omega)]
    rfl
  | .Variable x, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_var c m x hok]; rfl
  | .BooleanLiteral b, s, n, hok, hp, hn =>
    read_lit N c _ s n rfl hok hp hn
  | .UnitLiteral, s, n, hok, hp, hn =>
    read_lit N c _ s n rfl hok hp hn
  | .RoundNearestTiesToEven, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundNearestTiesToAway, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundTowardPositive, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundTowardNegative, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundTowardZero, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .IntegerLiteral i, s, n, hok, hp, hn =>
    read_lit N c _ s n rfl hok hp hn
  | .FractionLiteral p q, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    simp only [ExprOk] at hok
    rw [read_op_slash, readDivision, fracOf_intLit p q hok]
    rfl
  | .BVLiteral sg w v, s, n, hok, hp, hn =>
    read_lit N c _ s n rfl hok hp hn
  | .CharLiteral k, s, n, hok, hp, hn =>
    read_lit N c _ s n rfl hok hp hn
  | .FPLiteral e sg v, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [printExpr, Option.some.injEq] at hp; subst hp
    simp only [ExprOk] at hok
    obtain ⟨he, hs, h0, h1⟩ := hok
    have hp2 : ∀ k : Nat, (0 : Int) < 2 ^ k := fun k => Int.pow_pos (by decide)
    have hsplit : e.toNat + sg.toNat = (e.toNat + (sg - 1).toNat) + 1 := by omega
    rw [hsplit, Int.pow_succ] at h1
    simp only [bitsLit]
    rw [read_fp, binLit_binOf 1 _ (Int.ediv_nonneg h0 (Int.le_of_lt (hp2 _)))
        (by rw [Int.ediv_lt_iff_lt_mul (hp2 _)]; simpa [Int.mul_comm] using h1),
      binLit_binOf _ _ (Int.emod_nonneg _ (by have := hp2 e.toNat; omega))
        (Int.emod_lt_of_pos _ (hp2 _)),
      binLit_binOf _ _ (Int.emod_nonneg _ (by have := hp2 (sg - 1).toNat; omega))
        (Int.emod_lt_of_pos _ (hp2 _))]
    simp only
    rw [fp_bits v e.toNat (sg - 1).toNat h0]
    show Except.ok (Expr.FPLiteral _ _ _) = _
    simp only [readBack]
    congr 2 <;> omega
  | .StringLiteral cs, s, n, hok, hp, hn =>
    read_lit N c _ s n rfl hok hp hn
  | .Lambda ps b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printSorteds N ps with _ | ss <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hss, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Lambda.sizeOf_spec] at hn
    rw [read_lambda, (read_params N c ps ss hok.1 hss).1, read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Forall ps b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printSorteds N ps with _ | ss <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hss, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Forall.sizeOf_spec] at hn
    rw [read_forall, (read_params N c ps ss hok.1 hss).2 m,
      read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FunctionInvocation f tps args, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨⟨hsym, hq, hb, hx, hkind, hid⟩, hargs, htps⟩ := hok
    simp only [Expr.FunctionInvocation.sizeOf_spec] at hn
    rcases hss : printExprs N args with _ | ss <;> simp [printExpr, hss] at hp
    have ia := read_prints N c args ss m hargs hss (by omega)
    have hu : c.table.kind (N.fn f) ≠ "uninterpreted" := by rw [hkind]; decide
    cases tps with
    | nil =>
      simp only [Option.some.injEq] at hp; subst hp
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        rw [appOrAtom, read_bang c m _ (bang_of_sym hsym) hq hb hx]
        simp [hkind, hid, readBack, readBacks]
      | cons s0 ss =>
        rw [appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_call c _ _ _ hsym), readCall]
        simp only [hkind, beq_self_eq_true, ite_true, ia, hid]
        rfl
    | cons t ts =>
      rcases htt : printTys N (t :: ts) with _ | sts <;> simp [htt] at hp
      subst hp
      have hty := tys_read N c (t :: ts) sts htps htt
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        cases sts with
        | nil => exact absurd hty (by intro h; cases h)
        | cons st sts =>
          rw [keyed, appOrAtom, read_of_sym (readSym_keyed0 c _ _ _ _ hsym), readKeyed0]
          simp only [hkind, beq_self_eq_true, ite_true, hid, hty]
          rfl
      | cons s0 ss =>
        rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_keyed c _ _ _ _ hsym), readKeyed]
        simp only [ia, hkind, hid, hty]
        rfl
  | .UninterpretedCall u tps args, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨⟨hsym, hq, hb, hx, hkind, hid⟩, hargs, ⟨hpoly, hkeyed⟩, htps⟩ := hok
    simp only [Expr.UninterpretedCall.sizeOf_spec] at hn
    rcases hss : printExprs N args with _ | ss <;> simp [printExpr, hss] at hp
    have ia := read_prints N c args ss m hargs hss (by omega)
    have hf : c.table.kind (N.unint u tps) ≠ "function" := by rw [hkind]; decide
    have hc : c.table.kind (N.unint u tps) ≠ "constructor" := by rw [hkind]; decide
    cases tps with
    | nil =>
      cases hpu : N.unintPoly u with
      | false =>
        simp only [hpu, Bool.false_eq_true, ite_false, Option.some.injEq] at hp; subst hp
        cases ss with
        | nil =>
          have := printExprs_nil hss; subst this
          rw [appOrAtom, read_bang c m _ (bang_of_sym hsym) hq hb hx]
          simp [hkind, hid, readBack, readBacks]
        | cons s0 ss =>
          rw [appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_call c _ _ _ hsym), readCall]
          simp only [hkind, beq_self_eq_true, ite_true, ia, hid, beq_iff_eq]
          rfl
      | true =>
        -- under the sort of its result, which the reader leaves aside (`Table.unkeyed`)
        have hu := hpoly rfl hpu
        have hu' : N.unint u [] ∈ c.table.unkeyed := by simpa using hu
        simp only [hpu, ite_true, Option.some.injEq] at hp; subst hp
        cases ss with
        | nil =>
          have := printExprs_nil hss; subst this
          rw [keyed, appOrAtom]
          generalize N.sortOf _ = r
          have hk0 : readKeyed0 c (N.unint u []) (.atom "") [] =
              .ok (.UninterpretedCall u [] []) := by
            simp [readKeyed0, hkind, hid, hu', pure, Except.pure]
          match r with
          | .expr (t :: ts) =>
            rw [read_of_sym (readSym_keyed0 c _ _ _ _ hsym)]
            simp [readKeyed0, hkind, hid, hu', readBack, readBacks, pure, Except.pure]
          | .atom _ =>
            rw [read_of_sym (readSym_unkeyed0 c _ _ _ hsym hu (by intro _ _ h; cases h)), hk0]
            simp [readBack, readBacks]
          | .expr [] =>
            rw [read_of_sym (readSym_unkeyed0 c _ _ _ hsym hu (by intro _ _ h; cases h)), hk0]
            simp [readBack, readBacks]
        | cons s0 ss =>
          rw [keyed, appOrAtom.eq_2 _ _ (by simp)]
          generalize N.sortOf _ = r
          match r with
          | .expr ts =>
            rw [read_of_sym (readSym_keyed c _ _ _ _ hsym), readKeyed]
            simp only [ia, hkind, hid, hu, ite_true]
            rfl
          | .atom _ =>
            rw [read_of_sym (readSym_unkeyed c _ _ _ _ hsym hu (by intro _ h; cases h)), readKeyed]
            simp only [ia, hkind, hid, hu, ite_true]
            rfl
    | cons t ts =>
      have hk := hkeyed (by simp)
      rcases htt : printTys N (t :: ts) with _ | sts <;> simp [htt] at hp
      subst hp
      have hty := tys_read N c (t :: ts) sts htps htt
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        cases sts with
        | nil => exact absurd hty (by intro h; cases h)
        | cons st sts =>
          rw [keyed, appOrAtom, read_of_sym (readSym_keyed0 c _ _ _ _ hsym), readKeyed0]
          simp only [hkind, beq_self_eq_true, beq_iff_eq, ite_true, hid, hty, hk,
            Bool.false_eq_true, ite_false]
          rfl
      | cons s0 ss =>
        rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_keyed c _ _ _ _ hsym),
          readKeyed]
        simp only [ia, hkind, hid, hty, hk, Bool.false_eq_true, ite_false]
        rfl
  | .ADT k tps es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨⟨hsym, hq, hb, hx, hkind, hid⟩, hargs, htps⟩ := hok
    simp only [Expr.ADT.sizeOf_spec] at hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    have ia := read_prints N c es ss m hargs hss (by omega)
    have hf : c.table.kind (N.ctor k) ≠ "function" := by rw [hkind]; decide
    have hu : c.table.kind (N.ctor k) ≠ "uninterpreted" := by rw [hkind]; decide
    cases tps with
    | nil =>
      simp only [Option.some.injEq] at hp; subst hp
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        rw [appOrAtom, read_bang c m _ (bang_of_sym hsym) hq hb hx]
        simp [hkind, hid, readBack, readBacks]
      | cons s0 ss =>
        rw [appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_call c _ _ _ hsym), readCall]
        simp only [hkind, beq_self_eq_true, ite_true, ia, hid, beq_iff_eq]
        rfl
    | cons t ts =>
      rcases htt : printTys N (t :: ts) with _ | sts <;> simp [htt] at hp
      subst hp
      have hty := tys_read N c (t :: ts) sts htps htt
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        rw [keyed, appOrAtom, read_of_sym (readSym_keyed0 c _ _ _ _ hsym), readKeyed0]
        simp only [hkind, beq_self_eq_true, ite_true, hid, hty]
        rfl
      | cons s0 ss =>
        rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_keyed c _ _ _ _ hsym),
          readKeyed]
        simp only [ia, hkind, hid, List.drop_succ_cons, List.drop_zero, hty]
        rfl
  | .ADTSelector e sel, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨hok, ⟨hsym, hq, hb, hx, hkind, hid⟩, hfield, hsort⟩ := hok
    simp only [Expr.ADTSelector.sizeOf_spec] at hn
    rcases hse : printExpr N e with _ | se <;> simp [printExpr, hse] at hp
    have ie := read_print N c e se m hok hse (by omega)
    have hf : c.table.kind (N.sel sel) ≠ "function" := by rw [hkind]; decide
    have hu : c.table.kind (N.sel sel) ≠ "uninterpreted" := by rw [hkind]; decide
    have hc : c.table.kind (N.sel sel) ≠ "constructor" := by rw [hkind]; decide
    split at hp <;> (simp only [Option.some.injEq] at hp; subst hp)
    · rename_i st ts' t ts heq
      obtain ⟨xs, hxs⟩ := hsort _ _ heq (by simp)
      rw [keyed, appOrAtom.eq_2 _ _ (by simp), hxs, read_of_sym (readSym_keyed c _ _ _ _ hsym),
        readKeyed]
      simp only [List.mapM_cons, List.mapM_nil, ie, hkind, hfield]
      rfl
    · rw [read_of_sym (readSym_call c _ _ _ hsym), readCall]
      simp only [hkind, beq_self_eq_true, ite_true, beq_iff_eq,
        List.mapM_cons, List.mapM_nil, ie, hfield]
      rfl
  | .IfExpr i a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsi : printExpr N i with _ | si <;> rcases hsa : printExpr N a with _ | sa <;>
      rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsi, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    obtain ⟨hi, ha, hb, hc⟩ := hok
    simp only [Expr.IfExpr.sizeOf_spec] at hn
    have hpe : printExpr N (.IfExpr i a b) = some (.expr [.atom "ite", si, sa, sb]) := by
      simp [printExpr, hsi, hsa, hsb]
    rcases hch : bagChain (.expr [.atom "ite", si, sa, sb]) with _ | ⟨t, qs⟩
    · obtain ⟨hc1, hc2⟩ := hc si sa sb hsi hsa hsb
      have hrb : readBack N c (.IfExpr i a b) =
          Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
        flatBag_none (N := N) (e := .IfExpr i a b) _ hpe hch
      rw [hrb, read_ite _ _ _ _ _ hch,
        readIte_plain _ _ _ _ _ (fun x hx => hc1 x hx) (fun x z hx => hc2 x z hx),
        read_print N c i si m hi hsi (by omega), read_print N c a sa m ha hsa (by omega),
        read_print N c b sb m hb hsb (by omega)]
      rfl
    · -- the unions of a bag of several pairs, which the reader reads as the bag of the pairs
      obtain ⟨st, steps, hst⟩ := bagSteps_of_chain hch
      obtain ⟨k, v, ss, steps0, rfl, hsa', rfl⟩ := bagSteps_ite rfl hst
      obtain ⟨T, ps, hpa, ht, hm⟩ := read_steps c sa (K := sizeOf a) hsa'
        fun n _ => read_print N c a sa (n + 1) ha hsa (by omega)
      obtain ⟨rk, rv, hl, hkv⟩ := read_last c (K := sizeOf b)
        fun n _ => read_print N c b _ (n + 1) hb hsb (by omega)
      have hrb : readBack N c (.IfExpr i a b) = .FiniteBag (ps ++ [.ExprPair rk rv]) T :=
        flatBag_some (N := N) (e := .IfExpr i a b) hpe hch (by rw [rbPairs_mkIte]; simp [hpa, hl])
      obtain ⟨rfl, rfl⟩ := bagChain_steps hst hch
      rw [read_iteChain c m _ _ _ hch, hrb]
      change ((steps0 ++ [(ss, k, v)]).map (fun x : List Sexp × Sexp × Sexp => x.2)).mapM (pairRd c m) >>= (fun qs =>
        tyRead c t >>= fun T => pure (Expr.FiniteBag qs T)) = _
      rw [List.map_append, List.map_cons, List.map_nil, mapM_snoc_ok (hm m (by omega))
        (by simp only [pairRd, (hkv m (by omega)).1, (hkv m (by omega)).2]; rfl), ht]
      rfl
  | .PropIf i a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsi : printExpr N i with _ | si <;> rcases hsa : printExpr N a with _ | sa <;>
      rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsi, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    obtain ⟨hi, ha, hb, hc⟩ := hok
    simp only [Expr.PropIf.sizeOf_spec] at hn
    have hpe : printExpr N (.PropIf i a b) = some (.expr [.atom "ite", si, sa, sb]) := by
      simp [printExpr, hsi, hsa, hsb]
    rcases hch : bagChain (.expr [.atom "ite", si, sa, sb]) with _ | ⟨t, qs⟩
    · obtain ⟨hc1, hc2⟩ := hc si sa sb hsi hsa hsb
      have hrb : readBack N c (.PropIf i a b) =
          Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
        flatBag_none (N := N) (e := .PropIf i a b) _ hpe hch
      rw [hrb, read_ite _ _ _ _ _ hch,
        readIte_plain _ _ _ _ _ (fun x hx => hc1 x hx) (fun x z hx => hc2 x z hx),
        read_print N c i si m hi hsi (by omega), read_print N c a sa m ha hsa (by omega),
        read_print N c b sb m hb hsb (by omega)]
      rfl
    · -- the unions of a bag of several pairs, which the reader reads as the bag of the pairs
      obtain ⟨st, steps, hst⟩ := bagSteps_of_chain hch
      obtain ⟨k, v, ss, steps0, rfl, hsa', rfl⟩ := bagSteps_ite rfl hst
      obtain ⟨T, ps, hpa, ht, hm⟩ := read_steps c sa (K := sizeOf a) hsa'
        fun n _ => read_print N c a sa (n + 1) ha hsa (by omega)
      obtain ⟨rk, rv, hl, hkv⟩ := read_last c (K := sizeOf b)
        fun n _ => read_print N c b _ (n + 1) hb hsb (by omega)
      have hrb : readBack N c (.PropIf i a b) = .FiniteBag (ps ++ [.ExprPair rk rv]) T :=
        flatBag_some (N := N) (e := .PropIf i a b) hpe hch (by rw [rbPairs_mkIte]; simp [hpa, hl])
      obtain ⟨rfl, rfl⟩ := bagChain_steps hst hch
      rw [read_iteChain c m _ _ _ hch, hrb]
      change ((steps0 ++ [(ss, k, v)]).map (fun x : List Sexp × Sexp × Sexp => x.2)).mapM (pairRd c m) >>= (fun qs =>
        tyRead c t >>= fun T => pure (Expr.FiniteBag qs T)) = _
      rw [List.map_append, List.map_cons, List.map_nil, mapM_snoc_ok (hm m (by omega))
        (by simp only [pairRd, (hkv m (by omega)).1, (hkv m (by omega)).2]; rfl), ht]
      rfl
  | .BVWideningCast a w, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    simp only [ExprOk] at hok
    obtain ⟨hoka, hw⟩ := hok
    simp only [Expr.BVWideningCast.sizeOf_spec] at hn
    have ia := read_print N c a sa m hoka hsa (by omega)
    split at hp <;> simp only [Option.some.injEq, reduceCtorEq] at hp <;> subst hp
    · rename_i v heq
      obtain ⟨hv, hwid⟩ := hw _ _ _ heq hsa
      rw [num, read_sign_extend, numeral_repr, hwid]
      simp only
      rw [ia]
      show Except.ok (Expr.BVWideningCast _ _) = _
      simp only [readBack]
      congr 2; omega
    · rename_i v heq
      obtain ⟨hv, hwid⟩ := hw _ _ _ heq hsa
      rw [num, read_zero_extend, numeral_repr, hwid]
      simp only
      rw [ia]
      show Except.ok (Expr.BVWideningCast _ _) = _
      simp only [readBack]
      congr 2; omega
  | .BVToInt a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    simp only [ExprOk] at hok
    obtain ⟨hoka, hsg, hus⟩ := hok
    simp only [Expr.BVToInt.sizeOf_spec] at hn
    have ia := read_print N c a sa m hoka hsa (by omega)
    split at hp <;> simp only [Option.some.injEq, reduceCtorEq] at hp <;> subst hp
    · rename_i w heq
      have := hus w sa heq hsa
      rw [read_bv2nat, ite_eq_right (by simpa using this), ia]
      rfl
    · rename_i w heq
      have hw := hsg w heq
      rw [signedToIntPrint, bitsLit, read_ite _ _ _ _ _ (by simp [bagChain, bagSteps]),
        readIte_signed _ _ _ _ _ _ (signedToIntOf_print w.toNat sa (by omega)), ia]
      rfl
  | .FPToBV w sg r a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsr : printExpr N r with _ | sr <;> rcases hsa : printExpr N a with _ | sa <;>
      simp [printExpr, hsr, hsa] at hp
    simp only [ExprOk] at hok
    obtain ⟨hokr, hoka, hw, _⟩ := hok
    simp only [Expr.FPToBV.sizeOf_spec] at hn
    have ir := read_print N c r sr m hokr hsr (by omega)
    have ia := read_print N c a sa m hoka hsa (by omega)
    split at hp <;> simp only [Option.some.injEq, reduceCtorEq] at hp
    subst hp
    rename_i ne ns _
    have hf := fpToBVOf_print ne.toNat ns.toNat w.toNat sg sr sa (by omega)
    unfold fpToBVPrint at hf ⊢
    rw [read_ite _ _ _ _ _ (by simp [bagChain, bagSteps]), readIte_fp _ _ _ _ _ _ _ _ hf, ir, ia]
    show Except.ok (Expr.FPToBV _ _ _ _) = _
    simp only [readBack]
    congr 2; omega
  | .FiniteSet es t, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases ht : printTy N t with _ | st <;> rcases hss : printExprs N es with _ | ss <;>
      simp [printExpr, ht, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    obtain ⟨hes, st', hst', hty⟩ := hok
    rw [ht] at hst'; cases hst'
    simp only [Expr.FiniteSet.sizeOf_spec] at hn
    have ip := read_prints N c es ss m hes hss (by omega)
    cases es with
    | nil =>
      simp [printExprs] at hss; subst hss
      rw [inserts, read_emptyset, tyRead_of hty]; rfl
    | cons e es' =>
      simp only [List.cons.sizeOf_spec] at hn
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [read_inserts c (m' + 1) _ _ ss _ (by rw [read_emptyset, tyRead_of hty]; rfl) ip
        (printExprs_ne hss)]
      rfl
  | .FiniteBag ps t, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hpp : printPairs N ps with _ | qs <;> simp [printExpr, hpp] at hp
    simp only [ExprOk] at hok
    obtain ⟨hps, hemp, hone⟩ := hok
    simp only [Expr.FiniteBag.sizeOf_spec] at hn
    match ps, qs, hpp, hps, hemp, hone, hn, hp with
    | [], qs, hpp, _, hemp, _, _, hp =>
      simp [printPairs] at hpp; subst hpp
      obtain ⟨st, hst, hty⟩ := hemp (by simp)
      simp [hst] at hp; subst hp
      rw [read_bagempty, tyRead_of hty]; rfl
    | [.ExprPair a b], qs, hpp, hps, _, hone, hn, hp =>
      rcases ha : printExpr N a with _ | sa <;> rcases hb : printExpr N b with _ | sb <;>
        simp [printPairs, ha, hb] at hpp
      subst hpp
      simp at hp; subst hp
      simp only [PairsOk] at hps
      simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hn
      obtain ⟨T0, hel⟩ := Option.ne_none_iff_exists'.mp (hone rfl)
      simp only [read_singleton, hel, readBack, readBackPairs, bagElemTy, Option.getD_some]
      rw [ read_print N c a sa m hps.1 ha (by omega),
        read_print N c b sb m hps.2.1 hb (by omega)]
      rfl
    | p1 :: p2 :: ps', qs, hpp, hps, hemp, _, hn, hp =>
      obtain ⟨st, hst, hty⟩ := hemp (by simp)
      have hl := printPairs_length hpp
      obtain ⟨q1, q2, qs', rfl⟩ : ∃ q1 q2 qs', qs = q1 :: q2 :: qs' := by
        match qs, hl with | q1 :: q2 :: qs', _ => exact ⟨_, _, _, rfl⟩
      simp [hst] at hp; subst hp
      have hsz := pair_sizeOf_le (p1 :: p2 :: ps')
      simp only [List.length_cons] at hl hsz
      have hr := read_pairs N c _ _ (sizeOf (p1 :: p2 :: ps')) hps hpp
        (fun p hp => by have := hsz.2 p hp; omega)
      have hks := printPairs_keys N hpp
      have hok := bagStepsOk_print N _ _ hks
        (fun a ha hla s hs => bagLitS_print N c a hla (pairsOk_keys N c hps a ha) s hs)
        (fun a ha b hb hla hlb hab => print_lit_ne N c a b hla hlb (pairsOk_keys N c hps a ha)
          (pairsOk_keys N c hps b hb) hab)
      have hlen : (bagMasks ((p1 :: p2 :: ps').map pairKey)).length = (q1 :: q2 :: qs').length := by
        rw [bagMasks_length]; simp [hl]
      have hsteps := bagSteps_unionsFrom ((bagMasks ((p1 :: p2 :: ps').map pairKey)).zip
        (q1 :: q2 :: qs')) (.expr [.atom "as", .atom "bag.empty", st]) st [] rfl
      have hch : bagChain (unionsFrom printOps (.expr [.atom "as", .atom "bag.empty", st])
          ((bagMasks ((p1 :: p2 :: ps').map pairKey)).zip (q1 :: q2 :: qs'))) =
          some (st, q1 :: q2 :: qs') := by
        unfold bagChain
        rw [hsteps, List.nil_append]
        have hm : ((bagMasks ((p1 :: p2 :: ps').map pairKey)).zip (q1 :: q2 :: qs')).map (·.2) =
            q1 :: q2 :: qs' := List.map_snd_zip (by omega)
        simp only [List.map_cons, bagMasks, List.zip_cons_cons, stepsOf] at hok hm ⊢
        simp only [hok, ↓reduceIte, stepsOf_map_snd, hm]
      show readExpr c (m + 1) (unionsFrom printOps (.expr [.atom "as", .atom "bag.empty", st])
          ((bagMasks ((p1 :: p2 :: ps').map pairKey)).zip (q1 :: q2 :: qs'))) = _
      rw [read_chain c m hch, read_pairsM c _ m (by have := hsz.1; omega) _ _ hr, tyRead_of hty]
      cases p1; cases p2
      rfl
  | .FiniteMap ps d k v, s, n, hok, hp, hn => by
    rcases hk : printTy N k with _ | sk <;> rcases hv : printTy N v with _ | sv <;>
      rcases hd : printExpr N d with _ | sd <;> rcases hpp : printPairs N ps with _ | qs <;>
      simp [printExpr, hk, hv, hd, hpp] at hp
    subst hp
    simp only [ExprOk] at hok
    obtain ⟨hps, hokd, ⟨sk', hsk, htk⟩, ⟨sv', hsv, htv⟩⟩ := hok
    rw [hk] at hsk; cases hsk; rw [hv] at hsv; cases hsv
    simp only [Expr.FiniteMap.sizeOf_spec] at hn
    have := ty_sizeOf_pos k
    refine read_stores N c ps qs _ (.FiniteMap [] (readBack N c d) k v) (sizeOf d + 2) hps hpp
      (by omega) ?_ n (by omega)
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [read_const, read_print N c d sd j' hokd hd (by omega), tyRead_of htk, tyRead_of htv]
    rfl
  | .Plus a b, s, n, hok, hp, hn => by
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    have hok' := hok
    simp only [ExprOk] at hok'
    simp only [Expr.Plus.sizeOf_spec] at hn
    exact read_plus N c a b sa sb h hsa hsb hok hh
      (fun k hk => read_print N c a sa k hok'.1 hsa hk)
      (fun k hk => read_print N c b sb k hok'.2.1 hsb hk) n (by omega)
  | .Times a b, s, n, hok, hp, hn => by
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    have hok' := hok
    simp only [ExprOk] at hok'
    simp only [Expr.Times.sizeOf_spec] at hn
    exact read_times N c a b sa sb h hsa hsb hok hh
      (fun k hk => read_print N c a sa k hok'.1 hsa hk)
      (fun k hk => read_print N c b sb k hok'.2.1 hsb hk) n (by omega)

theorem read_pairs (N : Names) (c : Ctx) : ∀ (ps : List ExprPair) (qs : List (Sexp × Sexp))
    (K : Nat), PairsOk N c ps → printPairs N ps = some qs → (∀ p ∈ ps, sizeOf p ≤ K) →
    Forall2 (PairReads c K) qs ((readBackPairs N c ps).map pairPair)
  | [], qs, _, _, hp, _ => by
    simp [printPairs] at hp; subst hp; exact .nil
  | .ExprPair a b :: ps, qs, K, hok, hp, hK => by
    rcases ha : printExpr N a with _ | sa <;> rcases hb : printExpr N b with _ | sb <;>
      rcases hr : printPairs N ps with _ | r <;> simp [printPairs, ha, hb, hr] at hp
    subst hp
    simp only [PairsOk] at hok
    have h1 := hK _ List.mem_cons_self
    simp only [ExprPair.ExprPair.sizeOf_spec] at h1
    simp only [readBackPairs, List.map_cons, pairPair]
    exact .cons (fun j hj => ⟨read_print N c a sa j hok.1 ha (by omega),
      read_print N c b sb j hok.2.1 hb (by omega)⟩)
      (read_pairs N c ps r K hok.2.2 hr (fun p hp => hK p (List.mem_cons_of_mem _ hp)))

theorem read_prints (N : Names) (c : Ctx) : ∀ (es : List Expr) (ss : List Sexp) (n : Nat),
    ExprsOk N c es → printExprs N es = some ss → sizeOf es < n + 1 →
    ss.mapM (readExpr c n) = .ok (readBacks N c es)
  | [], ss, n, _, hp, _ => by
    simp [printExprs] at hp; subst hp; rfl
  | e :: es, ss, n, hok, hp, hn => by
    rcases hs : printExpr N e with _ | s <;> rcases hss : printExprs N es with _ | ss' <;>
      simp [printExprs, hs, hss] at hp
    subst hp
    simp only [ExprsOk] at hok
    simp only [List.cons.sizeOf_spec] at hn
    rw [List.mapM_cons, read_print N c e s n hok.1 hs (by omega),
      read_prints N c es ss' n hok.2 hss (by omega)]
    rfl

theorem read_stores (N : Names) (c : Ctx) : ∀ (ps : List ExprPair) (qs : List (Sexp × Sexp))
    (sb : Sexp) (be : Expr) (J : Nat), PairsOk N c ps → printPairs N ps = some qs → 1 ≤ J →
    (∀ j, J ≤ j → readExpr c j sb = .ok be) → ∀ n, J + sizeOf ps ≤ n →
    readExpr c n (stores sb qs) = .ok ((readBackPairs N c ps).foldl (fun m (p : ExprPair) =>
      match p with | .ExprPair a b => .MapUpdated m a b) be)
  | [], qs, sb, be, J, _, hp, _, hb, n, hn => by
    simp [printPairs] at hp; subst hp
    exact hb n (by simp at hn; omega)
  | .ExprPair a b :: ps, qs, sb, be, J, hok, hp, hJ, hb, n, hn => by
    rcases ha : printExpr N a with _ | sa <;> rcases hb' : printExpr N b with _ | sb' <;>
      rcases hr : printPairs N ps with _ | r <;> simp [printPairs, ha, hb', hr] at hp
    subst hp
    simp only [PairsOk] at hok
    obtain ⟨hoka, hokb, hokps⟩ := hok
    simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hn
    rw [stores]
    refine read_stores N c ps r _ (.MapUpdated be (readBack N c a) (readBack N c b))
      (J + 1 + sizeOf a + sizeOf b) hokps hr (by omega) ?_ n (by omega)
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [read_MapUpdated, hb j' (by omega), read_print N c a sa j' hoka ha (by omega),
      read_print N c b sb' j' hokb hb' (by omega)]
    rfl

end

end Inox.InputPrint
