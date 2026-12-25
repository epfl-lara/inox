/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DeepSteps
public import Inox.Joined.UnfoldProp
public import Inox.Steps.Assumed
public import Inox.Steps.Exact
public import Inox.Steps.Values
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Assumptions of propositions merged into one

Inox joins nested assumptions into one of the conjunction of what they assume, and lifts them out
of the bodies that they are in. With propositions, `(passume p (passume q b))` becomes
`(passume (pand p q) b)`, and `(assume a (passume q b))` becomes `(passume (pand a q) b)`. Each
assumption is read at a level below that of the body, and the conjunction at one level: there is
one above the levels of all of them (`Lv`).

Propositions are compared up to the names of the variables that they bind (`alphaLets`).
`chainP` compares what is assumed in its order, which keeps the result both ways, and `coverP` asks
only that what the new term assumes is among what the term does, which keeps the value. Boolean
conditions count in the latter where they need no fuel (`flatE`), so that they hold at any level.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.FMono

/-! ## The same propositions in the same order -/

mutual
/-- The conjuncts of a proposition, where a conjunction of nothing is one. -/
def pconj : Expr → List Expr
  | .PropAnd (e :: es) => pconj e ++ pconjL es
  | e => [e]

/-- The conjuncts of each of the propositions. -/
def pconjL : List Expr → List Expr
  | [] => []
  | e :: es => pconj e ++ pconjL es
end

/-- The propositions that the nested assumptions at the top of `e` assume, and their body. -/
def passumed : Expr → List Expr × Expr
  | .PropAssume p a => (pconj p ++ (passumed a).1, (passumed a).2)
  | e => ([], e)

/-- Whether the propositions are the same, up to the names of the variables that they bind. -/
def sameP (p p' : Expr) : Bool :=
  exprEq 1000 p p' || alphaLets [] p p' && letsBound [] p

/-- Whether the propositions of the lists are the same (`sameP`). -/
def sameL (es es' : List Expr) : Bool :=
  es.length == es'.length && (es.zip es').all fun (p, p') => sameP p p'

/-- `t` and `t'` assume the same propositions, in the same order, of the same body. -/
def chainP (t t' : Expr) : Bool :=
  exprEq 1000 (passumed t).2 (passumed t').2 && sameL (passumed t).1 (passumed t').1

/-- `r` under the assumptions of the propositions `ps`, one after the other. -/
def underP (A : Asm) (env : Env) (r : Result Value) : List Expr → Result Value
  | [] => r
  | p :: ps => match A.as env p with
    | some true => underP A env r ps
    | some false => .Stuck
    | none => .OutOfFuel

theorem underP_append {A : Asm} {env : Env} {r : Result Value} : ∀ (ps qs : List Expr),
    underP A env r (ps ++ qs) = underP A env (underP A env r qs) ps
  | [], _ => rfl
  | p :: ps, qs => by simp only [List.cons_append, underP, underP_append ps qs]

section
variable {A : Asm} {O : Oracle} {P : Program} {env : Env}

theorem tr_le (hO : O.Sound) {B B' : Asm} (h : B.Le B') {e : Expr} {r : Bool} (ht : Tr B O P env e r) :
    Tr B' O P env e r := ht.imp fun _ => ftruth_le hO h

/-- The same propositions hold or fail alike. -/
theorem sameP_tr (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A) {p p' : Expr}
    (h : sameP p p' = true) (r : Bool) : Tr A O P env p r ↔ Tr A O P env p' r := by
  obtain ⟨tys, vs⟩ := env
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [exprEq_eq _ _ _ h]
  · rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := alphaLets_tr hO hR hTW hL (tys := tys) (vs := vs) (r := r) p [] vs h.1 fun _ => rfl
    exact ⟨h1, h2 [] h.2 fun _ h => by cases h⟩

/-- The same propositions are assumed alike. -/
theorem sameP_as (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A) {p p' : Expr}
    (h : sameP p p' = true) : A.as env p = A.as env p' := by
  cases hL with
  | zero => rfl
  | mk L hL _ _ =>
    have hle : ∀ B, L B → B.Le (asmC noGraph O P) := fun B hB => (hL B hB).le hO
    refine opt_eq fun r => ?_
    rw [asmL_as_iff hO hle, asmL_as_iff hO hle]
    exact exists_congr fun B => and_congr_right fun hB => sameP_tr hO hR hTW (hL B hB) h r

theorem sameL_under (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {r : Result Value} : ∀ {es es' : List Expr}, sameL es es' = true → underP A env r es = underP A env r es'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [sameL] at h
  | a :: es, b :: es', h => by
    simp only [sameL, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      beq_iff_eq, Nat.add_right_cancel_iff] at h
    rw [underP, underP, sameP_as hO hR hTW hL h.2.1, sameL_under hO hR hTW hL (es := es) (es' := es')
      (by simp [sameL, h.1, h.2.2])]

/-- An assumption of a conjunction is one of the first conjunct, and under it one of the others. -/
theorem as_and_cons (hO : O.Sound) (hL : Lv noGraph O P A) {a b : Expr} {es : List Expr} :
    A.as env (.PropAnd (a :: b :: es)) =
      match A.as env a with
      | some true => A.as env (.PropAnd (b :: es))
      | x => x := by
  cases hL with
  | zero => rfl
  | mk L hL _ hd =>
    have hle : ∀ B, L B → B.Le (asmC noGraph O P) := fun B hB => (hL B hB).le hO
    have has := fun (e : Expr) (r : Bool) => asmL_as_iff (L := L) hO hle (env := env) (p := e) (r := r)
    refine opt_eq fun r => ?_
    rw [has]
    constructor
    · rintro ⟨B, hB, h⟩
      rcases (tr_and_cons hO).1 h with ⟨h1, h2⟩ | ⟨h1, rfl⟩
      · rw [(has a true).2 ⟨B, hB, h1⟩]
        exact (has _ r).2 ⟨B, hB, h2⟩
      · rw [(has a false).2 ⟨B, hB, h1⟩]
    · intro h
      split at h
      · next ha =>
        obtain ⟨B, hB, h1⟩ := (has a true).1 ha
        obtain ⟨B', hB', h2⟩ := (has _ r).1 h
        obtain ⟨C, hC, hl, hl'⟩ := hd B B' hB hB'
        exact ⟨C, hC, (tr_and_cons hO).2 (.inl ⟨tr_le hO hl h1, tr_le hO hl' h2⟩)⟩
      · next x hx =>
        obtain ⟨B, hB, h1⟩ := (has a r).1 h
        cases r with
        | true => exact (hx h).elim
        | false => exact ⟨B, hB, (tr_and_cons hO).2 (.inr ⟨h1, rfl⟩)⟩

theorem as_and_one (hO : O.Sound) (hL : Lv noGraph O P A) {a : Expr} :
    A.as env (.PropAnd [a]) = A.as env a := by
  cases hL with
  | zero => rfl
  | mk L hL _ _ =>
    have hle : ∀ B, L B → B.Le (asmC noGraph O P) := fun B hB => (hL B hB).le hO
    refine opt_eq fun r => ?_
    rw [asmL_as_iff hO hle, asmL_as_iff hO hle]
    refine exists_congr fun B => and_congr_right fun _ => ?_
    show Tr B O P env _ r ↔ Tr B O P env a r
    rw [tr_and_cons hO, tr_and_nil]
    cases r <;> simp

/-- An assumption of a conjunction, after one of its first conjunct. -/
theorem underP_cons (hO : O.Sound) (hL : Lv noGraph O P A) {r : Result Value} {a : Expr} {es : List Expr} :
    underP A env (if es = [] then r else underP A env r [.PropAnd es]) [a] =
      underP A env r [.PropAnd (a :: es)] := by
  cases es with
  | nil => simp only [ite_true, underP, as_and_one hO hL]
  | cons b es =>
    simp only [reduceCtorEq, ite_false, underP, as_and_cons hO hL]
    cases A.as env a with
    | none => rfl
    | some x => cases x <;> rfl

mutual
theorem underP_pconj (hO : O.Sound) (hL : Lv noGraph O P A) : ∀ (p : Expr) (r : Result Value),
    underP A env r (pconj p) = underP A env r [p]
  | e, r => by
    unfold pconj
    split
    · next e' es =>
      rw [underP_append, underP_pconj hO hL e', underP_pconjL hO hL es, underP_cons hO hL]
    · rfl

theorem underP_pconjL (hO : O.Sound) (hL : Lv noGraph O P A) : ∀ (es : List Expr) (r : Result Value),
    underP A env r (pconjL es) = if es = [] then r else underP A env r [.PropAnd es]
  | [], _ => rfl
  | e :: es, r => by
    rw [pconjL, underP_append, underP_pconj hO hL e, underP_pconjL hO hL es, underP_cons hO hL]
    simp
end

theorem passumed_eval (hO : O.Sound) (hL : Lv noGraph O P A) {n : Int} : ∀ e : Expr,
    fevalA A noGraph O P n env e =
      underP A env (fevalA A noGraph O P n env (passumed e).2) (passumed e).1
  | e => by
    unfold passumed
    split
    · next p a =>
      simp only [underP_append, underP_pconj hO hL p _, ← passumed_eval hO hL a, underP]
      rw [fevalA]
      cases A.as env p with
      | none => rfl
      | some x => cases x <;> rfl
    · rfl

theorem chainP_equiv (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A) {Fs : List Fact} {t t' : Expr}
    (h : chainP t t' = true) : Equiv (A := A) O P Fs t t' := by
  intro n env _
  simp only [chainP, Bool.and_eq_true] at h
  rw [passumed_eval hO hL t, passumed_eval hO hL t', sameL_under hO hR hTW hL h.2, exprEq_eq _ _ _ h.1]

end

/-! ## Propositions among those that hold -/

mutual
/-- What holds where a proposition does: the proposition, its conjuncts, and those of its Boolean
expressions that need no fuel. -/
def allConj : Expr → List Expr
  | .PropAnd es => .PropAnd es :: allConjL es
  | .And es => .And es :: if flatL es then allConjL es else []
  | e => [e]

/-- `allConj` of each of the propositions. -/
def allConjL : List Expr → List Expr
  | [] => []
  | e :: es => allConj e ++ allConjL es
end

/-- What the nested assumptions at the top of `e` assume, of propositions and of Boolean conditions
that need no fuel, and their body. -/
def assumedP : Expr → List Expr × Expr
  | .PropAssume p a => (allConj p ++ (assumedP a).1, (assumedP a).2)
  | .Assume p a => if flatE p then (allConj p ++ (assumedP a).1, (assumedP a).2) else ([], .Assume p a)
  | e => ([], e)

/-- `t'` assumes only what is among `hs`, of the body `b`. -/
def coverP (hs : List Expr) (b : Expr) : Expr → Bool
  | .PropAssume p a => ((pconj p).all fun c => hs.any fun d => exprEq 1000 c d || !flatE d && sameP d c) && (pconj p).any (!flatE ·) &&
      coverP hs b a || exprEq 1000 b (.PropAssume p a)
  | e => exprEq 1000 b e

/-- What holds where `e` does, for `e` no proposition, and not one of those that need no fuel: `e`
without the assumptions that it goes through, and their conditions (`Steps.unasm`). -/
def gone (e : Expr) : List Expr :=
  if propForm e || flatE e then [] else (Inox.Steps.unasm e).1 :: (Inox.Steps.unasm e).2

/-- The check of a step that merges assumptions of propositions, which keeps the result both ways if
`part`. The conditions that are assumed in what is assumed may be lifted out of it, and those that are
assumed in the body left out. -/
def mergeP (part : Bool) (t t' : Expr) : Bool :=
  chainP t t' || !part &&
    let (hs, b) := assumedP t
    let hs := hs ++ hs.flatMap gone
    coverP hs b t' || coverP hs (Inox.Steps.unasm b).1 t'

section
variable {A : Asm} {O : Oracle} {P : Program} {env : Env}

/-- An expression that needs no fuel is no proposition. -/
theorem flatE_leaf {e : Expr} (h : flatE e = true) : propForm e = false := by
  cases e <;> first | rfl | simp [flatE] at h

theorem flatL_mem : ∀ {es : List Expr}, flatL es = true → ∀ e ∈ es, flatE e = true
  | [], _, e, he => by cases he
  | a :: es, h, e, he => by
    simp only [flatL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact flatL_mem h.2 e he

/-- An expression that needs no fuel holds at every level where its value is that it does. -/
theorem tr_flat {e : Expr} (h : flatE e = true) {n : Int}
    (hv : feval_boolA A noGraph O P n env e = .Ok true) (B : Asm) : Tr B O P env e true := by
  obtain ⟨tys, vars⟩ := env
  refine ⟨n, ?_⟩
  rw [ftruthA_leaf _ _ _ _ _ _ (flatE_leaf h), ← flatE_eval (A := A) (n := n) e h fun _ _ => rfl,
    Inox.Simplified.eval_bool_ok.mp hv]
  rfl

theorem and_all : ∀ {es : List Expr} {n : Int} {v : Value}, feval_andA A noGraph O P n env es = .Ok v →
    ∃ b, v = .BoolV b ∧ (b = true → ∀ e ∈ es, feval_boolA A noGraph O P n env e = .Ok true)
  | [], _, _, h => by rw [feval_andA] at h; cases h; exact ⟨true, rfl, fun _ _ h => by cases h⟩
  | e :: es, n, v, h => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next ht =>
        obtain ⟨c, hc, ha⟩ := and_all h
        refine ⟨c, hc, fun h1 a hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · rw [hb, ht]
        · exact ha h1 a hm
      · cases h; exact ⟨false, rfl, fun h => by cases h⟩
    · cases h
    · cases h

theorem tr_all (hO : O.Sound) {B : Asm} : ∀ {es : List Expr},
    Tr B O P env (.PropAnd es) true ↔ ∀ e ∈ es, Tr B O P env e true
  | [] => by simp [tr_and_nil]
  | e :: es => by simp [tr_and_cons hO, tr_all hO (es := es)]

mutual
theorem allConj_mem (hO : O.Sound) {B : Asm} : ∀ (p : Expr), Tr B O P env p true →
    ∀ c ∈ allConj p, Tr B O P env c true
  | e, h, c, hc => by
    unfold allConj at hc
    split at hc
    · next es =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h
      · exact allConjL_mem hO es ((tr_all hO).1 h) c hc
    · next es =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h
      split at hc
      · next hf =>
        obtain ⟨m, hm⟩ := h
        rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at hm
        cases hv : feval_andA B noGraph O P m env es with
        | Ok v =>
          obtain ⟨b, rfl, ha⟩ := and_all hv
          rw [hv] at hm
          cases hm
          exact allConjL_mem hO es (fun e he => tr_flat (flatL_mem hf e he) (ha rfl e he) B) c hc
        | Stuck => rw [hv] at hm; cases hm
        | OutOfFuel => rw [hv] at hm; cases hm
      · cases hc
    · cases List.mem_singleton.mp hc; exact h

theorem allConjL_mem (hO : O.Sound) {B : Asm} : ∀ (es : List Expr), (∀ e ∈ es, Tr B O P env e true) →
    ∀ c ∈ allConjL es, Tr B O P env c true
  | [], _, c, hc => by simp [allConjL] at hc
  | e :: es, h, c, hc => by
    rw [allConjL] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact allConj_mem hO e (h e List.mem_cons_self) c hc
    · exact allConjL_mem hO es (fun a ha => h a (List.mem_cons_of_mem _ ha)) c hc
end

mutual
theorem pconj_all (hO : O.Sound) {B : Asm} : ∀ (p : Expr), (∀ c ∈ pconj p, Tr B O P env c true) →
    Tr B O P env p true
  | e, h => by
    unfold pconj at h
    split at h
    · next e' es =>
      have h1 := pconj_all hO e' fun c hc => h c (List.mem_append_left _ hc)
      refine (tr_all hO).2 fun a ha => ?_
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h1
      · exact pconjL_all hO es (fun c hc => h c (List.mem_append_right _ hc)) a ha
    · exact h _ (List.mem_singleton.mpr rfl)

theorem pconjL_all (hO : O.Sound) {B : Asm} : ∀ (es : List Expr), (∀ c ∈ pconjL es, Tr B O P env c true) →
    ∀ e ∈ es, Tr B O P env e true
  | [], _, e, he => by cases he
  | a :: es, h, e, he => by
    rw [pconjL] at h
    have h1 := pconj_all hO a fun c hc => h c (List.mem_append_left _ hc)
    rcases List.mem_cons.mp he with rfl | he
    · exact h1
    · exact pconjL_all hO es (fun c hc => h c (List.mem_append_right _ hc)) e he
end

/-- What holds at one of the levels `L`, or at every level, where it needs no fuel. -/
def HeldAsm (L : Asm → Prop) (O : Oracle) (P : Program) (env : Env) (c : Expr) : Prop :=
  (∃ B, L B ∧ Tr B O P env c true) ∨ flatE c = true ∧ ∀ B, Tr B O P env c true

/-- What holds together at one level, if some of it holds at one. -/
theorem held_all (hO : O.Sound) {L : Asm → Prop}
    (hd : ∀ B B', L B → L B' → ∃ C, L C ∧ B.Le C ∧ B'.Le C) : ∀ {cs : List Expr} {B0 : Asm}, L B0 →
      (∀ c ∈ cs, HeldAsm L O P env c) → ∃ B, L B ∧ B0.Le B ∧ ∀ c ∈ cs, Tr B O P env c true
  | [], B0, h0, _ => ⟨B0, h0, .refl _, fun _ h => by cases h⟩
  | c :: cs, B0, h0, h => by
    obtain ⟨B, hB, hl, ha⟩ := held_all hO hd h0 fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases h c List.mem_cons_self with ⟨B', hB', hc⟩ | ⟨-, hc⟩
    · obtain ⟨C, hC, h1, h2⟩ := hd B B' hB hB'
      refine ⟨C, hC, hl.trans h1, fun a hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact tr_le hO h2 hc
      · exact tr_le hO h1 (ha a hm)
    · refine ⟨B, hB, hl, fun a hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hc B
      · exact ha a hm

theorem allConj_flat : ∀ (p : Expr), flatE p = true → ∀ c ∈ allConj p, flatE c = true
  | p, h, c, hc => by
    have H : ∀ (n : Nat) (p : Expr), sizeOf p < n → flatE p = true → ∀ c ∈ allConj p, flatE c = true := by
      intro n
      induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro p hn h c hc
        unfold allConj at hc
        split at hc
        · simp [flatE] at h
        · next es =>
          rcases List.mem_cons.mp hc with rfl | hc
          · exact h
          have hl : flatL es = true := by simpa only [flatE] using h
          rw [ite_eq_left hl] at hc
          have : ∀ l : List Expr, (∀ e ∈ l, e ∈ es) → c ∈ allConjL l → flatE c = true := by
            intro l
            induction l with
            | nil => intro _ h; simp [allConjL] at h
            | cons a l il =>
              intro hs h
              rw [allConjL] at h
              rcases List.mem_append.mp h with h | h
              · have hm := hs a List.mem_cons_self
                have := List.sizeOf_lt_of_mem hm
                exact ih a (by simp at hn; omega) (flatL_mem hl a hm) c h
              · exact il (fun e he => hs e (List.mem_cons_of_mem _ he)) h
          exact this es (fun _ h => h) hc
        · cases List.mem_singleton.mp hc; exact h
    exact H _ p (Nat.lt_succ_self _) h c hc

/-- Where a term has a value, what it assumes holds, and its body has the value. -/
theorem assumedP_ok (hO : O.Sound) {L : Asm → Prop}
    (has : ∀ p r, A.as env p = some r ↔ ∃ B, L B ∧ Tr B O P env p r) {n : Int}
    {v : Value} : ∀ e : Expr, fevalA A noGraph O P n env e = .Ok v →
      (∀ c ∈ (assumedP e).1, HeldAsm L O P env c) ∧
        fevalA A noGraph O P n env (assumedP e).2 = .Ok v
  | e, h => by
    unfold assumedP
    split
    · next p a =>
      rw [fevalA] at h
      split at h
      · next hs =>
        obtain ⟨B, hB, hp⟩ := (has _ _).1 hs
        obtain ⟨h1, h2⟩ := assumedP_ok hO has a h
        exact ⟨fun c hc => (List.mem_append.mp hc).elim (fun hc => .inl ⟨B, hB, allConj_mem hO p hp c hc⟩)
          (h1 c), h2⟩
      · cases h
      · cases h
    · next p a =>
      split
      · next hf =>
        rw [fevalA] at h
        split at h
        · next b hb =>
          split at h
          · next ht =>
            subst ht
            obtain ⟨h1, h2⟩ := assumedP_ok hO has a h
            exact ⟨fun c hc => (List.mem_append.mp hc).elim
              (fun hc => .inr ⟨allConj_flat p hf c hc, fun B => allConj_mem hO p (tr_flat hf hb B) c hc⟩)
              (h1 c), h2⟩
          · cases h
        · cases h
        · cases h
      · exact ⟨fun _ h => (by cases h), h⟩
    · exact ⟨fun _ h => (by cases h), h⟩

theorem coverP_ok (hO : O.Sound) {L : Asm → Prop}
    (has : ∀ p r, A.as env p = some r ↔ ∃ B, L B ∧ Tr B O P env p r)
    (hd : ∀ B B', L B → L B' → ∃ C, L C ∧ B.Le C ∧ B'.Le C)
    (hsame : ∀ B, L B → ∀ {p p'}, sameP p p' = true → Tr B O P env p true → Tr B O P env p' true)
    {n : Int} {v : Value} {hs : List Expr}
    {b : Expr} (hh : ∀ c ∈ hs, HeldAsm L O P env c)
    (hb : fevalA A noGraph O P n env b = .Ok v) : ∀ e : Expr, coverP hs b e = true →
      fevalA A noGraph O P n env e = .Ok v
  | e, h => by
    unfold coverP at h
    split at h
    · next p a =>
      rcases Bool.or_eq_true_iff.mp h with h | h
      · simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨hall, c, hc, hf⟩, ha⟩ := h
        have hheld : ∀ c ∈ pconj p, HeldAsm L O P env c := fun c hc => by
          obtain ⟨d, hd, he⟩ := hall c hc
          rcases Bool.or_eq_true_iff.mp he with he | he
          · rw [exprEq_eq _ _ _ he]
            exact hh d hd
          · rw [Bool.and_eq_true, Bool.not_eq_true'] at he
            rcases hh d hd with ⟨B, hB, h⟩ | ⟨h, -⟩
            · exact .inl ⟨B, hB, hsame B hB he.2 h⟩
            · rw [he.1] at h; cases h
        rcases hheld c hc with ⟨B0, hB0, -⟩ | ⟨h1, -⟩
        · obtain ⟨B, hB, -, hBa⟩ := held_all hO hd hB0 hheld
          rw [fevalA, (has _ _).2 ⟨B, hB, pconj_all hO p hBa⟩]
          exact coverP_ok hO has hd hsame hh hb a ha
        · rw [hf] at h1; cases h1
      · rw [← exprEq_eq _ _ _ h]; exact hb
    · rw [← exprEq_eq _ _ _ h]; exact hb

/-- What `gone` gives of a condition that holds does too. -/
theorem gone_held (hO : O.Sound) {L : Asm → Prop} (hloc : ∀ B : Asm, L B → Inox.FLocal.ALocal B) {e : Expr}
    (h : HeldAsm L O P env e) :
    ∀ c ∈ gone e, HeldAsm L O P env c := by
  intro c hc
  unfold gone at hc
  split at hc
  · cases hc
  · next hf =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
    rcases h with ⟨B, hB, n, hn⟩ | ⟨h, -⟩
    · have hA := hloc B hB
      obtain ⟨m, v, hv⟩ := tr_val ⟨n, hn⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inl ⟨B, hB, tr_of_vals hO hA (fun k w hw => ⟨k, (Inox.Steps.unasm_ok e w hw).1⟩) ⟨n, hn⟩⟩
      · exact .inl ⟨B, hB, (tr_iff_val hO hA (eval_bool_ok.mp ((Inox.Steps.unasm_ok e v hv).2 c hc))).2 rfl⟩
    · rw [h] at hf; cases hf.2

/-- **Merging the assumptions of propositions keeps the value**, and the results both ways where they
are the same in the same order. -/
theorem mergeP_keeps (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A) {part : Bool} {Fs : List Fact} {t t' : Expr}
    (h : mergeP part t t' = true) : Keeps A O P part Fs t t' := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have he := chainP_equiv hO hR hTW hL (Fs := Fs) h
    exact ⟨refines_of_equiv he, fun _ => Inox.Steps.both_of_equiv he⟩
  · rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨fun n env v _ hv => ?_, fun hp => by rw [h.1] at hp; cases hp⟩
    have key : ∀ L : Asm → Prop, (∀ B, L B → Lv noGraph O P B) →
        (∀ p r, A.as env p = some r ↔ ∃ B, L B ∧ Tr B O P env p r) →
        (∀ B B', L B → L B' → ∃ C, L C ∧ B.Le C ∧ B'.Le C) → fevalA A noGraph O P n env t' = .Ok v :=
      fun L hlv has hd => by
        have hloc := fun B hB => (hlv B hB).local hO
        have hsame := fun B hB {p p' : Expr} (h : sameP p p' = true) =>
          (sameP_tr (env := env) hO hR hTW (hlv B hB) h true).1
        have ⟨h1, h2⟩ := assumedP_ok hO has t hv
        have h3 : ∀ c ∈ (assumedP t).1 ++ (assumedP t).1.flatMap gone, HeldAsm L O P env c := fun c hc => by
          rcases List.mem_append.mp hc with hc | hc
          · exact h1 c hc
          · obtain ⟨d, hd, hc⟩ := List.mem_flatMap.mp hc
            exact gone_held hO hloc (h1 d hd) c hc
        rcases Bool.or_eq_true_iff.mp h.2 with h | h
        · exact coverP_ok hO has hd hsame h3 h2 t' h
        · exact coverP_ok hO has hd hsame h3 (Inox.Steps.unasm_ok _ v h2).1 t' h
    cases hL with
    | zero =>
      exact key (fun _ => False) (fun _ h => h.elim) (fun p r => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => h.elim⟩)
        (fun _ _ h => h.elim)
    | mk L hL _ hd => exact key L hL (fun p r => asmL_as_iff hO fun B hB => (hL B hB).le hO) hd

end

/-! ## One assumption for each proposition

The lowering assumes each conjunct of an assumed proposition on its own, a Boolean one by `assume`.
So does the body that it is compared with (`splitAll`). The Boolean conjuncts before the first
proposition are assumed as propositions (`Inox.Bridge.assumeEach`): the input assumes them all at once,
which has no truth at the lowest level. -/

/-- Whether the condition has a Boolean value where the facts `Fs` hold, which needs no fuel
(`flatE`), `n` deep: also an equality of integers or Booleans, which are compared at any fuel. -/
def freeE (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    (flatE e && decide (Inox.Steps.Values.valOf cs ss 100 Fs e = some .bool)) || match e with
    | .Not a => freeE cs ss Fs n a
    | .And es | .Or es => es.all (freeE cs ss Fs n)
    | .Implies a b => freeE cs ss Fs n a && freeE cs ss Fs n b
    | .Equals a b => flatE a && flatE b && [Inox.Steps.Values.VK.int, .bool].any fun k =>
        decide (Inox.Steps.Values.valOf cs ss 100 Fs a = some k) &&
          decide (Inox.Steps.Values.valOf cs ss 100 Fs b = some k)
    | _ => false

/-- The conditions `ps` assumed one after the other, of `a`: as Boolean conditions where they have
Boolean values and need no fuel, after a proposition (`seen`), which has no truth at the lowest level. -/
def nestP (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (a : Expr) :
    Bool → List Expr → Expr
  | _, [] => a
  | seen, p :: ps =>
    if freeE cs ss Fs 100 p && seen then
      .Assume p (nestP cs ss Fs a seen ps)
    else .PropAssume p (nestP cs ss Fs a true ps)

/-- `nestP` of an assumed proposition. -/
def splitP (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) : Expr → Option Expr
  | .PropAssume p a => some (nestP cs ss Fs a false (pconj p))
  | _ => none

/-- The positions of the assumptions of propositions of `e` in its lets, branches, assumptions and
constructions, those of the operands first, `n` deep. -/
def propPos : Nat → Expr → List (List Nat)
  | 0, _ => []
  | n + 1, e =>
    let at' := fun (p : List Nat) e => (propPos n e).map (p ++ ·)
    match e with
    | .Let _ v b => at' [1, 0, 1] v ++ at' [2] b
    | .IfExpr c a b => at' [1] c ++ at' [2] a ++ at' [3] b
    | .Assume _ a => at' [2] a
    | .PropAssume _ a => at' [2] a ++ [[]]
    | .ADT _ _ es => (es.zipIdx 1).flatMap fun (e, i) => at' [i] e
    | .ADTSelector a _ => at' [1] a
    | _ => []

/-- `e` with one assumption for each proposition that it assumes. -/
def splitAll (cs : List Constructor) (ss : List ADTSort) (part : Bool) (Fs : List Fact) (e : Expr) : Expr :=
  (propPos 1000 e).foldl (fun e p =>
    (rewriteAt (splitP cs ss) (fun _ _ _ => part) Fs p e).getD e) e

section
variable {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {env : Env}

local notation "PP" => Program.Program fns cs ss is eqm ft

theorem freeE_leaf {Fs : List Fact} : ∀ {n : Nat} {e : Expr}, freeE cs ss Fs n e = true → propForm e = false
  | n + 1, e, h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact flatE_leaf (Bool.and_eq_true_iff.mp h).1
    · cases e <;> first | rfl | simp at h

/-- The conjunction and the disjunction of conditions that have values at every fuel and level. -/
theorem free_lists {P : Program} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, ∀ (B : Asm) (m : Int), fevalA B noGraph O P m env e = .Ok (.BoolV b)) →
    (∃ b, ∀ (B : Asm) (m : Int), feval_andA B noGraph O P m env es = .Ok (.BoolV b)) ∧
      ∃ b, ∀ (B : Asm) (m : Int), feval_orA B noGraph O P m env es = .Ok (.BoolV b)
  | [], _ => ⟨⟨true, fun _ _ => by rw [feval_andA]⟩, ⟨false, fun _ _ => by rw [feval_orA]⟩⟩
  | e :: es, h => by
    obtain ⟨⟨a, ha⟩, ⟨o, ho⟩⟩ := free_lists (es := es) fun e he => h e (.tail _ he)
    obtain ⟨b, hb⟩ := h e (.head _)
    have hb' := fun B m => Inox.Simplified.eval_bool_ok.mpr (hb B m)
    cases b with
    | true =>
      exact ⟨⟨a, fun B m => by rw [feval_andA, hb' B m]; simpa using ha B m⟩,
        ⟨true, fun B m => by rw [feval_orA, hb' B m]; simp⟩⟩
    | false =>
      exact ⟨⟨false, fun B m => by rw [feval_andA, hb' B m]; simp⟩,
        ⟨o, fun B m => by rw [feval_orA, hb' B m]; simpa using ho B m⟩⟩

/-- A condition that needs no fuel has one Boolean value at every fuel and level. -/
theorem freeE_eval (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {n : Int} {Fs : List Fact}
    (hF : ∀ f ∈ Fs, f.Holds (A := A) O PP n env) :
    ∀ {k : Nat} {e : Expr}, freeE cs ss Fs k e = true →
      ∃ b, ∀ (B : Asm) (m : Int), fevalA B noGraph O PP m env e = .Ok (.BoolV b)
  | k + 1, e, h => by
    have hf : ∀ {e : Expr} (B : Asm) (m : Int), flatE e = true →
        fevalA B noGraph O PP m env e = fevalA A noGraph O PP n env e := fun B m he => by
      obtain ⟨tys, vars⟩ := env
      exact flatE_eval _ he fun _ _ => rfl
    have hv' := fun {e k} h => Inox.Steps.Values.valOf_ok (O := O) (fns := fns) (is := is) (eqm := eqm)
      (ft := ft) hA 100 Fs e (k := k) (env := env) h hF
    have ih := fun {e} => freeE_eval hO hA hF (k := k) (e := e)
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨v, h1, b, rfl⟩ := hv' h.2
      exact ⟨b, fun B m => (hf B m h.1).trans h1⟩
    split at h
    · next a =>
      obtain ⟨b, hb⟩ := ih h
      exact ⟨!b, fun B m => by simp only [fevalA, Inox.Simplified.eval_bool_ok.mpr (hb B m)]⟩
    · next es =>
      obtain ⟨b, hb⟩ := (free_lists fun e he => ih (List.all_eq_true.mp h e he)).1
      exact ⟨b, fun B m => by rw [fevalA, hb]⟩
    · next es =>
      obtain ⟨b, hb⟩ := (free_lists fun e he => ih (List.all_eq_true.mp h e he)).2
      exact ⟨b, fun B m => by rw [fevalA, hb]⟩
    · next a c =>
      rw [Bool.and_eq_true] at h
      obtain ⟨b, hb⟩ := ih h.1
      obtain ⟨d, hd⟩ := ih h.2
      refine ⟨!b || d, fun B m => ?_⟩
      simp only [fevalA, Inox.Simplified.eval_bool_ok.mpr (hb B m), Inox.Simplified.eval_bool_ok.mpr (hd B m)]
      cases b <;> rfl
    · next a b =>
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ha, hb⟩, c, hc, h1, h2⟩ := h
      obtain ⟨v, hv, hk⟩ := hv' h1
      obtain ⟨w, hw, hl⟩ := hv' h2
      obtain ⟨c, he⟩ : ∃ c, ∀ i, O.value_eq PP i v w = .Ok c := by
        rcases List.mem_cons.mp hc with rfl | hc
        · obtain ⟨x, rfl⟩ := hk
          obtain ⟨y, rfl⟩ := hl
          exact ⟨decide (x = y), fun i => by rw [hO.value_eq]; simp⟩
        · cases List.mem_singleton.mp hc
          obtain ⟨x, rfl⟩ := hk
          obtain ⟨y, rfl⟩ := hl
          exact ⟨decide (x = y), fun i => by rw [hO.value_eq]; simp⟩
      exact ⟨c, fun B m => by simp only [fevalA, hf B m ha, hf B m hb, hv, hw, he]⟩
    · cases h

theorem nestP_eq (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {L : Asm → Prop}
    (has : ∀ p r, A.as env p = some r ↔ ∃ B, L B ∧ Tr B O PP env p r)
    {n : Int} {Fs : List Fact} (hF : ∀ f ∈ Fs, f.Holds (A := A) O PP n env) {a : Expr} :
    ∀ (ps : List Expr) (seen : Bool),
      ((seen = true → ∃ B, L B) →
        fevalA A noGraph O PP n env (nestP cs ss Fs a seen ps) =
          underP A env (fevalA A noGraph O PP n env a) ps) ∧
      ∀ v, underP A env (fevalA A noGraph O PP n env a) ps = .Ok v →
        fevalA A noGraph O PP n env (nestP cs ss Fs a seen ps) = .Ok v
  | [], _ => ⟨fun _ => rfl, fun _ h => h⟩
  | p :: ps, seen => by
    have key : ∀ {B : Asm}, L B → freeE cs ss Fs 100 p = true →
        ∃ b, feval_boolA A noGraph O PP n env p = .Ok b ∧ A.as env p = some b := by
      intro B hB hf
      obtain ⟨b, hb⟩ := freeE_eval hO hA hF hf
      refine ⟨b, Inox.Simplified.eval_bool_ok.mpr (hb A n), (has p b).2 ⟨B, hB, n, ?_⟩⟩
      rw [ftruthA_leaf _ _ _ _ _ _ (freeE_leaf hf), hb]
      rfl
    unfold nestP
    split
    · next hc =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨hf, hs⟩ := hc
      refine ⟨fun hse => ?_, fun v h => ?_⟩
      · obtain ⟨B, hB⟩ := hse hs
        obtain ⟨b, h1, h2⟩ := key hB hf
        rw [fevalA, h1, underP, h2, (nestP_eq hO hA has hF ps seen).1 hse]
        cases b <;> simp
      · rw [underP] at h
        split at h
        · next hs =>
          obtain ⟨B, hB, -⟩ := (has p true).1 hs
          obtain ⟨b, h1, h2⟩ := key hB hf
          rw [hs] at h2
          cases h2
          rw [fevalA, h1]
          simpa using (nestP_eq hO hA has hF ps seen).2 v h
        · cases h
        · cases h
    · refine ⟨fun hse => ?_, fun v h => ?_⟩
      · rw [fevalA, underP]
        cases hs : A.as env p with
        | none => rfl
        | some b =>
          cases b with
          | false => rfl
          | true =>
            obtain ⟨B, hB, -⟩ := (has p true).1 hs
            exact (nestP_eq hO hA has hF ps true).1 (fun _ => ⟨B, hB⟩)
      · rw [underP] at h
        rw [fevalA]
        split at h
        · next hs => rw [hs]; exact (nestP_eq hO hA has hF ps true).2 v h
        · cases h
        · cases h

theorem splitP_keeps (hO : O.Sound) (hL : Lv noGraph O PP A) {part : Bool} {Fs : List Fact} {t t' : Expr}
    (h : splitP cs ss Fs t = some t') : Keeps A O PP part Fs t t' := by
  unfold splitP at h
  split at h
  swap
  · cases h
  next p a =>
  cases h
  have hs : ∀ env : Env, ∃ L : Asm → Prop, ∀ p r, A.as env p = some r ↔ ∃ B, L B ∧ Tr B O PP env p r := by
    intro env
    cases hL with
    | zero => exact ⟨fun _ => False, fun p r => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => h.elim⟩⟩
    | mk L hL _ _ => exact ⟨L, fun p r => asmL_as_iff hO fun B hB => (hL B hB).le hO⟩
  have he : ∀ (n : Int) (env : Env), fevalA A noGraph O PP n env (.PropAssume p a) =
      underP A env (fevalA A noGraph O PP n env a) (pconj p) := by
    intro n env
    rw [underP_pconj hO hL, fevalA, underP]
    cases A.as env p with
    | none => rfl
    | some x => cases x <;> rfl
  refine ⟨fun n env v hF hv => ?_, fun hp => Inox.Steps.both_of_equiv fun n env hF => ?_⟩
  · obtain ⟨L, has⟩ := hs env
    rw [he] at hv
    exact (nestP_eq hO (hL.local hO) has hF _ false).2 v hv
  · obtain ⟨L, has⟩ := hs env
    rw [he]
    exact ((nestP_eq hO (hL.local hO) has hF _ false).1 (fun h => by cases h)).symm

theorem Keeps.refl {P : Program} {part : Bool} {Fs : List Fact} {t : Expr} : Keeps A O P part Fs t t :=
  ⟨refines_refl, fun _ => .refl⟩

theorem Keeps.trans (hO : O.Sound) {P : Program} {part : Bool} {Fs : List Fact} {t t' t'' : Expr}
    (h : Keeps A O P part Fs t t') (h' : Keeps A O P part Fs t' t'') : Keeps A O P part Fs t t'' :=
  ⟨refines_trans h.1 h'.1, fun hp => (h.2 hp).trans hO (h'.2 hp)⟩

/-- **One assumption for each proposition keeps the value, and the results.** -/
theorem splitAll_keeps (hO : O.Sound) (hL : Lv noGraph O PP A) {part : Bool} {Fs : List Fact} (e : Expr) :
    Keeps A O PP part Fs e (splitAll cs ss part Fs e) := by
  have hA := hL.local hO
  suffices H : ∀ (ps : List (List Nat)) (e : Expr), Keeps A O PP part Fs e (ps.foldl (fun e p =>
      (rewriteAt (splitP cs ss) (fun _ _ _ => part) Fs p e).getD e) e) from H _ e
  intro ps
  induction ps with
  | nil => intro e; exact .refl
  | cons p ps ih =>
    intro e
    refine Keeps.trans hO ?_ (ih _)
    show Keeps A O PP part Fs e ((rewriteAt (splitP cs ss) (fun _ _ _ => part) Fs p e).getD e)
    cases h : rewriteAt (splitP cs ss) (fun _ _ _ => part) Fs p e with
    | none => exact .refl
    | some e' =>
      have hk := fun Fs t t' (h : splitP cs ss Fs t = some t') => splitP_keeps (part := part) (is := is) (eqm := eqm)
        (ft := ft) (fns := fns) hO hL h
      show Keeps A O PP part Fs e e'
      cases part with
      | false => exact ⟨rewriteAt_refines hO hA (fun Fs t t' ht => (hk Fs t t' ht).1)
          (fun _ _ _ _ hq => absurd hq (by simp)) _ _ _ _ h, fun hp => by cases hp⟩
      | true =>
        have h := Inox.Steps.rewriteAt_both hO hA (fun Fs t t' ht => (hk Fs t t' ht).2 rfl) _ _ _ _ h
        exact ⟨h.refines, fun _ => h⟩

end

end Inox.Joined
