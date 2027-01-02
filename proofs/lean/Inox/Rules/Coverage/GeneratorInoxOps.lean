/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Rules.Coverage.GeneratorFreshen

@[expose] public section

/-!
# The operations of Inox's encoding

`inoxOps heads` is the model's `Ops` for the certificates whose functions, with their arities, are
`heads`, as the template test reads them:

- a call is an application whose chain of applications (`spine`) ends at a function of `heads`, with as
  many arguments as its arity, and that is no fresh symbol;
- an application is special where its function is not a chain of applications down to a term without
  operands (`chainB`), and so are the binders `exists` and `choice`; quantifiers are not, since `rec`
  encodes them by their instances (`recForall`) before it reaches their existentials (`asForall`);
- the guard of a selector of a datatype of more than one constructor is its tester, unless it selects
  from a construction of that constructor; that of a division or a modulo is that its divisor is not zero;
- the `n`-th fresh symbol of the prefix `pfx` is named `gen!pfx!n`, which no function of `heads` is
  taken for.

The quotient fields, the invariants of constructions and the lifting of assumptions keep their defaults,
which Inox uses where the program has no quotients and no sort invariants. `inoxOps_hyp` proves that it
meets `Sites.Hyp`, what the proofs that the calls of the templates are reached need.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace InoxOps

/-- The mark of the names of the fresh symbols. -/
def freshMark : native_String := "gen!".toList.map Char.toNat

/-- The name of the `n`-th fresh symbol of the prefix `pfx`. -/
def freshName (n : Nat) (pfx : String) : native_String :=
  freshMark ++ pfx.toList.map Char.toNat ++ ("!" ++ toString n).toList.map Char.toNat

/-- Whether the name is that of a fresh symbol. -/
def isFreshName (s : native_String) : Bool := freshMark.isPrefixOf s

theorem isFreshName_freshName (n : Nat) (pfx : String) : isFreshName (freshName n pfx) = true := by
  unfold isFreshName freshName
  rw [List.append_assoc]
  exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)

private theorem append_sep_inj {c : Nat} : ∀ {a b u v : List Nat}, (∀ x ∈ a, x ≠ c) → (∀ x ∈ b, x ≠ c) →
    a ++ c :: u = b ++ c :: v → a = b ∧ u = v
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: b, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (hb y (by simp))
  | x :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (ha x (by simp))
  | x :: a, y :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := append_sep_inj (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h.2
    exact ⟨by rw [h.1, h1], h2⟩

private theorem digits_ne_bang (n : Nat) : ∀ x ∈ (Nat.toDigits 10 n).map Char.toNat, x ≠ 33 := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  intro h
  have h1 : c.val.toNat = 33 := h
  have : ('0'.val).toNat ≤ c.val.toNat := this.1
  simp at this
  omega

private theorem map_toNat_inj : ∀ {a b : List Char}, a.map Char.toNat = b.map Char.toNat → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [Char.toNat_inj.mp h.1, map_toNat_inj h.2]

private theorem freshName_eq (n : Nat) (pfx : String) :
    freshName n pfx = (freshMark ++ pfx.toList.map Char.toNat) ++ 33 :: (Nat.toDigits 10 n).map Char.toNat := by
  simp [freshName]

/-- **The names of fresh symbols tell their numbers and prefixes**: what follows the last `!` is the
number, as its digits are no `!`. -/
theorem freshName_inj {n m : Nat} {p q : String} (h : freshName n p = freshName m q) : n = m ∧ p = q := by
  rw [freshName_eq, freshName_eq] at h
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h'
  obtain ⟨h1, h2⟩ := append_sep_inj (fun x hx => digits_ne_bang n x (List.mem_reverse.mp hx))
    (fun x hx => digits_ne_bang m x (List.mem_reverse.mp hx)) h'
  have hd : Nat.toDigits 10 n = Nat.toDigits 10 m := map_toNat_inj (List.reverse_inj.mp h1)
  have hp := List.reverse_inj.mp (List.append_cancel_right h2)
  refine ⟨?_, String.toList_injective (map_toNat_inj hp)⟩
  rw [← Nat.ofDigitChars_toDigits (b := 10) (n := n) (by decide) (by decide),
    ← Nat.ofDigitChars_toDigits (b := 10) (n := m) (by decide) (by decide), hd]

/-- The function of an application is a chain of applications down to a term without operands. -/
def chainB : SmtTerm → Bool
  | .Apply g _ => chainB g
  | t => (argsOf t).isEmpty && (bodiesOf t).isEmpty

/-- The number of constructors of the datatype `s` of the declaration. -/
def consCount (s : native_String) : SmtDatatypeDecl → Nat
  | .nil => 0
  | .cons s' d r => if s' == s then dtLen d else consCount s r
where
  dtLen : SmtDatatype → Nat
    | .null => 0
    | .sum _ d => dtLen d + 1

/-- The head of the chain of applications of a term. -/
def spineHead : SmtTerm → SmtTerm
  | .Apply f _ => spineHead f
  | t => t

end InoxOps

/-- The refinements of the functions whose results are of a refined Boolean type (`typingByTruth`): for the name
of a function, its parameters and its two templates, where the call holds and where it doesn't (`{ r | r == p }`
gives `p` and `!p`, any other refinement itself at `r = true` and at `r = false`). -/
abbrev Refs := native_String → Option (List (native_String × SmtType) × SmtTerm × SmtTerm)

/-- The names that Inox's `freshenLocals` gives the binders of the refinement of a call (`Freshener`: a fresh identifier
for each binder of each instance), for each call and binder. -/
abbrev Binders := SmtTerm → native_String → native_String

open InoxOps in
/-- The operations of Inox's encoding for the functions `heads`, of their arities, whose results have the
refinements `refs` (by default none), the binders of whose instances at a call are renamed by `bnd` (by default
kept). -/
def inoxOps (heads : List (native_String × Nat)) (refs : Refs := fun _ => none) (bnd : Binders := fun _ x => x) : Ops where
  call t := match t with
    | .Apply f _ => match spine f with
      | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s
      | _ => false
    | _ => false
  /- The calls that Inox merges across the branches of a conditional are its function calls. -/
  fnCall t := match t with
    | .Apply f _ => match spine f with
      | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s
      | _ => false
    | _ => false
  guard t := match t with
    | .Apply (.DtSel s dd i _) x =>
      if consCount s dd ≤ 1 then none else
      match spineHead x with
      | .DtCons _ _ j => if j == i then none else some (.Apply (.DtTester s dd i) x)
      | _ => some (.Apply (.DtTester s dd i) x)
    | .div _ d | .mod _ d => match d with
      | .Numeral 0 => some (.Boolean false)
      | .Numeral _ => none
      | d => some (.not (.eq d (.Numeral 0)))
    | _ => none
  special t := match t with
    | .exists .. | .choice .. => true
    | .Apply f _ => !chainB f
    | _ => false
  fresh n pfx T := .UConst (freshName n pfx) T
  /- `typingByTruth(fi.tfd, fi.args)`: the templates of the function at the arguments of the call
  (`replaceFromSymbols`), their binders renamed (`freshenLocals`). -/
  truthOf t := match t with
    | .Apply f _ => match spine f with
      | (.UConst s _, k) => if heads.contains (s, k + 1) && !isFreshName s then
          (refs s).map fun r =>
            let σ := (r.1.zip (spineOf t).2).map fun q => (q.1.1, q.1.2, q.2)
            (freshenL (bnd t) [] (substSmt σ r.2.1), freshenL (bnd t) [] (substSmt σ r.2.2))
        else none
      | _ => none
    | _ => none

/-- The fresh symbols of Inox's operations are constants of their sorts. -/
theorem inoxOps_fresh (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) :
    ∀ n pfx T, ∃ d, (inoxOps heads refs bnd).fresh n pfx T = .UConst d T :=
  fun _ _ _ => ⟨_, rfl⟩

/-- **No fresh symbol of Inox's operations is made twice**: each tells its number and its prefix. -/
theorem inoxOps_fresh_inj (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) :
    ∀ n m p q T T', (inoxOps heads refs bnd).fresh n p T = (inoxOps heads refs bnd).fresh m q T' → n = m ∧ p = q := by
  intro n m p q T T' h
  exact InoxOps.freshName_inj (SmtTerm.UConst.inj h).1

namespace InoxOps

open Sites

variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}

theorem isCall_of_spine {s : native_String} {T : SmtType} : ∀ {f : SmtTerm},
    (spine f).1 = .UConst s T → isCall f = true
  | f, h => by
    cases f
    case Apply g b => simp only [spine] at h; simp only [isCall]; exact isCall_of_spine h
    all_goals simp_all [spine, isCall]
termination_by f => sizeOf f

theorem chain_of_chainB {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders} :
    ∀ {f : SmtTerm}, chainB f = true → Chain (inoxOps heads refs bnd) f
  | f, h => by
    cases f
    case Apply g b =>
      simp only [chainB] at h
      exact .app (by simp [inoxOps, h]) (chain_of_chainB h)
    all_goals (simp only [chainB, Bool.and_eq_true, List.isEmpty_iff] at h; exact .leaf h.1 h.2)
termination_by f => sizeOf f

theorem guard_calls (t g : SmtTerm) (h : (inoxOps heads refs bnd).guard t = some g) (s : SmtTerm)
    (hs : CallIn (inoxOps heads refs bnd) g s) : CallIn (inoxOps heads refs bnd) t s := by
  have hne : ∀ c, CallIn (inoxOps heads refs bnd) (.Numeral c) s → False := fun c h => by
    cases h with
    | here hc => simp [inoxOps] at hc
    | arg ha _ => simp [argsOf] at ha
    | body hb _ => simp [bodiesOf] at hb
  have htester : ∀ sn dd i x, CallIn (inoxOps heads refs bnd) (.Apply (.DtTester sn dd i) x) s →
      CallIn (inoxOps heads refs bnd) x s := fun sn dd i x h => by
    cases h with
    | here hc => simp [inoxOps, spine] at hc
    | arg ha h =>
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · cases h with
        | here hc => simp [inoxOps] at hc
        | arg ha _ => simp [argsOf] at ha
        | body hb _ => simp [bodiesOf] at hb
      · exact h
    | body hb _ => simp [bodiesOf] at hb
  have hdiv : ∀ d, CallIn (inoxOps heads refs bnd) (.not (.eq d (.Numeral 0))) s → CallIn (inoxOps heads refs bnd) d s := by
    intro d h
    cases h with
    | here hc => simp [inoxOps] at hc
    | arg ha h =>
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      cases h with
      | here hc => simp [inoxOps] at hc
      | arg ha h =>
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h
        · exact (hne _ h).elim
      | body hb _ => simp [bodiesOf] at hb
    | body hb _ => simp [bodiesOf] at hb
  have hfalse : CallIn (inoxOps heads refs bnd) (.Boolean false) s → False := fun h => by
    cases h with
    | here hc => simp [inoxOps] at hc
    | arg ha _ => simp [argsOf] at ha
    | body hb _ => simp [bodiesOf] at hb
  unfold inoxOps at h
  dsimp only at h
  split at h
  · rename_i sn dd i j x
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · cases h; exact .arg (by simp [argsOf]) (htester _ _ _ _ hs)
      · cases h; exact .arg (by simp [argsOf]) (htester _ _ _ _ hs)
  all_goals first
    | (split at h
       · cases h; exact (hfalse hs).elim
       · cases h
       · cases h; exact .arg (by simp [argsOf]) (hdiv _ hs))
    | cases h

theorem guard_atom (t g : SmtTerm) (h : (inoxOps heads refs bnd).guard t = some g) : Atom g := by
  unfold inoxOps at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, (fun c hc => by cases hc), nofun⟩
      · cases h; exact ⟨rfl, (fun c hc => by cases hc), nofun⟩
  all_goals first
    | (split at h
       · cases h; exact ⟨rfl, (fun c hc => by cases hc), nofun⟩
       · cases h
       · cases h; exact ⟨rfl, (fun c hc => by cases hc; rfl), nofun⟩)
    | cases h

/-- Only calls are typed by truth. -/
theorem truthOf_call {t : SmtTerm} (h : ((inoxOps heads refs bnd).truthOf t).isSome = true) :
    (∃ g a, t = .Apply g a) ∧ (inoxOps heads refs bnd).call t = true := by
  cases t
  case Apply g a =>
    refine ⟨⟨g, a, rfl⟩, ?_⟩
    revert h
    simp only [inoxOps]
    generalize spine g = sp
    obtain ⟨hd, k⟩ := sp
    cases hd <;> simp
    split <;> simp_all
  all_goals simp only [inoxOps, Option.isSome_none, Bool.false_eq_true] at h

/-- Whether a call is typed by truth, of the chain of applications of its function: a function of `heads` at its
arity, that is no fresh symbol, and whose result is refined. -/
def truthHead (heads : List (native_String × Nat)) (refs : Refs) : SmtTerm × Nat → Bool
  | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s && (refs s).isSome
  | _ => false

/-- Whether an application is typed by truth depends only on the chain of applications of its function. -/
theorem truthOf_apply_isSome (f y : SmtTerm) :
    ((inoxOps heads refs bnd).truthOf (.Apply f y)).isSome = truthHead heads refs (spine f) := by
  simp only [inoxOps]
  generalize spine f = sp
  obtain ⟨hd, k⟩ := sp
  cases hd
  case UConst s U => simp only [truthHead]; split <;> simp_all
  all_goals rfl

/-- **Inox's operations meet what the proofs that the calls are reached need** (`Sites.Hyp`), where the refinements of the calls have no calls and no lets
(`hplain`, which the model still needs: it fails where a refined function's refinement calls a function, or mentions a
parameter where the call's argument has a call). -/
theorem inoxOps_hyp (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders)
    (hplain : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (inoxOps heads refs bnd).call s = true ∨ (letVarOf s).isSome) h ∧
      Free (fun s => (inoxOps heads refs bnd).call s = true ∨ (letVarOf s).isSome) f)
    (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f) : Hyp (inoxOps heads refs bnd) where
  callApp t h := by
    unfold inoxOps at h
    dsimp only at h
    split at h
    · rename_i f a
      split at h
      · rename_i s T k hsp
        exact ⟨f, a, rfl, isCall_of_spine (s := s) (T := T) (by rw [hsp])⟩
      · cases h
    · cases h
  callHead f a g b h := by
    show (match spine f with
      | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s
      | _ => false) = (match spine g with
      | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s
      | _ => false)
    rw [h]
  chain f a h := by
    have : chainB f = true := by simpa [inoxOps] using h
    exact chain_of_chainB this
  freshLeaf n pfx T := ⟨_, _, rfl⟩
  freshCall n pfx T := rfl
  freshHead n pfx T := by
    intro f y h
    show (match spine f with
      | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s
      | _ => false) = false
    have hsp : spine f = (.UConst (freshName n pfx) T, (spine f).2) := by
      rw [← show (inoxOps heads refs bnd).fresh n pfx T = .UConst (freshName n pfx) T from rfl, ← h]
    rw [hsp]
    simp [isFreshName_freshName]
  guardCalls := guard_calls
  guardAtom := guard_atom
  specialNot x := rfl
  specialExists x T b := rfl
  specialAnd x y := rfl
  specialOr x y := rfl
  specialBool b := rfl
  quotEqEq t h := by cases h
  repSelApp _ _ h := by cases h
  eqvApp _ _ h := by cases h
  truthApp _ h := (truthOf_call h).1
  truthPlain := hplain
  truthLets := hlets
  truthCall _ h := (truthOf_call h).2
  noQuotArg t := rfl
  noClass t := rfl
  noInv t := by simp [inoxOps]
  noLift e := rfl
  freshSort n pfx T := ⟨freshName n pfx, rfl⟩
  freshName n m p q T T' s U U' h h' := by
    injection h with h1
    injection h' with h2
    exact InoxOps.freshName_inj (h1.trans h2.symm)

/-- The symbols that may be the functions of Inox's calls: the constants named as a function. -/
def inoxHd (heads : List (native_String × Nat)) : SmtTerm → Bool
  | .UConst s _ => heads.any fun p => p.1 == s
  | _ => false

/-- A term that `inoxHd` doesn't tell is not the function of a call. -/
theorem inoxHd_headless (heads : List (native_String × Nat)) :
    ∀ t, inoxHd heads t = false → Headless (inoxOps heads refs bnd) t := by
  intro t h
  by_cases hU : ∃ s T, t = .UConst s T
  · obtain ⟨s, T, rfl⟩ := hU
    intro f y hf
    show (match spine f with
      | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s
      | _ => false) = false
    rcases hsp : spine f with ⟨b, k⟩
    rw [hsp] at hf
    simp only at hf
    subst hf
    simp only [Bool.and_eq_false_iff]
    left
    cases hc : heads.contains (s, k + 1)
    · rfl
    · have hm : (s, k + 1) ∈ heads := by simpa using hc
      simp only [inoxHd, List.any_eq_false, beq_iff_eq] at h
      exact (h _ hm rfl).elim
  · exact headless_of_ne (o := inoxOps heads) (inoxOps_hyp heads _ _ (fun _ _ _ h => by simp only [inoxOps, Option.map_none] at h; split at h <;> (try split at h) <;> simp_all)
    (fun _ _ _ h => by simp only [inoxOps, Option.map_none] at h; split at h <;> (try split at h) <;> simp_all)) fun s T h => hU ⟨s, T, h⟩


/-- Inox's fresh symbols have generator names. -/
theorem inoxOps_freshName (heads : List (native_String × Nat)) :
    ∀ j pfx T s U, (inoxOps heads refs bnd).fresh j pfx T = .UConst s U → isFreshName s = true := by
  intro j pfx T s U h
  cases h
  exact isFreshName_freshName j pfx

end InoxOps

section
open InoxOps Sites Sites.LetsTame

theorem chainB_of_ne {f : SmtTerm} (hA : ∀ g b, f ≠ .Apply g b) :
    InoxOps.chainB f = ((argsOf f).isEmpty && (bodiesOf f).isEmpty) := by
  cases f <;> first | rfl | exact (hA _ _ rfl).elim

theorem chainB_rt {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) :
    ∀ (n : Nat) (f : SmtTerm), InoxOps.chainB f = true → InoxOps.chainB (replaceT m bd n f) = true
  | 0, _, h => h
  | n + 1, f, h => by
    by_cases hA : ∃ g b, f = .Apply g b
    · obtain ⟨g, b, rfl⟩ := hA
      have hne : ¬ SmtTerm.Apply g b = m := ne_of_not_ite hm fun _ _ _ h => by cases h
      rw [replaceT_succ]; simp only [hne, ↓reduceIte]
      simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ,
        InoxOps.chainB] at h ⊢
      exact chainB_rt hm n g h
    · have hA' : ∀ g b, f ≠ .Apply g b := fun g b h => hA ⟨g, b, h⟩
      have h0 : argsOf f = [] := by
        rw [chainB_of_ne hA'] at h; exact List.isEmpty_iff.mp (Bool.and_eq_true _ _ ▸ h).1
      rw [rt_leaf hm h0]; exact h

set_option linter.internalConstructors false in
/-- **Inox's operations keep the terms that aren't special** under the replacement of a let variable. -/
theorem inoxOps_replHyp (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) :
    ReplHyp (inoxOps heads refs bnd) where
  quotRepl _ _ _ _ _ _ _ := rfl
  /- The replacement keeps the chain of applications of a function, or makes the constant its bottom, which is the
  function of no call, so of no call typed by truth, or leaves a bottom that is no constant. -/
  truthRepl m bd n t _ hbd hbh ht := by
    have hbl : argsOf bd = [] := by obtain ⟨s, U, rfl⟩ := hbd; rfl
    rcases rt_view (m := m) (bd := bd) n t with hb | hj
    · rw [hb.2.2]; obtain ⟨s, U, rfl⟩ := hbd; rfl
    · rw [hj.2]
      by_cases hA : ∃ g x, t = .Apply g x
      · obtain ⟨g, x, rfl⟩ := hA
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ]
        rw [truthOf_apply_isSome] at ht ⊢
        rcases spine_replaceT hbl (n - 1) g with h' | h' | h'
        · rw [h']; exact ht
        · cases hc : truthHead heads refs (spine (replaceT m bd (n - 1) g))
          · rfl
          · have hs : ((inoxOps heads refs bnd).truthOf
                (.Apply (replaceT m bd (n - 1) g) (replaceT m bd (n - 1) x))).isSome = true := by
              rw [truthOf_apply_isSome]; exact hc
            have := (truthOf_call hs).2
            rw [hbh _ _ h'] at this; cases this
        · generalize spine (replaceT m bd (n - 1) g) = sp at h' ⊢
          obtain ⟨hd, k⟩ := sp
          cases hd <;> simp only [truthHead]
          exact (h' _ _ rfl).elim
      · cases hw : withArgsOf t ((argsOf t).map (replaceT m bd (n - 1))) with
        | Apply g' c' => obtain ⟨g, c, h⟩ := withArgsOf_apply hw; exact (hA ⟨g, c, h⟩).elim
        | _ => rfl
  specialRepl m bd n t hm' hbd ht := by
    have hm := ite_of_letVarOf hm'
    rcases rt_view (m := m) (bd := bd) n t with hb | hj
    · rw [hb.2.2]; obtain ⟨s, U, rfl⟩ := hbd; rfl
    · rw [hj.2]
      by_cases hA : ∃ g x, t = .Apply g x
      · obtain ⟨g, x, rfl⟩ := hA
        have hf : InoxOps.chainB g = true := by
          have : (!InoxOps.chainB g) = false := ht
          simpa using this
        show (!InoxOps.chainB (replaceT m bd (n - 1) g)) = false
        rw [chainB_rt hm _ g hf]; rfl
      · cases t
        case Apply g x => exact (hA ⟨g, x, rfl⟩).elim
        all_goals exact ht

end

end Inox.Rules.Coverage.Gen
