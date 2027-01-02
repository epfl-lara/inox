/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.WTCheck
import all Inox.Semantics

@[expose] public section

/-!
# The invariants of constructions, decided

`InvLw` (`Lowered/Accepts.lean`) asks, for one fuel, that the invariant of a constructor has a
lowering whatever names stand for the fields. `invOkB` decides a test that implies it
(`invOkB_sound`), so that the checker needs no assumption (`checkWT_inv_sound`):

- what `instInv` gives has no binders and no constructions, and its depth is at most the fuel of
  `instInv`: the steps of the lowering give such an expression the same at every fuel of at least
  this depth (`lowerPlain_fr`), and every function that lowers expressions gives it that
  (`lowerPlain_lowerFn`), so one fuel serves all names;
- what `instInv` gives for two choices of names has the same types (`instInv_sim`), so one choice of
  names is checked.
-/

namespace Inox.Lowered

open Inox.Semantics

/-! ## The expressions that `instInv` gives -/

/-- The expressions that `instInv` gives, of depth at most `d`. -/
inductive Fr : Nat → Expr → Prop
  | var {d x} : Fr (d + 1) (.Variable x)
  | int {d i} : Fr (d + 1) (.IntegerLiteral i)
  | bool {d b} : Fr (d + 1) (.BooleanLiteral b)
  | frac {d a b} : Fr (d + 1) (.FractionLiteral a b)
  | error {d} : Fr (d + 1) .Error
  | not {d a} : Fr d a → Fr (d + 1) (.Not a)
  | uminus {d a} : Fr d a → Fr (d + 1) (.UMinus a)
  | isCtor {d a c} : Fr d a → Fr (d + 1) (.IsConstructor a c)
  | sel {d a f} : Fr d a → Fr (d + 1) (.ADTSelector a f)
  | plus {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Plus a b)
  | minus {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Minus a b)
  | times {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Times a b)
  | division {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Division a b)
  | remainder {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Remainder a b)
  | modulo {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Modulo a b)
  | lt {d a b} : Fr d a → Fr d b → Fr (d + 1) (.LessThan a b)
  | gt {d a b} : Fr d a → Fr d b → Fr (d + 1) (.GreaterThan a b)
  | le {d a b} : Fr d a → Fr d b → Fr (d + 1) (.LessEquals a b)
  | ge {d a b} : Fr d a → Fr d b → Fr (d + 1) (.GreaterEquals a b)
  | equals {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Equals a b)
  | implies {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Implies a b)
  | assume {d a b} : Fr d a → Fr d b → Fr (d + 1) (.Assume a b)
  | ite {d c a b} : Fr d c → Fr d a → Fr d b → Fr (d + 1) (.IfExpr c a b)
  | and {d es} : (∀ e ∈ es, Fr d e) → Fr (d + 1) (.And es)
  | or {d es} : (∀ e ∈ es, Fr d e) → Fr (d + 1) (.Or es)
  | call {d f es} : (∀ e ∈ es, Fr d e) → Fr (d + 1) (.FunctionInvocation f [] es)
  | elem {d a b} : Fr d a → Fr d b → Fr (d + 1) (.ElementOfSet a b)
  | subset {d a b} : Fr d a → Fr d b → Fr (d + 1) (.SubsetOf a b)
  | setAdd {d a b} : Fr d a → Fr d b → Fr (d + 1) (.SetAdd a b)
  | union {d a b} : Fr d a → Fr d b → Fr (d + 1) (.SetUnion a b)
  | inter {d a b} : Fr d a → Fr d b → Fr (d + 1) (.SetIntersection a b)
  | diff {d a b} : Fr d a → Fr d b → Fr (d + 1) (.SetDifference a b)
  | mapApply {d a b} : Fr d a → Fr d b → Fr (d + 1) (.MapApply a b)
  | mapUpd {d a b c} : Fr d a → Fr d b → Fr d c → Fr (d + 1) (.MapUpdated a b c)
  | tsel {d a i} : Fr d a → (∀ es, a ≠ .Tuple es) → Fr (d + 1) (.TupleSelect a i)
  | app {d f es} : Fr d f → (∀ e ∈ es, Fr d e) → Fr (d + 1) (.Application f es)

theorem Fr.notTuple {d : Nat} {e : Expr} (h : Fr d e) : ∀ es, e ≠ .Tuple es := by
  intro es he; subst he; cases h

theorem Fr.mono {d : Nat} {e : Expr} (h : Fr d e) : Fr (d + 1) e := by
  induction h with
  | and _ ih => exact .and ih
  | or _ ih => exact .or ih
  | call _ ih => exact .call ih
  | tsel _ hn ih => exact .tsel ih hn
  | app _ _ ihf ih => exact .app ihf ih
  | _ => constructor <;> assumption

theorem pick_mem : ∀ {fs : List Param} {as : List Expr} {f : Id} {a : Expr},
    pick fs as f = some a → a ∈ as
  | .Param g _ :: fs, b :: as, f, a, h => by
    simp only [pick] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (pick_mem h)
  | [], _, _, _, h | _ :: _, [], _, _, h => by simp [pick] at h

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM g = some l' → ∀ b ∈ l', ∃ a ∈ l, g a = some b
  | [], l', h, b, hb => by simp at h; subst h; cases hb
  | a :: l, l', h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, by simp, hy⟩
    · obtain ⟨a', ha', h'⟩ := mapM_mem hys b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem conjOf_fr {d : Nat} {es : List Expr} (h : ∀ e ∈ es, Fr d e) : Fr (d + 1) (conjOf es) := by
  have hf : ∀ e ∈ es.filter (fun e => !isTrueLit e), Fr d e := fun e he => h e (List.mem_filter.mp he).1
  unfold conjOf
  split
  · next x hx =>
    rw [hx] at hf
    split
    · exact (hf x (by simp)).mono
    · exact .and hf
  · exact .and hf

theorem instInv_fr {c p : Id} {fields : List Param} {xs : List Id} :
    ∀ (n : Nat) (e I : Expr), instInv c p fields (xs.map .Variable) n e = some I → Fr n I := by
  intro n
  induction n with
  | zero => intro e I h; simp [instInv] at h
  | succ n ih =>
    intro e I h
    have un : ∀ {a : Expr} {g : Expr → Expr} {I : Expr}, (∀ a', Fr n a' → Fr (n + 1) (g a')) →
        (instInv c p fields (xs.map .Variable) n a).map g = some I → Fr (n + 1) I := by
      intro a g I hg h
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hg _ (ih _ _ ha)
    have bin : ∀ {a b : Expr} {g : Expr → Expr → Expr} {I : Expr},
        (∀ a' b', Fr n a' → Fr n b' → Fr (n + 1) (g a' b')) →
        (instInv c p fields (xs.map .Variable) n a).bind (fun a' =>
          (instInv c p fields (xs.map .Variable) n b).map (g a' ·)) = some I → Fr (n + 1) I := by
      intro a b g I hg h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hg _ _ (ih _ _ ha) (ih _ _ hb)
    have list : ∀ {es es' : List Expr},
        es.mapM (instInv c p fields (xs.map .Variable) n) = some es' → ∀ e ∈ es', Fr n e := by
      intro es es' h e he
      obtain ⟨a, _, ha⟩ := mapM_mem h e he
      exact ih _ _ ha
    have picked : ∀ {f : Id} {I : Expr}, pick fields (xs.map .Variable) f = some I → Fr (n + 1) I := by
      intro f I h
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp (pick_mem h)
      exact .var
    cases e
    case IntegerLiteral => simp only [instInv, Option.some.injEq] at h; subst h; exact .int
    case BooleanLiteral => simp only [instInv, Option.some.injEq] at h; subst h; exact .bool
    case FractionLiteral => simp only [instInv, Option.some.injEq] at h; subst h; exact .frac
    case Error => simp only [instInv, Option.some.injEq] at h; subst h; exact .error
    case Not a =>
      simp only [instInv] at h
      split at h
      · cases h; exact .bool
      · exact un (fun _ h => .not h) h
    case UMinus a => simp only [instInv] at h; exact un (fun _ h => .uminus h) h
    case IsConstructor a d =>
      simp only [instInv] at h
      split at h
      · split at h
        · cases h; exact .bool
        · cases h
      · exact un (fun _ h => .isCtor h) h
    case ADTSelector a f =>
      simp only [instInv] at h
      split at h
      · split at h
        · exact picked h
        · cases h
      · exact un (fun _ h => .sel h) h
    case Plus => simp only [instInv] at h; exact bin (fun _ _ h h' => .plus h h') h
    case Minus => simp only [instInv] at h; exact bin (fun _ _ h h' => .minus h h') h
    case Times => simp only [instInv] at h; exact bin (fun _ _ h h' => .times h h') h
    case Division => simp only [instInv] at h; exact bin (fun _ _ h h' => .division h h') h
    case Remainder => simp only [instInv] at h; exact bin (fun _ _ h h' => .remainder h h') h
    case Modulo => simp only [instInv] at h; exact bin (fun _ _ h h' => .modulo h h') h
    case LessThan => simp only [instInv] at h; exact bin (fun _ _ h h' => .lt h h') h
    case GreaterThan => simp only [instInv] at h; exact bin (fun _ _ h h' => .gt h h') h
    case LessEquals => simp only [instInv] at h; exact bin (fun _ _ h h' => .le h h') h
    case GreaterEquals => simp only [instInv] at h; exact bin (fun _ _ h h' => .ge h h') h
    case Equals => simp only [instInv] at h; exact bin (fun _ _ h h' => .equals h h') h
    case Implies => simp only [instInv] at h; exact bin (fun _ _ h h' => .implies h h') h
    case Assume => simp only [instInv] at h; exact bin (fun _ _ h h' => .assume h h') h
    case IfExpr d a b =>
      simp only [instInv] at h
      split at h
      · exact (ih _ _ h).mono
      · exact (ih _ _ h).mono
      · obtain ⟨d', hd, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .ite (ih _ _ hd) (ih _ _ ha) (ih _ _ hb)
    case And es =>
      simp only [instInv] at h
      obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      exact conjOf_fr (list hes)
    case Or es =>
      simp only [instInv] at h
      split at h
      · next x hes =>
        have hx : Fr n x := list hes x (by simp)
        split at h
        · cases h; exact hx.mono
        · cases h; exact .or (list hes)
      · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .or (list hes)
    case FunctionInvocation f tps es =>
      cases tps with
      | nil =>
        simp only [instInv] at h
        obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .call (list hes)
      | cons t tps => simp [instInv] at h
    case ElementOfSet => simp only [instInv] at h; exact bin (fun _ _ h h' => .elem h h') h
    case SubsetOf => simp only [instInv] at h; exact bin (fun _ _ h h' => .subset h h') h
    case SetAdd => simp only [instInv] at h; exact bin (fun _ _ h h' => .setAdd h h') h
    case SetUnion => simp only [instInv] at h; exact bin (fun _ _ h h' => .union h h') h
    case SetIntersection => simp only [instInv] at h; exact bin (fun _ _ h h' => .inter h h') h
    case SetDifference => simp only [instInv] at h; exact bin (fun _ _ h h' => .diff h h') h
    case MapApply => simp only [instInv] at h; exact bin (fun _ _ h h' => .mapApply h h') h
    case MapUpdated a b d =>
      simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, d', hd, rfl⟩ := h
      exact .mapUpd (ih _ _ ha) (ih _ _ hb) (ih _ _ hd)
    case TupleSelect a i =>
      simp only [instInv] at h
      split at h
      · cases h
      · next ra hra =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .tsel (ih _ _ ha) fun es he => hra es (he ▸ ha)
    case Application f es =>
      simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨f', hf, es', hes, rfl⟩ := h
      exact .app (ih _ _ hf) (list hes)
    all_goals simp [instInv] at h

/-! ## One fuel for all names -/

section
variable {S : LSig} {lc : List Param → Expr → Option Id}

theorem argsAt_congr {r r' : Expr → Option (Expr × LK)} : ∀ (es : List Expr) (ks : List LK),
    (∀ e ∈ es, r e = r' e) → argsAt r es ks = argsAt r' es ks
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | e :: es, k :: ks, h => by
    simp only [argsAt, h e (by simp), argsAt_congr es ks fun a ha => h a (by simp [ha])]

theorem anyAll_congr {r r' : Expr → Option (Expr × LK)} : ∀ (es : List Expr),
    (∀ e ∈ es, r e = r' e) → anyAll r es = anyAll r' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [anyAll, h e (by simp), anyAll_congr es fun a ha => h a (by simp [ha])]

theorem negAll_congr {r r' : Expr → Option (Expr × LK)} : ∀ (es : List Expr),
    (∀ e ∈ es, r (.Not e) = r' (.Not e)) → negAll r es = negAll r' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [negAll, h e (by simp), negAll_congr es fun a ha => h a (by simp [ha])]

theorem lowerNot_congr {r r' : Expr → Option (Expr × LK)} {d : Nat} {a : Expr} (ha : Fr d a)
    (h : ∀ e, Fr d e → r e = r' e) (ko : LK) : lowerNot r ko a = lowerNot r' ko a := by
  have h0 := h a ha
  cases ha with
  | lt hx hy | gt hx hy | le hx hy | ge hx hy =>
    simp only [lowerNot, h _ hx.mono, h _ hy.mono]
  | and hes =>
    simp only [lowerNot, negAll_congr _ fun e he => h _ (.not (hes e he))]
  | implies hx hy => simp only [lowerNot, h _ hx.mono, h _ (.not hy)]
  | _ => simp only [lowerNot, h0]

theorem lowerIte_congr {r r' : Expr → Option (Expr × LK)} {c' a b : Expr} (ha : r a = r' a)
    (hb : r b = r' b) : lowerIte r c' a b = lowerIte r' c' a b := by
  unfold lowerIte
  split <;> simp only [ha, hb]

theorem lowerStep_tsel {rec : (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)}
    {Γ : Id → Option (Expr × LK)} {a : Expr} {i : Int} (hn : ∀ es, a ≠ .Tuple es) :
    lowerStep S lc rec Γ (.TupleSelect a i) = selectAt S (rec Γ a) i := by
  cases a <;> first | exact absurd rfl (hn _) | rfl

theorem lowerStep_congr {r r' : (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)} {d : Nat}
    {e : Expr} (he : Fr (d + 1) e) (h : ∀ Γ e, Fr d e → r Γ e = r' Γ e)
    (Γ : Id → Option (Expr × LK)) : lowerStep S lc r Γ e = lowerStep S lc r' Γ e := by
  cases he with
  | var | int | bool | frac => rfl
  | error => rfl
  | not ha => exact lowerNot_congr ha (h Γ) _
  | uminus ha | isCtor ha | sel ha => simp only [lowerStep, h Γ _ ha]
  | plus ha hb | minus ha hb | times ha hb | division ha hb | remainder ha hb | modulo ha hb
  | lt ha hb | gt ha hb | le ha hb | ge ha hb | equals ha hb | implies ha hb | assume ha hb =>
    simp only [lowerStep, h Γ _ ha, h Γ _ hb]
  | ite hc ha hb =>
    simp only [lowerStep, h Γ _ hc]
    congr 1
    funext c'
    exact lowerIte_congr (h Γ _ ha) (h Γ _ hb)
  | and hes | or hes =>
    simp only [lowerStep, anyAll_congr _ fun a ha => h Γ a (hes a ha)]
  | @call _ f es hes =>
    have hargs := fun ks => argsAt_congr es ks fun a ha => h Γ a (hes a ha)
    simp only [lowerStep, hargs]
    split
    · rfl
    · split
      · rfl
      · split
        · next a => simp only [h Γ a (hes a (by simp))]
        · rfl
  | elem ha hb | subset ha hb | setAdd ha hb | union ha hb | inter ha hb | diff ha hb
  | mapApply ha hb =>
    simp only [lowerStep, h Γ _ ha, h Γ _ hb]
  | mapUpd ha hb hc => simp only [lowerStep, h Γ _ ha, h Γ _ hb, h Γ _ hc]
  | tsel ha hn => simp only [lowerStep_tsel hn, h Γ _ ha]
  | @app _ f es hf hes =>
    have hargs := fun ks => argsAt_congr es ks fun a ha => h Γ a (hes a ha)
    simp only [lowerStep, lowerApp, h Γ _ hf, hargs]

/-- **What the steps of the lowering give an expression that `instInv` gives is the same at every fuel of
at least its depth.** -/
theorem lowerPlain_fr : ∀ (d : Nat) (e : Expr), Fr d e → ∀ n m, d ≤ n → d ≤ m →
    ∀ Γ, lowerPlain S lc n Γ e = lowerPlain S lc m Γ e := by
  intro d
  induction d with
  | zero => intro e he; cases he
  | succ d ih =>
    intro e he n m hn hm Γ
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [lowerPlain]
    rw [lowerStep_congr (r := lowerPlain S lc n) (r' := lowerPlain S lc m) he
      (fun Γ e he => ih e he n m (by omega) (by omega) Γ)]

/-- `r'` gives what `r` gives, where it gives something. -/
def Extends (r r' : Expr → Option (Expr × LK)) (e : Expr) : Prop := r e = none ∨ r' e = r e

theorem atK_none (k : LK) : atK none k = none := rfl

theorem argsAt_extends {r r' : Expr → Option (Expr × LK)} : ∀ {es : List Expr} {ks : List LK}
    {es' : List Expr}, (∀ e ∈ es, Extends r r' e) → argsAt r es ks = some es' →
      argsAt r' es ks = some es'
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | e :: es, k :: ks, es', he, h => by
    simp only [argsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨e', h1, es1, h2, h3⟩ := h
    refine ⟨e', ?_, es1, argsAt_extends (fun a ha => he a (by simp [ha])) h2, h3⟩
    rcases he e (by simp) with h0 | h0
    · rw [h0] at h1; cases h1
    · rw [h0]; exact h1

theorem anyAll_extends {r r' : Expr → Option (Expr × LK)} : ∀ {es es' : List Expr},
    (∀ e ∈ es, Extends r r' e) → anyAll r es = some es' → anyAll r' es = some es'
  | [], _, _, h => h
  | e :: es, es', he, h => by
    simp only [anyAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨e', h1, es1, h2, h3⟩ := h
    refine ⟨e', ?_, es1, anyAll_extends (fun a ha => he a (by simp [ha])) h2, h3⟩
    rcases he e (by simp) with h0 | h0
    · rw [h0] at h1; cases h1
    · rw [h0]; exact h1

theorem negAll_extends {r r' : Expr → Option (Expr × LK)} : ∀ {es es' : List Expr},
    (∀ e ∈ es, Extends r r' (.Not e)) → negAll r es = some es' → negAll r' es = some es'
  | [], _, _, h => h
  | e :: es, es', he, h => by
    simp only [negAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨e', h1, es1, h2, h3⟩ := h
    refine ⟨e', ?_, es1, negAll_extends (fun a ha => he a (by simp [ha])) h2, h3⟩
    rcases he e (by simp) with h0 | h0
    · rw [h0] at h1; cases h1
    · rw [h0]; exact h1

/-! What a step gives that isn't nothing, it gives with what the operands are lowered to. -/

theorem bin2_noneL {rb : Option (Expr × LK)} {ka kb k : LK} {mk : Expr → Expr → Expr} :
    bin2 none rb ka kb mk k = none := rfl

theorem bin2_noneR {ra : Option (Expr × LK)} {ka kb k : LK} {mk : Expr → Expr → Expr} :
    bin2 ra none ka kb mk k = none := by
  simp [bin2, atK_none]

theorem un1_none {ka k : LK} {mk : Expr → Expr} : un1 none ka mk k = none := rfl

theorem lowerOrd_noneL {rb : Option (Expr × LK)} {ko : LK} {mk : Expr → Expr → Expr} :
    lowerOrd none rb ko mk = none := rfl

theorem lowerOrd_noneR {ra : Option (Expr × LK)} {ko : LK} {mk : Expr → Expr → Expr} :
    lowerOrd ra none ko mk = none := by
  unfold lowerOrd; split <;> first | exact bin2_noneR | simp_all

theorem signedPrim_none : signedPrim none = none := rfl

theorem lowerBvBin_noneL {rb : Option (Expr × LK)} {ko : LK} {mk : Expr → Expr → Expr} {f : Bool}
    {u : Option (Int → Int)} : lowerBvBin none rb mk f u ko = none := rfl

theorem lowerBvBin_noneR {ra : Option (Expr × LK)} {ko : LK} {mk : Expr → Expr → Expr} {f : Bool}
    {u : Option (Int → Int)} : lowerBvBin ra none mk f u ko = none := by
  unfold lowerBvBin
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all [signedPrim_none]
      · exact bin2_noneR

theorem opBvK_none {ra : Option (Expr × LK)} {o : Option Bool × Option Int} :
    opBvK ra o none = none := rfl

theorem lowerEq_noneL {rb : Option (Expr × LK)} : lowerEq S none rb = none := rfl

theorem lowerEq_noneR {ra : Option (Expr × LK)} : lowerEq S ra none = none := by
  unfold lowerEq; split <;> simp_all

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem lowerStep_extends {r r' : (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)} {d : Nat}
    {e : Expr} (he : Fr (d + 1) e) {Γ : Id → Option (Expr × LK)}
    (h : ∀ a, Fr d a → Extends (r Γ) (r' Γ) a) {x : Expr × LK} (hx : lowerStep S lc r Γ e = some x) :
    lowerStep S lc r' Γ e = some x := by
  have un : ∀ {a : Expr} (g : Option (Expr × LK) → Option (Expr × LK)), Fr d a → g none = none →
      g (r Γ a) = some x → g (r' Γ a) = some x := by
    intro a g ha hg hx
    rcases h a ha with h0 | h0
    · rw [h0, hg] at hx; cases hx
    · rw [h0]; exact hx
  have bin : ∀ {a b : Expr} (g : Option (Expr × LK) → Option (Expr × LK) → Option (Expr × LK)),
      Fr d a → Fr d b → (∀ rb, g none rb = none) → (∀ ra, g ra none = none) →
      g (r Γ a) (r Γ b) = some x → g (r' Γ a) (r' Γ b) = some x := by
    intro a b g ha hb hl hr hx
    rcases h a ha with h0 | h0
    · rw [h0, hl] at hx; cases hx
    · rcases h b hb with h1 | h1
      · rw [h1, hr] at hx; cases hx
      · rw [h0, h1]; exact hx
  cases he with
  | var | int | bool | frac | error => exact hx
  | @not _ a ha =>
    simp only [lowerStep] at hx ⊢
    have plain := un (fun ra => un1 ra .any .Not .prim) ha rfl
    cases ha with
    | lt ha hb =>
      exact bin (fun ra rb => lowerOrd ra rb (opK S) .GreaterEquals) ha.mono hb.mono
        (fun _ => lowerOrd_noneL) (fun _ => lowerOrd_noneR) hx
    | gt ha hb =>
      exact bin (fun ra rb => lowerOrd ra rb (opK S) .LessEquals) ha.mono hb.mono
        (fun _ => lowerOrd_noneL) (fun _ => lowerOrd_noneR) hx
    | le ha hb =>
      exact bin (fun ra rb => lowerOrd ra rb (opK S) .GreaterThan) ha.mono hb.mono
        (fun _ => lowerOrd_noneL) (fun _ => lowerOrd_noneR) hx
    | ge ha hb =>
      exact bin (fun ra rb => lowerOrd ra rb (opK S) .LessThan) ha.mono hb.mono
        (fun _ => lowerOrd_noneL) (fun _ => lowerOrd_noneR) hx
    | implies ha hb =>
      exact bin (fun ra rb => bin2 ra rb .any .any (fun x' ny => .And [x', ny]) .prim) ha.mono (.not hb)
        (fun _ => bin2_noneL) (fun _ => bin2_noneR) hx
    | and hes =>
      simp only [lowerNot, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨es', h1, h2⟩ := hx
      exact ⟨es', negAll_extends (fun a ha => h _ (.not (hes a ha))) h1, h2⟩
    | _ => exact plain hx
  | uminus ha =>
    rcases h _ ha with h0 | h0
    · simp [lowerStep, h0, un1_none, signedPrim_none] at hx
    · simp only [lowerStep, h0]; exact hx
  | isCtor ha =>
    rcases h _ ha with h0 | h0
    · exfalso
      simp only [lowerStep, h0, un1_none] at hx
      split at hx
      · next hs =>
        obtain ⟨_, _, hs⟩ := List.exists_of_findSome?_eq_some hs
        split at hs <;> cases hs
      · split at hx <;> cases hx
    · simp only [lowerStep, h0]; exact hx
  | sel ha =>
    rcases h _ ha with h0 | h0
    · exfalso
      simp only [lowerStep, h0, un1_none] at hx
      split at hx
      · obtain ⟨_, _, hs⟩ := List.exists_of_findSome?_eq_some hx
        split at hs <;> cases hs
      · split at hx
        · next hs =>
          obtain ⟨_, _, hs⟩ := List.exists_of_findSome?_eq_some hs
          split at hs <;> cases hs
        · split at hx <;> cases hx
    · simp only [lowerStep, h0]; exact hx
  | division ha hb | remainder ha hb | modulo ha hb =>
    rcases h _ ha with h0 | h0
    · simp [lowerStep, h0, bin2_noneL, signedPrim_none, opBvK_none] at hx
    · rcases h _ hb with h1 | h1
      · exfalso
        simp only [lowerStep, h1, bin2_noneR, atK_none, Option.map_none] at hx
        split at hx
        · split at hx <;> cases hx
        · cases hx
      · simp only [lowerStep, h0, h1]; exact hx
  | plus ha hb | minus ha hb | times ha hb
  | lt ha hb | gt ha hb | le ha hb | ge ha hb | equals ha hb | implies ha hb =>
    rcases h _ ha with h0 | h0
    · exfalso
      simp [lowerStep, h0, bin2_noneL, lowerBvBin_noneL, lowerOrd_noneL, lowerEq_noneL,
        signedPrim_none] at hx
    · rcases h _ hb with h1 | h1
      · exfalso
        simp [lowerStep, h1, bin2_noneR, lowerBvBin_noneR, lowerOrd_noneR, lowerEq_noneR,
          signedPrim_none] at hx
      · simp only [lowerStep, h0, h1]; exact hx
  | assume ha hb =>
    rcases h _ ha with h0 | h0
    · simp [lowerStep, h0, atK_none] at hx
    · rcases h _ hb with h1 | h1
      · simp [lowerStep, h1] at hx
      · simp only [lowerStep, h0, h1]; exact hx
  | @ite _ c a b hc ha hb =>
    rcases h _ hc with h0 | h0
    · simp [lowerStep, h0, atK_none] at hx
    · simp only [lowerStep, h0, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨c', h1, hx⟩ := hx
      refine ⟨c', h1, ?_⟩
      unfold lowerIte at hx ⊢
      split at hx
      · rcases h _ hb with h1 | h1
        · simp [h1] at hx
        · simp only [h1]; exact hx
      · rcases h _ ha with h1 | h1
        · simp [h1] at hx
        · simp only [h1]; exact hx
      · rcases h _ ha with h1 | h1
        · simp [h1] at hx
        · rcases h _ hb with h2 | h2
          · simp [h2] at hx
          · simp only [h1, h2]; exact hx
  | and hes | or hes =>
    simp only [lowerStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
    obtain ⟨es', h1, h2⟩ := hx
    exact ⟨es', anyAll_extends (fun a ha => h _ (hes a ha)) h1, h2⟩
  | @call _ f es hes =>
    have args : ∀ {ks es'}, argsAt (r Γ) es ks = some es' → argsAt (r' Γ) es ks = some es' :=
      argsAt_extends fun a ha => h _ (hes a ha)
    simp only [lowerStep, Option.bind_eq_bind] at hx ⊢
    split at hx
    · obtain ⟨es', h1, h2⟩ := Option.bind_eq_some_iff.mp hx
      rw [args h1]; exact h2
    · split at hx
      · obtain ⟨es', h1, h2⟩ := Option.bind_eq_some_iff.mp hx
        rw [args h1]; exact h2
      · split at hx
        · next a =>
          rcases h _ (hes a (by simp)) with h0 | h0
          · exfalso
            simp only [h0, un1_none] at hx
            obtain ⟨_, _, hx⟩ := List.exists_of_findSome?_eq_some hx
            split at hx <;> cases hx
          · simp only [h0]; exact hx
        · cases hx
  | elem ha hb | subset ha hb | setAdd ha hb | union ha hb | inter ha hb | diff ha hb
  | mapApply ha hb =>
    rcases h _ ha with h0 | h0
    · exfalso
      simp only [lowerStep, h0] at hx
      revert hx
      first
        | (simp [atK_none, bin2_noneL, setBinOp]; done)
        | (cases r Γ _ <;> simp [atK_none]; split <;> simp; done)
        | (simp only [atK_none, bin2_noneL, setBinOp, Option.bind_eq_some_iff, not_exists, not_and]
           intro y _; split <;> simp)
    · rcases h _ hb with h1 | h1
      · exfalso
        simp only [lowerStep, h1] at hx
        revert hx
        first
          | (simp [atK_none, bin2_noneR, setBinOp]; done)
          | (cases r Γ _ <;> simp [atK_none]; split <;> simp; done)
          | (cases r Γ _ <;> simp [atK_none, bin2_noneR]; split <;> simp [bin2_noneR]; done)
          | (simp only [atK_none, bin2_noneR, setBinOp, Option.bind_eq_some_iff, not_exists, not_and]
             intro y _; split <;> simp)
      · simp only [lowerStep, h0, h1]; exact hx
  | mapUpd ha hb hc =>
    rcases h _ ha with h0 | h0
    · simp [lowerStep, h0] at hx
    · rcases h _ hb with h1 | h1
      · exfalso
        simp only [lowerStep, h1] at hx
        revert hx
        cases r Γ _ <;> simp [atK_none]; split <;> simp
      · rcases h _ hc with h2 | h2
        · exfalso
          simp only [lowerStep, h2] at hx
          revert hx
          cases r Γ _ <;> simp [atK_none]; split <;> simp
        · simp only [lowerStep, h0, h1, h2]; exact hx
  | tsel ha hn =>
    rw [lowerStep_tsel hn] at hx ⊢
    rcases h _ ha with h0 | h0
    · simp [h0, selectAt, un1_none] at hx
    · rw [h0]; exact hx
  | @app _ f es hf hes =>
    have args : ∀ {ks es'}, argsAt (r Γ) es ks = some es' → argsAt (r' Γ) es ks = some es' :=
      argsAt_extends fun a ha => h _ (hes a ha)
    rcases h _ hf with h0 | h0
    · simp [lowerStep, h0] at hx
    · simp only [lowerStep, h0, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨y, h1, h2⟩ := hx
      refine ⟨y, h1, ?_⟩
      unfold lowerApp at h2 ⊢
      split at h2
      · split at h2
        · obtain ⟨es', h3, h4⟩ := Option.map_eq_some_iff.mp h2
          simp only [args h3, Option.map_some, h4]
        · cases h2
      · split at h2
        · split at h2
          · obtain ⟨es', h3, h4⟩ := Option.map_eq_some_iff.mp h2
            simp only [args h3, Option.map_some, h4]
            split <;> first | rfl | contradiction
          · cases h2
        · cases h2
      · cases h2

/-- What the steps of the lowering give an expression that `instInv` gives, every function that
lowers expressions gives it. -/
theorem lowerPlain_lowerFn {L : Nat → (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)}
    [hL : LowerFn S lc L] : ∀ (n d : Nat) (e : Expr), Fr d e → ∀ {Γ x},
    lowerPlain S lc n Γ e = some x → L n Γ e = some x
  | 0, _, _, _, _, _, h => by cases h
  | _ + 1, 0, _, he, _, _, _ => by cases he
  | n + 1, d + 1, e, he, Γ, x, h => by
    refine hL.step ?_
    simp only [lowerPlain] at h
    cases hs : lowerStep S lc (lowerPlain S lc n) Γ e with
    | none => rw [hs] at h; cases h
    | some y =>
      rw [lowerStep_extends (r' := L n) he (fun a ha => ?_) hs, ← hs]; exact h
      cases hr : lowerPlain S lc n Γ a with
      | none => exact .inl hr
      | some z => exact .inr ((lowerPlain_lowerFn n d a ha hr).trans hr.symm)

end

/-! ## One choice of names for all -/

/-- The value of a result, without its failure. -/
def okOf {α : Type} : WTM α → Option α
  | .ok a => some a
  | .error _ => none

theorem okOf_ok {α : Type} {x : WTM α} {a : α} : okOf x = some a ↔ x = .ok a := by
  cases x <;> simp [okOf]

@[simp] theorem okOf_bind {α β : Type} (x : WTM α) (f : α → WTM β) :
    okOf (x >>= f) = (okOf x).bind fun a => okOf (f a) := by cases x <;> rfl

@[simp] theorem okOf_pure {α : Type} (a : α) : okOf (pure a : WTM α) = some a := rfl

@[simp] theorem okOf_error {α : Type} (f : WTFail) : okOf (.error f : WTM α) = none := rfl

@[simp] theorem okOf_req (b : Bool) (c : WTCond) (e : Expr) :
    okOf (req b c e) = if b then some () else none := by cases b <;> rfl

@[simp] theorem okOf_orFail {α : Type} (o : Option α) (c : WTCond) (e : Expr) :
    okOf (orFail o c e) = o := by cases o <;> rfl

@[simp] theorem okOf_fits (S : LSig) (U T : Ty) (e : Expr) :
    okOf (fits S U T e) = if optKEq (S.kindAt U) (S.kindAt T) then some () else none :=
  okOf_req _ _ _

/-- The rules don't depend on the expression where they succeed. -/
theorem okOf_arithR (S : LSig) (e e' : Expr) (U V : Ty) :
    okOf (arithR S e U V) = okOf (arithR S e' U V) := by
  simp only [arithR, okOf_bind, okOf_req, okOf_fits, okOf_pure]

theorem okOf_remR (S : LSig) (e e' : Expr) (U V : Ty) :
    okOf (remR S e U V) = okOf (remR S e' U V) := by
  simp only [remR, okOf_bind, okOf_req, okOf_fits, okOf_pure]

theorem okOf_ordR (S : LSig) (e e' : Expr) (U V : Ty) :
    okOf (ordR S e U V) = okOf (ordR S e' U V) := by
  simp only [ordR, okOf_bind, okOf_req, okOf_fits, okOf_pure]

theorem okOf_dataOf (S : LSig) (e e' : Expr) (U : Ty) :
    okOf (dataOf S e U) = okOf (dataOf S e' U) := by
  unfold dataOf; split <;> rfl

theorem okOf_kindIf (S : LSig) (e e' : Expr) (A : Ty) (ok : LK → Bool) :
    okOf (kindIf S e A ok) = okOf (kindIf S e' A ok) := by simp [kindIf]

theorem okOf_repTy (S : LSig) (tys : List Ty) (k : LK) (e e' : Expr) :
    okOf (repTy S tys k e) = okOf (repTy S tys k e') := by simp [repTy]

/-- What `setOf`, `mapOf` and `tupleOf` give, whatever the expression. -/
def setOfO (S : LSig) (U : Ty) : Option Ty :=
  match viewTy S U with
  | .SetType A => some A
  | _ => none

def mapOfO (S : LSig) (U : Ty) : Option (Ty × Ty) :=
  match viewTy S U with
  | .MapType A B => some (A, B)
  | _ => none

def tupleOfO (S : LSig) (U : Ty) : Option (List Ty) :=
  match viewTy S U with
  | .TupleType Ts => some Ts
  | _ => none

/-- What `kindIf` gives, whatever the expression. -/
def kindIfO (S : LSig) (A : Ty) (ok : LK → Bool) : Option Unit :=
  (S.kindAt A).bind fun k => if ok k then some () else none

theorem okOf_setOf (S : LSig) (e : Expr) (U : Ty) : okOf (setOf S e U) = setOfO S U := by
  unfold setOf setOfO; generalize viewTy S U = V; cases V <;> rfl

theorem okOf_mapOf (S : LSig) (e : Expr) (U : Ty) : okOf (mapOf S e U) = mapOfO S U := by
  unfold mapOf mapOfO; generalize viewTy S U = V; cases V <;> rfl

theorem okOf_tupleOf (S : LSig) (e : Expr) (U : Ty) : okOf (tupleOf S e U) = tupleOfO S U := by
  unfold tupleOf tupleOfO; generalize viewTy S U = V; cases V <;> rfl

theorem okOf_kindIfO (S : LSig) (e : Expr) (A : Ty) (ok : LK → Bool) :
    okOf (kindIf S e A ok) = kindIfO S A ok := by
  unfold kindIf kindIfO
  cases S.kindAt A with
  | none => rfl
  | some k =>
    show okOf (req (ok k) .compared e) = _
    simp only [req, Option.bind_some]
    cases ok k <;> rfl

/-- What `repTy` gives, whatever the expression. -/
def repTyO (S : LSig) (tys : List Ty) (k : LK) : Option Ty :=
  (builtinTys k ++ tys).find? fun T => optKEq (S.kindAt T) (some k)

theorem okOf_repTyO (S : LSig) (tys : List Ty) (k : LK) (e : Expr) :
    okOf (repTy S tys k e) = repTyO S tys k := by
  simp [repTy, repTyO]

/-- The value of a Boolean literal. -/
def asBool : Expr → Option Bool
  | .BooleanLiteral b => some b
  | _ => none

theorem asBool_some {e : Expr} {b : Bool} (h : asBool e = some b) : e = .BooleanLiteral b := by
  cases e <;> simp [asBool] at h
  rw [h]

section
variable (S : LSig) (lc : List Param → Expr → Option Id) (tys : List Ty)

/-- The test of invariants that `instInv` needs none of: what it gives has no constructions. -/
def noInv : Id → List LK → Bool := fun _ _ => false

/-- Two expressions have the same types, where their variables are of `Δ` and of `Δ'`, and the same
form as far as `instInv` reads it. -/
structure Sim (Δ Δ' : Id → Option Ty) (a b : Expr) : Prop where
  ty : okOf (inferWT S lc tys noInv Δ a) = okOf (inferWT S lc tys noInv Δ' b)
  err : isError a = isError b
  lit : asBool a = asBool b
  bsh : testShaped a = testShaped b

variable {S lc tys} {Δ Δ' : Id → Option Ty}

theorem Sim.tys_eq : ∀ {es es' : List Expr}, List.Forall₂ (Sim S lc tys Δ Δ') es es' →
    okOf (inferWTs S lc tys noInv Δ es) = okOf (inferWTs S lc tys noInv Δ' es')
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    simp only [inferWTs, okOf_bind, okOf_pure, h.ty, Sim.tys_eq hs]

theorem mapM_sim {R : Expr → Expr → Prop} {g g' : Expr → Option Expr}
    (h : ∀ e a, g e = some a → ∃ b, g' e = some b ∧ R a b) : ∀ {es as : List Expr},
    es.mapM g = some as → ∃ bs, es.mapM g' = some bs ∧ List.Forall₂ R as bs
  | [], as, ha => by
    simp at ha; subst ha; exact ⟨[], by simp, .nil⟩
  | e :: es, as, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ha
    obtain ⟨a, ha, as', has, rfl⟩ := ha
    obtain ⟨b, hb, hr⟩ := h e a ha
    obtain ⟨bs, hbs, hrs⟩ := mapM_sim h has
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs], .cons hr hrs⟩

theorem pick_sim : ∀ {fs : List Param} {xs ys : List Id} {f : Id} {a : Expr},
    xs.length = ys.length → pick fs (xs.map .Variable) f = some a →
    ∃ (i : Nat) (h : i < xs.length) (h' : i < ys.length),
      a = .Variable xs[i] ∧ pick fs (ys.map .Variable) f = some (.Variable ys[i])
  | .Param g _ :: fs, x :: xs, y :: ys, f, a, hl, h => by
    simp only [List.map_cons, pick] at h ⊢
    split at h
    · next hg => cases h; exact ⟨0, by simp, by simp, rfl, by simp [hg]⟩
    · next hg =>
      obtain ⟨i, h1, h2, ha, hp⟩ := pick_sim (by simpa using hl) h
      exact ⟨i + 1, by simpa using h1, by simpa using h2, by simpa using ha, by simpa [hg] using hp⟩
  | [], _, _, _, _, _, h => by simp [pick] at h
  | _ :: _, [], _, _, _, _, h => by simp [pick] at h
  | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl

theorem isTrueLit_asBool (e : Expr) : isTrueLit e = (asBool e == some true) := by
  cases e <;> try rfl
  next b => cases b <;> rfl

theorem sim_filter : ∀ {es es' : List Expr}, List.Forall₂ (Sim S lc tys Δ Δ') es es' →
    List.Forall₂ (Sim S lc tys Δ Δ') (es.filter fun e => !isTrueLit e) (es'.filter fun e => !isTrueLit e)
  | [], [], .nil => .nil
  | a :: _, b :: _, .cons h hs => by
    have hl : isTrueLit a = isTrueLit b := by rw [isTrueLit_asBool, isTrueLit_asBool, h.lit]
    simp only [List.filter_cons, hl]
    split
    · exact .cons h (sim_filter hs)
    · exact sim_filter hs

theorem conjOf_sim {es es' : List Expr} (hs : List.Forall₂ (Sim S lc tys Δ Δ') es es') :
    Sim S lc tys Δ Δ' (conjOf es) (conjOf es') := by
  have node : ∀ l l', List.Forall₂ (Sim S lc tys Δ Δ') l l' → Sim S lc tys Δ Δ' (.And l) (.And l') :=
    fun l l' hs =>
      ⟨by simp only [inferWT, okOf_bind, okOf_pure, okOf_req, Sim.tys_eq hs], rfl, rfl, rfl⟩
  have hf := sim_filter hs
  unfold conjOf
  generalize es.filter (fun e => !isTrueLit e) = l at hf ⊢
  generalize es'.filter (fun e => !isTrueLit e) = l' at hf ⊢
  match l, l', hf with
  | [], [], .nil => exact node _ _ .nil
  | [x], [y], .cons hxy .nil =>
    simp only
    rw [← hxy.bsh]
    split
    · exact hxy
    · exact node _ _ (.cons hxy .nil)
  | x :: x' :: t, y :: y' :: t', hxy => exact node _ _ hxy

theorem instInv_sim {c p : Id} {fields : List Param} {xs ys : List Id} (hl : xs.length = ys.length)
    (hv : ∀ (i : Nat) (h : i < xs.length) (h' : i < ys.length), Δ xs[i] = Δ' ys[i]) :
    ∀ (n : Nat) (e I : Expr), instInv c p fields (xs.map .Variable) n e = some I →
      ∃ J, instInv c p fields (ys.map .Variable) n e = some J ∧ Sim S lc tys Δ Δ' I J := by
  intro n
  induction n with
  | zero => intro e I h; simp [instInv] at h
  | succ n ih =>
    intro e I h
    have un : ∀ {a : Expr} {g : Expr → Expr} {I : Expr},
        (∀ a' b', Sim S lc tys Δ Δ' a' b' → Sim S lc tys Δ Δ' (g a') (g b')) →
        (instInv c p fields (xs.map .Variable) n a).map g = some I →
        ∃ J, (instInv c p fields (ys.map .Variable) n a).map g = some J ∧ Sim S lc tys Δ Δ' I J := by
      intro a g I hg h
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b', hb, hs⟩ := ih _ _ ha
      exact ⟨g b', by simp [hb], hg _ _ hs⟩
    have bin : ∀ {a b : Expr} {g : Expr → Expr → Expr} {I : Expr},
        (∀ a' a'' b' b'', Sim S lc tys Δ Δ' a' a'' → Sim S lc tys Δ Δ' b' b'' →
          Sim S lc tys Δ Δ' (g a' b') (g a'' b'')) →
        (instInv c p fields (xs.map .Variable) n a).bind (fun a' =>
          (instInv c p fields (xs.map .Variable) n b).map (g a' ·)) = some I →
        ∃ J, (instInv c p fields (ys.map .Variable) n a).bind (fun a' =>
          (instInv c p fields (ys.map .Variable) n b).map (g a' ·)) = some J ∧
          Sim S lc tys Δ Δ' I J := by
      intro a b g I hg h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a'', ha', hsa⟩ := ih _ _ ha
      obtain ⟨b'', hb', hsb⟩ := ih _ _ hb
      exact ⟨g a'' b'', by simp [ha', hb'], hg _ _ _ _ hsa hsb⟩
    have lit : ∀ b : Bool, Sim S lc tys Δ Δ' (.BooleanLiteral b) (.BooleanLiteral b) :=
      fun b => ⟨by simp only [inferWT, okOf_pure], rfl, rfl, rfl⟩
    cases e
    case IntegerLiteral i =>
      simp only [instInv, Option.some.injEq] at h ⊢; subst h
      exact ⟨_, rfl, by simp only [inferWT, okOf_pure], rfl, rfl, rfl⟩
    case BooleanLiteral b =>
      simp only [instInv, Option.some.injEq] at h ⊢; subst h
      exact ⟨_, rfl, lit _⟩
    case FractionLiteral a b =>
      simp only [instInv, Option.some.injEq] at h ⊢; subst h
      exact ⟨_, rfl, by simp only [inferWT, okOf_pure], rfl, rfl, rfl⟩
    case Error =>
      simp only [instInv, Option.some.injEq] at h ⊢; subst h
      exact ⟨_, rfl, by simp only [inferWT, okOf_error], rfl, rfl, rfl⟩
    case Not a =>
      have node : ∀ a' b', Sim S lc tys Δ Δ' a' b' → Sim S lc tys Δ Δ' (.Not a') (.Not b') :=
        fun a' b' hs => ⟨by simp only [inferWT, okOf_bind, okOf_pure, okOf_fits, hs.ty],
          rfl, rfl, rfl⟩
      simp only [instInv] at h ⊢
      cases ha : instInv c p fields (xs.map .Variable) n a with
      | none => rw [ha] at h; simp at h
      | some a' =>
        obtain ⟨b', hb, hs⟩ := ih _ _ ha
        rw [ha] at h; rw [hb]
        cases hlit : asBool a' with
        | some v =>
          cases asBool_some hlit
          cases asBool_some (hs.lit ▸ hlit)
          simp only [Option.some.injEq] at h ⊢; subst h
          exact ⟨_, rfl, lit _⟩
        | none =>
          have hlit' : asBool b' = none := hs.lit ▸ hlit
          have h1 : I = .Not a' := by
            split at h
            · next v e => cases e; simp [asBool] at hlit
            · simpa using h.symm
          subst h1
          refine ⟨.Not b', ?_, node _ _ hs⟩
          split
          · next v e => cases e; simp [asBool] at hlit'
          · rfl
    case UMinus a =>
      simp only [instInv] at h ⊢
      exact un (fun a' b' hs => ⟨by simp only [inferWT, okOf_bind, okOf_pure, okOf_req, hs.ty],
        rfl, rfl, rfl⟩) h
    case IsConstructor a d =>
      have node : ∀ a' b', Sim S lc tys Δ Δ' a' b' →
          Sim S lc tys Δ Δ' (.IsConstructor a' d) (.IsConstructor b' d) := fun a' b' hs => by
        refine ⟨?_, rfl, rfl, rfl⟩
        simp only [inferWT, okOf_bind, okOf_pure, okOf_orFail, hs.ty]
        congr 1; funext U
        rw [okOf_dataOf S (.IsConstructor a' d) (.IsConstructor b' d)]
      simp only [instInv] at h ⊢
      split at h
      · split at h
        · next hq => cases h; exact ⟨_, by simp [hq], lit _⟩
        · cases h
      · exact un node h
    case ADTSelector a f =>
      have node : ∀ a' b', Sim S lc tys Δ Δ' a' b' →
          Sim S lc tys Δ Δ' (.ADTSelector a' f) (.ADTSelector b' f) := fun a' b' hs => by
        refine ⟨?_, rfl, rfl, rfl⟩
        simp only [inferWT, okOf_bind, okOf_req, okOf_orFail, hs.ty]
        congr 1; funext U
        rw [okOf_dataOf S (.ADTSelector a' f) (.ADTSelector b' f)]
        congr 1; funext s
        simp only [okOf_repTy S tys _ (.ADTSelector a' f) (.ADTSelector b' f)]
      simp only [instInv] at h ⊢
      split at h
      · split at h
        · next q hq =>
          obtain ⟨i, h1, h2, rfl, hp⟩ := pick_sim hl h
          refine ⟨.Variable ys[i], by simpa [hq] using hp, ?_, rfl, rfl, rfl⟩
          simp only [inferWT, okOf_orFail, hv i h1 h2]
        · cases h
      · exact un node h
    case Plus =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_arithR ..
    case Minus =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_arithR ..
    case Times =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_arithR ..
    case Division =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_arithR ..
    case Remainder =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_remR ..
    case Modulo =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_remR ..
    case LessThan =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_ordR ..
    case GreaterThan =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_ordR ..
    case LessEquals =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_ordR ..
    case GreaterEquals =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, ha.ty, hb.ty]
      congr 1; funext U; congr 1; funext V; exact okOf_ordR ..
    case Equals =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, okOf_pure, okOf_fits, ha.ty, hb.ty]
      congr 1; funext U
      rw [okOf_kindIf S (.Equals a' b') (.Equals a'' b'')]
    case Implies =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, okOf_pure, okOf_fits, ha.ty, hb.ty]
    case Assume =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, okOf_fits, ha.ty, hb.ty]
    case IfExpr d a b =>
      simp only [instInv] at h ⊢
      cases hd : instInv c p fields (xs.map .Variable) n d with
      | none => rw [hd] at h; simp at h
      | some d' =>
        obtain ⟨d'', hd', hsd⟩ := ih _ _ hd
        rw [hd] at h; rw [hd']
        cases hlit : asBool d' with
        | some v =>
          cases asBool_some hlit
          cases asBool_some (hsd.lit ▸ hlit)
          cases v <;> exact ih _ _ h
        | none =>
          have hlit' : asBool d'' = none := hsd.lit ▸ hlit
          have h' : (some d').bind (fun d' => (instInv c p fields (xs.map .Variable) n a).bind
              fun a' => (instInv c p fields (xs.map .Variable) n b).map (.IfExpr d' a' ·))
              = some I := by
            split at h
            · next e => cases e; simp [asBool] at hlit
            · next e => cases e; simp [asBool] at hlit
            · exact h
          simp only [Option.bind_some] at h'
          obtain ⟨a', ha, h'⟩ := Option.bind_eq_some_iff.mp h'
          obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h'
          obtain ⟨a'', ha', hsa⟩ := ih _ _ ha
          obtain ⟨b'', hb', hsb⟩ := ih _ _ hb
          refine ⟨.IfExpr d'' a'' b'', ?_, ?_, rfl, rfl, rfl⟩
          · split
            · next e => cases e; simp [asBool] at hlit'
            · next e => cases e; simp [asBool] at hlit'
            · simp [ha', hb']
          · simp only [inferWT, okOf_bind, okOf_fits, hsd.ty, hsa.err, hsb.err]
            congr 1; funext C; congr 1; funext _
            split
            · exact hsb.ty
            · split
              · exact hsa.ty
              · simp only [okOf_bind, okOf_pure, okOf_fits, hsa.ty, hsb.ty]
    case And es =>
      simp only [instInv] at h ⊢
      obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨es'', hes', hs⟩ := mapM_sim (fun e a => ih e a) hes
      exact ⟨conjOf es'', by simp [hes'], conjOf_sim hs⟩
    case Or es =>
      have node : ∀ es' es'', List.Forall₂ (Sim S lc tys Δ Δ') es' es'' →
          Sim S lc tys Δ Δ' (.Or es') (.Or es'') := fun es' es'' hs =>
        ⟨by simp only [inferWT, okOf_bind, okOf_pure, okOf_req, Sim.tys_eq hs], rfl, rfl, rfl⟩
      simp only [instInv] at h ⊢
      cases hes : es.mapM (instInv c p fields (xs.map .Variable) n) with
      | none => rw [hes] at h; simp at h
      | some es' =>
        obtain ⟨es'', hes', hs⟩ := mapM_sim (fun e a => ih e a) hes
        rw [hes] at h; rw [hes']
        match es', es'', hs with
        | [], _, .nil =>
          cases h; exact ⟨_, rfl, node _ _ .nil⟩
        | [z], _, .cons hz .nil =>
          have h1 : I = .Or [z] := by
            split at h
            · next e => cases e
            · simpa using h.symm
          subst h1
          refine ⟨_, ?_, node _ _ (.cons hz .nil)⟩
          split
          · next e => cases e
          · rfl
        | z :: x :: w :: t, _, .cons hz (.cons hx (.cons hw ht)) =>
          have h1 : I = .Or (z :: x :: w :: t) := by
            split at h
            · next e => cases e
            · simpa using h.symm
          subst h1
          refine ⟨_, ?_, node _ _ (.cons hz (.cons hx (.cons hw ht)))⟩
          split
          · next e => cases e
          · rfl
        | [z, x], _, .cons (b := z') hz (.cons (b := x') hx .nil) =>
          by_cases hf : asBool z = some false
          · cases asBool_some hf
            cases asBool_some (hz.lit ▸ hf)
            simp only at h ⊢
            rw [← hx.bsh]
            split at h
            · next hc => cases h; exact ⟨x', by simp [hc], hx⟩
            · next hc =>
              cases h
              exact ⟨_, by simp [hc], node _ _ (.cons hz (.cons hx .nil))⟩
          · have hf' : ¬asBool z' = some false := hz.lit ▸ hf
            have h1 : I = .Or [z, x] := by
              split at h
              · next e => cases e; exact absurd rfl hf
              · simpa using h.symm
            subst h1
            refine ⟨_, ?_, node _ _ (.cons hz (.cons hx .nil))⟩
            split
            · next e => cases e; exact absurd rfl hf'
            · rfl
    case FunctionInvocation f tps es =>
      cases tps with
      | cons t tps => simp [instInv] at h
      | nil =>
        simp only [instInv] at h ⊢
        obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨es'', hes', hs⟩ := mapM_sim (fun e a => ih e a) hes
        refine ⟨.FunctionInvocation f [] es'', by simp [hes'], ?_, rfl, rfl, rfl⟩
        simp only [inferWT, okOf_bind, okOf_req, okOf_orFail, Sim.tys_eq hs]
        congr 1; funext r; congr 1; funext Ts; congr 1; funext _
        exact okOf_repTy ..
    case ElementOfSet | SubsetOf | SetAdd | SetUnion | SetIntersection | SetDifference | MapApply =>
      simp only [instInv] at h ⊢
      refine bin (fun a' a'' b' b'' ha hb => ⟨?_, rfl, rfl, rfl⟩) h
      simp only [inferWT, okOf_bind, okOf_pure, okOf_fits, okOf_setOf, okOf_mapOf, okOf_kindIfO,
        ha.ty, hb.ty]
    case MapUpdated a b d =>
      simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨a', ha, b', hb, d', hd, rfl⟩ := h
      obtain ⟨a'', ha', hsa⟩ := ih _ _ ha
      obtain ⟨b'', hb', hsb⟩ := ih _ _ hb
      obtain ⟨d'', hd', hsd⟩ := ih _ _ hd
      refine ⟨_, ⟨a'', ha', b'', hb', d'', hd', rfl⟩, ?_, rfl, rfl, rfl⟩
      simp only [inferWT, okOf_bind, okOf_pure, okOf_fits, okOf_mapOf, okOf_kindIfO, hsa.ty,
        hsb.ty, hsd.ty]
    case TupleSelect a i =>
      simp only [instInv] at h ⊢
      cases ha : instInv c p fields (xs.map .Variable) n a with
      | none => rw [ha] at h; simp at h
      | some a' =>
        obtain ⟨b', hb, hs⟩ := ih _ _ ha
        rw [ha] at h; rw [hb]
        split at h
        · next es he => cases he; exact absurd rfl (Fr.notTuple (instInv_fr _ _ _ ha) es)
        · split
          · next es he => cases he; exact absurd rfl (Fr.notTuple (instInv_fr _ _ _ hb) es)
          · simp only [Option.map_some, Option.some.injEq] at h ⊢
            subst h
            refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
            simp only [inferWT, okOf_bind, okOf_req, okOf_orFail, okOf_tupleOf, hs.ty]
    case Application f es =>
      simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨f', hf, es', hes, rfl⟩ := h
      obtain ⟨f'', hf', hsf⟩ := ih _ _ hf
      obtain ⟨es'', hes', hs⟩ := mapM_sim (fun e a => ih e a) hes
      refine ⟨_, ⟨f'', hf', es'', hes', rfl⟩, ?_, rfl, rfl, rfl⟩
      simp only [inferWT, okOf_bind, hsf.ty]
      congr 1; funext F
      split
      · simp only [okOf_bind, okOf_orFail, okOf_req, Sim.tys_eq hs]
        congr 1; funext r; congr 1; funext Ts; congr 1; funext _
        exact okOf_repTy ..
      · rfl
    all_goals simp [instInv] at h

end

/-! ## The test -/

/-- The names that stand for the `n` fields where the test reads them. -/
def fieldNames (n : Nat) : List Id := (List.range n).map fun i => String.ofList (List.replicate i 'x')

theorem fieldNames_length (n : Nat) : (fieldNames n).length = n := by simp [fieldNames]

theorem fieldNames_nodup (n : Nat) : (fieldNames n).Nodup := by
  refine List.Pairwise.map _ (fun a b hab h => hab ?_) List.nodup_range
  have := congrArg (List.length ∘ String.toList) h
  simpa using this

/-- The types of the names `xs`, which are `Ts`. -/
def namesTy (xs : List Id) (Ts : List Ty) : Id → Option Ty := fun z => (xs.zip Ts).lookup z

theorem lookup_zip_names {α : Type} : ∀ {xs : List Id} {Ts : List α} (_ : xs.Nodup) (i : Nat)
    (h : i < xs.length) (h' : i < Ts.length), (xs.zip Ts).lookup xs[i] = some Ts[i]
  | x :: xs, T :: Ts, _, 0, _, _ => by simp
  | x :: xs, T :: Ts, hn, i + 1, h, h' => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    have hne : (xs[i]'(by simpa using h) == x) = false := by
      simp only [beq_eq_false_iff_ne]
      intro e
      exact hx (e ▸ List.getElem_mem _)
    simp only [List.getElem_cons_succ, List.zip_cons_cons, List.lookup_cons, hne]
    exact lookup_zip_names hn i (by simpa using h) (by simpa using h')

/-- The type of a parameter. -/
def paramTy : Param → Ty
  | .Param _ T => T

section
variable (S : LSig) (lc : List Param → Expr → Option Id) (tys : List Ty)

/-- Whether the invariant of the constructor `c`, whose fields are of the kinds `ks`, is well typed
once its fields are variables of their declared types. -/
def invOkB (c : Id) (ks : List LK) : Bool :=
  match S.invs c with
  | some (p, fields, B) =>
    let Ts := fields.map paramTy
    let xs := fieldNames ks.length
    kindsFit S Ts ks && S.plainFields fields &&
      match instInv c p fields (xs.map .Variable) 1000 B with
      | some I => (checkWT S lc tys noInv (namesTy xs Ts) I .BooleanType).isOk
      | none => false
  | none => false

variable {S lc tys}

/-- **The test implies `InvLw`.** -/
theorem invOkB_sound (c : Id) (ks : List LK) (h : invOkB S lc tys c ks = true) :
    InvLw S lc c ks := by
  unfold invOkB at h
  split at h
  case h_2 => cases h
  next p fields B hinv =>
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hk, hpf⟩, h⟩ := h
  obtain ⟨hlT, hkT⟩ := kindsFit_spec hk
  split at h
  case h_2 => cases h
  next I hI =>
  have hchk : ∃ u, checkWT S lc tys noInv (namesTy (fieldNames ks.length) (fields.map paramTy)) I
      .BooleanType = .ok u := by
    cases hc : checkWT S lc tys noInv (namesTy (fieldNames ks.length) (fields.map paramTy)) I
      .BooleanType with
    | ok u => exact ⟨u, rfl⟩
    | error f => rw [hc] at h; cases h
  obtain ⟨u, hchk⟩ := hchk
  refine ⟨p, fields, B, hinv, hpf, fun L _ => ⟨1000, fun xs hn hxl n hn1000 => ?_⟩⟩
  have hl : (fieldNames ks.length).length = xs.length := by rw [fieldNames_length, hxl]
  have hv : ∀ (i : Nat) (h : i < (fieldNames ks.length).length) (h' : i < xs.length),
      namesTy (fieldNames ks.length) (fields.map paramTy) (fieldNames ks.length)[i] =
        namesTy xs (fields.map paramTy) xs[i] := by
    intro i h1 h2
    have hi : i < (fields.map paramTy).length := by
      rw [fieldNames_length] at h1; omega
    simp only [namesTy, lookup_zip_names (fieldNames_nodup _) i h1 hi, lookup_zip_names hn i h2 hi]
  obtain ⟨J, hJ, hs⟩ := instInv_sim (S := S) (lc := lc) (tys := tys) hl hv 1000 B I hI
  have hwt : WT S lc (namesTy xs (fields.map paramTy)) J .BooleanType := by
    simp only [checkWT, bind_ok] at hchk
    obtain ⟨U, hU, hfit⟩ := hchk
    have hU' : inferWT S lc tys noInv (namesTy xs (fields.map paramTy)) J = .ok U := by
      rw [← okOf_ok, ← hs.ty, okOf_ok]; exact hU
    exact (inferWT_sound (by simp [noInv]) J _ U hU').fit hfit
  obtain ⟨N, hN⟩ := (lower_accepts (L := lowerPlain S lc) hwt _ rfl).1
  have hΓ : CtxAt S (namesTy xs (fields.map paramTy)) (varsCtx xs ks) := by
    refine CtxAt.of_exact fun z T hz => ?_
    have hz' : (xs.zip (fields.map paramTy)).lookup z = some T := hz
    obtain ⟨i, hi, hzi⟩ : ∃ (i : Nat) (hi : i < xs.length), xs[i] = z := by
      obtain ⟨l1, l2, hl', _⟩ := List.lookup_eq_some_iff.mp hz'
      have : (z, T) ∈ xs.zip (fields.map paramTy) := by rw [hl']; simp
      exact List.getElem_of_mem (List.of_mem_zip this).1
    subst hzi
    have hiT : i < (fields.map paramTy).length := by omega
    have hik : i < ks.length := by omega
    rw [lookup_zip_names hn i hi hiT] at hz'
    cases hz'
    exact ⟨.Variable xs[i], ks[i], by simp [varsCtx, lookup_zip_names hn i hi hik],
      hkT i hiT hik⟩
  obtain ⟨J', h'⟩ := hN _ hΓ (max N 1000) (by omega)
  rw [lowerPlain_fr 1000 J (instInv_fr _ _ _ hJ) (max N 1000) n (by omega) hn1000] at h'
  have h' := lowerPlain_lowerFn (L := L) n 1000 J (instInv_fr _ _ _ hJ) h'
  exact ⟨J, hJ, J', by simp [h', atK, Sub]⟩

/-- **The checker succeeds only if the expression is well typed**, with no assumption on the
invariants. -/
theorem checkWT_inv_sound {Δ : Id → Option Ty} {e : Expr} {T : Ty} {u : Unit}
    (h : checkWT S lc tys (invOkB S lc tys) Δ e T = .ok u) : WT S lc Δ e T :=
  checkWT_sound invOkB_sound h

/-- **The checker succeeds only if the proposition is well formed**, with no assumption on the
invariants. -/
theorem checkWP_inv_sound {Q : Id → Bool} {Δ : Id → Option Ty} {B : List Id} {e : Expr}
    (h : checkWP S lc tys (invOkB S lc tys) Q Δ B e = .ok ()) :
    WP S lc (fun x => Q x = true) Δ B e :=
  checkWP_sound invOkB_sound e Δ B h

end

end Inox.Lowered
