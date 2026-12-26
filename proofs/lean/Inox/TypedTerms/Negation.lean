/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.GuardTotal
public import Inox.Joined.FreeVars
public import Inox.FLocal
public import Inox.Data
import all Inox.FEval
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
# The negations of a predicate

A predicate that doesn't hold may be false or have no value, where one of its assumptions doesn't
hold. `negs` gives predicates of which one holds unless the predicate does (`negs_ok`): its
negation where it always has a value (`Inox.Lowered.tk_total`), and otherwise those of its parts
and of what it assumes, under the conditions where they are evaluated. A call of a function whose
body has assumptions is its body at the arguments (`lets`).
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered Inox.Joined

/-- `e` where the variables `xs` have the values of `as`. -/
def lets : List Id → List Expr → Expr → Expr
  | x :: xs, a :: as, e => .Let x a (lets xs as e)
  | _, _, e => e

/-- `f` of each member, where it has a value for all. -/
def allSome {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a, allSome f as with
    | some l, some l' => some (l ++ l')
    | _, _ => none

/-- Predicates of which one holds unless `e` does, in the functions `fs` and to the depth `n`, where
the variables have the kinds `Γ`. The bodies of functions are read where no type parameter is in
scope, which `nt` says. -/
def negs (nt : Bool) (fs : List FunDef) (fk : GFK) : Nat → List (Id × SK) → Expr → Option (List Expr)
  | 0, _, _ => none
  | n + 1, Γ, e =>
    match tk false fk Γ e with
    | some (.bool, _) => some [.Not e]
    | _ => match e with
      | .Assume a b => match negs nt fs fk n Γ a, negs nt fs fk n Γ b with
        | some l, some l' => some (l ++ l')
        | _, _ => none
      | .And es => allSome (negs nt fs fk n Γ) es
      | .Implies c b => match tk false fk Γ c, negs nt fs fk n Γ b with
        | some (.bool, _), some l => some (l.map fun q => .And [c, q])
        | _, _ => none
      | .IfExpr c a b => match tk false fk Γ c, negs nt fs fk n Γ a, negs nt fs fk n Γ b with
        | some (.bool, _), some l, some l' =>
          some (l.map (fun q => .And [c, q]) ++ l'.map fun q => .And [.Not c, q])
        | _, _, _ => none
      | .Let x v b => match tk false fk Γ v with
        | some (k, _) => (negs nt fs fk n ((x, k) :: Γ) b).map (·.map (.Let x v))
        | none => none
      | .FunctionInvocation f [] args => match lookup_fun fs f, tkL false fk Γ args with
        | .Ok (.FunDef _ [] params _ _ body), some (ks, _) =>
          if nt && decide (params.length = ks.length) && decide params.Nodup &&
              params.all fun x => args.all fun a => !(occurs_free x a) then
            match negs nt fs fk n (params.zip ks) body with
            | some l => if l.all fun q => (fvE q).all params.contains then
                some (l.map (lets params args)) else none
            | none => none
          else none
        | _, _ => none
      | _ => none

section
variable {O : Oracle} {P : Program}

/-- The value of `e` with some fuel is `v`. -/
def Evs (O : Oracle) (P : Program) (env : Env) (e : Expr) (v : Value) : Prop :=
  ∃ n, feval noGraph O P n env e = .Ok v

theorem evs_mono (hO : O.Sound) {n m : Int} (h : n ≤ m) {env : Env} {e : Expr} {v : Value}
    (hv : feval noGraph O P n env e = .Ok v) : feval noGraph O P m env e = .Ok v :=
  (Inox.FMono.feval_mono_all hO h e env).ok hv

theorem boolA_ok {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval noGraph O P n env e = .Ok (.BoolV b)) :
    feval_boolA (asmC noGraph O P) noGraph O P n env e = .Ok b := by
  rw [feval_boolA]; simp only [show fevalA (asmC noGraph O P) noGraph O P n env e = _ from h]

theorem evs_not {env : Env} {e : Expr} {b : Bool} (h : Evs O P env e (.BoolV b)) :
    Evs O P env (.Not e) (.BoolV !b) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  show fevalA _ _ _ _ _ _ _ = _
  rw [fevalA, boolA_ok h]

theorem evs_and2 (hO : O.Sound) {env : Env} {a b : Expr} (h1 : Evs O P env a (.BoolV true))
    (h2 : Evs O P env b (.BoolV true)) : Evs O P env (.And [a, b]) (.BoolV true) := by
  obtain ⟨n, h1⟩ := h1
  obtain ⟨m, h2⟩ := h2
  refine ⟨max n m, ?_⟩
  show fevalA _ _ _ _ _ _ _ = _
  rw [fevalA, feval_andA, boolA_ok (evs_mono hO (Int.le_max_left n m) h1), feval_andA,
    boolA_ok (evs_mono hO (Int.le_max_right n m) h2), feval_andA]
  simp

theorem evs_and (hO : O.Sound) {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, Evs O P env e (.BoolV true)) → Evs O P env (.And es) (.BoolV true)
  | [], _ => ⟨0, by show fevalA _ _ _ _ _ _ _ = _; rw [fevalA, feval_andA]⟩
  | e :: es, h => by
    obtain ⟨n, h1⟩ := h e List.mem_cons_self
    obtain ⟨m, h2⟩ := evs_and hO fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨max n m, ?_⟩
    have h2 := evs_mono hO (Int.le_max_right n m) h2
    have h2' : fevalA (asmC noGraph O P) noGraph O P (max n m) env (.And es) = _ := h2
    rw [fevalA] at h2'
    show fevalA _ _ _ _ _ _ _ = _
    rw [fevalA, feval_andA, boolA_ok (evs_mono hO (Int.le_max_left n m) h1)]
    simpa using h2'

theorem evs_let (hO : O.Sound) {env : Env} {x : Id} {a b : Expr} {v w : Value}
    (h1 : Evs O P env a v) (h2 : Evs O P (env_bind env x v) b w) : Evs O P env (.Let x a b) w := by
  obtain ⟨n, h1⟩ := h1
  obtain ⟨m, h2⟩ := h2
  refine ⟨max n m, ?_⟩
  have h1 : fevalA _ _ _ _ _ _ _ = _ := evs_mono hO (Int.le_max_left n m) h1
  show fevalA _ _ _ _ _ _ _ = _
  rw [fevalA, h1]
  exact evs_mono hO (Int.le_max_right n m) h2

theorem evs_local {e : Expr} {tys : List TypeBinding} {v1 v2 : List Binding} {v : Value}
    (ha : ∀ z, occurs_free z e = true → lookup_var v1 z = lookup_var v2 z)
    (h : Evs O P (.Env tys v1) e v) : Evs O P (.Env tys v2) e v := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n tys _ _
    ha).symm.trans h⟩

/-- The arguments of a call have values with the same fuel. -/
theorem args_of_list {n : Int} {env : Env} : ∀ {as : List Expr} {vs : List Value},
    feval_listA (asmC noGraph O P) noGraph O P n env as = .Ok vs →
      List.Forall₂ (fun a v => feval noGraph O P n env a = .Ok v) as vs
  | [], vs, h => by rw [feval_listA] at h; cases h; exact .nil
  | a :: as, vs, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws => cases h; exact .cons hv (args_of_list hws)
      · cases h
      · cases h
    · cases h
    · cases h

theorem list_of_args {n : Int} {env : Env} : ∀ {as : List Expr} {vs : List Value},
    List.Forall₂ (fun a v => feval noGraph O P n env a = .Ok v) as vs →
      feval_listA (asmC noGraph O P) noGraph O P n env as = .Ok vs
  | [], _, .nil => by rw [feval_listA]
  | a :: as, _, .cons h hs => by
    rw [feval_listA, show fevalA (asmC noGraph O P) noGraph O P n env a = _ from h,
      list_of_args hs]

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} : ∀ {as : List α} {bs : List β},
    (∀ a ∈ as, ∀ b, R a b → S a b) → List.Forall₂ R as bs → List.Forall₂ S as bs
  | [], _, _, .nil => .nil
  | a :: _, _, h, .cons h1 hs =>
    .cons (h a List.mem_cons_self _ h1)
      (forall₂_imp_mem (fun a ha => h a (List.mem_cons_of_mem _ ha)) hs)

/-- `lets` has the value of its body where the variables have the values of the arguments, which
don't mention them. -/
theorem evs_lets (hO : O.Sound) {tys : List TypeBinding} {q : Expr} {w : Value} : ∀ {xs : List Id}
    {as : List Expr} {vs : List Value} {bs vars : List Binding}, xs.Nodup →
    (∀ x ∈ xs, ∀ a ∈ as, occurs_free x a = false) →
    List.Forall₂ (fun a v => Evs O P (.Env tys vars) a v) as vs → bind_all xs vs = .Ok bs →
    (∀ vars', (∀ z ∈ xs, lookup_var vars' z = lookup_var bs z) →
      (∀ z ∉ xs, lookup_var vars' z = lookup_var vars z) → Evs O P (.Env tys vars') q w) →
    Evs O P (.Env tys vars) (lets xs as q) w
  | [], _, _, _, _, _, _, _, _, hq => by
    simp only [lets]
    exact hq _ (fun _ h => by cases h) fun _ _ => rfl
  | x :: xs, [], _, _, _, _, _, .nil, hb, _ => by simp [bind_all] at hb
  | x :: xs, a :: as, _, bs, vars, hn, hf, .cons (b := v) (l₂ := vs) ha has, hb, hq => by
    rw [List.nodup_cons] at hn
    simp only [bind_all] at hb
    split at hb
    · next bs' hb' =>
      cases hb
      refine evs_let hO ha ?_
      show Evs O P (.Env tys (.Binding x v :: vars)) (lets xs as q) w
      refine evs_lets hO hn.2 (fun y hy b hb => hf y (.tail _ hy) b (.tail _ hb)) ?_ hb'
        (fun vars' h1 h2 => hq vars' (fun z hz => ?_) fun z hz => ?_)
      · refine forall₂_imp_mem (fun b hb u h => ?_) has
        refine evs_local (fun z hz => ?_) h
        rw [lookup_var]
        split
        · next hzx =>
          rw [hzx, hf x List.mem_cons_self b (List.mem_cons_of_mem _ hb)] at hz; cases hz
        · rfl
      · rw [lookup_var]
        split
        · next hzx => subst hzx; rw [h2 _ hn.1, lookup_var]; simp
        · next hzx =>
          rcases List.mem_cons.mp hz with hz | hz
          · exact absurd hz hzx
          · exact h1 z hz
      · have hzx : z ≠ x := fun h => hz (h ▸ List.mem_cons_self)
        rw [h2 z fun h => hz (List.mem_cons_of_mem _ h), lookup_var]; simp [hzx]
    · cases hb
    · cases hb

theorem allSome_spec {α β : Type} {f : α → Option (List β)} : ∀ {as : List α} {l : List β},
    allSome f as = some l → ∀ a ∈ as, ∃ l', f a = some l' ∧ l' ⊆ l
  | [], _, _, _, h => by cases h
  | a :: as, l, h, a', ha => by
    unfold allSome at h
    split at h
    · next l1 l2 h1 h2 =>
      cases h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨l1, h1, List.subset_append_left _ _⟩
      · obtain ⟨l', h3, h4⟩ := allSome_spec h2 a' ha
        exact ⟨l', h3, fun _ h => List.mem_append_right _ (h4 h)⟩
    · cases h

end

/-- One of the predicates of `negs` holds, unless the predicate does. -/
theorem negs_ok {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    {fk : GFK} (hfk : fkOk false (.Program fs cs ss is fe ft) fk = true) {nt : Bool} :
    ∀ (n : Nat) {Γ : List (Id × SK)} {e : Expr} {l : List Expr} {env : Env},
      negs nt fs fk n Γ e = some l → EnvK Γ env →
      (nt = true → env_types env = []) →
      Evs O (.Program fs cs ss is fe ft) env e (.BoolV true) ∨
        ∃ q ∈ l, Evs O (.Program fs cs ss is fe ft) env q (.BoolV true)
  | 0, _, _, _, _, h, _, _ => by cases h
  | n + 1, Γ, e, l, env, h, hE, hnt => by
    have ih := fun {Γ e l env} => negs_ok hO hfk (nt := nt) n (Γ := Γ) (e := e) (l := l) (env := env)
    have hbool : ∀ {c m}, tk false fk Γ c = some (.bool, m) →
        ∃ b, Evs O (.Program fs cs ss is fe ft) env c (.BoolV b) := fun h => by
      obtain ⟨v, hv, b, rfl⟩ := tk_total hO hfk h hE
      exact ⟨b, _, hv⟩
    unfold negs at h
    split at h
    · next m hk =>
      cases h
      obtain ⟨b, hb⟩ := hbool hk
      cases b
      · exact .inr ⟨_, List.mem_singleton_self _, evs_not hb⟩
      · exact .inl hb
    · split at h
      · -- an assumption
        next a b _ =>
        split at h
        · next l1 l2 h1 h2 =>
          cases h
          rcases ih h1 hE hnt with ha | ⟨q, hq, hqv⟩
          · rcases ih h2 hE hnt with hb | ⟨q, hq, hqv⟩
            · left
              obtain ⟨n1, ha⟩ := ha
              obtain ⟨n2, hb⟩ := hb
              refine ⟨max n1 n2, ?_⟩
              show fevalA _ _ _ _ _ _ _ = _
              rw [fevalA, boolA_ok (evs_mono hO (Int.le_max_left n1 n2) ha)]
              simpa using evs_mono hO (Int.le_max_right n1 n2) hb
            · exact .inr ⟨q, List.mem_append_right _ hq, hqv⟩
          · exact .inr ⟨q, List.mem_append_left _ hq, hqv⟩
        · cases h
      · -- a conjunction
        next es _ =>
        by_cases hall : ∀ e ∈ es, Evs O (.Program fs cs ss is fe ft) env e (.BoolV true)
        · exact .inl (evs_and hO hall)
        · simp only [not_forall] at hall
          obtain ⟨e, he, hne⟩ := hall
          obtain ⟨l', hl', hsub⟩ := allSome_spec h e he
          rcases ih hl' hE hnt with h | ⟨q, hq, hqv⟩
          · exact absurd h hne
          · exact .inr ⟨q, hsub hq, hqv⟩
      · -- an implication
        next c b _ =>
        split at h
        · next m l1 hc h1 =>
          cases h
          obtain ⟨b0, hcv⟩ := hbool hc
          cases b0
          · left
            obtain ⟨n1, hcv⟩ := hcv
            refine ⟨n1, ?_⟩
            show fevalA _ _ _ _ _ _ _ = _
            rw [fevalA, boolA_ok hcv]; simp
          · rcases ih h1 hE hnt with hb | ⟨q, hq, hqv⟩
            · left
              obtain ⟨n1, hcv⟩ := hcv
              obtain ⟨n2, hb⟩ := hb
              refine ⟨max n1 n2, ?_⟩
              show fevalA _ _ _ _ _ _ _ = _
              rw [fevalA, boolA_ok (evs_mono hO (Int.le_max_left n1 n2) hcv),
                boolA_ok (evs_mono hO (Int.le_max_right n1 n2) hb)]
              simp
            · exact .inr ⟨_, List.mem_map_of_mem hq, evs_and2 hO hcv hqv⟩
        · cases h
      · -- a conditional
        next c a b _ =>
        split at h
        · next m l1 l2 hc h1 h2 =>
          cases h
          obtain ⟨b0, hcv⟩ := hbool hc
          cases b0
          · rcases ih h2 hE hnt with hb | ⟨q, hq, hqv⟩
            · left
              obtain ⟨n1, hcv⟩ := hcv
              obtain ⟨n2, hb⟩ := hb
              refine ⟨max n1 n2, ?_⟩
              show fevalA _ _ _ _ _ _ _ = _
              rw [fevalA, boolA_ok (evs_mono hO (Int.le_max_left n1 n2) hcv)]
              simpa using evs_mono hO (Int.le_max_right n1 n2) hb
            · exact .inr ⟨_, List.mem_append_right _ (List.mem_map_of_mem hq),
                evs_and2 hO (evs_not hcv) hqv⟩
          · rcases ih h1 hE hnt with hb | ⟨q, hq, hqv⟩
            · left
              obtain ⟨n1, hcv⟩ := hcv
              obtain ⟨n2, hb⟩ := hb
              refine ⟨max n1 n2, ?_⟩
              show fevalA _ _ _ _ _ _ _ = _
              rw [fevalA, boolA_ok (evs_mono hO (Int.le_max_left n1 n2) hcv)]
              simpa using evs_mono hO (Int.le_max_right n1 n2) hb
            · exact .inr ⟨_, List.mem_append_left _ (List.mem_map_of_mem hq), evs_and2 hO hcv hqv⟩
        · cases h
      · -- a definition
        next x v b _ =>
        split at h
        · next k m hk =>
          obtain ⟨l1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨w, hw, hkw⟩ := tk_total hO hfk hk hE
          rcases ih h1 (envK_bind hE hkw) (by obtain ⟨_, _⟩ := env; exact hnt) with hb | ⟨q, hq, hqv⟩
          · exact .inl (evs_let hO ⟨_, hw⟩ hb)
          · exact .inr ⟨_, List.mem_map_of_mem hq, evs_let hO ⟨_, hw⟩ hqv⟩
        · cases h
      · -- a call
        next f args _ =>
        split at h
        · next f0 params ptys res body ks m hf hks =>
          split at h
          · next hok =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              Bool.not_eq_true'] at hok
            obtain ⟨⟨⟨hnt1, hlen⟩, hnd⟩, hfree⟩ := hok
            split at h
            · next l1 h1 =>
              split at h
              · next hfv =>
                cases h
                obtain ⟨tys, vars⟩ := env
                obtain rfl : tys = [] := hnt hnt1
                rcases tk_goL (A := asmC noGraph O (.Program fs cs ss is fe ft)) (G := noGraph) hO
                    (fun _ _ _ => rfl) hfk m (fun N' _ => tk_done hO (fun _ _ _ => rfl) hfk N')
                    args Γ ks m hks (Nat.le_refl _) _ hE m (Int.le_refl _) with
                  ⟨h, -⟩ | ⟨vs, hvs, hkvs⟩
                · cases h
                obtain ⟨bs, hbs, hE'⟩ := envK_bind_all (params := params) hkvs hlen
                rcases ih h1 (hE' []) (fun _ => rfl) with ⟨n2, hb⟩ | ⟨q, hq, hqv⟩
                · left
                  refine ⟨max (m : Int) (max n2 0 + 1), ?_⟩
                  have hvs' := list_of_args ((args_of_list hvs).imp fun _ _ h =>
                    evs_mono hO (Int.le_max_left (m : Int) (max n2 0 + 1)) h)
                  show fevalA _ _ _ _ _ _ _ = _
                  rw [fevalA, hvs']
                  simp only
                  unfold fcallA
                  rw [dite_eq_right (show ¬ max (m : Int) (max n2 0 + 1) ≤ 0 by omega)]
                  simp only [hf, hbs, bind_types]
                  have hle : n2 ≤ max (m : Int) (max n2 0 + 1) - 1 := by omega
                  exact evs_mono hO hle hb
                · refine .inr ⟨_, List.mem_map_of_mem hq, evs_lets hO hnd (fun x hx a ha =>
                    hfree x hx a ha) ((args_of_list hvs).imp fun _ _ h => ⟨_, h⟩) hbs
                    fun vars' h1 _ => evs_local (fun z hz => (h1 z ?_).symm) hqv⟩
                  have := List.all_eq_true.mp (List.all_eq_true.mp hfv q hq) z (fvE_sound q hz)
                  simpa using this
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

end Inox.TypedTerms
