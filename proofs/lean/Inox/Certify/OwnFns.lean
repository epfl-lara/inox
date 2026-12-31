/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.NestLink
public import Inox.Certify.CallLink
public import Inox.Joined.QuotChoose
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Quantifiers over quotients

A quantifier of the input over a quotient, or over a datatype or tuples that hold values of quotients, is one over the
values of the query whose quotients are their own classes (`Own`): the query guards it with functions that say so
(`ownFns`), which `ownBody` gives the bodies of. These functions have values for all values of their datatypes
(`ownCall_ok`), and those that they hold of are ones that values of the types of the input are lowered to
(`ownFn_ok`).
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv Inox.Joined
open Inox.Quotient (HasE ctorSort Stored detB detB_simple sq_closed)
open Inox.Encoded (FunIn)

/-! ## The bodies of the functions -/

/-- The conjunction of `es`. -/
def mkAnd : List Expr → Expr
  | [] => .BooleanLiteral true
  | [e] => e
  | es => .And es

mutual
/-- What says of the value of `e`, of the type `T` of the query, that its quotients are their own classes: `true`
for a type whose datatypes are of `F`, which hold none, and for others the calls of the functions `A` of their datatypes. -/
def ownAt (F : List Id) (A : List (Id × Id)) : Ty → Expr → Option Expr
  | .TupleType Ts, e => if tyIn F (.TupleType Ts) then some (.BooleanLiteral true) else
      (ownsAt F A Ts e 1).map mkAnd
  | .ADTType s [], e => if F.contains s then some (.BooleanLiteral true) else
      (A.lookup s).map fun g => .FunctionInvocation g [] [e]
  | T, _ => if tyIn F T then some (.BooleanLiteral true) else none
/-- `ownAt` for the components of `e` from the `i`-th on, of the types `Ts`. -/
def ownsAt (F : List Id) (A : List (Id × Id)) : List Ty → Expr → Int → Option (List Expr)
  | [], _, _ => some []
  | T :: Ts, e, i => (ownAt F A T (.TupleSelect e i)).bind fun g => (ownsAt F A Ts e (i + 1)).map (g :: ·)
end

/-- `ownAt` for the fields `fs` of the value of the variable `x`. -/
def ownFields (F : List Id) (A : List (Id × Id)) (x : Id) : List (Id × Ty) → Option (List Expr)
  | [] => some []
  | f :: fs => (ownAt F A f.2 (.ADTSelector (.Variable x) f.1)).bind fun g => (ownFields F A x fs).map (g :: ·)

/-- `ownAt` for the fields of the value of `x`, where it is of one of the constructors `cs`. -/
def ownCases (F : List Id) (A : List (Id × Id)) (x : Id) : List (Id × List (Id × Ty)) → Option Expr
  | [] => some (.BooleanLiteral true)
  | c :: cs => (ownFields F A x c.2).bind fun gs => (ownCases F A x cs).map fun e =>
      .IfExpr (.IsConstructor (.Variable x) c.1) (mkAnd gs) e

/-- The body of the function that says of the value of `x`, of the datatype `s` of the query, that its quotients are their own
classes: for a datatype of a quotient of `qs` that the value is its own class, and for another one that this holds of
its fields. The values of the first datatypes have a class, and those of the others are of no constructor of `V`. -/
def ownBody (D : List Data) (qs : List ClassSig) (V F : List Id) (A : List (Id × Id)) (s x : Id) : Option Expr :=
  match qs.find? (·.d == s) with
  | some q => if q.full && (qs.all fun q' => q'.c != q.c || decide (q' = q)) && eqTyCheck D (.ADTType s []) then
      some (.Equals (.Variable x) (.FunctionInvocation q.g [] [.Variable x])) else none
  | none => (findData D s).bind fun d => if notQuotData D qs s && d.ctors.all (fun c => !V.contains c.1) then
      ownCases F A x d.ctors else none

/-- Each function `A` of a datatype has the body that `ownBody` gives. -/
def ownBodiesOk (P : Program) (D : List Data) (qs : List ClassSig) (V : List Id) (A : List (Id × Id)) : Bool :=
  let F := freeFineData D qs V
  freeClosed D qs F && fineData D V F && A.all fun a => match lookup_fun (progFuns P) a.2 with
    | .Ok (.FunDef f [] [x] _ _ body) => f == a.2 && (ownBody D qs V F A a.1 x).any (exprEq 1000 body)
    | _ => false

section
variable [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {qs : List ClassSig} {V F : List Id}
  {A : List (Id × Id)} {G' : Graph}

/-- `g` has a Boolean value in `env`, which says that `C` holds. -/
def Says (G : Graph) (O : Oracle) (P : Program) (env : Env) (g : Expr) (C : Prop) : Prop :=
  ∃ b N, (∀ f, N ≤ f → feval G O P f env g = .Ok (.BoolV b)) ∧ (b = true → C)

omit [FunTyping] in
theorem says_true {env : Env} {C : Prop} (h : C) : Says G O P env (.BooleanLiteral true) C :=
  ⟨true, 0, fun f _ => by simp [fevalA], fun _ => h⟩

omit [FunTyping] in
theorem Says.imp {env : Env} {g : Expr} {C C' : Prop} (h : Says G O P env g C) (hc : C → C') : Says G O P env g C' :=
  let ⟨b, N, h1, h2⟩ := h
  ⟨b, N, h1, fun hb => hc (h2 hb)⟩

theorem says_and {env : Env} {α : Type} {Q : α → Prop} (L : List (α × Expr)) (h : ∀ a ∈ L, Says G O P env a.2 (Q a.1)) :
    Says G O P env (mkAnd (L.map Prod.snd)) (∀ a ∈ L, Q a.1) := by
  match L, h with
  | [], _ => exact says_true fun _ h => by cases h
  | [a], h => exact (h a (.head _)).imp fun h b hb => by cases List.mem_singleton.mp hb; exact h
  | a :: b :: L, h =>
    obtain ⟨c, N, h1, h2⟩ := andA_eval (A := asmC G O P) (G := G) (O := O) (P := P) (env := env) (Q := Q) (a :: b :: L) fun a ha => by
      obtain ⟨c, N, h1, h2⟩ := h a ha
      exact ⟨c, N, fun f hf => by simp [feval_boolA, h1 f hf], h2⟩
    exact ⟨c, N, fun f hf => by simpa only [List.map_cons, mkAnd, fevalA] using h1 f hf, h2⟩

/-- The quotients of `v` are their own classes, and `v` has no construction of `V`. -/
def OwnFine (G : Graph) (O : Oracle) (P : Program) (D : List Data) (qs : List ClassSig) (V : List Id) (v : Value) : Prop :=
  Own G O P D qs v ∧ Fine qs V v

/-- The calls of the functions `A` at values smaller than `n` say that their quotients are their own classes. -/
def CallsSay (G G' : Graph) (O : Oracle) (P : Program) (D : List Data) (qs : List ClassSig) (V : List Id)
    (A : List (Id × Id)) (n : Nat) : Prop :=
  ∀ s g v, (s, g) ∈ A → sizeOf v < n → HasV D v (.ADTType s []) → ∀ te,
    ∃ b N, (∀ f, N ≤ f → fcall G O P f g [] te [v] = .Ok (.BoolV b)) ∧ (b = true → OwnFine G' O P D qs V v)

omit [FunTyping] in
theorem mem_of_lookupA {A : List (Id × Id)} {s g : Id} (h : A.lookup s = some g) : (s, g) ∈ A :=
  Inox.Lowered.mem_of_lookup h

mutual
theorem ownAt_ok (hF : freeClosed D qs F = true) (hV : fineData D V F = true) {n : Nat}
    (hA : CallsSay G G' O P D qs V A n) {env : Env} : ∀ {T : Ty} {e g : Expr} {w : Value}, ownAt F A T e = some g →
      sizeOf w < n → HasV D w T → (∃ N : Int, ∀ f, N ≤ f → feval G O P f env e = .Ok w) →
      Says G O P env g (OwnFine G' O P D qs V w)
  | T, e, g, w, h, hn, hw, he => by
    have free : tyIn F T = true → OwnFine G' O P D qs V w := fun h =>
      ⟨own_of_tyIn hF _ w T (Nat.lt_succ_self _) hw h, fine_of_tyIn hF hV _ w T (Nat.lt_succ_self _) hw h⟩
    unfold ownAt at h
    split at h
    · next Ts _ =>
      split at h
      · next hf => cases h; exact says_true (free hf)
      · obtain ⟨gs, h', rfl⟩ := Option.map_eq_some_iff.mp h
        cases w <;> try (simp [HasV] at hw; done)
        rename_i vs
        simp only [HasV, hasVs_iff] at hw
        obtain ⟨L, rfl, hL⟩ := ownsAt_ok hF hV hA (env := env) h' (vs := vs) (fun v hv => by
            have := List.sizeOf_lt_of_mem hv
            simp at hn; omega) hw.2 (fun j w hj => by
            obtain ⟨N, he⟩ := he
            refine ⟨N, fun f hf => ?_⟩
            simp only [fevalA, he f hf]
            exact Inox.Joined.nth_succ_of_getElem? _ _ _ hj)
        refine (says_and (Q := fun v => OwnFine G' O P D qs V v) L fun a ha => (hL.1 a ha)).imp fun hq => ?_
        have hq : ∀ v ∈ vs, OwnFine G' O P D qs V v := fun v hv => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hL.2 ▸ hv)
          exact hq a ha
        exact ⟨.tuple fun v hv => (hq v hv).1, .tuple fun v hv => (hq v hv).2⟩
    · next s _ =>
      split at h
      · next hf => cases h; exact says_true (free (by simpa [tyIn] using hf))
      · obtain ⟨g', h', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨N, he⟩ := he
        obtain ⟨b, N', h1, h2⟩ := hA _ g' w (mem_of_lookupA h') hn hw (env_types env)
        exact ⟨b, max N N', fun f hf => by
          simp only [fevalA, feval_listA, he f (by omega)]
          exact h1 f (by omega), h2⟩
    · split at h
      · next hf => cases h; exact says_true (free hf)
      · cases h
theorem ownsAt_ok (hF : freeClosed D qs F = true) (hV : fineData D V F = true) {n : Nat}
    (hA : CallsSay G G' O P D qs V A n) {env : Env} : ∀ {Ts : List Ty} {e : Expr} {i : Int} {gs : List Expr} {vs : List Value},
      ownsAt F A Ts e i = some gs → (∀ v ∈ vs, sizeOf v < n) → List.Forall₂ (HasV D) vs Ts →
      (∀ (j : Nat) w, vs[j]? = some w → ∃ N : Int, ∀ f, N ≤ f → feval G O P f env (.TupleSelect e (i + j)) = .Ok w) →
      ∃ L : List (Value × Expr), L.map Prod.snd = gs ∧
        (∀ a ∈ L, Says G O P env a.2 (OwnFine G' O P D qs V a.1)) ∧ L.map Prod.fst = vs
  | [], _, _, _, _, h, _, hv, _ => by
    cases hv; simp only [ownsAt, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, rfl⟩
  | T :: Ts, e, i, gs, vs0, h, hn, hvs0, he => by
    obtain ⟨v, vs, hv, hvs, rfl⟩ := List.forall₂_cons_right_iff.mp hvs0
    simp only [ownsAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, h1, gs', h2, rfl⟩ := h
    have hg := ownAt_ok hF hV hA h1 (hn v (.head _)) hv (by simpa using he 0 v rfl)
    obtain ⟨L, rfl, a1, a2⟩ := ownsAt_ok hF hV hA h2 (fun v hv => hn v (.tail _ hv)) hvs (fun j w hj => by
      have := he (j + 1) w hj
      rwa [show i + ((j + 1 : Nat) : Int) = i + 1 + j by push_cast; ring] at this)
    exact ⟨(v, g) :: L, rfl, fun a ha => by
      cases ha with
      | head => exact hg
      | tail _ ha => exact a1 a ha, by simp [a2]⟩
end

/-- The selection of a field of distinct ones gives its value. -/
theorem select_zip : ∀ {ps : List Param} {fs : List (Id × Ty)} {vs : List Value}, List.Forall₂ FieldParam ps fs →
    List.Forall₂ (HasV D) vs (fs.map Prod.snd) → (fs.map Prod.fst).Nodup →
    ∀ p ∈ vs.zip fs, select_field ps vs p.2.1 = .Ok p.1
  | _, _, _, .nil, .nil, _, _, h => by cases h
  | .Param x T :: ps, f :: fs, v :: vs, .cons hp hps, .cons hv hvs, hn, p, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨rfl, -⟩ := hp
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp [select_field]
    · have : f.1 ≠ p.2.1 := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨p.2, (List.of_mem_zip h).2, rfl⟩)
      simp only [select_field, this, dite_false]
      exact select_zip hps hvs hn.2 p h

theorem ownFields_ok (hF : freeClosed D qs F = true) (hV : fineData D V F = true) {n : Nat}
    (hA : CallsSay G G' O P D qs V A n) {env : Env} {x : Id} : ∀ {fs : List (Id × Ty)} {gs : List Expr} {vs : List Value},
      ownFields F A x fs = some gs → (∀ v ∈ vs, sizeOf v < n) → List.Forall₂ (HasV D) vs (fs.map Prod.snd) →
      (∀ p ∈ vs.zip fs, ∃ N : Int, ∀ f, N ≤ f → feval G O P f env (.ADTSelector (.Variable x) p.2.1) = .Ok p.1) →
      ∃ L : List (Value × Expr), L.map Prod.snd = gs ∧
        (∀ a ∈ L, Says G O P env a.2 (OwnFine G' O P D qs V a.1)) ∧ L.map Prod.fst = vs
  | [], _, _, h, _, hv, _ => by
    cases hv; simp only [ownFields, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, rfl⟩
  | f :: fs, gs, vs0, h, hn, hvs0, he => by
    obtain ⟨v, vs, hv, hvs, rfl⟩ := List.forall₂_cons_right_iff.mp hvs0
    simp only [ownFields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, h1, gs', h2, rfl⟩ := h
    have hg := ownAt_ok hF hV hA h1 (hn v (.head _)) hv (he (v, f) (by simp))
    obtain ⟨L, rfl, a1, a2⟩ := ownFields_ok hF hV hA h2 (fun v hv => hn v (.tail _ hv)) hvs
      (fun p hp => he p (by simp [hp]))
    exact ⟨(v, g) :: L, rfl, fun a ha => by
      cases ha with
      | head => exact hg
      | tail _ ha => exact a1 a ha, by simp [a2]⟩

/-- **The functions `A` say of the values of their datatypes that their quotients are their own classes**, where the
graph `G` doesn't answer them, and gives the classes that `G'` gives. -/
theorem ownCall_ok [G.Reads] (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) (hb : ownBodiesOk P D qs V A = true)
    (hG : ∀ a ∈ A, G a.2 = none)
    (hq : ∀ q ∈ qs, q.full = true → ClassOk G' O P D q ∧ ∀ te v w n, fcall G' O P n q.g [] [] [v] = .Ok w →
      ∀ m : Int, 0 < m → fcall G O P m q.g [] te [v] = .Ok w) : ∀ n, CallsSay G G' O P D qs V A n
  | 0 => fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun s g v hm hn hv te => by
    have ih := ownCall_ok hO hD hPD hb hG hq n
    have hb' := hb
    simp only [ownBodiesOk, Bool.and_eq_true, List.all_eq_true] at hb'
    obtain ⟨⟨hF, hV⟩, hb'⟩ := hb'
    have h := hb' _ hm
    generalize hl : lookup_fun (progFuns P) g = l at h
    split at h
    swap
    · cases h
    next f x pts u body =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
    obtain ⟨rfl, b0, hB, he⟩ := h
    obtain rfl := exprEq_eq _ _ _ he
    have hFn : FunIn f [] [x] body P := by cases P; exact ⟨_, _, hl⟩
    suffices h : Says G O P (.Env (bind_types [] [] te) [.Binding x v]) body (OwnFine G' O P D qs V v) by
      obtain ⟨b, N, h1, h2⟩ := h
      refine ⟨b, max N 0 + 1, fun m hm' => ?_, h2⟩
      rw [Inox.Lowered.fcall_fun (hG _ hm) hFn (by omega) _ _ (bs := [.Binding x v]) (by simp [bind_all])]
      exact h1 _ (by omega)
    obtain ⟨c, vs, d, i, fs, rfl, hc, rfl, hvs⟩ := hasV_data hv
    obtain ⟨hdm, hi⟩ := findCtor_spec hc
    unfold ownBody at hB
    split at hB
    · next q hfq =>
      have hqm := List.mem_of_find?_eq_some hfq
      have hqd : q.d = d.name := by simpa using List.find?_some hfq
      split at hB
      swap
      · cases hB
      next hc1 =>
      cases hB
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc1
      obtain ⟨hcl, hcall⟩ := hq q hqm hc1.1.1
      obtain ⟨w, ⟨N, w', h1, h2, h3⟩, -, -⟩ := hcl.total hc1.1.1 _ (hqd ▸ hv)
      have hveq : ∀ m, O.value_eq P m (.ADTV c [] vs) w' =
          .Ok (open Classical in decide (trV D (.ADTV c [] vs) = trV D w')) := fun m =>
        value_eq_hasV hD hO _ hPD (eqTy_of_check hD (hqd ▸ hc1.2)) (hqd ▸ hv) h2
      refine ⟨open Classical in decide (trV D (.ADTV c [] vs) = trV D w'), 1, fun m hm => by simp [fevalA, feval_listA, env_vars, lookup_var, hcall _ _ _ _ h1 m (by omega), hveq], fun h => ?_⟩
      have hself : ClassOf G' O P D q (.ADTV c [] vs) (.ADTV c [] vs) := ⟨N, w', h1, h2, (of_decide_eq_true h).symm⟩
      obtain ⟨y, hy⟩ := hcl.shape _ (hqd ▸ hv)
      cases hy
      exact ⟨.adt (fun q' hq' h => by rw [(hc1.1.2 q' hq').resolve_left (fun hn => hn h)]; exact hself)
        fun h => absurd rfl (h q hqm), .quot hqm⟩
    · simp only [findData_of_mem hD.nodup hdm, Option.bind_some] at hB
      split at hB
      swap
      · cases hB
      next hc1 =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc1
      have hcm : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
      have hnq : ∀ q ∈ qs, q.c ≠ c := fun q hq e => by
        have := List.all_eq_true.mp hc1.1 q hq
        simp [e, hc] at this
      have hcV : c ∉ V := fun h => by simpa [h] using hc1.2 _ hcm
      obtain ⟨fns, ks, ss, is, eqs, ft, hPe⟩ : ∃ fns ks ss is eqs ft, P = .Program fns ks ss is eqs ft := by
        cases P; exact ⟨_, _, _, _, _, _, rfl⟩
      obtain ⟨ps, hlc, hps⟩ : ∃ ps, lookup_ctor ks c = .Ok (.Constructor c d.name ps) ∧ List.Forall₂ FieldParam ps fs := by
        subst hPe; exact (hPD.1 _ _ _ _ hc).1
      have hnd : (fs.map Prod.fst).Nodup := by
        have := (List.nodup_flatMap.mp hD.sels).1 d hdm
        exact (List.nodup_flatMap.mp this).1 _ hcm
      have hown : ∀ {gs : List Expr}, ownFields (freeFineData D qs V) A x fs = some gs →
          Says G O P (.Env (bind_types [] [] te) [.Binding x (.ADTV c [] vs)]) (mkAnd gs) (OwnFine G' O P D qs V (.ADTV c [] vs)) := by
        intro gs hgs
        obtain ⟨L, rfl, a1, a2⟩ := ownFields_ok hF hV ih
          (env := .Env (bind_types [] [] te) [.Binding x (.ADTV c [] vs)]) hgs (vs := vs) (fun v hv => by
            have := List.sizeOf_lt_of_mem hv
            simp at hn; omega) hvs (fun p hp => ⟨0, fun f _ => by
              have hs := select_zip hps hvs hnd p hp
              simp only [fevalA, env_vars, lookup_var, dite_true, Graph.Reads.sel]
              rw [hPe]
              simp only [hlc, hs]⟩)
        refine (says_and L a1).imp fun hq => ?_
        have hq : ∀ v ∈ vs, OwnFine G' O P D qs V v := fun v hv => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (a2 ▸ hv)
          exact hq a ha
        exact ⟨.adt (fun q hq h => absurd h (hnq q hq)) fun _ v hv => (hq v hv).1,
          .adt (fun _ => hcV) fun _ v hv => (hq v hv).2⟩
      -- the case of the constructor of the value
      have hcs : ∀ (cs : List (Id × List (Id × Ty))) (e : Expr), (∀ p ∈ cs, p ∈ d.ctors) → (c, fs) ∈ cs →
          ownCases (freeFineData D qs V) A x cs = some e →
          Says G O P (.Env (bind_types [] [] te) [.Binding x (.ADTV c [] vs)]) e (OwnFine G' O P D qs V (.ADTV c [] vs)) := by
        intro cs
        induction cs with
        | nil => intro _ _ h; cases h
        | cons p cs ih =>
          intro e hsub hm he
          simp only [ownCases, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
          obtain ⟨gs, h1, e', h2, rfl⟩ := he
          by_cases hpc : p.1 = c
          · obtain rfl : p = (c, fs) := by
              obtain ⟨j, hj⟩ := List.getElem?_of_mem (hsub p (.head _))
              have := findCtor_of hD hdm (c := p.1) (fs := p.2) hj
              rw [hpc, hc] at this
              cases this
              exact Prod.ext hpc rfl
            obtain ⟨b, N, h1, h2⟩ := hown h1
            exact ⟨b, N, fun f hf => by simp [fevalA, feval_boolA, env_vars, lookup_var, h1 f hf], h2⟩
          · obtain ⟨b, N, h1, h2⟩ := ih e' (fun p hp => hsub p (.tail _ hp))
              ((List.mem_cons.mp hm).resolve_left fun h => hpc (by rw [← h])) h2
            exact ⟨b, N, fun f hf => by simp [fevalA, feval_boolA, env_vars, lookup_var, hpc, h1 f hf], h2⟩
      exact hcs _ _ (fun _ h => h) hcm hB
end

/-! ## The functions of a link -/

/-- The functions of the typing functions of the link, by their datatypes. -/
def typFnTable (A : List (Ty × Id × Id)) : List (Id × Id) := A.map fun t => (t.2.2, t.2.1)

/-- The entry `t` of the typing functions of the link says of the values of a datatype that holds quotients that these are
their own classes. -/
def isOwnFn (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) (t : Ty × Id × Id) : Bool :=
  let D := dataOf r
  let qs := quotClasses R r L Q es
  let V := badCtors R L
  !(freeData D qs).contains t.2.2 && match lookup_fun (progFuns (linkProgram R r L)) t.2.1 with
    | .Ok (.FunDef _ [] [x] _ _ body) =>
      (ownBody D qs V (freeFineData D qs V) (typFnTable L.typFns) t.2.2 x).any (exprEq 1000 body)
    | _ => false

/-- The functions of the link that say of the values of datatypes that hold quotients that these are their own classes. -/
def ownFns (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List (Ty × Id × Id) :=
  L.typFns.filter (isOwnFn R r L Q es)

/-- The other typing functions of the link. -/
def plainFns (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List (Ty × Id × Id) :=
  L.typFns.filter fun t => !isOwnFn R r L Q es t

/-- The entry `t` of `ownFns` is of a type of the input whose instance is lowered to its datatype of the query, and is among
the instances without quotients or those of `nestInsts`. -/
def ownFnOk (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) (t : Ty × Id × Id) : Bool :=
  noAnswerB R L t.2.1 && qdOf R r L t.2.2 && match t.1 with
  | .ADTType s Ts =>
    let i := (L.sig R).instOf s (erase_all Ts)
    let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
    let U := nestInsts R r L Q es W (quotClasses R r L Q es) (es.length + 1) (typedInsts R L es)
    L.srt i == s && tysEqB (L.instTargs R i) Ts && detB (Inox.Quotient.inList (quotInsts R L)) (.ADTType s Ts) &&
      flatTyB R.sorts (.ADTType s Ts) && quotData (dataOf r) L i == t.2.2 &&
      W.all (fun s => (typedInsts R L es).contains s && flatInstB R r L W s) &&
      U.all (nestOkB R r L Q es W (quotClasses R r L Q es) U) && (W.contains i || U.contains i)
  | _ => false

/-- The functions `ownFns` of the link are such functions (`ownFnOk`), one for a datatype of the query, which no
other pair or typing function of the link has. -/
def ownFnsCheck (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : Bool :=
  let A := ownFns R r L Q es
  A.isEmpty || heldOk R.funs R.ctors R.sorts &&
    ownBodiesOk (linkProgram R r L) (dataOf r) (quotClasses R r L Q es) (badCtors R L) (typFnTable A) &&
    A.all fun t => ownFnOk R r L Q es t && A.all (fun t' => t'.2.2 != t.2.2 || tyEq 100 t'.1 t.1) &&
      (quotPairs R r L es).all (fun m => m.2.2 != t.2.2) && (plainFns R r L Q es).all fun t' => t'.2.2 != t.2.2

variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- `v` is a value of the type `T` of the input that is lowered to `v'`. -/
def LowOf (O : Oracle) (R : InputRead) (L : Link) (es : List Id) (F : Value → Prop) (T : Ty) (v v' : Value) : Prop :=
  (∀ E, env_types E = [] → O.has_type R.program E v T = true) ∧
    Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (fieldKindOfTy (L.sig R).instOf T) v ∧
    VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (fieldKindOfTy (L.sig R).instOf T) v v' (linkCT O (linkCd O R.program) R L)

/-- The functions `ownFns` of the link have values for the values of their datatypes, and those that they hold of are what
values of their types are lowered to. -/
theorem ownFn_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L))
    (hD : DataOk (dataOf r)) (hty : quotTypesCheck R L es = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hc : ownFnsCheck R r L Q es = true)
    {G : Graph} [G.Reads] (hG : ∀ t ∈ ownFns R r L Q es, G t.2.1 = none)
    (hGq : ∀ g, baseGraph (cmpSorts R.program) O R r L Q es F g = linkGraph (cmpSorts R.program) O R r L Q es F g →
      G g = linkGraph (cmpSorts R.program) O R r L Q es F g)
    {T : Ty} {g s' : Id} (hm : (T, g, s') ∈ ownFns R r L Q es) {v' : Value} {E' : Env}
    (ht : O.has_type (linkProgram R r L) E' v' (.ADTType s' []) = true) (tenv : List TypeBinding) :
    ∃ b f0, (∀ f, f0 ≤ f → fcall G O (linkProgram R r L) f g [] tenv [v'] = .Ok (.BoolV b)) ∧
      (b = true → ∃ v, LowOf O R L es F T v v') := by
  unfold ownFnsCheck at hc
  dsimp only at hc
  rw [Bool.or_eq_true] at hc
  have hc := hc.resolve_left fun h => by rw [List.isEmpty_iff.mp h] at hm; cases hm
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hh, hb⟩, hc⟩ := hc
  have h := List.all_eq_true.mp hc _ hm
  simp only [Bool.and_eq_true, ownFnOk] at h
  obtain ⟨⟨⟨⟨⟨-, hqd⟩, h⟩, -⟩, -⟩, -⟩ := h
  simp only [qdOf, Bool.and_eq_true] at hqd
  obtain ⟨⟨hw, hn⟩, hfr⟩ := hqd
  have hV : HasV (dataOf r) v' (.ADTType s' []) :=
    hasV_of_has_type_kC hO hTQ.toAnswered hD (Bool.and_eq_true_iff.mp hw).1 (progData_programWithR _ _ _ _ _) (sizeOf v' + 1) v' _ E'
      (Nat.lt_succ_self _) (by simp only [fieldTyN, List.isEmpty_nil, Bool.true_and]; exact hn)
      (by simp only [FragTy]; exact hfr) ht
  obtain ⟨b, f0, h1, h2⟩ := ownCall_ok (G := G) (G' := linkGraph (cmpSorts R.program) O R r L Q es F) hO hD
    (progData_programWithR _ _ _ _ _) hb (fun a ha => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact hG t ht)
    (fun q hq hf => ⟨quotClasses_ok hO hTW hty H hh hq, fun te v w n h1 m hm => by
      obtain ⟨_, -, e, he⟩ := quotClasses_mem hq
      obtain ⟨c, θ, s, k, f, kr, rfl, g1, g2, g3, -, -, g5, g6, -⟩ := classAt_spec he
      have hk' : (L.sig R).kinds c θ = some (s, [k]) := g1
      have hgr := linkGraph_abs H.base g6 g1
      have hgb : baseGraph (cmpSorts R.program) O R r L Q es F q.g =
          linkGraph (cmpSorts R.program) O R r L Q es F q.g := by
        rw [hgr]
        simp only [baseGraph, quotGraph, Quots.absAt_find g6, hk']
      have h0 : ¬ n ≤ 0 := fun h0 => by rw [fcall_zero h0] at h1; cases h1
      rw [fcall_graph hgr h0] at h1
      rw [fcall_graph ((hGq _ hgb).trans hgr) (by omega)]
      exact h1⟩) (sizeOf v' + 1) s' g v' (List.mem_map.mpr ⟨_, hm, rfl⟩) (Nat.lt_succ_self _) hV tenv
  refine ⟨b, f0, h1, fun hb => ?_⟩
  obtain ⟨hown, hfn⟩ := h2 hb
  cases T with
  | ADTType s Ts =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, hW⟩, hU⟩, hi⟩ := h
    have e2 := tysEqB_eq e2
    have hW : ∀ s ∈ flatInsts R r L (es.length + 1) (typedInsts R L es), (typedInsts R L es).contains s = true ∧
        flatInstB R r L (flatInsts R r L (es.length + 1) (typedInsts R L es)) s = true :=
      fun s hs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hW s hs)
    have hit : (typedInsts R L es).contains ((L.sig R).instOf s (erase_all Ts)) = true := by
      rcases Bool.or_eq_true_iff.mp hi with hi | hi
      · exact (hW _ (List.contains_iff_mem.mp hi)).1
      · have := List.all_eq_true.mp hU _ (List.contains_iff_mem.mp hi)
        simp only [nestOkB, Bool.and_eq_true] at this
        exact this.1.1
    obtain ⟨v, a2, a3, a4⟩ := nest_up hO hTW hty H hW hU (k := .data ((L.sig R).instOf s (erase_all Ts))) (v' := v')
      (by simpa only [nestKind] using hi) rfl rfl (by simpa only [kindLowTy, e5] using hV) hown hfn
    have a1 := hasE_of_has H.typedKinds H.typedTys (fun _ h => h) (k := .data _) hit rfl a2
    refine ⟨v, fun E hE => ?_, a2, a3⟩
    simp only [Inox.Lowered.kindTy, e1, e2] at a1 a4
    simp only [quotTypesCheck, Bool.and_eq_true] at hty
    have hc := flat_closed hty.1.1.1.1.1.1.1.1 hTW hO a1 a4 ⟨e3, e4⟩
    obtain ⟨tys, vs⟩ := E
    cases hE
    have h8 : Intended.resolveT [] (Ty.ADTType s Ts) = .ADTType s Ts := Inox.QEquiv.resolveT_nil _
    rw [← h8] at hc
    exact hTW.detC _ _ (hc.inv hTW.rhs_sq (sq_equivalence.symm (sq_closed (by rw [h8]; exact detB_simple e3))))
  | _ => simp at h

end Inox.Certify
