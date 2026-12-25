/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Decode
import all Inox.Semantics

@[expose] public section


/-!
# Bags up to the order of their entries

The encoder makes a bag the class of a tree under the equality of multiplicities, so its
encoding fixes the multiplicity of each element and nothing else. A bag of the semantics is a
list of entries, and the order of the entries, and which of two equal elements a bag holds,
depend on how the bag was computed. Two bags with the same encoding are therefore equal only
up to that order and those representatives (`rel_bag_same`).

`BagEq K E` relates values that are equal up to bags that give the elements of `K i`, for one of
the types `i` of elements, the same multiplicities, under the equality `E i` of these elements, and `QBag` lifts it to questions.
`Oracle.RespectsBags` states that the oracle doesn't tell such values apart. Soundness doesn't
imply it. In `(x == g) != (y == g)`, where `x` and `y` are the same closure, the answer to
whether that closure equals `g` doesn't matter, so the definition determines the result even
where it doesn't determine that answer. Where `y` is the closure with a bag that it captures
reordered, the two comparisons are different questions, which a sound oracle may answer
differently. Nothing here assumes the statement, or proves that some sound oracle meets it.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

/-! ## Bags with the same encoding -/

section Same
variable {O : Oracle} {P : Program} {N : Names} {R : Value → Value → Prop}
  {E : Value → Value → Bool}

/-- Bags that encode as the same tree give every element the same multiplicity. -/
theorem enc_same (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {xs ys : List BagEntry}
    {t : Value} (hx : Enc O P N R E xs t) (hy : Enc O P N R E ys t) :
    ∀ w, Dom R w → mult E xs w = mult E ys w := by
  obtain ⟨_, h1⟩ := hx
  obtain ⟨_, h2⟩ := hy
  rintro w ⟨w', hw⟩
  obtain ⟨_, m1⟩ := h1 w w' hw
  obtain ⟨_, m2⟩ := h2 w w' hw
  exact mult_func hO hN hP m1 m2

/-- Two bags of elements of `K` are the same bag: they are canonical, of the same type, and give
each element of `K` the same multiplicity. -/
def SameBag (K : Value → Prop) (E : Value → Value → Bool) (t : Ty) (xs : List BagEntry) (u : Ty)
    (ys : List BagEntry) : Prop :=
  erase t = erase u ∧ Canon E K xs ∧ Canon E K ys ∧ ∀ w, K w → mult E xs w = mult E ys w

/-- Two bags that relate to the same encoding are the same bag. -/
theorem rel_bag_same (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {i : Nat}
    {v v' w : Value} (h1 : Rel O P N R E T0 S (.bag i) v w)
    (h2 : Rel O P N R E T0 S (.bag i) v' w) :
    ∃ t xs u ys, v = .BagV t xs ∧ v' = .BagV u ys ∧ SameBag (Dom (R i)) (E i) t xs u ys := by
  cases h1 with
  | bag _ t xs c args hxs henc hc ht =>
  cases h2 with
  | bag _ u ys c2 args2 hys henc2 hc2 hu =>
  exact ⟨t, xs, u, ys, rfl, rfl, ht.trans hu.symm, hxs, hys, enc_same hO hN hP henc henc2⟩

end Same

/-! ## Values and questions equal up to the order of bags -/

/-- `v` and `w` are equal up to bags that are the same bag (`SameBag`): in tuples, in the fields
of constructors, in the elements of sets, in the entries and defaults of maps, and in the values of the free variables of closures and propositions. -/
inductive BagEq (K : Nat → Value → Prop) (E : Nat → Value → Value → Bool) : Value → Value → Prop where
  | refl (v : Value) : BagEq K E v v
  | bag {t u : Ty} {xs ys : List BagEntry} (i : Nat) (h : SameBag (K i) (E i) t xs u ys) :
      BagEq K E (.BagV t xs) (.BagV u ys)
  | tuple {vs ws : List Value} (hl : vs.length = ws.length)
      (h : ∀ p ∈ vs.zip ws, BagEq K E p.1 p.2) : BagEq K E (.TupleV vs) (.TupleV ws)
  | adt (c : Id) (tps : List Ty) {vs ws : List Value} (hl : vs.length = ws.length)
      (h : ∀ p ∈ vs.zip ws, BagEq K E p.1 p.2) : BagEq K E (.ADTV c tps vs) (.ADTV c tps ws)
  | set (t : Ty) {vs ws : List Value} (hl : vs.length = ws.length)
      (h : ∀ p ∈ vs.zip ws, BagEq K E p.1 p.2) : BagEq K E (.SetV t vs) (.SetV t ws)
  | map (t u : Ty) {xs ys : List MapEntry} {d e : Value} (hl : xs.length = ys.length)
      (hk : ∀ k v k' v', (.MapEntry k v, .MapEntry k' v') ∈ xs.zip ys → BagEq K E k k')
      (hv : ∀ k v k' v', (.MapEntry k v, .MapEntry k' v') ∈ xs.zip ys → BagEq K E v v')
      (hd : BagEq K E d e) : BagEq K E (.MapV t u xs d) (.MapV t u ys e)
  | closure (ps : List Param) (body : Expr) (tys : List TypeBinding) {vars vars' : List Binding}
      (hd : ∀ x, occurs_free x (.Lambda ps body) = true →
        ((∃ v, lookup_var vars x = .Ok v) ↔ ∃ v', lookup_var vars' x = .Ok v'))
      (h : ∀ x v v', occurs_free x (.Lambda ps body) = true → lookup_var vars x = .Ok v →
        lookup_var vars' x = .Ok v' → BagEq K E v v') :
      BagEq K E (.ClosureV ps body (.Env tys vars)) (.ClosureV ps body (.Env tys vars'))
  | prop (p : Expr) (tys : List TypeBinding) {vars vars' : List Binding}
      (hd : ∀ x, occurs_free x p = true →
        ((∃ v, lookup_var vars x = .Ok v) ↔ ∃ v', lookup_var vars' x = .Ok v'))
      (h : ∀ x v v', occurs_free x p = true → lookup_var vars x = .Ok v →
        lookup_var vars' x = .Ok v' → BagEq K E v v') :
      BagEq K E (.PropV p (.Env tys vars)) (.PropV p (.Env tys vars'))

/-- Bindings of the same variables, in the same order, to values equal up to the order of
bags. -/
def BindsBag (K : Nat → Value → Prop) (E : Nat → Value → Value → Bool) : List Binding → List Binding → Prop
  | [], [] => True
  | .Binding x v :: bs, .Binding y w :: bs' => x = y ∧ BagEq K E v w ∧ BindsBag K E bs bs'
  | _, _ => False

/-- Environments with the same type bindings whose bindings of variables are equal up to the
order of bags. -/
def EnvBag (K : Nat → Value → Prop) (E : Nat → Value → Value → Bool) (env env' : Env) : Prop :=
  env_types env = env_types env' ∧ BindsBag K E (env_vars env) (env_vars env')

/-- Questions that ask the same of values and environments equal up to the order of bags. Lists
of values relate as tuples do, and the entries of bags and maps as these do. -/
def QBag (K : Nat → Value → Prop) (E : Nat → Value → Value → Bool) : Question → Question → Prop
  | .has_type P env v t, .has_type P2 env2 v2 t2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E v v2 ∧ t = t2
  | .holds P env e, .holds P2 env2 e2 => P = P2 ∧ EnvBag K E env env2 ∧ e = e2
  | .invariant_holds P f args tenv v, .invariant_holds P2 f2 args2 tenv2 v2 =>
    P = P2 ∧ f = f2 ∧ args = args2 ∧ tenv = tenv2 ∧ BagEq K E v v2
  | .function_has_type P env f ts t, .function_has_type P2 env2 f2 ts2 t2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E f f2 ∧ ts = ts2 ∧ t = t2
  | .pi_has_type P env f ps t, .pi_has_type P2 env2 f2 ps2 t2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E f f2 ∧ ps = ps2 ∧ t = t2
  | .function_terminates P env f ts, .function_terminates P2 env2 f2 ts2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E f f2 ∧ ts = ts2
  | .pi_terminates P env f ps, .pi_terminates P2 env2 f2 ps2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E f f2 ∧ ps = ps2
  | .sigma_has_type P env vs ps t, .sigma_has_type P2 env2 vs2 ps2 t2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E (.TupleV vs) (.TupleV vs2) ∧ ps = ps2 ∧ t = t2
  | .have_types P env vs ts, .have_types P2 env2 vs2 ts2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E (.TupleV vs) (.TupleV vs2) ∧ ts = ts2
  | .params_have_types P env vs ps, .params_have_types P2 env2 vs2 ps2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E (.TupleV vs) (.TupleV vs2) ∧ ps = ps2
  | .all_have_type P env vs t, .all_have_type P2 env2 vs2 t2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E (.TupleV vs) (.TupleV vs2) ∧ t = t2
  | .bag_has_type P env xs t, .bag_has_type P2 env2 xs2 t2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ BagEq K E (.BagV t xs) (.BagV t2 xs2) ∧ t = t2
  | .map_has_type P env xs t u, .map_has_type P2 env2 xs2 t2 u2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ (∀ d, BagEq K E (.MapV t u xs d) (.MapV t2 u2 xs2 d)) ∧
      t = t2 ∧ u = u2
  | .assumption_holds P env e, .assumption_holds P2 env2 e2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ e = e2
  | .assumption_fails P env e, .assumption_fails P2 env2 e2 =>
    P = P2 ∧ EnvBag K E env env2 ∧ e = e2
  | .prop_holds P env e, .prop_holds P2 env2 e2 => P = P2 ∧ EnvBag K E env env2 ∧ e = e2
  | .prop_fails P env e, .prop_fails P2 env2 e2 => P = P2 ∧ EnvBag K E env env2 ∧ e = e2
  | .fails P env e, .fails P2 env2 e2 => P = P2 ∧ EnvBag K E env env2 ∧ e = e2
  | .ext_equal P a b, .ext_equal P2 a2 b2 => P = P2 ∧ BagEq K E a a2 ∧ BagEq K E b b2
  | _, _ => False

/-- The oracle doesn't tell apart values that are equal up to the order of the bags of elements
of `K`, and up to which of the elements equal under `E` these hold: it answers the same questions
of them alike (`QBag`) and admits them alike. This is for bags what `Oracle.Respects` is for
renamed closures and propositions. -/
structure _root_.Inox.Semantics.Oracle.RespectsBags (O : Oracle) (K : Nat → Value → Prop)
    (E : Nat → Value → Value → Bool) : Prop where
  answer : ∀ q q', QBag K E q q' → O.answer q = O.answer q'
  admits : ∀ P t v w, BagEq K E v w → O.admits P t v = O.admits P t w

end Inox.Encoded
