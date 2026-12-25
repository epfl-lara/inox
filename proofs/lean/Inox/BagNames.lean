/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered
public import Inox.BagTyping
public import Inox.Simplified
import all Inox.Semantics

@[expose] public section


/-!
# The names of the encoder of bags in a program

The certificate names the definitions of the encoder of bags (its `encoders` witness): its datatype
and its functions `get`, `inv` and `equals`, which names the function that goes through the keys of a bag. `namesOfGet` reads the other names of the encoder
from the program, from the definition of `get` and the constructors that it tests, and
`bagsCheck` decides that the program defines them as the encoder does (`HasBags`, `HasSort`,
`HasEquals`), with distinct names (`Names.Distinct`): nothing is matched by the names that Inox
gives these definitions, and nothing is trusted, as a program that doesn't define them so fails
the check.
-/

namespace Inox.Bags

open Inox.Semantics Inox.Lowered

/-- The names of the encoder, read from the definition of its function `get` in the functions
`fs` and the constructors `cs`. -/
def namesOfGet (fs : List FunDef) (cs : List Constructor) (get : Id) : Option Names :=
  match lookup_fun fs get with
  | .Ok (.FunDef _ [T] [x, b] _ _ (.IfExpr (.IsConstructor _ node) (.Let v1 _ (.Let v2 _ _))
      (.IfExpr (.And [.IsConstructor _ elem, _]) _ _))) =>
    match lookup_ctor cs node, lookup_ctor cs elem with
    | .Ok (.Constructor _ bag [.Param op _, .Param left _, .Param right _]),
      .Ok (.Constructor _ _ [.Param key _, .Param value _]) =>
      match cs.findSome? (fun
          | .Constructor c s [] => if s = bag then some c else none
          | _ => none),
        cs.findSome? (fun
          | .Constructor c s [.Param f (.ADTType t _)] => if t = bag then some (c, s, f) else none
          | _ => none) with
      | some leaf, some (wrap, wbag, tree) =>
        some (Names.mk bag wbag wrap tree node elem leaf op left right key value get T b x v1 v2)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- Whether the names are distinct where `Names.Distinct` asks. -/
def distinctCheck (N : Names) : Bool :=
  N.node != N.elem && N.node != N.leaf && N.elem != N.leaf && N.op != N.left &&
    N.op != N.right && N.left != N.right && N.key != N.value && N.b != N.x && N.b != N.v1 &&
    N.b != N.v2 && N.x != N.v1 && N.x != N.v2 && N.v1 != N.v2 && N.wrap != N.node &&
    N.wrap != N.elem && N.wrap != N.leaf

theorem distinctCheck_sound {N : Names} (h : distinctCheck N = true) : N.Distinct := by
  simp only [distinctCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- Whether `d` is the definition of the function `f` of the type parameters `tps`, the
parameters `ps` and the body `b`. -/
def funIs (d : Result FunDef) (f : Id) (tps ps : List Id) (b : Expr) : Bool :=
  match d with
  | .Ok (.FunDef g tps' ps' _ _ b') => g == f && tps' == tps && ps' == ps && exprEq 1000 b' b
  | _ => false

theorem funIs_sound {d : Result FunDef} {f : Id} {tps ps : List Id} {b : Expr}
    (h : funIs d f tps ps b = true) : ∃ pts r, d = .Ok (.FunDef f tps ps pts r b) := by
  unfold funIs at h
  split at h
  · next _ _ _ pts r _ =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := h
    exact ⟨pts, r, by rw [exprEq_eq _ _ _ hb]⟩
  · cases h

/-- Whether the fields are those of the names and types `fs`. -/
def fieldsAre : List Param → List (Id × Ty) → Bool
  | [], [] => true
  | .Param f T :: ps, (g, U) :: rest => f == g && tyEq 100 T U && fieldsAre ps rest
  | _, _ => false

theorem fieldsAre_sound : ∀ {ps : List Param} {fs : List (Id × Ty)}, fieldsAre ps fs = true →
    ps = fs.map fun (f, T) => .Param f T
  | [], [], _ => rfl
  | .Param f T :: ps, (g, U) :: rest, h => by
    simp only [fieldsAre, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hT⟩, hr⟩ := h
    rw [tyEq_eq _ _ _ hT, fieldsAre_sound hr]
    rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [fieldsAre] at h

/-- Whether `d` is the constructor `c` of the sort `s` with the fields `fs`. -/
def ctorIs (d : Result Constructor) (c s : Id) (fs : List (Id × Ty)) : Bool :=
  match d with
  | .Ok (.Constructor c' s' ps) => c' == c && s' == s && fieldsAre ps fs
  | _ => false

theorem ctorIs_sound {d : Result Constructor} {c s : Id} {fs : List (Id × Ty)}
    (h : ctorIs d c s fs = true) : d = .Ok (.Constructor c s (fs.map fun (f, T) => .Param f T)) := by
  unfold ctorIs at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hf⟩ := h
    rw [fieldsAre_sound hf]
  · cases h

/-- Whether the datatypes of the encoder have no constructors but its own (`OnlyTrees`,
`OnlyWrap`). -/
def onlyCheck (N : Names) (cs : List Constructor) : Bool :=
  cs.all fun
    | .Constructor c s _ =>
      (s != N.bag || c == N.node || c == N.elem || c == N.leaf) && (s != N.wbag || c == N.wrap)

theorem onlyCheck_sound {N : Names} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (h : onlyCheck N cs = true) :
    OnlyTrees N (.Program fs cs ss is eqm ft) ∧ OnlyWrap N (.Program fs cs ss is eqm ft) := by
  have key : ∀ c k s ps, lookup_ctor cs c = .Ok (.Constructor k s ps) →
      ((s = N.bag → c = N.node ∨ c = N.elem ∨ c = N.leaf) ∧ (s = N.wbag → c = N.wrap)) := by
    intro c k s ps hl
    obtain ⟨hm, _, _, e⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases e
    have := List.all_eq_true.1 h _ hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    refine ⟨fun e => ?_, fun e => this.2.resolve_left (not_not_intro e)⟩
    rcases this.1 with ((h | h) | h) | h
    · exact absurd e h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  exact ⟨fun c k ps hl => (key c k _ ps hl).1 rfl, fun c k ps hl => (key c k _ ps hl).2 rfl⟩

/-- Whether the program defines the encoder of the names `N` as the encoder does, with the
invariant `inv` of the parameter `bi` and the equality `eq` of the parameters `b1` and `b2`. -/
def bagsCheck (N : Names) (inv bi eq b1 b2 : Id) : Program → Bool
  | .Program fs cs ss _ _ _ =>
    distinctCheck N &&
    funIs (lookup_fun fs N.get) N.get [N.T] [N.x, N.b] (getBody N) &&
    ctorIs (lookup_ctor cs N.node) N.node N.bag
      [(N.op, .IntegerType), (N.left, .ADTType N.bag [.TypeParameter N.T]),
       (N.right, .ADTType N.bag [.TypeParameter N.T])] &&
    ctorIs (lookup_ctor cs N.elem) N.elem N.bag [(N.key, .TypeParameter N.T), (N.value, .IntegerType)] &&
    ctorIs (lookup_ctor cs N.leaf) N.leaf N.bag [] &&
    funIs (lookup_fun fs inv) inv [N.T] [bi] (invBody N bi) &&
    (match lookup_sort ss N.bag with
      | .Ok (.Sort s tps (some i) none) => s == N.bag && tps == [N.T] && i == inv
      | _ => false) &&
    ctorIs (lookup_ctor cs N.wrap) N.wrap N.wbag [(N.tree, .ADTType N.bag [.TypeParameter N.T])] &&
    (match lookup_sort ss N.wbag with
      | .Ok (.Sort s tps none (some e)) => s == N.wbag && tps == [N.T] && e == eq
      | _ => false) &&
    (match lookup_fun fs eq with
      | .Ok (.FunDef _ _ _ _ _ (.And (.FunctionInvocation same _ _ :: _))) =>
        (match lookup_fun fs same with
          | .Ok (.FunDef _ _ [keys, c1, c2] _ _ _) =>
            keys != c1 && keys != c2 && c1 != c2 &&
              funIs (lookup_fun fs eq) eq [N.T] [b1, b2] (equalsBody N same b1 b2) &&
              funIs (lookup_fun fs same) same [N.T] [keys, c1, c2] (sameBody N same keys c1 c2)
          | _ => false)
      | _ => false) &&
    b1 != N.x && b2 != N.x && b1 != b2 && onlyCheck N cs

theorem bagsCheck_sound {N : Names} {inv bi eq b1 b2 : Id} {P : Program}
    (h : bagsCheck N inv bi eq b1 b2 P = true) :
    N.Distinct ∧ HasBags N P ∧ HasSort N inv bi P ∧ HasEquals N eq b1 b2 P ∧
      b1 ≠ N.x ∧ b2 ≠ N.x ∧ b1 ≠ b2 ∧ HasWrap N eq P ∧ OnlyTrees N P ∧ OnlyWrap N P := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [bagsCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hg⟩, hn⟩, he⟩, hl⟩, hi⟩, hs⟩, hw⟩, hws⟩, hq⟩, h1⟩, h2⟩, h12⟩, ho⟩ := h
  refine ⟨distinctCheck_sound hd, ⟨funIs_sound hg, ctorIs_sound hn, ctorIs_sound he⟩,
    ⟨funIs_sound hi, ?_, ctorIs_sound hl⟩, ?_, h1, h2, h12, ⟨ctorIs_sound hw, ?_⟩, onlyCheck_sound ho⟩
  rotate_left
  · split at hq
    · split at hq
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
        obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hq
        exact ⟨_, _, _, _, k1, k2, k3, funIs_sound k4, funIs_sound k5⟩
      · cases hq
    · cases hq
  · split at hws
    · next s tps e hl' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hws
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hws
      exact hl'
    · cases hws
  split at hs
  · next s tps i hl' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact hl'
  · cases hs

end Inox.Bags
