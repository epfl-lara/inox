/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bags
public import Inox.FSound
public import Inox.ContainsFunction
import all Inox.Semantics

@[expose] public section


/-!
# The values of the encoder's datatypes of bags

A value of the encoder's datatype of trees is a tree (`Tree`) of values of the type of its elements,
with multiplicities of zero or more, as its invariant says (`tree_of_typed`), where the datatype has
the constructors of the encoder only (`OnlyTrees`). Every tree encodes a bag, whose elements are
among those of the tree (`tree_enc`). The other way round, each canonical bag has an encoding
(`encodeEntries`, `enc_entries`), which is of the datatype (`has_type_entries`). The type of the
elements is any type, such as a refinement, whose typing is well-founded.
-/

namespace Inox.Bags

open Inox.Semantics

/-- Two results of a call that don't run out of fuel are the same. -/
theorem _root_.Inox.Bridge.call_det {O : Oracle} {P : Program} {g : Bool} (hO : O.Sound) {f : Id} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {n m : Int}
    (h : call O P g n f tps tenv vs ≠ .OutOfFuel) (h' : call O P g m f tps tenv vs ≠ .OutOfFuel) :
    call O P g n f tps tenv vs = call O P g m f tps tenv vs := by
  rcases Int.le_total n m with hnm | hnm
  · rcases Inox.Bridge.call_mono_all hO hnm f tps tenv vs with h1 | h1
    · exact absurd h1 h
    · exact h1.symm
  · rcases Inox.Bridge.call_mono_all hO hnm f tps tenv vs with h1 | h1
    · exact absurd h1 h'
    · exact h1

/-- The trees of the encoder whose elements are of `K` and of multiplicities of zero or more. -/
inductive Tree (N : Names) (K : Value → Prop) : Value → Prop where
  | leaf (tps : List Ty) : Tree N K (.ADTV N.leaf tps [])
  | elem (tps : List Ty) (v : Value) (n : Int) (hv : K v) (hn : 0 ≤ n) :
      Tree N K (.ADTV N.elem tps [v, .IntV n])
  | node (tps : List Ty) (op : Int) (a b : Value) (ha : Tree N K a) (hb : Tree N K b) :
      Tree N K (.ADTV N.node tps [.IntV op, a, b])

/-- The type arguments of the constructors of a tree are `T0`, and its multiplicities are zero or
more. With the elements of a type, this is what the typing of the datatype asks for. -/
inductive TreeOf (N : Names) (T0 : Ty) : Value → Prop where
  | leaf : TreeOf N T0 (.ADTV N.leaf [T0] [])
  | elem (v : Value) (n : Int) (hn : 0 ≤ n) : TreeOf N T0 (.ADTV N.elem [T0] [v, .IntV n])
  | node (op : Int) {a b : Value} (ha : TreeOf N T0 a) (hb : TreeOf N T0 b) :
      TreeOf N T0 (.ADTV N.node [T0] [.IntV op, a, b])

section
variable {O : Oracle} {Ps P : Program} {N : Names} {K : Value → Prop}
  {R : Value → Value → Prop} {E : Value → Value → Bool}

/-- The elements of the entries are of `J`. -/
def KeysOf (J : Value → Prop) (xs : List BagEntry) : Prop :=
  ∀ y n, BagEntry.BagEntry y n ∈ xs → J y

/-- The elements of canonical entries are of `K`. -/
theorem canon_keys : ∀ {xs : List BagEntry}, Canon E K xs → KeysOf K xs
  | [], _, _, _, h => by cases h
  | .BagEntry _ _ :: _, ⟨hx, _, _, hr⟩, y, m, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact hx
    · exact canon_keys hr y m hm

theorem keys_remove {J : Value → Prop} {v : Value} :
    ∀ {xs : List BagEntry}, KeysOf J xs → KeysOf J (remove E xs v)
  | [], h => h
  | .BagEntry x n :: rest, h => by
    have hr : KeysOf J rest := fun y m hy => h y m (List.mem_cons_of_mem _ hy)
    simp only [remove]
    split
    · exact keys_remove hr
    · intro y m hy
      rcases List.mem_cons.1 hy with e | hy
      · exact h y m (e ▸ List.mem_cons_self)
      · exact keys_remove hr y m hy

theorem keys_set {J : Value → Prop} {xs : List BagEntry} (h : KeysOf J xs) {v : Value} (hv : J v)
    (n : Int) : KeysOf J (set E xs v n) := by
  simp only [set]
  split
  · intro y m hy
    rcases List.mem_cons.1 hy with e | hy
    · cases e; exact hv
    · exact keys_remove h y m hy
  · exact keys_remove h

theorem keys_addAll {J : Value → Prop} : ∀ {xs acc : List BagEntry}, KeysOf J acc → KeysOf J xs →
    KeysOf J (addAll E acc xs)
  | [], _, hacc, _ => hacc
  | .BagEntry x n :: rest, acc, hacc, h =>
    keys_addAll (xs := rest) (acc := set E acc x (mult E acc x + n))
      (keys_set hacc (h x n List.mem_cons_self) _) fun y m hy => h y m (List.mem_cons_of_mem _ hy)

theorem keys_merge {J : Value → Prop} (op : BagOp) (ys : List BagEntry) :
    ∀ {xs acc : List BagEntry}, KeysOf J acc → KeysOf J xs → KeysOf J (merge E op acc xs ys)
  | [], _, hacc, _ => hacc
  | .BagEntry x n :: rest, acc, hacc, h =>
    keys_merge op ys (xs := rest) (acc := set E acc x (bag_combine op n (mult E ys x)))
      (keys_set hacc (h x n List.mem_cons_self) _) fun y m hy => h y m (List.mem_cons_of_mem _ hy)

/-- Every tree encodes a bag, whose elements are of `J` where those of the tree encode some of
`J`. -/
theorem tree_enc_keys (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    (hE : KeyEq O Ps (Dom R) E) (hR : KeyRel O P R E) {J J' : Value → Prop}
    (hJ : ∀ v', J' v' → ∃ v, J v ∧ R v v') {t : Value} (h : Tree N J' t) :
    ∃ xs, Canon E (Dom R) xs ∧ KeysOf J xs ∧ Enc O P N R E xs t := by
  have nil : KeysOf J [] := fun _ _ h => by cases h
  induction h with
  | leaf tps => exact ⟨[], trivial, nil, enc_empty tps⟩
  | elem tps v' n hj hn =>
    obtain ⟨v, hj, hv⟩ := hJ v' hj
    have hm := fun w w' hw => mult_elem (N := N) (w := w) (w' := w') hR hv hw n tps
    by_cases h0 : 0 < n
    · exact ⟨[.BagEntry v n], ⟨⟨v', hv⟩, h0, rfl, trivial⟩,
        fun y m hy => by cases List.mem_singleton.1 hy; exact hj, ⟨_, _, .elem tps v' n ⟨v, hv⟩⟩, hm⟩
    · obtain rfl : n = 0 := by omega
      exact ⟨[], trivial, nil, ⟨_, _, .elem tps v' 0 ⟨v, hv⟩⟩,
        fun w w' hw => by simpa [mult] using hm w w' hw⟩
  | node tps op a b _ _ iha ihb =>
    obtain ⟨xs, hxs, jx, ha⟩ := iha
    obtain ⟨ys, hys, jy, hb⟩ := ihb
    by_cases h0 : op = 0
    · subst h0
      exact ⟨_, canon_addAll hE hxs hys, keys_addAll jx jy, enc_union hE hxs hys ha hb tps⟩
    by_cases h1 : op = 1
    · subst h1
      exact ⟨_, canon_merge hE .DifferenceOp ys (acc := []) trivial hxs, keys_merge _ _ nil jx,
        enc_difference hE hxs hys ha hb tps⟩
    -- the function `get` takes any other operation for the intersection
    obtain ⟨_, h2⟩ := enc_intersection hE hxs hys ha hb tps
    obtain ⟨⟨_, _, s1⟩, k1⟩ := ha
    obtain ⟨⟨_, _, s2⟩, k2⟩ := hb
    refine ⟨_, canon_merge hE .IntersectionOp ys (acc := []) trivial hxs, keys_merge _ _ nil jx,
      ⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, fun w w' hw => ?_⟩
    obtain ⟨_, h2⟩ := h2 w w' hw
    obtain ⟨d1, k1⟩ := k1 w w' hw
    obtain ⟨d2, k2⟩ := k2 w w' hw
    rw [mult_func hO hN hP h2 (.node tps 2 a b w' d1 d2 _ _ k1 k2)]
    exact ⟨_, by simpa [combine, h0, h1] using Mult.node tps op a b w' d1 d2 _ _ k1 k2⟩

/-- Every tree encodes a bag. -/
theorem tree_enc (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    (hE : KeyEq O Ps (Dom R) E) (hR : KeyRel O P R E)
    {t : Value} (h : Tree N (Cod R) t) : ∃ xs, Canon E (Dom R) xs ∧ Enc O P N R E xs t :=
  let ⟨xs, h1, _, h2⟩ := tree_enc_keys (J := Dom R) hO hN hP hE hR
    (fun v' ⟨v, h⟩ => ⟨v, ⟨v', h⟩, h⟩) h
  ⟨xs, h1, h2⟩

/-! ## The trees of the encoder's datatype -/

/-- The datatype of the trees has the three constructors of the encoder only. -/
def OnlyTrees (N : Names) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c k fs, lookup_ctor cs c = .Ok (.Constructor k N.bag fs) →
      c = N.node ∨ c = N.elem ∨ c = N.leaf

/-- The invariant gives whether the multiplicity of an `Elem` is zero or more. -/
theorem inv_elem {inv bi : Id} (qa : Question → Bool) (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hN : N.Distinct) (tps tps' : List Ty) (tenv : List TypeBinding) (k : Value) (n : Int) :
    call_with O qa P true 1 inv tps tenv [.ADTV N.elem tps' [k, .IntV n]] =
      .Ok (.BoolV (decide (0 ≤ n))) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
  obtain ⟨-, -, helem⟩ := hP
  rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  by_cases hn : 0 ≤ n
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_lt.2 hn]
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_le.1 hn]

/-- The values of the type parameter of the datatype, in the type environments that its fields are
typed in, are those of `A` in `tys`. -/
inductive Under (N : Names) (tys : List TypeBinding) (A : Ty) : List TypeBinding → Ty → Prop where
  | base : Under N tys A tys A
  | step {tys' : List TypeBinding} {B : Ty} (h : Under N tys A tys' B) :
      Under N tys A (bind_types [N.T] [B] tys') (.TypeParameter N.T)

theorem under_resolve (hO : O.Sound) {tys : List TypeBinding} {A : Ty} {tys' : List TypeBinding}
    {B : Ty} (h : Under N tys A tys' B) : O.resolve tys' B = O.resolve tys A := by
  induction h with
  | base => rfl
  | step _ ih =>
    rw [hO.resolve]
    simp only [bind_types, lookup_type, dite_true]
    exact ih

theorem under_resolve_all (hO : O.Sound) {tys : List TypeBinding} {A : Ty}
    {tys' : List TypeBinding} {B : Ty} (h : Under N tys A tys' B) :
    O.resolve_all tys' [B] = O.resolve_all tys [A] := by
  simp only [hO.resolve_all, under_resolve hO h]

theorem under_det {tys : List TypeBinding} {A : Ty} {tys' : List TypeBinding} {B : Ty}
    (h : Under N tys A tys' B) {β : Bool} {v : Value}
    (hd : O.Det (.has_type P (.Env tys []) v A) β) : O.Det (.has_type P (.Env tys' []) v B) β := by
  induction h with
  | base => exact hd
  | step _ ih => exact Oracle.Det.tparam (y := N.T) (by simp [env_types, bind_types, lookup_type]) ih

/-- The invariant on an `Elem`, with any fuel that is not spent. -/
theorem inv_elem_fuel {inv bi : Id} (qa : Question → Bool) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hN : N.Distinct) (tps tps' : List Ty) (tenv : List TypeBinding)
    (k : Value) (n : Int) {fuel : Int} (hf : 0 < fuel) :
    call_with O qa P true fuel inv tps tenv [.ADTV N.elem tps' [k, .IntV n]] =
      .Ok (.BoolV (decide (0 ≤ n))) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
  obtain ⟨-, -, helem⟩ := hP
  rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  by_cases hn : 0 ≤ n
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_lt.2 hn]
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_le.1 hn]

open Classical in
/-- The truth of the invariant on an `Elem` is well-founded, whatever its multiplicity. -/
theorem inv_elem_wf {inv bi : Id} (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    (tps tps' : List Ty) (tenv : List TypeBinding) (k : Value) (n : Int) :
    O.WF (.invariant_holds P inv tps tenv (.ADTV N.elem tps' [k, .IntV n])) :=
  Oracle.WF.leaf fun qa qa' => by
    simp only [Oracle.rhsWith]
    have key : ∀ (qa : Question → Bool) (fuel : Int) (r : Value), ((decide (call_with O qa P true
        fuel inv tps tenv [.ADTV N.elem tps' [k, .IntV n]] = .Ok r)) &&
          (value_holds_with O qa P r)) = true ↔
        0 < fuel ∧ r = .BoolV (decide (0 ≤ n)) ∧ 0 ≤ n := by
      intro qa fuel r
      by_cases hf : 0 < fuel
      · rw [inv_elem_fuel qa hP hS hN tps tps' tenv k n hf]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Result.Ok.injEq, hf, true_and]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨rfl, by simpa [value_holds_with] using h⟩
        · rintro ⟨rfl, h⟩
          exact ⟨rfl, by simpa [value_holds_with] using h⟩
      · unfold call_with
        rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        simp [hf]
    simp only [key]

/-- The fields of an `Elem` that are typed. -/
theorem elem_fields (hO : O.Sound) {env : Env} {x y : Id} {T : Ty} {vs : List Value}
    (d : O.Det (.params_have_types P env vs [.Param x T, .Param y .IntegerType]) true) :
    ∃ v n, vs = [v, .IntV n] := by
  match vs, d with
  | [], d => cases Oracle.Det.functional _ _ _ d (Oracle.Det.leaf (β := false) fun _ _ => rfl)
  | [v], d =>
    have h := d.rhs Oracle.consistent_detAnswer
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    have w := (Oracle.Det.leaf (O := O) (q := .params_have_types P (env_bind env x v) []
      [.Param y .IntegerType]) (β := false) fun _ _ => rfl).agree Oracle.consistent_detAnswer
    rw [w] at h
    cases h.2
  | v :: w :: rest, d =>
    have h := hO.det d
    simp only [Oracle.answer] at h
    rw [hO.params_have_types _ _ _ _ d.wf, Bool.and_eq_true] at h
    have h2 := h.2
    have hw : O.WF (.params_have_types P (env_bind env x v) (w :: rest) [.Param y .IntegerType]) :=
      Oracle.WF.params_cons (by wf_leaf) (by cases rest <;> wf_leaf)
    rw [hO.params_have_types _ _ _ _ hw, Bool.and_eq_true] at h2
    obtain ⟨h2, h3⟩ := h2
    have hr : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h3; cases h3
    subst hr
    rw [hO.has_type _ _ _ _ (by wf_leaf)] at h2
    cases w <;> simp [prim_has_type] at h2 ⊢

/-- A value of such a type is a value of `A`. -/
theorem under_has_type (hO : O.Sound) (hT : O.Answered) {tys : List TypeBinding}
    {A : Ty} {tys' : List TypeBinding} {B : Ty} (h : Under N tys A tys' B) :
    ∀ {v : Value}, O.has_type P (.Env tys' []) v B = true →
      O.has_type P (.Env tys []) v A = true := by
  induction h with
  | base => exact id
  | step _ ih =>
    intro v hv
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) hv)] at hv
    simp only [bind_types, env_types, lookup_type] at hv
    exact ih hv

/-- A value of a datatype is a constructor. -/
theorem adt_of_typed (hO : O.Sound) (hT : O.Answered) {env : Env} {t : Value}
    {s : Id} {args : List Ty} (h : O.has_type P env t (.ADTType s args) = true) :
    ∃ c tps vs, t = .ADTV c tps vs := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h
  cases t <;> simp at h ⊢

open Classical in
/-- What a value of the encoder's datatype of trees is: a constructor of the encoder, whose
subtrees are of the datatype, whose element is of `A` and whose multiplicity is zero or more. -/
theorem typed_step (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    {inv bi : Id} (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    {tys : List TypeBinding} {A : Ty} {t : Value} {tys' : List TypeBinding} {B : Ty}
    {bs : List Binding} (hu : Under N tys A tys' B)
    (h : O.has_type P (.Env tys' bs) t (.ADTType N.bag [B]) = true) :
    (t = .ADTV N.leaf (erase_all (O.resolve_all tys' [B])) []) ∨
    (∃ v n, t = .ADTV N.elem (erase_all (O.resolve_all tys' [B])) [v, .IntV n] ∧ O.has_type P (.Env tys []) v A = true ∧ 0 ≤ n) ∨
    ∃ op a b bs1 bs2, t = .ADTV N.node (erase_all (O.resolve_all tys' [B])) [.IntV op, a, b] ∧
      O.has_type P (.Env (bind_types [N.T] [B] tys') bs1) a
        (.ADTType N.bag [.TypeParameter N.T]) = true ∧
      O.has_type P (.Env (bind_types [N.T] [B] tys') bs2) b
        (.ADTType N.bag [.TypeParameter N.T]) = true := by
  obtain ⟨c, tps, vs, rfl⟩ := adt_of_typed hO hT h
  have hSo := hT.so hO
  have params : ∀ {env x T ps v vs}, O.params_have_types P env (v :: vs) (.Param x T :: ps) = true →
      O.has_type P env v T = true ∧ O.params_have_types P (env_bind env x v) vs ps = true := by
    intro env x T ps v vs hp
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hp)] at hp
    simpa using hp
  have none : ∀ {env v vs}, O.params_have_types P env (v :: vs) [] ≠ true := by
    intro env v vs hp
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hp)] at hp
    simp at hp
  have some : ∀ {env p ps}, O.params_have_types P env [] (p :: ps) ≠ true := by
    intro env p ps hp
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hp)] at hp
    simp at hp
  have int : ∀ {env v}, O.has_type P env v .IntegerType = true → ∃ n, v = .IntV n := by
    intro env v hv
    rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) hv)] at hv
    cases v <;> simp [prim_has_type] at hv ⊢
  have tparam : ∀ {bs v}, O.has_type P (.Env (bind_types [N.T] [B] tys') bs) v
      (.TypeParameter N.T) = true → O.has_type P (.Env tys []) v A = true := by
    intro bs v hv
    rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) hv)] at hv
    simp only [bind_types, env_types, lookup_type] at hv
    exact under_has_type hO hT hu hv
  rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h
  cases P with
  | Program fs cs ss is eqs ft =>
  have hP' := hP
  have hS' := hS
  obtain ⟨-, hnode, helem⟩ := hP'
  obtain ⟨-, hsort, hleaf⟩ := hS'
  simp only [hsort, env_types] at h
  split at h
  · next k s2 fields hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, htp⟩, hps, hi⟩ := h
    have htp := of_decide_eq_true htp
    subst hs htp
    rcases hC c k fields hc with rfl | rfl | rfl
    · rw [hnode] at hc
      cases hc
      match vs, hps with
      | [v1, v2, v3], hps =>
        obtain ⟨h1, hps⟩ := params hps
        obtain ⟨h2, hps⟩ := params hps
        obtain ⟨h3, -⟩ := params hps
        obtain ⟨op, rfl⟩ := int h1
        exact .inr (.inr ⟨op, v2, v3, _, _, rfl, h2, h3⟩)
      | [], hps => exact absurd hps some
      | [_], hps => exact absurd (params hps).2 some
      | [_, _], hps => exact absurd (params (params hps).2).2 some
      | _ :: _ :: _ :: _ :: _, hps => exact absurd (params (params (params hps).2).2).2 none
    · rw [helem] at hc
      cases hc
      match vs, hps with
      | [v1, v2], hps =>
        obtain ⟨h1, hps⟩ := params hps
        obtain ⟨h2, -⟩ := params hps
        obtain ⟨n, rfl⟩ := int h2
        refine .inr (.inl ⟨v1, n, rfl, tparam h1, ?_⟩)
        rw [hSo.invariant_holds _ _ _ _ _ (hT.wf (q := .invariant_holds _ _ _ _ _) hi)] at hi
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hi
        obtain ⟨fuel, r, hr, hv⟩ := hi
        have e := inv_elem (O := O) O.answer hP hS hN [B] (erase_all (O.resolve_all tys' [B])) tys' v1 n
        rw [call_with_answer'] at e
        have e' := Inox.Bridge.call_det hO (by rw [hr]; nofun) (by rw [e]; nofun)
        rw [hr, e] at e'
        cases e'
        simpa [value_holds] using hv
      | [], hps => exact absurd hps some
      | [_], hps => exact absurd (params hps).2 some
      | _ :: _ :: _ :: _, hps => exact absurd (params (params hps).2).2 none
    · rw [hleaf] at hc
      cases hc
      match vs, hps with
      | [], _ => exact .inl rfl
      | _ :: _, hps => exact absurd hps none
  · simp at h

/-- A value of the encoder's datatype of trees, of the elements of the type `A`, is a tree of the
values of `A`. -/
theorem tree_of_typed (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    {inv bi : Id} (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    {tys : List TypeBinding} {A : Ty} (t : Value) {tys' : List TypeBinding} {B : Ty}
    {bs : List Binding} (hu : Under N tys A tys' B)
    (h : O.has_type P (.Env tys' bs) t (.ADTType N.bag [B]) = true) :
    Tree N (fun v => O.has_type P (.Env tys []) v A = true) t := by
  rcases typed_step hO hT hN hP hS hC hu h with
    rfl | ⟨v, n, rfl, hv, hn⟩ | ⟨op, a, b, _, _, rfl, h1, h2⟩
  · exact .leaf _
  · exact .elem _ v n hv hn
  · exact .node _ op a b (tree_of_typed hO hT hN hP hS hC a (.step hu) h1)
      (tree_of_typed hO hT hN hP hS hC b (.step hu) h2)
termination_by sizeOf t

/-- The type arguments and the multiplicities of such a value are those of a tree of the type. -/
theorem treeOf_of_typed (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    {inv bi : Id} (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    {tys : List TypeBinding} {A T0 : Ty} (hR : erase_all (O.resolve_all tys [A]) = [T0])
    (t : Value) {tys' : List TypeBinding} {B : Ty} {bs : List Binding} (hu : Under N tys A tys' B)
    (h : O.has_type P (.Env tys' bs) t (.ADTType N.bag [B]) = true) : TreeOf N T0 t := by
  have hs := typed_step hO hT hN hP hS hC hu h
  rw [under_resolve_all hO hu, hR] at hs
  rcases hs with rfl | ⟨v, n, rfl, hv, hn⟩ | ⟨op, a, b, _, _, rfl, h1, h2⟩
  · exact .leaf
  · exact .elem v n hn
  · exact .node op (treeOf_of_typed hO hT hN hP hS hC hR a (.step hu) h1)
      (treeOf_of_typed hO hT hN hP hS hC hR b (.step hu) h2)
termination_by sizeOf t

end

/-! ## The encodings of canonical bags -/

/-- The encoding of the entries `xs` at the type of the elements `T0`. -/
def encodeEntries (N : Names) (T0 : Ty) : List BagEntry → Value
  | [] => .ADTV N.leaf [T0] []
  | .BagEntry v n :: rest =>
    .ADTV N.node [T0] [.IntV 0, .ADTV N.elem [T0] [v, .IntV n], encodeEntries N T0 rest]

/-- The encoding of the bag of the entries `xs`: the bag of their tree. -/
def encodeBag (N : Names) (T0 : Ty) (xs : List BagEntry) : Value :=
  .ADTV N.wrap [T0] [encodeEntries N T0 xs]

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Value → Value → Prop}
  {E : Value → Value → Bool}

/-- The encoding of entries is a tree of the type. -/
theorem treeOf_entries (N : Names) (T0 : Ty) : ∀ {xs : List BagEntry},
    (∀ y n, BagEntry.BagEntry y n ∈ xs → 0 ≤ n) → TreeOf N T0 (encodeEntries N T0 xs)
  | [], _ => .leaf
  | .BagEntry x n :: _, h => .node 0 (.elem x n (h x n List.mem_cons_self))
      (treeOf_entries N T0 fun y m hy => h y m (List.mem_cons_of_mem _ hy))

/-- Entries of the same multiplicities, whose elements `R` relates. -/
inductive EntriesRel (R : Value → Value → Prop) : List BagEntry → List BagEntry → Prop where
  | nil : EntriesRel R [] []
  | cons {x x' : Value} (n : Int) {xs xs' : List BagEntry} (h : R x x')
      (hr : EntriesRel R xs xs') : EntriesRel R (.BagEntry x n :: xs) (.BagEntry x' n :: xs')

/-- Each canonical bag has an encoding. -/
theorem enc_entries (hE : KeyEq O Ps (Dom R) E) (hR : KeyRel O P R E) (T0 : Ty)
    {xs xs' : List BagEntry} (h : EntriesRel R xs xs') (hxs : Canon E (Dom R) xs) :
    Enc O P N R E xs (encodeEntries N T0 xs') := by
  induction h with
  | nil => exact enc_empty [T0]
  | @cons x x' n rest rest' hx _ ih =>
    obtain ⟨hK, _, h0, hrest⟩ := hxs
    obtain ⟨⟨_, _, sh⟩, hd⟩ := ih hrest
    refine ⟨⟨_, _, .node [T0] 0 _ _ _ _ _ _ (.elem [T0] x' n ⟨x, hx⟩) sh⟩, fun w w' hw => ?_⟩
    obtain ⟨d1, h1⟩ := mult_elem (N := N) hR hx hw n [T0]
    obtain ⟨d2, h2⟩ := hd w w' hw
    have hm := Mult.node [T0] 0 _ _ w' d1 d2 _ _ h1 h2
    refine ⟨max d1 d2 + 1, ?_⟩
    simp only [encodeEntries, mult]
    by_cases hxw : E x w = true
    · have hr : mult E rest w = 0 := by rw [← mult_congr hE hrest hK ⟨w', hw⟩ hxw]; exact h0
      simpa [combine, hxw, hr] using hm
    · simpa [combine, hxw] using hm

theorem encodeEntries_ctor (T0 : Ty) (xs : List BagEntry) :
    ∃ c args, encodeEntries N T0 xs = .ADTV c [T0] args ∧ (c = N.node ∨ c = N.elem ∨ c = N.leaf) := by
  cases xs with
  | nil => exact ⟨_, _, rfl, .inr (.inr rfl)⟩
  | cons e rest => cases e; exact ⟨_, _, rfl, .inl rfl⟩

end

/-! ## The typing of trees and bags is well-founded -/

section
variable {O : Oracle} {P : Program} {N : Names} {inv bi : Id}

/-- The invariant of the encoder's datatype holds of a `Node`, of a `Leaf` and of an `Elem` of a
multiplicity that is not negative. -/
theorem inv_call (qa : Question → Bool) (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P) (tps : List Ty)
    (tenv : List TypeBinding) {v : Value}
    (hv : (∃ tv args, v = .ADTV N.node tv args) ∨ (∃ tv, v = .ADTV N.leaf tv []) ∨
      ∃ tv k n, v = .ADTV N.elem tv [k, .IntV n] ∧ 0 ≤ n) :
    call_with O qa P true 1 inv tps tenv [v] = .Ok (.BoolV true) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
  obtain ⟨-, -, helem⟩ := hP
  rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  rcases hv with ⟨tv, args, rfl⟩ | ⟨tv, rfl⟩ | ⟨tv, k, n, rfl, hn⟩
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, hN.node_elem.symm]
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, hN.elem_leaf]
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field, hN.key_value,
      arith_le, arith_lt, Int.not_lt.2 hn]

open Classical in
theorem inv_det (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    (tps : List Ty) (tenv : List TypeBinding) {v : Value}
    (hv : (∃ tv args, v = .ADTV N.node tv args) ∨ (∃ tv, v = .ADTV N.leaf tv []) ∨
      ∃ tv k n, v = .ADTV N.elem tv [k, .IntV n] ∧ 0 ≤ n) :
    O.Det (.invariant_holds P inv tps tenv v) true :=
  Oracle.Det.step fun qa _ => by
    simp only [Oracle.rhsWith]
    exact decide_eq_true ⟨1, .BoolV true, by
      simp [inv_call (O := O) _ hN hP hS tps tenv hv, value_holds_with]⟩

theorem inv_holds (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    (tps : List Ty) (tenv : List TypeBinding) {v : Value}
    (hv : (∃ tv args, v = .ADTV N.node tv args) ∨ (∃ tv, v = .ADTV N.leaf tv []) ∨
      ∃ tv k n, v = .ADTV N.elem tv [k, .IntV n] ∧ 0 ≤ n) :
    O.invariant_holds P inv tps tenv v = true :=
  hO.det (inv_det hN hP hS tps tenv hv)

end

section
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {E : Value → Value → Bool}

/-- The typing of the values of the datatype of trees is well-founded, where that of the elements
is. -/
theorem tree_wf (hO : O.Sound) (hN : N.Distinct) {inv bi : Id} (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hC : OnlyTrees N P) {tys : List TypeBinding} {A : Ty}
    {n : Nat} (hA : ∀ v, sizeOf v < n → O.WF (.has_type P (.Env tys []) v A)) (t : Value)
    (ht : sizeOf t ≤ n)
    {tys' : List TypeBinding} {B : Ty} (bs : List Binding) (hu : Under N tys A tys' B) :
    O.WF (.has_type P (.Env tys' bs) t (.ADTType N.bag [B])) := by
  cases t
  case ADTV c tps vs =>
    have size : ∀ v ∈ vs, sizeOf v < sizeOf (Value.ADTV c tps vs) := fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp only [Value.ADTV.sizeOf_spec]
      omega
    have el : ∀ v ∈ vs, ∀ bs, O.WF (.has_type P (.Env (bind_types [N.T] [B] tys') bs) v
        (.TypeParameter N.T)) := fun v hv bs => by
      obtain ⟨β, d⟩ := hA v (Nat.lt_of_lt_of_le (size v hv) ht)
      exact ⟨β, Oracle.Det.tparam (env := .Env (bind_types [N.T] [B] tys') bs) (y := N.T)
        (by simp [env_types, bind_types, lookup_type]) (under_det hu d)⟩
    have sub : ∀ v ∈ vs, ∀ bs, O.WF (.has_type P (.Env (bind_types [N.T] [B] tys') bs) v
        (.ADTType N.bag [.TypeParameter N.T])) := fun v hv bs =>
      tree_wf hO hN hP hS hC hA v (Nat.le_trans (Nat.le_of_lt (size v hv)) ht) bs (.step hu)
    have hN' := hN
    have hP0 := hP
    have hS0 := hS
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hnode, helem⟩ := hP
    obtain ⟨-, hsort, hleaf⟩ := hS
    refine wf_adt fun c1 s2 fields s3 tparams inv' eqf hc hs hss _ => ?_
    rw [hsort] at hs
    cases hs
    subst hss
    rcases hC c c1 fields hc with rfl | rfl | rfl
    · rw [hnode] at hc
      cases hc
      have hw : O.WF (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types [N.T] [B] (env_types (.Env tys' bs))) []) vs
          [.Param N.op .IntegerType, .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
            .Param N.right (.ADTType N.bag [.TypeParameter N.T])]) := by
        match vs, sub with
        | [], _ => wf_leaf
        | [_], _ => exact Oracle.WF.params_cons (by wf_leaf) (by wf_leaf)
        | [_, v2], sub =>
          exact Oracle.WF.params_cons (by wf_leaf)
            (Oracle.WF.params_cons (sub v2 (by simp) _) (by wf_leaf))
        | _ :: v2 :: v3 :: rest, sub =>
          exact Oracle.WF.params_cons (by wf_leaf) (Oracle.WF.params_cons (sub v2 (by simp) _)
            (Oracle.WF.params_cons (sub v3 (by simp) _) (by cases rest <;> wf_leaf)))
      obtain ⟨β, d⟩ := hw
      exact ⟨β, d, fun _ f hf => by cases hf; exact ⟨_, inv_det hN hP0 hS0 _ _ (.inl ⟨_, _, rfl⟩)⟩⟩
    · rw [helem] at hc
      cases hc
      have hw : O.WF (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types [N.T] [B] (env_types (.Env tys' bs))) []) vs
          [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]) := by
        match vs, el with
        | [], _ => wf_leaf
        | [v1], el => exact Oracle.WF.params_cons (el v1 (by simp) _) (by wf_leaf)
        | v1 :: _ :: rest, el =>
          exact Oracle.WF.params_cons (el v1 (by simp) _)
            (Oracle.WF.params_cons (by wf_leaf) (by cases rest <;> wf_leaf))
      obtain ⟨β, d⟩ := hw
      refine ⟨β, d, fun hβ f hf => ?_⟩
      cases hf
      subst hβ
      obtain ⟨v, n, rfl⟩ : ∃ v n, vs = [v, .IntV n] := elem_fields hO d
      exact inv_elem_wf hN hP0 hS0 _ _ _ v n
    · rw [hleaf] at hc
      cases hc
      have hw : O.WF (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types [N.T] [B] (env_types (.Env tys' bs))) []) vs []) := by
        cases vs <;> wf_leaf
      obtain ⟨β, d⟩ := hw
      refine ⟨β, d, fun hβ f hf => ?_⟩
      cases hf
      subst hβ
      cases vs with
      | nil => exact ⟨_, inv_det hN hP0 hS0 _ _ (.inr (.inl ⟨_, rfl⟩))⟩
      | cons v rest =>
        have := Oracle.Det.functional _ _ _ d (Oracle.Det.leaf (β := false) fun _ _ => rfl)
        cases this
  all_goals wf_leaf
termination_by sizeOf t

/-- The datatype of bags has the encoder's constructor only. -/
def OnlyWrap (N : Names) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c k fs, lookup_ctor cs c = .Ok (.Constructor k N.wbag fs) →
      c = N.wrap

/-- The typing of the values of the datatype of bags is well-founded, where that of the elements
is. -/
theorem wrap_wf (hO : O.Sound) (hN : N.Distinct) {inv bi eq : Id} (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hC : OnlyTrees N P) (hW : HasWrap N eq P) (hCw : OnlyWrap N P)
    {tys : List TypeBinding} {A : Ty} (v : Value)
    (hA : ∀ w, sizeOf w < sizeOf v → O.WF (.has_type P (.Env tys []) w A)) (bs : List Binding) :
    O.WF (.has_type P (.Env tys bs) v (.ADTType N.wbag [A])) := by
  cases v
  case ADTV c tps vs =>
    have tr := fun t (ht : t ∈ vs) => tree_wf hO hN hP hS hC hA t (by
      have := List.sizeOf_lt_of_mem ht
      simp only [Value.ADTV.sizeOf_spec]
      omega) [] (.step .base)
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨hwrap, hwbag⟩ := hW
    refine wf_adt fun c1 s2 fields s3 tparams inv' eqf hc hs hss _ => ?_
    rw [hwbag] at hs
    cases hs
    subst hss
    obtain rfl := hCw c c1 fields hc
    rw [hwrap] at hc
    cases hc
    have hw : O.WF (.params_have_types (.Program fs cs ss is eqs ft)
        (.Env (bind_types [N.T] [A] (env_types (.Env tys bs))) []) vs
        [.Param N.tree (.ADTType N.bag [.TypeParameter N.T])]) := by
      match vs, tr with
      | [], _ => wf_leaf
      | t :: rest, tr => exact Oracle.WF.params_cons (tr t (by simp)) (by cases rest <;> wf_leaf)
    obtain ⟨β, d⟩ := hw
    exact ⟨β, d, fun _ f hf => by cases hf⟩
  all_goals wf_leaf

open Classical in
/-- A value of the datatype of bags is the bag of a tree of the elements. -/
theorem wrap_of_typed (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    {inv bi eq : Id} (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    (hW : HasWrap N eq P) (hCw : OnlyWrap N P) {tys : List TypeBinding} {A : Ty} {v : Value}
    {bs : List Binding} (h : O.has_type P (.Env tys bs) v (.ADTType N.wbag [A]) = true) :
    ∃ c args, v = .ADTV N.wrap (erase_all (O.resolve_all tys [A]))
        [.ADTV c (erase_all (O.resolve_all tys [A])) args] ∧
      (c = N.node ∨ c = N.elem ∨ c = N.leaf) ∧
      Tree N (fun v => O.has_type P (.Env tys []) v A = true)
        (.ADTV c (erase_all (O.resolve_all tys [A])) args) ∧
      ∀ T0, erase_all (O.resolve_all tys [A]) = [T0] →
        TreeOf N T0 (.ADTV c (erase_all (O.resolve_all tys [A])) args) := by
  obtain ⟨c, tps, vs, rfl⟩ := adt_of_typed hO hT h
  have hSo := hT.so hO
  rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h
  have hP0 := hP
  have hS0 := hS
  have hC0 := hC
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨hwrap, hwbag⟩ := hW
  simp only [hwbag, env_types] at h
  split at h
  · next k s2 fields hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, htp⟩, hps, -⟩ := h
    have htp := of_decide_eq_true htp
    subst hs htp
    obtain rfl := hCw c k fields hc
    rw [hwrap] at hc
    cases hc
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hps)] at hps
    cases vs with
    | nil => simp at hps
    | cons t rest =>
    simp only [Bool.and_eq_true] at hps
    obtain ⟨ht, hr⟩ := hps
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hr)] at hr
    cases rest with
    | cons _ _ => simp at hr
    | nil =>
    have hu : Under N tys A (bind_types [N.T] [A] tys) (.TypeParameter N.T) := .step .base
    have tr := tree_of_typed hO hT hN hP0 hS0 hC0 t hu ht
    have hs := typed_step hO hT hN hP0 hS0 hC0 hu ht
    rw [under_resolve_all hO hu] at hs
    have to := fun T0 h0 => treeOf_of_typed (T0 := T0) hO hT hN hP0 hS0 hC0 h0 t hu ht
    rcases hs with rfl | ⟨v, n, rfl, -, -⟩ | ⟨op, a, b, _, _, rfl, -, -⟩
    · exact ⟨_, _, rfl, .inr (.inr rfl), tr, to⟩
    · exact ⟨_, _, rfl, .inr (.inl rfl), tr, to⟩
    · exact ⟨_, _, rfl, .inl rfl, tr, to⟩
  · simp at h

/-! ## The encodings of canonical bags are of the datatype -/

/-- The encoding of entries of the type `A`, of the values of `T0`, is of the datatype of trees. -/
theorem has_type_entries (hO : O.Sound) (hN : N.Distinct) {inv bi : Id} (hP : HasBags N P)
    (hS : HasSort N inv bi P) {tys : List TypeBinding} {A T0 : Ty}
    (hR : erase_all (O.resolve_all tys [A]) = [T0]) :
    ∀ {xs : List BagEntry}, (∀ y n, BagEntry.BagEntry y n ∈ xs → 0 < n) →
      KeysOf (fun v => O.Det (.has_type P (.Env tys []) v A) true) xs →
      ∀ {tys' : List TypeBinding} {B : Ty}, Under N tys A tys' B → ∀ bs : List Binding,
      O.Det (.has_type P (.Env tys' bs) (encodeEntries N T0 xs) (.ADTType N.bag [B])) true
  | [], _, _, tys', B, hu, bs => by
    have he : erase_all (O.resolve_all tys' [B]) = [T0] := by rw [under_resolve_all hO hu, hR]
    have hinvd := inv_det (O := O) hN hP hS [B] tys'
      (v := .ADTV N.leaf [T0] []) (.inr (.inl ⟨_, rfl⟩))
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hsort, hleaf⟩ := hS
    rw [encodeEntries]
    exact Oracle.Det.adt hleaf hsort he Oracle.Det.params_nil (fun f hf => by cases hf; exact hinvd)
  | .BagEntry x n :: rest, hpos, hk, tys', B, hu, bs => by
    have hn := hpos x n List.mem_cons_self
    have he : erase_all (O.resolve_all tys' [B]) = [T0] := by rw [under_resolve_all hO hu, hR]
    have he' : erase_all (O.resolve_all (bind_types [N.T] [B] tys') [.TypeParameter N.T]) = [T0] := by
      rw [under_resolve_all hO hu.step, hR]
    have hinvd := inv_det (O := O) hN hP hS [B] tys'
      (v := encodeEntries N T0 (.BagEntry x n :: rest)) (.inl ⟨_, _, rfl⟩)
    have hinve := inv_det (O := O) hN hP hS [.TypeParameter N.T] (bind_types [N.T] [B] tys')
      (v := .ADTV N.elem [T0] [x, .IntV n]) (.inr (.inr ⟨_, _, _, rfl, Int.le_of_lt hn⟩))
    have hx := under_det hu.step.step (hk x n List.mem_cons_self)
    have hr := has_type_entries hO hN hP hS hR
      (fun y m hy => hpos y m (List.mem_cons_of_mem _ hy))
      (fun y m hy => hk y m (List.mem_cons_of_mem _ hy)) hu.step
      [.Binding N.left (.ADTV N.elem [T0] [x, .IntV n]), .Binding N.op (.IntV 0)]
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hnode, helem⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    rw [encodeEntries] at hinvd ⊢
    have hel : O.Det (.has_type (.Program fs cs ss is eqs ft)
        (.Env (bind_types [N.T] [B] tys') [.Binding N.op (.IntV 0)])
        (.ADTV N.elem [T0] [x, .IntV n]) (.ADTType N.bag [.TypeParameter N.T])) true :=
      Oracle.Det.adt helem hsort he'
        (Oracle.Det.params_cons hx (Oracle.Det.params_cons Oracle.Det.int Oracle.Det.params_nil))
        (fun f hf => by cases hf; exact hinve)
    exact Oracle.Det.adt hnode hsort he
      (Oracle.Det.params_cons Oracle.Det.int (Oracle.Det.params_cons hel
        (Oracle.Det.params_cons hr Oracle.Det.params_nil)))
      (fun f hf => by cases hf; exact hinvd)

/-- A tree of the type `T0`, of elements of the type `A`, of the values of `T0`, is of the datatype
of trees. -/
theorem has_type_tree (hO : O.Sound) (hN : N.Distinct) {inv bi : Id} (hP : HasBags N P)
    (hS : HasSort N inv bi P) {tys : List TypeBinding} {A T0 : Ty}
    (hR : erase_all (O.resolve_all tys [A]) = [T0]) {t : Value} (ht : TreeOf N T0 t) :
    ∀ {d : Nat} {ks : List Value},
      Shape N (fun v => O.Det (.has_type P (.Env tys []) v A) true) t d ks →
      ∀ {tys' : List TypeBinding} {B : Ty}, Under N tys A tys' B → ∀ bs : List Binding,
      O.Det (.has_type P (.Env tys' bs) t (.ADTType N.bag [B])) true := by
  have he : ∀ {tys' B}, Under N tys A tys' B → erase_all (O.resolve_all tys' [B]) = [T0] :=
    fun hu => by rw [under_resolve_all hO hu, hR]
  have hP0 := hP
  have hS0 := hS
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨-, hnode, helem⟩ := hP
  obtain ⟨-, hsort, hleaf⟩ := hS
  induction ht with
  | leaf =>
    intro d ks _ tys' B hu bs
    exact Oracle.Det.adt hleaf hsort (he hu) Oracle.Det.params_nil
      (fun f hf => by cases hf; exact inv_det hN hP0 hS0 _ _ (.inr (.inl ⟨_, rfl⟩)))
  | elem v n hn =>
    intro d ks sh tys' B hu bs
    have hv : O.Det (.has_type (.Program fs cs ss is eqs ft) (.Env tys []) v A) true := by
      generalize e : Value.ADTV N.elem [T0] [v, .IntV n] = w at sh
      cases sh with
      | leaf => exact absurd (Value.ADTV.inj e).1 hN.elem_leaf
      | elem _ _ _ hk => cases e; exact hk
      | node => exact absurd (Value.ADTV.inj e).1.symm hN.node_elem
    exact Oracle.Det.adt helem hsort (he hu)
      (Oracle.Det.params_cons (under_det hu.step hv)
        (Oracle.Det.params_cons Oracle.Det.int Oracle.Det.params_nil))
      (fun f hf => by
        cases hf; exact inv_det hN hP0 hS0 _ _ (.inr (.inr ⟨_, _, _, rfl, hn⟩)))
  | @node op a b _ _ iha ihb =>
    intro d ks sh tys' B hu bs
    have hab : ∃ d1 ks1 d2 ks2, Shape N (fun v => O.Det (.has_type (.Program fs cs ss is eqs ft)
        (.Env tys []) v A) true) a d1 ks1 ∧ Shape N (fun v => O.Det (.has_type
        (.Program fs cs ss is eqs ft) (.Env tys []) v A) true) b d2 ks2 := by
      generalize e : Value.ADTV N.node [T0] [.IntV op, a, b] = w at sh
      cases sh with
      | leaf => exact absurd (Value.ADTV.inj e).1 hN.node_leaf
      | elem => exact absurd (Value.ADTV.inj e).1 hN.node_elem
      | node _ _ _ _ _ _ _ _ h1 h2 => cases e; exact ⟨_, _, _, _, h1, h2⟩
    obtain ⟨_, _, _, _, h1, h2⟩ := hab
    exact Oracle.Det.adt hnode hsort (he hu)
      (Oracle.Det.params_cons Oracle.Det.int (Oracle.Det.params_cons (iha h1 hu.step _)
        (Oracle.Det.params_cons (ihb h2 hu.step _) Oracle.Det.params_nil)))
      (fun f hf => by cases hf; exact inv_det hN hP0 hS0 _ _ (.inl ⟨_, _, rfl⟩))

/-- The bag of such a tree is of the encoder's bags. -/
theorem has_type_wrap (hO : O.Sound) (hN : N.Distinct) {inv bi eq : Id} (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) {tys : List TypeBinding} {A T0 : Ty}
    (hR : erase_all (O.resolve_all tys [A]) = [T0]) {t : Value} (ht : TreeOf N T0 t) {d : Nat}
    {ks : List Value} (hk : Shape N (fun v => O.Det (.has_type P (.Env tys []) v A) true) t d ks)
    (bs : List Binding) :
    O.Det (.has_type P (.Env tys bs) (.ADTV N.wrap [T0] [t]) (.ADTType N.wbag [A])) true := by
  have ht := has_type_tree hO hN hP hS hR ht hk (Under.step .base) []
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨hwrap, hwbag⟩ := hW
  exact Oracle.Det.adt hwrap hwbag hR (Oracle.Det.params_cons ht Oracle.Det.params_nil)
    (fun f hf => by cases hf)

/-- The encodings of the bags are of the encoder's bags. -/
theorem has_type_bag (hO : O.Sound) (hN : N.Distinct) {inv bi eq : Id} (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) {tys : List TypeBinding} {A T0 : Ty}
    (hR : erase_all (O.resolve_all tys [A]) = [T0]) {xs : List BagEntry}
    (hxs : ∀ y n, BagEntry.BagEntry y n ∈ xs → 0 < n)
    (hk : KeysOf (fun v => O.Det (.has_type P (.Env tys []) v A) true) xs) (bs : List Binding) :
    O.Det (.has_type P (.Env tys bs) (encodeBag N T0 xs) (.ADTType N.wbag [A])) true := by
  have ht := has_type_entries hO hN hP hS hR hxs hk (Under.step .base) []
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨hwrap, hwbag⟩ := hW
  exact Oracle.Det.adt hwrap hwbag hR (Oracle.Det.params_cons ht Oracle.Det.params_nil)
    (fun f hf => by cases hf)

/-! ## The bags of the semantics -/

theorem bag_size {x : Value} {n : Int} {xs : List BagEntry} (b : Ty)
    (h : BagEntry.BagEntry x n ∈ xs) : sizeOf x < sizeOf (Value.BagV b xs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [BagEntry.BagEntry.sizeOf_spec, Value.BagV.sizeOf_spec] at this ⊢
  omega

theorem bag_entries_wf {env : Env} {A : Ty} : ∀ {xs : List BagEntry},
    (∀ x n, BagEntry.BagEntry x n ∈ xs → O.WF (.has_type P env x A)) →
    O.WF (.bag_has_type P env xs A)
  | [], _ => by wf_leaf
  | .BagEntry x n :: xs, hA => by
    have h1 := hA x n List.mem_cons_self
    have h2 := bag_entries_wf fun y m h => hA y m (List.mem_cons_of_mem _ h)
    wf_of [h1, h2]

theorem bag_entries_iff (hO : O.Sound) {env : Env} {A : Ty} : ∀ {xs : List BagEntry},
    (∀ x n, BagEntry.BagEntry x n ∈ xs → O.WF (.has_type P env x A)) →
    (O.bag_has_type P env xs A = true ↔
      ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type P env x A = true)
  | [], hA => by rw [hO.bag_has_type _ _ _ _ (bag_entries_wf hA)]; simp
  | .BagEntry x n :: xs, hA => by
    rw [hO.bag_has_type _ _ _ _ (bag_entries_wf hA)]
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      bag_entries_iff hO fun y m h => hA y m (List.mem_cons_of_mem _ h), List.mem_cons,
      BagEntry.BagEntry.injEq]
    constructor
    · rintro ⟨h1, h⟩ x' n' (⟨rfl, rfl⟩ | hm)
      · exact h1
      · exact h x' n' hm
    · exact fun h => ⟨h x n (.inl ⟨rfl, rfl⟩), fun x' n' hm => h x' n' (.inr hm)⟩

/-- The typing of the bags of the elements of a type is well-founded, where that of the elements
is. -/
theorem bag_wf {env : Env} {A : Ty} {v : Value}
    (hA : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x A)) :
    O.WF (.has_type P env v (.BagType A)) := by
  cases v
  case BagV b xs =>
    have w := bag_entries_wf fun x n h => hA x (bag_size b h)
    wf_of [w]
  all_goals wf_leaf

/-- The values of a type of bags. -/
theorem bag_iff (hO : O.Sound) {env : Env} {A : Ty} {v : Value}
    (hA : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x A)) :
    O.has_type P env v (.BagType A) = true ↔ ∃ b xs, v = .BagV b xs ∧
      erase b = erase (O.resolve (env_types env) A) ∧
      (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type P env x A = true) ∧
      ∃ fuel, distinct_values O P fuel (bag_elems xs) = .Ok true := by
  rw [hO.has_type _ _ _ _ (bag_wf hA)]
  constructor
  · intro h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      bag_entries_iff hO fun x n h => hA x (bag_size _ h)] at h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨b, xs, rfl, h⟩
    simpa only [Bool.and_eq_true, decide_eq_true_eq,
      bag_entries_iff hO fun x n h => hA x (bag_size _ h)] using h

/-- The bags of distinct values of a type are of the type of bags of it. -/
theorem bag_det (hO : O.Sound) {env : Env} {A b : Ty} {xs : List BagEntry}
    (hb : erase b = erase (O.resolve (env_types env) A))
    (hx : ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.Det (.has_type P env x A) true)
    (hd : ∃ fuel, distinct_values O P fuel (bag_elems xs) = .Ok true) :
    O.Det (.has_type P env (.BagV b xs) (.BagType A)) true := by
  have hw := fun x n h => (⟨_, (hx x n h).2⟩ : O.WF (.has_type P env x A))
  have w := bag_entries_wf hw
  have w' : O.WF (.has_type P env (.BagV b xs) (.BagType A)) := by wf_of [w]
  refine hO.det_true w' ?_
  simp only [Oracle.answer]
  rw [hO.has_type _ _ _ _ w']
  simp only [Bool.and_eq_true, decide_eq_true_eq, bag_entries_iff hO hw]
  exact ⟨hb, fun x n h => ⟨(hx x n h).1, hO.det (hx x n h).2⟩, hd⟩

end

/-! ## The bags of a solution are canonical -/

section Canonical
variable {O : Oracle} {P : Program} {K : Value → Prop} {E : Value → Value → Bool}

theorem mult_zero_of_contains (hO : O.Sound) (hE : KeyEq O P K E) {fuel : Int} {x : Value} (hx : K x) :
    ∀ {xs : List BagEntry}, (∀ y n, BagEntry.BagEntry y n ∈ xs → K y) →
      O.set_contains P fuel (bag_elems xs) x = .Ok false → mult E xs x = 0
  | [], _, _ => rfl
  | .BagEntry y n :: rest, hk, h => by
    have hy := hk y n List.mem_cons_self
    rw [hO.set_contains] at h
    rcases (hE.eq y x hy hx).le fuel with e | e <;> simp only [bag_elems, e] at h
    · cases h
    by_cases hyx : E y x = true
    · simp [hyx] at h
    · simp only [hyx, Bool.false_eq_true, ↓reduceDIte] at h
      simp only [mult, hyx, Bool.false_eq_true, ↓reduceIte]
      exact mult_zero_of_contains hO hE hx (fun z m hz => hk z m (List.mem_cons_of_mem _ hz)) h

theorem keys_of_bag_has_type (hO : O.Sound) (hT : O.Answered) {env : Env}
    {T : Ty} (hK : ∀ v, O.has_type P env v T = true → K v) :
    ∀ {xs : List BagEntry}, O.bag_has_type P env xs T = true →
      ∀ y n, BagEntry.BagEntry y n ∈ xs → K y
  | [], _, _, _, hm => by cases hm
  | .BagEntry x m :: rest, h, y, n, hm => by
    rw [(hT.so hO).bag_has_type _ _ _ _ (hT.wf (q := .bag_has_type _ _ _ _) h)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with he | he
    · cases he; exact hK _ h.1.2
    · exact keys_of_bag_has_type hO hT hK h.2 y n he

/-- The entries of a bag of its type are canonical: of elements of `K`, distinct, and with
positive multiplicities. -/
theorem canon_of_typed (hO : O.Sound) (hT : O.Answered) (hE : KeyEq O P K E)
    {fuel : Int} {env : Env} {T : Ty} (hK : ∀ v, O.has_type P env v T = true → K v)
    (hnc : ∀ v, K v → contains_function v = false) :
    ∀ {xs : List BagEntry}, O.bag_has_type P env xs T = true →
      distinct_values O P fuel (bag_elems xs) = .Ok true → Canon E K xs
  | [], _, _ => trivial
  | .BagEntry x n :: rest, h, hd => by
    have hks := keys_of_bag_has_type hO hT hK h
    rw [(hT.so hO).bag_has_type _ _ _ _ (hT.wf (q := .bag_has_type _ _ _ _) h)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hx := hK _ h.1.2
    simp only [bag_elems] at hd
    rw [distinct_values, dite_eq_right (by simp [hnc _ hx])] at hd
    split at hd
    · next c hc =>
      split at hd
      · cases hd
      · next hcf =>
        have hc' : c = false := by simpa using hcf
        subst hc'
        refine ⟨hx, h.1.1, ?_, canon_of_typed hO hT hE hK hnc h.2 hd⟩
        rw [Inox.without_functions_eq fun y hy =>
          let ⟨m, hm⟩ := Inox.mem_bag_elems hy; hnc y (hks y m (List.mem_cons_of_mem _ hm))] at hc
        exact mult_zero_of_contains hO hE hx
          (fun y m hy => hks y m (List.mem_cons_of_mem _ hy)) hc
    · cases hd
    · cases hd

end Canonical

end Inox.Bags
