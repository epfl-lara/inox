/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Encoded
import Inox.Simplified

/-!
# The encodings of the bags of a solution

A bag of the semantics, as its operations build it (`Canon`), has an encoding in the encoder's
datatype: the `Node`s of the operation `0` of the `Elem` of each entry, ending with a `Leaf`
(`encodeEntries`). It encodes the bag (`enc_entries`) and relates to it (`rel_entries`), so that a
solution of an input with bags gives values of the variables of its encoding.
-/

namespace Inox.Bags

open Inox.Semantics

/-- The encoding of the entries `xs` at the type of the elements `T0`. -/
def encodeEntries (N : Names) (T0 : Ty) : List BagEntry → Value
  | [] => .ADTV N.leaf [T0] []
  | .BagEntry v n :: rest =>
    .ADTV N.node [T0] [.IntV 0, .ADTV N.elem [T0] [v, .IntV n], encodeEntries N T0 rest]

/-- The encoding of the bag of the entries `xs`: the bag of their tree. -/
def encodeBag (N : Names) (T0 : Ty) (xs : List BagEntry) : Value :=
  .ADTV N.wrap [T0] [encodeEntries N T0 xs]

section
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {E : Value → Value → Bool}

theorem enc_entries (hE : KeyEq O P K E) (T0 : Ty) :
    ∀ {xs : List BagEntry}, Canon E K xs → Enc O P N K E xs (encodeEntries N T0 xs)
  | [], _ => enc_empty [T0]
  | .BagEntry x n :: rest, ⟨hx, _, h0, hrest⟩ => by
    obtain ⟨⟨_, _, sh⟩, d, hd⟩ := enc_entries hE T0 hrest
    refine ⟨⟨_, _, .node [T0] 0 _ _ _ _ _ _ (.elem [T0] x n hx) sh⟩, max 0 d + 1, fun w hw => ?_⟩
    have h1 := Mult.elem (O := O) (P := P) (N := N) [T0] x w n (E x w) (fun fuel => hE.eq fuel x w hx hw)
    have hm := Mult.node [T0] 0 _ _ w 0 d _ _ h1 (hd w hw)
    simp only [encodeEntries, mult]
    by_cases hxw : E x w = true
    · have hr : mult E rest w = 0 := by rw [← mult_congr hE hrest hx hw hxw]; exact h0
      simpa [combine, hxw, hr] using hm
    · simpa [combine, hxw] using hm

theorem encodeEntries_ctor (T0 : Ty) (xs : List BagEntry) :
    ∃ c args, encodeEntries N T0 xs = .ADTV c [T0] args ∧ (c = N.node ∨ c = N.elem ∨ c = N.leaf) := by
  cases xs with
  | nil => exact ⟨_, _, rfl, .inr (.inr rfl)⟩
  | cons e rest => cases e; exact ⟨_, _, rfl, .inl rfl⟩

/-- A bag of the semantics relates to its encoding. -/
theorem rel_entries (hE : KeyEq O P K E) {T0 : Ty} {Ko : Value → Prop} {S : Inox.Encoded.Sig}
    (t : Ty) {xs : List BagEntry} (hxs : Canon E K xs) :
    Inox.Encoded.Rel O P N K E T0 Ko S .bag (.BagV t xs) (encodeBag N T0 xs) := by
  obtain ⟨c, args, he, hc⟩ := encodeEntries_ctor (N := N) T0 xs
  have henc := enc_entries (O := O) (P := P) (N := N) hE T0 hxs
  rw [encodeBag, he]
  rw [he] at henc
  exact .bag t xs c args hxs henc hc

end

/-! ## The encodings are of the encoder's datatype -/

section Typed
variable {O : Oracle} {P : Program} {N : Names} {inv bi eq : Id}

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

/-- The types that the type parameter of the encoder's datatype stands for, in the environments
of types where the fields of the encodings are typed: `T0` at the top, and the type parameter
bound to the one before it below. -/
inductive Chain (N : Names) (T0 : Ty) : List TypeBinding → Ty → Prop where
  | base : Chain N T0 [] T0
  | step {tenv : List TypeBinding} {A : Ty} (h : Chain N T0 tenv A) :
      Chain N T0 (bind_types [N.T] [A] tenv) (.TypeParameter N.T)

theorem chain_resolve (hO : O.Sound) {T0 : Ty} :
    ∀ {tenv : List TypeBinding} {A : Ty}, Chain N T0 tenv A →
      O.resolve tenv A = O.resolve [] T0
  | _, _, .base => rfl
  | _, _, .step h => by
    rw [hO.resolve]
    simp only [bind_types, lookup_type, dite_true]
    exact chain_resolve hO h

/-- The values of `T0` are of the types of the chain, whatever the values of the variables. -/
theorem chain_det {T0 : Ty} {β : Bool} {v : Value}
    (hT0 : ∀ bs, O.Det (.has_type P (.Env [] bs) v T0) β) :
    ∀ {tenv : List TypeBinding} {A : Ty}, Chain N T0 tenv A → ∀ bs,
      O.Det (.has_type P (.Env tenv bs) v A) β
  | _, _, .base, bs => hT0 bs
  | _, _, .step h, _ =>
    Oracle.Det.tparam (y := N.T) (by simp [env_types, bind_types, lookup_type]) (chain_det hT0 h [])

theorem chain_wf {T0 : Ty} (hW0 : ∀ bs v, O.WF (.has_type P (.Env [] bs) v T0)) :
    ∀ {tenv : List TypeBinding} {A : Ty}, Chain N T0 tenv A → ∀ bs v,
      O.WF (.has_type P (.Env tenv bs) v A)
  | _, _, .base, bs, v => hW0 bs v
  | _, _, .step h, _, v =>
    let ⟨_, d⟩ := chain_wf hW0 h [] v
    ⟨_, Oracle.Det.tparam (y := N.T) (by simp [env_types, bind_types, lookup_type]) d⟩

theorem chain_has_type (hO : O.Sound) {T0 : Ty}
    (hW0 : ∀ bs v, O.WF (.has_type P (.Env [] bs) v T0))
    (hT0 : ∀ bs v, O.has_type P (.Env [] bs) v T0 = O.has_type P (.Env [] []) v T0) :
    ∀ {tenv : List TypeBinding} {A : Ty}, Chain N T0 tenv A → ∀ bs v,
      O.has_type P (.Env tenv bs) v A = O.has_type P (.Env [] []) v T0
  | _, _, .base, bs, v => hT0 bs v
  | _, _, .step h, bs, v => by
    rw [hO.has_type _ _ _ _ (chain_wf hW0 (.step h) bs v)]
    simp only [env_types, bind_types, lookup_type, dite_true]
    exact chain_has_type hO hW0 hT0 h [] v

end Typed

section Typed2
variable {O : Oracle} {P : Program} {N : Names} {inv bi eq : Id} {K : Value → Prop}
  {E : Value → Value → Bool} {T0 : Ty}

theorem chain_erase (hO : O.Sound) (hR : erase_all (O.resolve_all [] [T0]) = [T0])
    {tenv : List TypeBinding} {A : Ty} (h : Chain N T0 tenv A) :
    erase_all (O.resolve_all tenv [A]) = [T0] := by
  rw [hO.resolve_all] at hR ⊢
  simp only [hO.resolve_all] at hR ⊢
  rw [chain_resolve hO h]
  exact hR

theorem has_type_elem (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hR : erase_all (O.resolve_all [] [T0]) = [T0]) {k : Value}
    {n : Int} (hk : ∀ bs, O.Det (.has_type P (.Env [] bs) k T0) true) (hn : 0 ≤ n)
    {tenv : List TypeBinding} {A : Ty} (hc : Chain N T0 tenv A) (bs : List Binding) :
    O.Det (.has_type P (.Env tenv bs) (.ADTV N.elem [T0] [k, .IntV n]) (.ADTType N.bag [A]))
      true := by
  have he := chain_erase hO hR hc
  have hinvd := inv_det (O := O) hN hP hS [A] tenv
    (v := .ADTV N.elem [T0] [k, .IntV n]) (.inr (.inr ⟨_, _, _, rfl, hn⟩))
  have hkA := chain_det hk (Chain.step hc) []
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨-, -, helem⟩ := hP
  obtain ⟨-, hsort, -⟩ := hS
  exact Oracle.Det.adt helem hsort he
    (Oracle.Det.params_cons hkA (Oracle.Det.params_cons Oracle.Det.int Oracle.Det.params_nil))
    (fun f hf => by cases hf; exact hinvd)

theorem has_type_entries (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hR : erase_all (O.resolve_all [] [T0]) = [T0])
    (hK : ∀ v, K v → ∀ bs, O.Det (.has_type P (.Env [] bs) v T0) true) :
    ∀ {xs : List BagEntry}, Canon E K xs → ∀ {tenv : List TypeBinding} {A : Ty},
      Chain N T0 tenv A → ∀ bs : List Binding,
      O.Det (.has_type P (.Env tenv bs) (encodeEntries N T0 xs) (.ADTType N.bag [A])) true
  | [], _, tenv, A, hc, bs => by
    have he := chain_erase hO hR hc
    have hinvd := inv_det (O := O) hN hP hS [A] tenv
      (v := .ADTV N.leaf [T0] []) (.inr (.inl ⟨_, rfl⟩))
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hsort, hleaf⟩ := hS
    rw [encodeEntries]
    exact Oracle.Det.adt hleaf hsort he Oracle.Det.params_nil (fun f hf => by cases hf; exact hinvd)
  | .BagEntry x n :: rest, ⟨hx, hn, _, hrest⟩, tenv, A, hc, bs => by
    have he := chain_erase hO hR hc
    have hinvd := inv_det (O := O) hN hP hS [A] tenv
      (v := encodeEntries N T0 (.BagEntry x n :: rest)) (.inl ⟨_, _, rfl⟩)
    have hel := has_type_elem hO hN hP hS hR (hK x hx) (Int.le_of_lt hn) (Chain.step hc)
      [.Binding N.op (.IntV 0)]
    have hr := has_type_entries hO hN hP hS hR hK hrest (Chain.step hc)
      [.Binding N.left (.ADTV N.elem [T0] [x, .IntV n]), .Binding N.op (.IntV 0)]
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hnode, -⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    rw [encodeEntries] at hinvd ⊢
    exact Oracle.Det.adt hnode hsort he
      (Oracle.Det.params_cons Oracle.Det.int (Oracle.Det.params_cons hel
        (Oracle.Det.params_cons hr Oracle.Det.params_nil)))
      (fun f hf => by cases hf; exact hinvd)

/-- The encodings of the bags are of the encoder's bags. -/
theorem has_type_bag (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hR : erase_all (O.resolve_all [] [T0]) = [T0])
    (hK : ∀ v, K v → ∀ bs, O.Det (.has_type P (.Env [] bs) v T0) true) {xs : List BagEntry}
    (hxs : Canon E K xs) {tenv : List TypeBinding} {A : Ty} (hc : Chain N T0 tenv A)
    (bs : List Binding) :
    O.Det (.has_type P (.Env tenv bs) (encodeBag N T0 xs) (.ADTType N.wbag [A])) true := by
  have he := chain_erase hO hR hc
  have ht := has_type_entries hO hN hP hS hR hK hxs (Chain.step hc) []
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨hwrap, hwbag⟩ := hW
  exact Oracle.Det.adt hwrap hwbag he (Oracle.Det.params_cons ht Oracle.Det.params_nil)
    (fun f hf => by cases hf)

/-- The encodings are of the encoder's datatype as `OfTy` types values. -/
theorem ofTy_entries {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : HasBags N (.Program fns cs ss is eqm ft)) (hS : HasSort N inv bi (.Program fns cs ss is eqm ft))
    (hE0 : erase_all [T0] = [T0]) (hK : ∀ v, K v → Inox.Simplified.OfTy cs ss T0 v) :
    ∀ {xs : List BagEntry}, Canon E K xs →
      Inox.Simplified.OfTy cs ss (.ADTType N.bag [T0]) (encodeEntries N T0 xs)
  | [], _ => by
    obtain ⟨-, hsort, hleaf⟩ := hS
    exact .adt hleaf hsort rfl (by simp [Inox.Simplified.substParams]; exact .nil) hE0
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩ => by
    have hr := ofTy_entries hP hS hE0 hK hrest
    obtain ⟨-, hnode, helem⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    refine .adt hnode hsort rfl ?_ hE0
    simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, Inox.Simplified.substTys,
      List.zip, List.zipWith, List.lookup, beq_self_eq_true, Option.getD_some]
    refine .cons (.int 0) (.cons ?_ (.cons hr .nil))
    refine .adt helem hsort rfl ?_ hE0
    simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, List.zip, List.zipWith,
      List.lookup, beq_self_eq_true, Option.getD_some]
    exact .cons (hK x hx) (.cons (.int n) .nil)

/-- The encodings of the bags are of the encoder's bags as `OfTy` types values. -/
theorem ofTy_bag {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : HasBags N (.Program fns cs ss is eqm ft)) (hS : HasSort N inv bi (.Program fns cs ss is eqm ft))
    (hW : HasWrap N eq (.Program fns cs ss is eqm ft))
    (hE0 : erase_all [T0] = [T0]) (hK : ∀ v, K v → Inox.Simplified.OfTy cs ss T0 v)
    {xs : List BagEntry} (hxs : Canon E K xs) :
    Inox.Simplified.OfTy cs ss (.ADTType N.wbag [T0]) (encodeBag N T0 xs) := by
  have ht := ofTy_entries hP hS hE0 hK hxs
  obtain ⟨hwrap, hwbag⟩ := hW
  refine .adt hwrap hwbag rfl ?_ hE0
  simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, Inox.Simplified.substTys,
    List.zip, List.zipWith, List.lookup, beq_self_eq_true, Option.getD_some]
  exact .cons ht .nil

end Typed2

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
    simp only [bag_elems, hE.eq _ y x hy hx] at h
    by_cases hyx : E y x = true
    · simp [hyx] at h
    · simp only [hyx, Bool.false_eq_true, ↓reduceDIte] at h
      simp only [mult, hyx, Bool.false_eq_true, ↓reduceIte]
      exact mult_zero_of_contains hO hE hx (fun z m hz => hk z m (List.mem_cons_of_mem _ hz)) h

theorem keys_of_bag_has_type (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {env : Env}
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
theorem canon_of_typed (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') (hE : KeyEq O P K E)
    {fuel : Int} {env : Env} {T : Ty} (hK : ∀ v, O.has_type P env v T = true → K v)
    (hnc : ∀ v, K v → has_closure v = false) :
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
        exact mult_zero_of_contains hO hE hx
          (fun y m hy => hks y m (List.mem_cons_of_mem _ hy)) hc
    · cases hd
    · cases hd

end Canonical

end Inox.Bags
