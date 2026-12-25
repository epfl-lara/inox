/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
public import Inox.ClosedTyping
import all Inox.Semantics

@[expose] public section


/-!
# The typing of values depends only on what their type resolves to

A type `T` is `Fixed` in a program where the typing of values at any type that an environment
resolves to `T` is determined, and is that at `T`. Types of sets, maps, tuples and bags of such types
are such types, and so are those of the encoder's bags in the encoded program (`fixed_wrap`), whose
datatype has an invariant.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps

/-- The typing of values of a size below `n` at a type that an environment makes `T0` is determined,
and is that at `T0`. -/
def Fixed (O : Oracle) (Q : Program) (T0 : Ty) (n : Nat) : Prop :=
  ∀ tenv vars T v, sizeOf v < n → O.resolve tenv T = T0 →
    O.Det (.has_type Q (.Env tenv vars) v T) (O.has_type Q (.Env [] []) v T0)

section
variable {O : Oracle} {Q : Program}

theorem lookup_size : ∀ {tenv uenv : List TypeBinding} {a b : Id} {u : Ty},
    lookup_type tenv a = some (.TypeBinding b u uenv) → sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding c w wenv :: rest, uenv, a, b, u, h => by
    simp only [lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_size h
      simp only [List.cons.sizeOf_spec]
      omega

/-- `Fixed` of a type that is no type parameter, given the types that resolve to it other than type
parameters. -/
theorem fixed_of (hO : O.Sound) {T0 : Ty} (h0 : ∀ a, T0 ≠ .TypeParameter a)
    {n : Nat} (h : ∀ tenv vars T v, sizeOf v < n → (∀ a, T ≠ .TypeParameter a) → O.resolve tenv T = T0 →
      O.WF (.has_type Q (.Env tenv vars) v T) ∧
        O.has_type Q (.Env tenv vars) v T = O.has_type Q (.Env [] []) v T0) : Fixed O Q T0 n := by
  have go : ∀ m tenv vars T v, sizeOf v < n → sizeOf tenv < m → O.resolve tenv T = T0 →
      O.Det (.has_type Q (.Env tenv vars) v T) (O.has_type Q (.Env [] []) v T0) := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro tenv vars T v hv hn hr
      by_cases hT : ∃ a, T = .TypeParameter a
      · obtain ⟨a, rfl⟩ := hT
        rw [hO.resolve] at hr
        simp only at hr
        split at hr
        · next y u uenv hl =>
          exact .tparam hl (ih uenv [] u v hv (by have := lookup_size hl; omega) hr)
        · exact absurd hr.symm (h0 a)
      · obtain ⟨hw, he⟩ := h tenv vars T v hv (fun a ha => hT ⟨a, ha⟩) hr
        exact he ▸ hO.det_answer hw
  exact fun tenv vars T v hv => go (sizeOf tenv + 1) tenv vars T v hv (Nat.lt_succ_self _)

theorem Fixed.mono {T0 : Ty} {n m : Nat} (h : Fixed O Q T0 n) (hm : m ≤ n) : Fixed O Q T0 m :=
  fun tenv vars T v hv => h tenv vars T v (Nat.lt_of_lt_of_le hv hm)

theorem Fixed.wf {T0 : Ty} {n : Nat} (h : Fixed O Q T0 n) {tenv : List TypeBinding} {T : Ty}
    (hr : O.resolve tenv T = T0) (vars : List Binding) {v : Value} (hv : sizeOf v < n) :
    O.WF (.has_type Q (.Env tenv vars) v T) := ⟨_, h tenv vars T v hv hr⟩

theorem Fixed.same (hO : O.Sound) {T0 : Ty} {n : Nat} (h : Fixed O Q T0 n) {tenv : List TypeBinding}
    {T : Ty} (hr : O.resolve tenv T = T0) (vars : List Binding) {v : Value} (hv : sizeOf v < n) :
    O.has_type Q (.Env tenv vars) v T = O.has_type Q (.Env [] []) v T0 :=
  hO.det (h tenv vars T v hv hr)

theorem Fixed.nil_wf (hO : O.Sound) {T0 : Ty} {n : Nat} (h : Fixed O Q T0 n) (vars : List Binding)
    {v : Value} (hv : sizeOf v < n) : O.WF (.has_type Q (.Env [] vars) v T0) :=
  h.wf (Inox.Bridge.resolve_empty hO T0) vars hv

/-- The typing of the values smaller than one of a size up to `n`. -/
theorem Fixed.sub {T0 : Ty} {n : Nat} (h : Fixed O Q T0 n) {tenv : List TypeBinding} {T : Ty}
    (hr : O.resolve tenv T = T0) (vars : List Binding) {v : Value} (hv : sizeOf v < n + 1) :
    ∀ x, sizeOf x < sizeOf v → O.WF (.has_type Q (.Env tenv vars) x T) :=
  fun _ hx => h.wf hr vars (by omega)

theorem fixed_set (hO : O.Sound) {A : Ty} {n : Nat} (hA : Fixed O Q A n) :
    Fixed O Q (.SetType A) (n + 1) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hv hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next U =>
    rw [hO.resolve] at hr
    simp only [Ty.SetType.injEq] at hr
    have r0 := Inox.Bridge.resolve_empty hO A
    refine ⟨set_wf (hA.sub hr vars hv), Bool.eq_iff_iff.2 ?_⟩
    rw [set_iff hO (hA.sub hr vars hv), set_iff hO (hA.sub r0 [] hv)]
    simp only [env_types, hr, r0]
    refine exists_congr fun b => exists_congr fun xs => and_congr_right fun e =>
      and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun x hx => ?_
    subst e
    rw [hA.same hO hr vars (by have := set_size b hx; omega)]

theorem fixed_map (hO : O.Sound) {A B : Ty} {n : Nat} (hA : Fixed O Q A n) (hB : Fixed O Q B n) :
    Fixed O Q (.MapType A B) (n + 1) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hv hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next U V =>
    rw [hO.resolve] at hr
    simp only [Ty.MapType.injEq] at hr
    have r0 := Inox.Bridge.resolve_empty hO A
    have r1 := Inox.Bridge.resolve_empty hO B
    refine ⟨map_wf (hA.sub hr.1 vars hv) (hB.sub hr.2 vars hv), Bool.eq_iff_iff.2 ?_⟩
    rw [map_iff hO (hA.sub hr.1 vars hv) (hB.sub hr.2 vars hv),
      map_iff hO (hA.sub r0 [] hv) (hB.sub r1 [] hv)]
    simp only [env_types, hr, r0, r1]
    refine exists_congr fun kt => exists_congr fun vt => exists_congr fun xs => exists_congr fun d =>
      and_congr_right fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
    subst e
    rw [hB.same hO hr.2 vars (by have := default_size d xs kt vt; omega)]
    refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun k w =>
      forall_congr' fun h => ?_
    have := map_size (d := d) kt vt h
    rw [hA.same hO hr.1 vars (by omega), hB.same hO hr.2 vars (by omega)]

theorem fixed_bag (hO : O.Sound) {A : Ty} {n : Nat} (hA : Fixed O Q A n) :
    Fixed O Q (.BagType A) (n + 1) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hv hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next U =>
    rw [hO.resolve] at hr
    simp only [Ty.BagType.injEq] at hr
    have r0 := Inox.Bridge.resolve_empty hO A
    refine ⟨bag_wf (hA.sub hr vars hv), Bool.eq_iff_iff.2 ?_⟩
    rw [bag_iff hO (hA.sub hr vars hv), bag_iff hO (hA.sub r0 [] hv)]
    simp only [env_types, hr, r0]
    refine exists_congr fun b => exists_congr fun xs => and_congr_right fun e =>
      and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun x m =>
        forall_congr' fun hx => ?_
    subst e
    rw [hA.same hO hr vars (by have := bag_size b hx; omega)]

end

section
variable {O : Oracle} {P : Program} {N : Names} {inv bi eq : Id}

/-- A tree that is of the datatype of trees where its elements are of `A` is also of it where they
are of `A2`, where the values of `A` are and both resolve to the same type. -/
theorem tree_move (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    {tys tys2 : List TypeBinding} {A A2 : Ty} (hr : O.resolve tys A = O.resolve tys2 A2)
    {n : Nat} (hA : ∀ v, sizeOf v < n → O.has_type P (.Env tys []) v A = true → O.Det (.has_type P (.Env tys2 []) v A2) true)
    (t : Value) (hn : sizeOf t ≤ n) {tys' : List TypeBinding} {B : Ty} {bs : List Binding} (hu : Under N tys A tys' B)
    (h : O.has_type P (.Env tys' bs) t (.ADTType N.bag [B]) = true)
    {tys2' : List TypeBinding} {B2 : Ty} (bs2 : List Binding) (hu2 : Under N tys2 A2 tys2' B2) :
    O.Det (.has_type P (.Env tys2' bs2) t (.ADTType N.bag [B2])) true := by
  have he : erase_all (O.resolve_all tys' [B]) = erase_all (O.resolve_all tys2' [B2]) := by
    rw [under_resolve_all hO hu, under_resolve_all hO hu2]
    simp only [hO.resolve_all, hr]
  rcases typed_step hO hT hN hP hS hC hu h with
    rfl | ⟨v, m, rfl, hv, hm⟩ | ⟨op, a, b, bs1, bs3, rfl, h1, h2⟩
  · have hinvd := inv_det (O := O) hN hP hS [B2] tys2'
      (v := .ADTV N.leaf (erase_all (O.resolve_all tys' [B])) []) (.inr (.inl ⟨_, rfl⟩))
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hsort, hleaf⟩ := hS
    exact Oracle.Det.adt hleaf hsort he.symm Oracle.Det.params_nil
      (fun f hf => by cases hf; exact hinvd)
  · have hinvd := inv_det (O := O) hN hP hS [B2] tys2'
      (v := .ADTV N.elem (erase_all (O.resolve_all tys' [B])) [v, .IntV m])
      (.inr (.inr ⟨_, _, _, rfl, hm⟩))
    have hx := under_det hu2.step (hA v (Nat.lt_of_lt_of_le (by simp; omega) hn) hv)
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, -, helem⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    exact Oracle.Det.adt helem hsort he.symm
      (Oracle.Det.params_cons hx (Oracle.Det.params_cons Oracle.Det.int Oracle.Det.params_nil))
      (fun f hf => by cases hf; exact hinvd)
  · have hinvd := inv_det (O := O) hN hP hS [B2] tys2'
      (v := .ADTV N.node (erase_all (O.resolve_all tys' [B])) [.IntV op, a, b]) (.inl ⟨_, _, rfl⟩)
    have d1 := tree_move hO hT hN hP hS hC hr hA a (Nat.le_trans (by simp; omega) hn)
      hu.step h1 [.Binding N.op (.IntV op)] hu2.step
    have d2 := tree_move hO hT hN hP hS hC hr hA b (Nat.le_trans (by simp; omega) hn)
      hu.step h2
      [.Binding N.left a, .Binding N.op (.IntV op)] hu2.step
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hnode, -⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    exact Oracle.Det.adt hnode hsort he.symm
      (Oracle.Det.params_cons Oracle.Det.int (Oracle.Det.params_cons d1
        (Oracle.Det.params_cons d2 Oracle.Det.params_nil)))
      (fun f hf => by cases hf; exact hinvd)
termination_by sizeOf t

open Classical in
/-- `tree_move` for the encoder's bags. -/
theorem wrap_move (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P) (hW : HasWrap N eq P)
    (hCw : OnlyWrap N P) {tys tys2 : List TypeBinding} {A A2 : Ty}
    (hr : O.resolve tys A = O.resolve tys2 A2) {n : Nat} (hA : ∀ v, sizeOf v < n →
      O.has_type P (.Env tys []) v A = true → O.Det (.has_type P (.Env tys2 []) v A2) true)
    {v : Value} (hv : sizeOf v < n + 1) {bs : List Binding}
    (h : O.has_type P (.Env tys bs) v (.ADTType N.wbag [A]) = true) (bs2 : List Binding) :
    O.Det (.has_type P (.Env tys2 bs2) v (.ADTType N.wbag [A2])) true := by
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
    obtain ⟨ht, hr'⟩ := hps
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hr')] at hr'
    cases rest with
    | cons _ _ => simp at hr'
    | nil =>
    have d := tree_move hO hT hN hP0 hS0 hC0 hr hA t (by simp at hv; omega) (.step .base) ht []
      (.step .base)
    exact Oracle.Det.adt hwrap hwbag (by simp only [env_types, hO.resolve_all, hr])
      (Oracle.Det.params_cons d Oracle.Det.params_nil) (fun f hf => by cases hf)
  · simp at h

/-- The type of the encoder's bags of a type whose typing depends only on what it resolves to. -/
theorem fixed_wrap (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P) (hW : HasWrap N eq P)
    (hCw : OnlyWrap N P) {A : Ty} {n : Nat} (hA : Fixed O P A n) :
    Fixed O P (.ADTType N.wbag [A]) (n + 1) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hv hT' hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT' _)
  · next s args =>
    rw [hO.resolve] at hr
    simp only [Ty.ADTType.injEq] at hr
    obtain ⟨rfl, hr⟩ := hr
    cases args with
    | nil => rw [hO.resolve_all] at hr; cases hr
    | cons U rest =>
    cases rest with
    | cons _ _ => rw [hO.resolve_all] at hr; dsimp only at hr; rw [hO.resolve_all] at hr; simp at hr
    | nil =>
    rw [hO.resolve_all] at hr
    simp only [List.cons.injEq] at hr
    obtain ⟨hr, -⟩ := hr
    have e : O.resolve tenv U = O.resolve [] A := by rw [hr, Inox.Bridge.resolve_empty hO]
    have w := wrap_wf hO hN hP hS hC hW hCw v (hA.sub hr [] hv) vars
    refine ⟨w, Bool.eq_iff_iff.2 ⟨fun h => hO.det (wrap_move hO hT hN hP hS hC hW hCw e
      (fun v hs hv => ?_) hv h []), fun h => hO.det (wrap_move hO hT hN hP hS hC hW hCw e.symm
      (fun v hs hv => ?_) hv h vars)⟩⟩
    · exact hO.det_true (hA.nil_wf hO [] hs) ((hA.same hO hr [] hs).symm.trans hv)
    · exact hO.det_true (hA.wf hr [] hs) ((hA.same hO hr [] hs).trans hv)

end

section
variable {O : Oracle} {Q : Program}

theorem fixed_tuple_nil (hO : O.Sound) (n : Nat) : Fixed O Q (.TupleType []) n := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v _ hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next Us =>
    cases Us with
    | cons _ _ => rw [hO.resolve] at hr; dsimp only at hr; rw [hO.resolve_all] at hr; simp at hr
    | nil =>
      exact ⟨(nil_typed hO _ _ _).1, by
        rw [Bool.eq_iff_iff, (nil_typed hO _ _ _).2, (nil_typed hO _ _ _).2]⟩

theorem fixed_tuple_cons (hO : O.Sound) {A : Ty} {As : List Ty} {n : Nat} (hA : Fixed O Q A n)
    (hr' : Fixed O Q (.TupleType As) n) : Fixed O Q (.TupleType (A :: As)) (n + 1) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hv hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next Us =>
    cases Us with
    | nil => rw [hO.resolve] at hr; dsimp only at hr; rw [hO.resolve_all] at hr; simp at hr
    | cons U Us =>
      rw [hO.resolve] at hr
      dsimp only at hr
      rw [hO.resolve_all] at hr
      simp only [Ty.TupleType.injEq, List.cons.injEq] at hr
      have hr2 : O.resolve tenv (.TupleType Us) = .TupleType As := by
        rw [hO.resolve]; dsimp only; rw [hr.2]
      have r0 := Inox.Bridge.resolve_empty hO
      refine ⟨tuple_wf hO (hA.sub hr.1 vars hv) (hr'.sub hr2 vars hv), Bool.eq_iff_iff.2 ?_⟩
      rw [tuple_iff hO (hA.sub hr.1 vars hv) (hr'.sub hr2 vars hv),
        tuple_iff hO (hA.sub (r0 _) [] hv) (hr'.sub (r0 _) [] hv)]
      refine exists_congr fun u => exists_congr fun us => and_congr_right fun e => ?_
      subst e
      have := tuple_size (v := u) (vs := us)
      rw [hA.same hO hr.1 vars (by omega), hr'.same hO hr2 vars (by omega)]

end

end Inox.Encoded
