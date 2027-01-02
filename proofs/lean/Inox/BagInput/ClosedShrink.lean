/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.ClosedEnc
public import Inox.EncodesSubst
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# Encodings at types of elements without type parameters

An encoding at the types of elements of the coverage (`teOf C`) of an expression whose annotations have no type
parameters, to an encoding whose annotations have none, is one at the types of elements without type parameters
(`teC C`, `Encodes.teC`): each type of elements that the encoding reads is an annotation of the expression or of its
encoding, or the type of the same elements as one, and the signature reads the types of elements of its refinements
and one-way parameters only at finite tables, which `teOf C` isn't.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded

/-! ## Erasures -/

mutual
theorem noTP_erase_eq : ∀ t : Ty, noTP (erase t) = noTP t
  | .TupleType ts => by simp only [erase, noTP, noTPs_erase_all_eq ts]
  | .ADTType _ ts => by simp only [erase, noTP, noTPs_erase_all_eq ts]
  | .SetType t => by simp only [erase, noTP, noTP_erase_eq t]
  | .BagType t => by simp only [erase, noTP, noTP_erase_eq t]
  | .RefinementType _ t _ => by simp only [erase, noTP, noTP_erase_eq t]
  | .MapType k v => by simp only [erase, noTP, noTP_erase_eq k, noTP_erase_eq v]
  | .FunctionType ts t => by simp only [erase, noTP, noTPs_erase_all_eq ts, noTP_erase_eq t]
  | .PiType ps t => by simp only [erase, noTP, noTPs_erase_params_eq ps, noTP_erase_eq t]
  | .SigmaType ps t => by
    simp only [erase, noTP, noTPs_append_types_eq, noTPs_erase_params_eq ps, noTPs, noTP_erase_eq t, Bool.and_true]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by simp only [erase]
theorem noTPs_erase_all_eq : ∀ ts : List Ty, noTPs (erase_all ts) = noTPs ts
  | [] => by simp only [erase_all]
  | t :: ts => by simp only [erase_all, noTPs, noTP_erase_eq t, noTPs_erase_all_eq ts]
theorem noTPs_erase_params_eq : ∀ ps : List Param, noTPs (erase_params ps) = noTPPs ps
  | [] => by simp only [erase_params, noTPs, noTPPs]
  | .Param _ t :: ps => by simp only [erase_params, noTPs, noTPPs, noTP_erase_eq t, noTPs_erase_params_eq ps]
theorem noTPs_append_types_eq : ∀ ts us : List Ty, noTPs (append_types ts us) = (noTPs ts && noTPs us)
  | [], us => by simp only [append_types, noTPs, Bool.true_and]
  | t :: ts, us => by simp only [append_types, noTPs, noTPs_append_types_eq ts us, Bool.and_assoc]
end

theorem noTPs_list_append : ∀ ts us : List Ty, noTPs (ts ++ us) = (noTPs ts && noTPs us)
  | [], us => by simp only [List.nil_append, noTPs, Bool.true_and]
  | t :: ts, us => by simp only [List.cons_append, noTPs, noTPs_list_append ts us, Bool.and_assoc]

theorem noTPs_param_types_eq : ∀ ps : List Param, noTPs (param_types ps) = noTPPs ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [param_types, noTPs, noTPPs, noTPs_param_types_eq ps]

theorem noTPs_of_any {ts : List Ty} (h : ts.any (fun t => !noTP t) = false) : ∀ t ∈ ts, noTP t = true := by
  intro t ht
  have := List.any_eq_false.1 h t ht
  simpa using this

theorem refines_noTP {T A : Ty} (h : Refines T A) : noTP T = noTP A := by
  induction h with
  | refl => rfl
  | refine _ ih => simp only [noTP, ih]
  | tupleCons _ _ ih ihr => simp only [noTP, noTPs] at ihr ⊢; rw [ih, ihr]
  | bag _ ih | set _ ih => simp only [noTP, ih]
  | map _ _ ihk ih => simp only [noTP, ihk, ih]
  | adt _ ih => simp only [noTP] at ih ⊢; exact ih
  | fn _ _ ih ihr => simp only [noTP] at ih ⊢; rw [ih, ihr]
  | pi _ _ ih ihr => simp only [noTP] at ih ⊢; rw [ih, ihr, noTPs_param_types_eq]
  | sigma _ ih =>
    simp only [noTP] at ih ⊢
    rw [ih, noTPs_append_types_eq, noTPs_param_types_eq]; simp [noTPs]

/-! ## The types of elements without type parameters -/

/-- The types of elements of the coverage without type parameters. -/
def teC (C : Inox.Input.Coverage) (i : Nat) (T : Ty) : Prop := teOf C i T ∧ noTP T = true

theorem teOf_noTP {C : Inox.Input.Coverage} {i : Nat} {T : Ty} (h : teOf C i T) : noTP T = noTP (elemsAt C i) := by
  rw [← h.1, noTP_erase_eq]

theorem le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by simp at h
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_of_mem h; simp only [List.sum_cons]; omega

/-- The types of elements of the coverage are no finite table: they have one at each element. -/
theorem teOf_ne_list {C : Inox.Input.Coverage} (hel : elemsOk C.plain = true) (L : List (Nat × Ty)) :
    teOf C ≠ fun i T => (i, T) ∈ L := by
  intro h
  have hm : ((L.map Prod.fst).sum + 1, elemsAt C ((L.map Prod.fst).sum + 1)) ∈ L := by
    have := congrFun (congrFun h ((L.map Prod.fst).sum + 1)) (elemsAt C ((L.map Prod.fst).sum + 1))
    exact this ▸ teOf_eq hel rfl
  have := le_sum_of_mem (l := L.map Prod.fst) (List.mem_map.2 ⟨_, hm, rfl⟩)
  omega

variable {C : Inox.Input.Coverage}

theorem ElemTys.teC {is : List Nat} {ts : List Ty} (h : ElemTys (teOf C) is ts) (hts : ∀ t ∈ ts, noTP t = true) :
    ElemTys (teC C) is ts := by
  induction h with
  | nil => exact .nil
  | cons hT _ ih =>
    exact .cons ⟨hT, hts _ List.mem_cons_self⟩ (ih fun t ht => hts t (List.mem_cons_of_mem _ ht))

theorem erase_all_noTP {ts : List Ty} (h : ∀ t ∈ ts, noTP t = true) : ∀ t ∈ erase_all ts, noTP t = true := by
  have : noTPs ts = true := noTPs_all h
  exact noTPs_mem (by rw [noTPs_erase_all_eq]; exact this)

theorem InvCall.teC {S : Sig} {cl u : Bool} {g : Id} {tps : List Ty} {k : Kind} (h : InvCall S (teOf C) cl u g tps k)
    (htps : ∀ t ∈ tps, noTP t = true) : InvCall S (teC C) cl u g tps k := by
  obtain ⟨kb, rfl, h⟩ := h
  refine ⟨_, rfl, ?_⟩
  rcases h with ⟨is, h1, h2, h3, h4⟩ | h
  · exact .inl ⟨is, h1, h2.imp (fun h => ElemTys.teC h htps)
      (fun ⟨e, h⟩ => ⟨e, ElemTys.teC h (erase_all_noTP htps)⟩), h3, h4⟩
  · exact .inr h

mutual
theorem KTy.shrink {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {E1 E2 : Nat → Ty → Prop}
    (hE : ∀ i T, E1 i T → noTP T = true → E2 i T) :
    ∀ {k : Kind} {t : Ty}, KTy ar pk ek E1 k t → noTP t = true → KTy ar pk ek E2 k t
  | _, _, .elem h, ht => .elem (hE _ _ h ht)
  | _, _, .elemK h, ht => .elemK (hE _ _ h ht)
  | _, _, .refine h, ht => .refine (KTy.shrink hE h (by simpa only [noTP] using ht))
  | _, _, .int, _ => .int
  | _, _, .bool, _ => .bool
  | _, _, .prim, _ => .prim
  | _, _, .tuple h, ht => .tuple (KTys.shrink hE h (by simpa only [noTP] using ht))
  | _, _, .set h, ht => .set (KTy.shrink hE h (by simpa only [noTP] using ht))
  | _, _, .map hk hv, ht => by
    simp only [noTP, Bool.and_eq_true] at ht
    exact .map (KTy.shrink hE hk ht.1) (KTy.shrink hE hv ht.2)
  | _, _, .adt ha hp h, ht => .adt ha hp (KTys.shrink hE h (by simpa only [noTP] using ht))
  | _, _, .app ha hb h, ht => .app ha hb (KTys.shrink hE h (by simpa only [noTP] using ht))
  | _, _, .bag, _ => .bag
  | _, _, .sigma h, ht => .sigma (KTys.shrink hE h (by
      simp only [noTP, Bool.and_eq_true] at ht
      rw [noTPs_list_append, noTPs_param_types_eq, ht.1]; simp [noTPs, ht.2]))
  | _, _, .fn h, _ => .fn h
theorem KTys.shrink {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {E1 E2 : Nat → Ty → Prop}
    (hE : ∀ i T, E1 i T → noTP T = true → E2 i T) :
    ∀ {ks : List Kind} {ts : List Ty}, KTys ar pk ek E1 ks ts → noTPs ts = true → KTys ar pk ek E2 ks ts
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, ht => by
    simp only [noTPs, Bool.and_eq_true] at ht
    exact .cons (KTy.shrink hE h ht.1) (KTys.shrink hE hs ht.2)
end

theorem keyTy_teC {k : Kind} {t : Ty} (h : (sigOf C).keyTy (teOf C) k t) (ht : noTP t = true) :
    (sigOf C).keyTy (teC C) k t :=
  KTy.shrink (fun _ _ h hT => ⟨⟨h.1, hT⟩, h.2⟩) h ht

theorem refine_teOf_false (hel : elemsOk C.plain = true) {Γ : List (Id × Kind)} {k : Kind} {x : Id} {p p' : Expr} :
    ¬ (sigOf C).refine (teOf C) Γ k x p p' := by
  rintro ⟨L, -, hL⟩
  exact teOf_ne_list hel L hL

theorem oneWay_teOf_false (hel : elemsOk C.plain = true) {Γ : List (Id × Kind)} {k : Kind} {t t' : Ty} :
    ¬ (sigOf C).oneWay (teOf C) Γ k t t' := by
  rintro ⟨L, -, hL⟩
  exact teOf_ne_list hel L hL

theorem ParamKind.teC (hel : elemsOk C.plain = true) {t t' : Ty} {k : Kind}
    (h : ParamKind (sigOf C) C.names (teOf C) t t' k) : noTP t = true → ParamKind (sigOf C) C.names (teC C) t t' k := by
  induction h with
  | elem hT hq hk he hn => intro ht; exact .elem ⟨hT, ht⟩ hq hk he hn
  | pure h => intro _; exact .pure h
  | bag _ hk hT hA hA' hq ih =>
    intro ht
    simp only [noTP] at ht
    exact .bag (ih ht) hk ⟨hT, (refines_noTP hA).trans ht⟩ hA hA' hq
  | set _ hk hA hA' hn ih => intro ht; simp only [noTP] at ht; exact .set (ih ht) hk hA hA' hn
  | map _ _ hf hA hA' hn hB hB' hm hkk ihk ihv =>
    intro ht
    simp only [noTP, Bool.and_eq_true] at ht
    exact .map (ihk ht.1) (ihv ht.2) hf hA hA' hn hB hB' hm (keyTy_teC hkk ht.1)
  | tupleNil => intro _; exact .tupleNil
  | tupleCons _ _ ih ihr =>
    intro ht
    simp only [noTP, noTPs, Bool.and_eq_true] at ht
    exact .tupleCons (ih ht.1) (ihr (by simp only [noTP]; exact ht.2))
  | refine _ hp _ => intro _; exact absurd hp (refine_teOf_false hel)
  | inst h hPc hw => intro _; exact .inst h hPc hw

theorem ParamsOk.teC (hel : elemsOk C.plain = true) {b : Bool} {Γ : Id → Option Kind} {ps ps' : List Param}
    {ks : List Kind} (h : ParamsOk (sigOf C) C.names (teOf C) b Γ ps ps' ks) :
    (param_types ps).any (fun t => !noTP t) = false → ParamsOk (sigOf C) C.names (teC C) b Γ ps ps' ks := by
  induction h with
  | nil => intro _; exact .nil
  | cons hk _ ih =>
    intro hps
    simp only [param_types, List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at hps
    exact .cons (ParamKind.teC hel hk hps.1) (ih hps.2)
  | oneWay _ hk _ _ _ => intro _; exact absurd hk (oneWay_teOf_false hel)

theorem Inhab.teC {S : Sig} {t : Ty} (h : Inhab S (teOf C) t) (ht : noTP t = true) : Inhab S (teC C) t := by
  cases h with
  | int => exact .int
  | bool => exact .bool
  | elem => simp [noTP] at ht

theorem argTyAt_teC {t : Ty} {k : Kind} (h : ArgTyAt (sigOf C) C.names (teOf C) t k) (ht : noTP t = true) :
    ArgTyAt (sigOf C) C.names (teC C) t k := by
  intro O hO T0 he hE hK tys tys' _
  have hE' : T0 = elemsAt C := hE
  subst hE'
  have := h O hO (elemsAt C) he hE hK [] [] (tysAt_nil hO C.names (Q := fun _ => false) (fun _ h => by cases h))
  rwa [resolve_noTP hO [] t (freeTP_of_noTP ht), ← resolve_noTP hO tys t (freeTP_of_noTP ht)] at this

theorem dropAt_teC (hel : elemsOk C.plain = true) {i : Nat} {T : Ty} (hTc : noTP T = true)
    (ht : ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O C.names (fun _ => false) (teOf C) T0 tys tys' →
      erase_all (O.resolve_all tys' [T]) = [encTy C.names (T0 i)]) :
    ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O C.names (fun _ => false) (teC C) T0 tys tys' →
      erase_all (O.resolve_all tys' [T]) = [encTy C.names (T0 i)] := by
  intro O hO T0 tys tys' hT
  have h0 := ht O hO (elemsAt C) [] [] (tysAt_nil hO C.names (Q := fun _ => false) (fun _ h => by cases h))
  rw [Inox.Bridge.resolve_all_empty hO] at h0
  simp only [erase_all, List.cons.injEq, and_true] at h0
  have hc : noTP (elemsAt C i) = true := by rw [← noTP_encTy_eq C.names, ← h0, noTP_erase_eq]; exact hTc
  have h1 := hT.1 i (elemsAt C i) ⟨teOf_eq hel rfl, hc⟩
  rw [resolve_noTP hO tys _ (freeTP_of_noTP hc), elemsAt_erase hel] at h1
  rw [resolve_all_noTP hO tys' [T] (freeTPs_of_noTPs (by simp [noTPs, hTc])), ← h1]
  simp only [erase_all, h0]

theorem mergeAt_teC {tps : List Ty} (htc : noTPs tps = true)
    (ht : ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O C.names (fun _ => false) (teOf C) T0 tys tys' →
      (sigOf C).mergeTys T0 (erase_all (O.resolve_all tys' tps))) :
    ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O C.names (fun _ => false) (teC C) T0 tys tys' →
      (sigOf C).mergeTys T0 (erase_all (O.resolve_all tys' tps)) := by
  intro O hO T0 tys tys' _
  have h0 := ht O hO (elemsAt C) [] [] (tysAt_nil hO C.names (Q := fun _ => false) (fun _ h => by cases h))
  rw [Inox.Bridge.resolve_all_empty hO] at h0
  rw [resolve_all_noTP hO tys' tps (freeTPs_of_noTPs htc)]
  exact h0

/-! ## The operands of operations on bags -/

theorem primKind_ne_bag (k : Inox.Prim.PrimK) (i : Nat) : Kind.bag i ≠ primKind k := by
  cases k <;> simp [primKind]

/-- The type arguments of the wrapper of an encoded bag of elements without type parameters have none. -/
theorem wrap_tps_closed {cl : Bool} {Γ : Id → Option Kind} {b t : Expr} {tps : List Ty} {i : Nat} {u : Bool}
    (h : Encodes C.names (sigOf C) (teOf C) cl Γ b (.ADT C.names.wrap tps [t]) (.bag i) u)
    (hi : noTP (elemsAt C i) = true) : ∀ T ∈ tps, noTP T = true := by
  cases h
  case primOp => rename_i hk _; exact absurd hk (primKind_ne_bag _ _)
  all_goals simp only [List.mem_singleton, forall_eq]
  all_goals first
    | (rw [← refines_noTP ‹Refines _ _›, noTP_encTy_eq, teOf_noTP ‹teOf C _ _›]; exact hi)
    | (rw [noTP_encTy_eq, teOf_noTP ‹teOf C _ _›]; exact hi)

theorem operand_ann {b' b'' : Expr} (ho : IsOperand C.names b' b'') :
    ∀ {cl : Bool} {Γ : Id → Option Kind} {b : Expr} {i : Nat} {u : Bool},
      Encodes C.names (sigOf C) (teOf C) cl Γ b b' (.bag i) u → noTP (elemsAt C i) = true →
      anyE (fun _ => false) (fun t => !noTP t) b'' = false → anyE (fun _ => false) (fun t => !noTP t) b' = false := by
  induction ho with
  | wrapped tps t =>
    intro cl Γ b i u h hi ht
    have := wrap_tps_closed h hi
    simp only [anyE, anyL, Bool.false_or, Bool.or_false, ht, Bool.or_eq_false_iff, and_true]
    exact List.any_eq_false.2 fun T hT => by simp [this T hT]
  | sel e =>
    intro cl Γ b i u _ _ ht
    simp only [anyE, Bool.false_or] at ht
    exact ht
  | ite _ _ ihx ihy =>
    intro cl Γ b i u h hi ht
    cases h
    case primOp => rename_i hk _; exact absurd hk (primKind_ne_bag _ _)
    case ite =>
      rename_i hc ha hb
      simp only [anyE, Bool.false_or, Bool.or_eq_false_iff] at ht ⊢
      exact ⟨⟨ht.1.1, ihx ha hi ht.1.2⟩, ihy hb hi ht.2⟩

theorem anyL_primOp_ann {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK} {k : Inox.Prim.PrimK}
    (hp : Inox.Prim.PrimOp e e' es es' ks k) (h : anyE (fun _ => false) (fun t => !noTP t) e = false)
    (h' : anyE (fun _ => false) (fun t => !noTP t) e' = false) :
    anyE (fun _ => false) (fun t => !noTP t) (.Tuple es) = false ∧
      anyE (fun _ => false) (fun t => !noTP t) (.Tuple es') = false := by
  cases hp <;> simp_all [anyE, anyL]

set_option linter.unusedTactic false in
theorem Encodes.tuple_length' {N : Inox.Bags.Names} {S : Sig} {Te : Nat → Ty → Prop} {cl : Bool}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te cl Γ e e' k u) :
    ∀ {es ks}, e' = .Tuple es → k = .tuple ks → es.length = ks.length := by
  induction h <;> intro es ks he hk <;> (try cases he) <;> (try cases hk) <;> try rfl
  case tupleCons ih => simp only [List.length_cons, ih rfl rfl]
  case primOp hk _ => cases ‹Prim.PrimK› <;> cases hk
  case rebuild =>
    rename_i hTs _ _ _ _ hes _
    rw [← Expr.Tuple.inj hes, Inox.Bags.rebuildComps_length, (Inox.Bags.pairs_length hTs).symm]

/-! ## The encodings -/

theorem paramTy_mem : ∀ {ps : List Param} {p : Param}, p ∈ ps → Inox.Typing.paramTy p ∈ param_types ps
  | [], _, h => by simp at h
  | .Param x t :: ps, p, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [param_types, Inox.Typing.paramTy]
    · simp only [param_types, List.mem_cons]; exact .inr (paramTy_mem h)

theorem anyE_rebuildComps {q : Ty → Bool} {d : Id} {x : Expr} (hx : anyE (fun _ => false) q x = false) :
    ∀ (j : Int) (Ts : List (Option Ty)), anyL (fun _ => false) q (Inox.Bags.rebuildComps d x j Ts) = false ↔
      ∀ A, some A ∈ Ts → q A = false
  | _, [] => by simp [Inox.Bags.rebuildComps, anyL]
  | j, T :: Ts => by
    have ih := anyE_rebuildComps (d := d) hx (j + 1) Ts
    cases T <;> simp_all [Inox.Bags.rebuildComps, anyL, anyE]

theorem anyL_rebuildComps_e {q : Ty → Bool} {d : Id} {x : Expr} :
    ∀ (j : Int) (Ts : List (Option Ty)), Ts ≠ [] →
      anyL (fun _ => false) q (Inox.Bags.rebuildComps d x j Ts) = false → anyE (fun _ => false) q x = false
  | _, [], h, _ => absurd rfl h
  | j, T :: Ts, _, h => by cases T <;> simp_all [Inox.Bags.rebuildComps, anyL, anyE]

theorem anyE_rebuild {q : Ty → Bool} {d : Id} {Ts : List (Option Ty)} {e : Expr} (hT : Ts ≠ [])
    (h : anyE (fun _ => false) q (Inox.Bags.rebuildTuple d Ts e) = false) :
    anyE (fun _ => false) q e = false ∧ ∀ A, some A ∈ Ts → q A = false := by
  simp only [Inox.Bags.rebuildTuple, anyE, Bool.false_or] at h
  have he := anyL_rebuildComps_e 1 Ts hT h
  exact ⟨he, (anyE_rebuildComps he 1 Ts).1 h⟩

theorem rebuildComps_teC (hel : elemsOk C.plain = true) : ∀ {ks : List Kind} {Ts : List (Option Ty)},
    (∀ A, some A ∈ Ts → (!noTP A) = false) → Inox.Bags.Pairs (RebuildComp (sigOf C) C.names (teOf C)) ks Ts →
    Inox.Bags.Pairs (RebuildComp (sigOf C) C.names (teC C)) ks Ts
  | [], [], _, .nil => .nil
  | _ :: _, T :: _, hT, .cons h hr => by
    refine .cons ?_ (rebuildComps_teC hel (fun A hA => hT A (List.mem_cons_of_mem _ hA)) hr)
    rcases T with _ | A
    · trivial
    · obtain ⟨i, rfl, hA, ht⟩ := h
      have hc : noTP A = true := by simpa using hT A List.mem_cons_self
      exact ⟨i, rfl, hA, dropAt_teC hel hc ht⟩

local macro "sb" : tactic => `(tactic| first
  | assumption
  | (apply_assumption <;> simp_all [anyE, anyL, anyPairs, anyPairs_append]))

/-- **An encoding at the types of elements of the coverage** of an expression whose annotations have no type
parameters, to an encoding whose annotations have none, **is one at its types of elements without type
parameters.** -/
theorem Encodes.teC (hel : elemsOk C.plain = true) {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
    {u : Bool} (h : Encodes C.names (sigOf C) (teOf C) cl Γ e e' k u) :
    anyE (fun _ => false) (fun t => !noTP t) e = false → anyE (fun _ => false) (fun t => !noTP t) e' = false →
      Encodes C.names (sigOf C) (teC C) cl Γ e e' k u := by
  induction h
  case empty cl Γ i T hT base A hbase hA hfo =>
    intro h1 _
    exact .empty i ⟨hT, (refines_noTP hbase).trans (by simp_all [anyE, anyPairs])⟩ hbase hA hfo
  case single cl Γ i T hT e e' k base A hbase hA n hn hk he ihe =>
    intro h1 h2
    exact .single i ⟨hT, (refines_noTP hbase).trans (by simp_all [anyE, anyPairs])⟩ hbase hA n hn hk
      (ihe (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL]))
  case singleZero cl Γ i T hT e e' k base A hbase hA n hn hk he ihe =>
    intro h1 h2
    exact .singleZero i ⟨hT, (refines_noTP hbase).trans (by simp_all [anyE, anyPairs])⟩ hbase hA n hn hk
      (ihe (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL]))
  case singleIf cl Γ i T hT e e' m m' m'' k base A hbase hA hk he hm hm2 ihe ihm ihm2 =>
    intro h1 h2
    exact .singleIf i ⟨hT, (refines_noTP hbase).trans (by simp_all [anyE, anyPairs])⟩ hbase hA hk
      (ihe (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL]))
      (ihm (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL]))
      (ihm2 (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL]))
  case singleLet cl Γ i T hT e e' m m' m'' k base A hbase hA hk he x hm hm2 ihe ihm ihm2 =>
    intro h1 h2
    exact .singleLet i ⟨hT, (refines_noTP hbase).trans (by simp_all [anyE, anyPairs])⟩ hbase hA hk
      (ihe (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL])) x
      (ihm (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL]))
      (ihm2 (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyL]))
  case snoc cl Γ i T hT ps e e' m m' b' k base A hA hk b x y hxb hyb hyx hb he hm ihb ihe ihm =>
    intro h1 h2
    have hAc : noTP A = true := by simp_all [anyE, anyL, setTree]
    have hTc : noTP T = true := by rw [← noTP_encTy_eq C.names, refines_noTP hA]; exact hAc
    exact .snoc i ⟨hT, hTc⟩ hA hk b x y hxb hyb hyx
      (ihb (by simp_all [anyE, anyPairs, anyPairs_append]) (by simp_all [anyE]))
      (ihe (by simp_all [anyE, anyPairs, anyPairs_append]) (by simp_all [anyE]))
      (ihm (by simp_all [anyE, anyPairs, anyPairs_append]) (by simp_all [anyE]))
  case add cl Γ i T hT b b' b'' e e' k hk hb ob he ihb ihe =>
    intro h1 h2
    have hTc : noTP T = true := by rw [← noTP_encTy_eq C.names]; simp_all [anyE, anyL]
    have hi : noTP (elemsAt C i) = true := by rw [← teOf_noTP hT]; exact hTc
    have hb'' : anyE (fun _ => false) (fun t => !noTP t) b'' = false := by simp_all [anyE, anyL]
    exact .add i ⟨hT, hTc⟩ hk (ihb (by simp_all [anyE]) (operand_ann ob hb hi hb'')) ob
      (ihe (by simp_all [anyE]) (by simp_all [anyE, anyL]))
  case union cl Γ i T hT a a' a'' b b' b'' ha oa hb ob iha ihb =>
    intro h1 h2
    have hTc : noTP T = true := by rw [← noTP_encTy_eq C.names]; simp_all [anyE, anyL]
    have hi : noTP (elemsAt C i) = true := by rw [← teOf_noTP hT]; exact hTc
    have ha'' : anyE (fun _ => false) (fun t => !noTP t) a'' = false := by simp_all [anyE, anyL]
    have hb'' : anyE (fun _ => false) (fun t => !noTP t) b'' = false := by simp_all [anyE, anyL]
    exact .union i ⟨hT, hTc⟩ (iha (by simp_all [anyE]) (operand_ann oa ha hi ha'')) oa
      (ihb (by simp_all [anyE]) (operand_ann ob hb hi hb'')) ob
  case difference cl Γ i T hT a a' a'' b b' b'' ha oa hb ob iha ihb =>
    intro h1 h2
    have hTc : noTP T = true := by rw [← noTP_encTy_eq C.names]; simp_all [anyE, anyL]
    have hi : noTP (elemsAt C i) = true := by rw [← teOf_noTP hT]; exact hTc
    have ha'' : anyE (fun _ => false) (fun t => !noTP t) a'' = false := by simp_all [anyE, anyL]
    have hb'' : anyE (fun _ => false) (fun t => !noTP t) b'' = false := by simp_all [anyE, anyL]
    exact .difference i ⟨hT, hTc⟩ (iha (by simp_all [anyE]) (operand_ann oa ha hi ha'')) oa
      (ihb (by simp_all [anyE]) (operand_ann ob hb hi hb'')) ob
  case intersection cl Γ i T hT a a' a'' b b' b'' ha oa hb ob iha ihb =>
    intro h1 h2
    have hTc : noTP T = true := by rw [← noTP_encTy_eq C.names]; simp_all [anyE, anyL]
    have hi : noTP (elemsAt C i) = true := by rw [← teOf_noTP hT]; exact hTc
    have ha'' : anyE (fun _ => false) (fun t => !noTP t) a'' = false := by simp_all [anyE, anyL]
    have hb'' : anyE (fun _ => false) (fun t => !noTP t) b'' = false := by simp_all [anyE, anyL]
    exact .intersection i ⟨hT, hTc⟩ (iha (by simp_all [anyE]) (operand_ann oa ha hi ha'')) oa
      (ihb (by simp_all [anyE]) (operand_ann ob hb hi hb'')) ob
  case mult cl Γ i T hT e e' b b' b'' k hk he hb ob ihe ihb =>
    intro h1 h2
    have hTc : noTP T = true := by rw [← noTP_encTy_eq C.names]; simp_all [anyE, anyL]
    have hi : noTP (elemsAt C i) = true := by rw [← teOf_noTP hT]; exact hTc
    have hb'' : anyE (fun _ => false) (fun t => !noTP t) b'' = false := by simp_all [anyE, anyL]
    exact .mult i ⟨hT, hTc⟩ hk (ihe (by simp_all [anyE]) (by simp_all [anyE, anyL]))
      (ihb (by simp_all [anyE]) (operand_ann ob hb hi hb'')) ob
  case adt cl Γ u c s fs tps tps' es es' hc htps hnb hi ha iha =>
    intro h1 h2
    have htc : ∀ t ∈ tps, noTP t = true := noTPs_of_any (by simp_all [anyE])
    exact .adt tps tps' hc htps hnb (fun g hg => InvCall.teC (hi g hg) htc)
      (iha (by simp_all [anyE]) (by simp_all [anyE]))
  case adtApp cl Γ u c s fs ks tps tps' es es' hc ha htps hnb hi iha =>
    intro h1 h2
    have htc : ∀ t ∈ tps, noTP t = true := noTPs_of_any (by simp_all [anyE])
    exact .adtApp tps tps' hc (iha (by simp_all [anyE]) (by simp_all [anyE])) htps hnb
      (fun g hg => InvCall.teC (hi g hg) htc)
  case callPoly cl Γ u f is tps ks k es es' hf hts hnb hu hcl ha iha =>
    intro h1 h2
    have htc : ∀ t ∈ tps, noTP t = true := noTPs_of_any (by simp_all [anyE])
    exact .callPoly hf (hts.imp (fun h => ElemTys.teC h htc)
      (fun ⟨e, h, n⟩ => ⟨e, ElemTys.teC h (erase_all_noTP htc), n⟩)) hnb hu hcl
      (iha (by simp_all [anyE]) (by simp_all [anyE]))
  case uninterp cl Γ u is f tps ks k es es' hf hts hnb hu hcl ha iha =>
    intro h1 h2
    have htc : ∀ t ∈ tps, noTP t = true := noTPs_of_any (by simp_all [anyE])
    exact .uninterp hf (ElemTys.teC hts (erase_all_noTP htc)) hnb hu hcl
      (iha (by simp_all [anyE]) (by simp_all [anyE]))
  case mapMerge cl Γ f g kk kv tps m m' a a' b b' hS hl ht hm ha hb ihm iha ihb =>
    intro h1 h2
    have htc : noTPs tps = true := noTPs_all (noTPs_of_any (by simp_all [anyE]))
    exact .mapMerge hS hl (mergeAt_teC htc ht) (ihm (by simp_all [anyE]) (by simp_all [anyE, anyL]))
      (iha (by simp_all [anyE]) (by simp_all [anyE, anyL])) (ihb (by simp_all [anyE]) (by simp_all [anyE, anyL]))
  case drop cl Γ d i T e e' hS hT ht hp he ihe =>
    intro h1 h2
    have hTc : noTP T = true := by simp_all [anyE, anyL]
    exact .drop hS hT (dropAt_teC hel hTc ht) hp (ihe h1 (by simp_all [anyE, anyL]))
  case rebuild cl Γ d ks Ts e e' es' hS hTs hne hp hl he hes ihe =>
    intro h1 h2
    obtain ⟨h2e, h2T⟩ := anyE_rebuild hne (hes ▸ h2)
    exact .rebuild hS (rebuildComps_teC hel h2T hTs) hne hp hl (ihe h1 h2e) hes
  case lambda cl Γ u cb ub hub hcb Γ0 ps ps' body body' ks k hΓ hfree hfree' hp hb hps hnb hty hlt ihb =>
    intro h1 h2
    have hpc : noTP (.TupleType (param_types ps)) = true := by
      simp only [noTP]; exact noTPs_all (noTPs_of_any (by simp_all [anyE]))
    exact .lambda hub hcb Γ0 hΓ hfree hfree' hp (ihb (by simp_all [anyE]) (by simp_all [anyE])) hps hnb
      (fun hc => argTyAt_teC (hty hc) hpc) trivial
  case forall_ cl cb Γ u ub hub hcb ps ps' body body' ks kb b h2' hk hkb hb ihb =>
    intro h1 h2
    exact .forall_ hub hcb h2' (ParamsOk.teC hel hk (by simp_all [anyE])) hkb
      (ihb (by simp_all [anyE]) (by simp_all [anyE]))
  case forallUnused cl cb Γ u ub hub hcb ps body body' kb hps hkb hb ihb =>
    intro h1 h2
    have hpc := noTPs_of_any (ts := param_types ps) (by simp_all [anyE])
    exact .forallUnused hub hcb (fun p hp => Inhab.teC (hps p hp) (hpc _ (paramTy_mem hp))) hkb
      (ihb (by simp_all [anyE]) (by simp_all [anyE]))
  case primOp cl Γ u e e' es es' ks k hp ha kk hk iha =>
    intro h1 h2
    have := anyL_primOp_ann hp h1 h2
    exact .primOp hp (iha this.1 this.2) hk
  case mapEmpty cl Γ u kk kv d d' kt vt hkt hvt hd hkk ihd =>
    intro h1 h2
    have hkc : noTP kt = true := by simp_all [anyE, anyPairs]
    exact .mapEmpty hkt hvt (ihd (by simp_all [anyE, anyPairs]) (by simp_all [anyE, anyPairs]))
      (keyTy_teC hkk hkc)
  case mapLit cl Γ u kk kv ks ks' vs vs' d d' kt vt hu hkt hvt hks hvs hd hkk ihks ihvs ihd =>
    intro h1 h2
    have hl : ks.length = vs.length := by
      have := hvs.tuple_length rfl rfl
      simp only [List.length_replicate] at this; exact this.symm
    have hl' : ks'.length = vs'.length := by
      have h1 := Encodes.tuple_length' hks rfl rfl
      have h2 := Encodes.tuple_length' hvs rfl rfl
      simp only [List.length_replicate] at h1 h2; omega
    simp only [anyE, Bool.false_or, Bool.or_eq_false_iff] at h1 h2
    have z1 := anyPairs_zipWith _ _ ks vs h1.1.1.1 hl
    have z2 := anyPairs_zipWith _ _ ks' vs' h2.1.1.1 hl'
    exact .mapLit hu hkt hvt (ihks (by simp [anyE, z1.1]) (by simp [anyE, z2.1]))
      (ihvs (by simp [anyE, z1.2]) (by simp [anyE, z2.2])) (ihd h1.1.1.2 h2.1.1.2)
      (keyTy_teC hkk (by simpa using h1.1.2))
  case var => intro h1 h2; apply Encodes.var <;> sb
  case int => intro h1 h2; apply Encodes.int <;> sb
  case bool => intro h1 h2; apply Encodes.bool <;> sb
  case plus => intro h1 h2; apply Encodes.plus <;> sb
  case minus => intro h1 h2; apply Encodes.minus <;> sb
  case lt => intro h1 h2; apply Encodes.lt <;> sb
  case gt => intro h1 h2; apply Encodes.gt <;> sb
  case le => intro h1 h2; apply Encodes.le <;> sb
  case ge => intro h1 h2; apply Encodes.ge <;> sb
  case times => intro h1 h2; apply Encodes.times <;> sb
  case idiv => intro h1 h2; apply Encodes.idiv <;> sb
  case irem => intro h1 h2; apply Encodes.irem <;> sb
  case imod => intro h1 h2; apply Encodes.imod <;> sb
  case uminus => intro h1 h2; apply Encodes.uminus <;> sb
  case eq => intro h1 h2; apply Encodes.eq <;> sb
  case not => intro h1 h2; apply Encodes.not <;> sb
  case andNil => intro h1 h2; apply Encodes.andNil <;> sb
  case andCons => intro h1 h2; apply Encodes.andCons <;> sb
  case orNil => intro h1 h2; apply Encodes.orNil <;> sb
  case orCons => intro h1 h2; apply Encodes.orCons <;> sb
  case implies => intro h1 h2; apply Encodes.implies <;> sb
  case ite => intro h1 h2; apply Encodes.ite <;> sb
  case let_ => intro h1 h2; apply Encodes.let_ <;> sb
  case assume => intro h1 h2; apply Encodes.assume <;> sb
  case tupleNil => intro h1 h2; apply Encodes.tupleNil <;> sb
  case tupleCons => intro h1 h2; apply Encodes.tupleCons <;> sb
  case tupleSelect => intro h1 h2; apply Encodes.tupleSelect <;> sb
  case sel => intro h1 h2; apply Encodes.sel <;> sb
  case isCtor => intro h1 h2; apply Encodes.isCtor <;> sb
  case selApp => intro h1 h2; apply Encodes.selApp <;> sb
  case isCtorApp => intro h1 h2; apply Encodes.isCtorApp <;> sb
  case callAt => intro h1 h2; apply Encodes.callAt <;> sb
  case mapMergeOp => intro h1 h2; apply Encodes.mapMergeOp <;> sb
  case app => intro h1 h2; apply Encodes.app <;> sb
  case propNot => intro h1 h2; apply Encodes.propNot <;> sb
  case propImplies => intro h1 h2; apply Encodes.propImplies <;> sb
  case propEquals => intro h1 h2; apply Encodes.propEquals <;> sb
  case propIf => intro h1 h2; apply Encodes.propIf <;> sb
  case propAndNil => intro h1 h2; apply Encodes.propAndNil <;> sb
  case propAndCons => intro h1 h2; apply Encodes.propAndCons <;> sb
  case propOrNil => intro h1 h2; apply Encodes.propOrNil <;> sb
  case propOrCons => intro h1 h2; apply Encodes.propOrCons <;> sb
  case propAssume => intro h1 h2; apply Encodes.propAssume <;> sb
  case error => intro h1 h2; apply Encodes.error <;> sb
  case frac => intro h1 h2; apply Encodes.frac <;> sb
  case bvLit => intro h1 h2; apply Encodes.bvLit <;> sb
  case div => intro h1 h2; apply Encodes.div <;> sb
  case toSigned => intro h1 h2; apply Encodes.toSigned <;> sb
  case strLit => intro h1 h2; apply Encodes.strLit <;> sb
  case strConcat => intro h1 h2; apply Encodes.strConcat <;> sb
  case strLen => intro h1 h2; apply Encodes.strLen <;> sb
  case substr => intro h1 h2; apply Encodes.substr <;> sb
  case toUnsigned => intro h1 h2; apply Encodes.toUnsigned <;> sb
  case mapApply => intro h1 h2; apply Encodes.mapApply <;> sb
  case mapUpdated => intro h1 h2; apply Encodes.mapUpdated <;> sb
  case setEmpty => intro h1 h2; apply Encodes.setEmpty <;> sb
  case setLit => intro h1 h2; apply Encodes.setLit <;> sb
  case setAdd => intro h1 h2; apply Encodes.setAdd <;> sb
  case member => intro h1 h2; apply Encodes.member <;> sb
  case subset => intro h1 h2; apply Encodes.subset <;> sb
  case setUnion => intro h1 h2; apply Encodes.setUnion <;> sb
  case setInter => intro h1 h2; apply Encodes.setInter <;> sb
  case setDiff => intro h1 h2; apply Encodes.setDiff <;> sb
  case extEquals => intro h1 h2; apply Encodes.extEquals <;> sb
  case extMember => intro h1 h2; apply Encodes.extMember <;> sb
  case extSubset => intro h1 h2; apply Encodes.extSubset <;> sb

end Inox.BagInput
