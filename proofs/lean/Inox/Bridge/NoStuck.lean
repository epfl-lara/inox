/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Agreement

/-!
# Expressions of the fragment that don't get stuck

Under `PartialFunctions`, an instance of a quantifier that gets stuck doesn't count against it, as
in the semantics. Inox's solvers then state an instance as holding unless it fails (`body ∨ fails`),
except where the body can't fail (`isPartiallyPure`). The rules of the checker that read an instance
as its body alone are sound only for such bodies: `safeB` is the checker's version of this test,
and an expression of the fragment (`HasTy`) that passes it never gets stuck (`noStuck`), at any
type, wherever its variables have values of their types.
-/

namespace Inox.Bridge
open Inox.Semantics Inox.FMono

/-- Whether an expression of the fragment is known not to get stuck (`noStuck`): it uses no
division, remainder, modulo, function call, selector, assumption, let or quantifier, and equality
only at the types whose values the semantics compares (`EqTy`, where `tyE` gives the type of the
operands in `Γ`). The operations on sets and maps compare their elements and keys, and are left out
with the rest. -/
def safeB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .BVLiteral _ _ _ | .StringLiteral _
  | .FractionLiteral _ _ => true
  | .Equals a b => safeB D S Γ a && safeB D S Γ b && eqTyCheck D (tyE D S Γ a)
  | .Implies a b | .Plus a b | .Minus a b | .Times a b | .LessThan a b
  | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .StringConcat a b | .BVAnd a b
  | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b =>
    safeB D S Γ a && safeB D S Γ b
  | .IfExpr c a b | .SubString c a b => safeB D S Γ c && safeB D S Γ a && safeB D S Γ b
  | .Not a | .UMinus a | .BVNot a | .StringLength a | .IsConstructor a _ | .TupleSelect a _
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a => safeB D S Γ a
  | .And es | .Or es | .Tuple es | .ADT _ _ es => es.all (safeB D S Γ)
  | _ => false

/-- Destructure a value of a type of the bridge of numbers, Booleans or bit vectors. -/
macro "vd " h:ident : tactic => `(tactic| first
  | (obtain ⟨_, hv⟩ := hasV_int $h; subst hv)
  | (obtain ⟨_, hv, _, _, _⟩ := hasV_bv $h; subst hv)
  | (obtain ⟨_, hv⟩ := hasV_real $h; subst hv)
  | (obtain ⟨_, hv⟩ := hasV_bool $h; subst hv))

/-- The variables of `Γ` have values in `env`. -/
def EnvBd (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v

/-- `e` doesn't get stuck with `n` fuel wherever the variables of `Γ` have values of their types. -/
def NS (G : Graph) (O : Oracle) (P : Program) (D : List Data) (n : Int) (Γ : List (Id × Ty))
    (e : Expr) : Prop :=
  ∀ env, EnvTy D Γ env → EnvBd Γ env → feval G O P n env e ≠ .Stuck

theorem nth_ns : ∀ {vs : List Value} {i : Int}, 1 ≤ i → (i - 1).toNat < vs.length → nth vs i ≠ .Stuck
  | [], _, _, h => by simp at h
  | _ :: vs, i, h1, h2 => by
    rw [nth]
    by_cases hi : i = 1
    · simp [hi]
    · rw [dif_neg hi]
      apply nth_ns (by omega)
      simp only [List.length_cons] at h2
      omega

theorem mem_zip_left {α β : Type} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length → ∀ {a}, a ∈ as → ∃ b, (a, b) ∈ as.zip bs
  | [], _, _, _, ha => by cases ha
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (bs := ys) (by simpa using h) ha'
      exact ⟨b, by simp [hb]⟩

section
variable {G : Graph} {O : Oracle} {P : Program}

theorem and_ns {n : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval_bool G O P n env e ≠ .Stuck) →
      feval_and G O P n env es ≠ .Stuck
  | [], _, h' => by rw [Semantics.feval_andA] at h'; cases h'
  | e :: es, h, h' => by
    rw [Semantics.feval_andA] at h'
    split at h'
    · split at h'
      · exact and_ns (fun x hx => h x (.tail _ hx)) h'
      · cases h'
    · exact h e (.head _) ‹_›
    · cases h'

theorem or_ns {n : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval_bool G O P n env e ≠ .Stuck) →
      feval_or G O P n env es ≠ .Stuck
  | [], _, h' => by rw [Semantics.feval_orA] at h'; cases h'
  | e :: es, h, h' => by
    rw [Semantics.feval_orA] at h'
    split at h'
    · split at h'
      · cases h'
      · exact or_ns (fun x hx => h x (.tail _ hx)) h'
    · exact h e (.head _) ‹_›
    · cases h'

theorem list_ns {n : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P n env e ≠ .Stuck) →
      feval_list G O P n env es ≠ .Stuck
  | [], _, h' => by rw [Semantics.feval_listA] at h'; cases h'
  | e :: es, h, h' => by
    rw [Semantics.feval_listA] at h'
    split at h'
    · split at h'
      · cases h'
      · exact list_ns (fun x hx => h x (.tail _ hx)) ‹_›
      · cases h'
    · exact h e (.head _) ‹_›
    · cases h'

variable {D : List Data}

theorem bool_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .BooleanType) :
    feval_bool G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_boolA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, rfl⟩ := hasV_bool (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

theorem int_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .IntegerType) :
    feval_int G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_intA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, rfl⟩ := hasV_int (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

theorem string_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .StringType) :
    feval_string G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_stringA] at h
  split at h
  · rename_i v hv
    have := h2 _ hv
    cases v <;> first | no_hasV this | simp at h
  · exact h1 ‹_›
  · cases h

end

set_option hygiene false in
/-- A binary operation of numbers, bit vectors or comparisons: its operands don't get stuck, and
the operation doesn't on values of their types. -/
macro "ns_bin " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic| (
  intro hs env hE hB hst
  simp only [safeB, Bool.and_eq_true] at hs
  rw [fevalA] at hst
  split at hst
  · rename_i x hx
    split at hst
    · rename_i y hy
      have hx' := ((ev hO hty hS hPD hct $ha) env _ hE hx).1
      have hy' := ((ev hO hty hS hPD hct $hb) env _ hE hy).1
      vd hx'
      vd hy'
      simp [arith_plus, arith_minus, arith_times, arith_lt, arith_le, bv_binary, same_bv,
        real] at hst <;> simp_all [Rat.den_nz]
    · exact $ihb hs.2 env hE hB ‹_›
    · cases hst
  · exact $iha hs.1 env hE hB ‹_›
  · cases hst))

theorem noStuck [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hty : Inox.Extend.LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (h : HasTy D S Γ e T) : safeB D S Γ e = true → NS G O P D n Γ e := by
  induction h with
  | var hx _ =>
    intro _ env _ hB hst
    rw [fevalA] at hst
    obtain ⟨v, hv⟩ := hB _ _ hx
    rw [hv] at hst; cases hst
  | int _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | bool _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | plus ha hb iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        obtain ⟨_, rfl⟩ := hasV_int ((ev hO hty hS hPD hct ha) env _ hE hx).1
        obtain ⟨_, rfl⟩ := hasV_int ((ev hO hty hS hPD hct hb) env _ hE hy).1
        simp [arith_plus] at hst
      · exact ihb hs.2 env hE hB ‹_›
      · cases hst
    · exact iha hs.1 env hE hB ‹_›
    · cases hst

  | minus ha hb iha ihb => ns_bin ha hb iha ihb
  | times ha hb iha ihb => ns_bin ha hb iha ihb
  | bvPlus ha hb iha ihb => ns_bin ha hb iha ihb
  | bvMinus ha hb iha ihb => ns_bin ha hb iha ihb
  | bvTimes ha hb iha ihb => ns_bin ha hb iha ihb
  | rPlus ha hb iha ihb => ns_bin ha hb iha ihb
  | rMinus ha hb iha ihb => ns_bin ha hb iha ihb
  | rTimes ha hb iha ihb => ns_bin ha hb iha ihb
  | lt ha hb iha ihb => ns_bin ha hb iha ihb
  | gt ha hb iha ihb => ns_bin ha hb iha ihb
  | le ha hb iha ihb => ns_bin ha hb iha ihb
  | ge ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLt ha hb iha ihb => ns_bin ha hb iha ihb
  | bvGt ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLe ha hb iha ihb => ns_bin ha hb iha ihb
  | bvGe ha hb iha ihb => ns_bin ha hb iha ihb
  | sLt ha hb iha ihb => ns_bin ha hb iha ihb
  | sGt ha hb iha ihb => ns_bin ha hb iha ihb
  | sLe ha hb iha ihb => ns_bin ha hb iha ihb
  | sGe ha hb iha ihb => ns_bin ha hb iha ihb
  | rLt ha hb iha ihb => ns_bin ha hb iha ihb
  | rGt ha hb iha ihb => ns_bin ha hb iha ihb
  | rLe ha hb iha ihb => ns_bin ha hb iha ihb
  | rGe ha hb iha ihb => ns_bin ha hb iha ihb
  | bvAnd ha hb iha ihb => ns_bin ha hb iha ihb
  | bvOr ha hb iha ihb => ns_bin ha hb iha ihb
  | bvXor ha hb iha ihb => ns_bin ha hb iha ihb
  | bvShl ha hb iha ihb => ns_bin ha hb iha ihb
  | bvAShr ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLShr ha hb iha ihb => ns_bin ha hb iha ihb
  | ite hc _ _ ihc iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · exact iha hs.1.2 env hE hB hst
      · exact ihb hs.2 env hE hB hst
    · exact bool_ns (ihc hs.1.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hc) env _ hE h).1) ‹_›
    · cases hst
  | and hes ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    exact and_ns (fun e he => bool_ns (ih e he (hs e he) env hE hB)
      (fun _ h => ((ev hO hty hS hPD hct (hes e he)) env _ hE h).1)) hst
  | or hes ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    exact or_ns (fun e he => bool_ns (ih e he (hs e he) env hE hB)
      (fun _ h => ((ev hO hty hS hPD hct (hes e he)) env _ hE h).1)) hst
  | not ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact bool_ns (iha hs env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | implies ha hb iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · split at hst
        · cases hst
        · exact bool_ns (ihb hs.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
        · cases hst
      · cases hst
    · exact bool_ns (iha hs.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | @equals _ _ _ T ha hb _ iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    have hT : EqTy D T := eqTy_of_check hS.data (by rw [← tyE_eq ha]; exact hs.2)
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        rw [value_eq_hasV hS.data hO P hPD hT ((ev hO hty hS hPD hct ha) env _ hE hx).1
          ((ev hO hty hS hPD hct hb) env _ hE hy).1] at hst
        simp at hst
      · exact ihb hs.1.2 env hE hB ‹_›
      · cases hst
    · exact iha hs.1.1 env hE hB ‹_›
    · cases hst
  | uminus ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | bvNeg ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | rNeg ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | bvNot ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | u2s ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | s2u ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | narrow ha _ _ iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | widen ha _ iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | bv2int ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg, bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | int2bv ha _ iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact int_ns (iha hs env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | bvLit _ _ _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | strLit _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | frac hd => intro _ _ _ _ hst; rw [fevalA] at hst; simp [real, hd] at hst
  | strConcat ha hb iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · cases hst
      · exact string_ns (ihb hs.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
      · cases hst
    · exact string_ns (iha hs.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | strLen ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact string_ns (iha hs env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | substr ha hb hc iha ihb ihc =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · split at hst
        · split at hst <;> cases hst
        · exact int_ns (ihc hs.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hc) env _ hE h).1) ‹_›
        · cases hst
      · exact int_ns (ihb hs.1.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
      · cases hst
    · exact string_ns (iha hs.1.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | @adt _ c d i fs _ hc hl _ ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · cases P with
      | Program _ _ _ _ _ _ =>
      obtain ⟨⟨_, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
      rw [fconstructA] at hst
      simp only [hlc, hls] at hst
      cases hst
    · refine list_ns (fun e he => ?_) ‹_›
      obtain ⟨T', hT'⟩ := mem_zip_left (bs := fs.map Prod.snd) (by simpa using hl) he
      exact ih (e, T') hT' (hs e he) env hE hB
    · cases hst
  | isCons _ ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      obtain ⟨_, _, _, _, _, rfl, -⟩ := hasV_data ((ev hO hty hS hPD hct ha) env _ hE hx).1
      simp at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | @tuple _ _ _ _ hl _ ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · refine list_ns (fun e he => ?_) ‹_›
      obtain ⟨T', hT'⟩ := mem_zip_left hl he
      exact ih (e, T') hT' (hs e he) env hE hB
    · cases hst
  | tupSel ha h1 hT iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      obtain ⟨_, rfl, hvs⟩ := hasV_tuple ((ev hO hty hS hPD hct ha) env _ hE hx).1
      simp only at hst
      refine nth_ns h1 ?_ hst
      rw [hvs.length_eq]
      exact (List.getElem?_eq_some_iff.mp hT).1
    · exact iha hs env hE hB ‹_›
    · cases hst
  | _ => intro hs; simp [safeB] at hs

end Inox.Bridge
