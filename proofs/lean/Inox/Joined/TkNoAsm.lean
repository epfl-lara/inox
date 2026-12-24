/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.GuardTotal
public import Inox.Joined.NoAsmEval
public import Inox.Canon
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
# The guard fragment assumes nothing

Expressions of the fragment `tk false fk` have no `PropAssume`, and call only the functions of
`fk`, whose bodies are of the fragment (`fkOk`): they are of `noAsm` with the functions of `fk`
as safe names (`tk_noAsm`, `safeIn_fk`).
-/

namespace Inox.Semantics

open Inox.Lowered

/-- The functions of `fk` as safe names. -/
def fkSafe (fk : GFK) : Safe := ⟨fun f => (fk.lookup f).isSome, fun _ => false, fun _ => false⟩

mutual
theorem tk_noAsm {fk : GFK} : ∀ {Γ : List (Id × SK)} {e : Expr} {r : SK × Nat},
    tk false fk Γ e = some r → noAsm (fkSafe fk) e = true
  | _, .IntegerLiteral _, _, _ | _, .BooleanLiteral _, _, _ | _, .Variable _, _, _ => rfl
  | Γ, .Equals a b, _, h => by
    simp only [tk] at h
    split at h
    · next ha hb => simp only [noAsm, tk_noAsm ha, tk_noAsm hb, Bool.and_self]
    · cases h
  | Γ, .Tuple es, _, h => by
    simp only [tk, Option.map_eq_some_iff] at h
    obtain ⟨⟨ks, n⟩, hs, -⟩ := h
    simp only [noAsm]; exact tkL_noAsm hs
  | Γ, .TupleSelect a i, _, h => by
    simp only [tk] at h
    split at h
    · next ha => simp only [noAsm]; exact tk_noAsm ha
    · cases h
  | Γ, .Not a, _, h => by
    simp only [tk] at h
    split at h
    · next ha => simp only [noAsm]; exact tk_noAsm ha
    · cases h
  | Γ, .And es, _, h | Γ, .Or es, _, h => by
    simp only [tk, Option.map_eq_some_iff] at h
    obtain ⟨n, hs, -⟩ := h
    simp only [noAsm]; exact tkB_noAsm hs
  | Γ, .Implies a b, _, h => by
    simp only [tk] at h
    split at h
    · next ha hb => simp only [noAsm, tk_noAsm ha, tk_noAsm hb, Bool.and_self]
    · cases h
  | Γ, .IfExpr c a b, _, h => by
    simp only [tk] at h
    split at h
    · next hc ha hb => simp only [noAsm, tk_noAsm hc, tk_noAsm ha, tk_noAsm hb, Bool.and_self]
    · cases h
  | Γ, .Assume p b, _, h => by
    simp only [tk] at h
    split at h
    · simp at h
    · cases h
  | Γ, .Let x v b, _, h => by
    simp only [tk] at h
    split at h
    · next hv =>
      split at h
      · next hb => simp only [noAsm, tk_noAsm hv, tk_noAsm hb, Bool.and_self]
      · cases h
    · cases h
  | Γ, .LessThan a b, _, h | Γ, .LessEquals a b, _, h | Γ, .GreaterThan a b, _, h
  | Γ, .GreaterEquals a b, _, h | Γ, .Plus a b, _, h | Γ, .Minus a b, _, h
  | Γ, .Times a b, _, h => by
    simp only [tk, tkII] at h
    split at h
    · next ha hb => simp only [noAsm, tk_noAsm ha, tk_noAsm hb, Bool.and_self]
    · cases h
  | Γ, .FunctionInvocation f _ args, _, h => by
    simp only [tk] at h
    split at h
    · next hf ha =>
      simp only [noAsm, tkL_noAsm ha, Bool.and_true]
      simp [fkSafe, hf]
    · cases h
  | _, .Lambda _ _, _, h | _, .Application _ _, _, h | _, .UninterpretedCall _ _ _, _, h
  | _, .ADT _ _ _, _, h | _, .PropAssume _ _, _, h => by simp [tk] at h
theorem tkB_noAsm {fk : GFK} : ∀ {Γ : List (Id × SK)} {es : List Expr} {n : Nat},
    tkB false fk Γ es = some n → noAsmL (fkSafe fk) es = true
  | _, [], _, _ => rfl
  | Γ, e :: es, _, h => by
    simp only [tkB] at h
    split at h
    · next he hs => simp only [noAsmL, tk_noAsm he, tkB_noAsm hs, Bool.and_self]
    · cases h
theorem tkL_noAsm {fk : GFK} : ∀ {Γ : List (Id × SK)} {es : List Expr} {r : List SK × Nat},
    tkL false fk Γ es = some r → noAsmL (fkSafe fk) es = true
  | _, [], _, _ => rfl
  | Γ, e :: es, _, h => by
    simp only [tkL] at h
    split at h
    · next he hs => simp only [noAsmL, tk_noAsm he, tkL_noAsm hs, Bool.and_self]
    · cases h
end

mutual
/-- The free variables of an expression of the fragment are variables of `Γ`. -/
theorem tk_free {fk : GFK} (x : Id) : ∀ {Γ : List (Id × SK)} {e : Expr} {r : SK × Nat},
    tk false fk Γ e = some r → occurs_free x e = true → (Γ.lookup x).isSome = true
  | _, .IntegerLiteral _, _, _, hx | _, .BooleanLiteral _, _, _, hx => by simp [occurs_free] at hx
  | _, .Variable y, _, h, hx => by
    simp only [occurs_free, decide_eq_true_eq] at hx; subst hx
    simp only [tk, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, -⟩ := h
    simp [hk]
  | Γ, .Equals a b, _, h, hx | Γ, .Implies a b, _, h, hx => by
    simp only [tk] at h
    split at h
    · next ha hb =>
      simp only [occurs_free, Bool.or_eq_true] at hx
      exact hx.elim (tk_free x ha) (tk_free x hb)
    · cases h
  | Γ, .Tuple es, _, h, hx => by
    simp only [tk, Option.map_eq_some_iff] at h
    obtain ⟨⟨ks, n⟩, hs, -⟩ := h
    simp only [occurs_free] at hx; exact tkL_free x hs hx
  | Γ, .TupleSelect a i, _, h, hx | Γ, .Not a, _, h, hx => by
    simp only [tk] at h
    split at h
    · next ha => simp only [occurs_free] at hx; exact tk_free x ha hx
    · cases h
  | Γ, .And es, _, h, hx | Γ, .Or es, _, h, hx => by
    simp only [tk, Option.map_eq_some_iff] at h
    obtain ⟨n, hs, -⟩ := h
    simp only [occurs_free] at hx; exact tkB_free x hs hx
  | Γ, .IfExpr c a b, _, h, hx => by
    simp only [tk] at h
    split at h
    · next hc ha hb =>
      simp only [occurs_free, Bool.or_eq_true] at hx
      exact hx.elim (tk_free x hc) fun hx => hx.elim (tk_free x ha) (tk_free x hb)
    · cases h
  | Γ, .Assume p b, _, h, _ => by
    simp only [tk] at h
    split at h
    · simp at h
    · cases h
  | Γ, .Let y v b, _, h, hx => by
    simp only [tk] at h
    split at h
    · next hv =>
      split at h
      · next hb =>
        simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hx
        rcases hx with hx | ⟨hne, hx⟩
        · exact tk_free x hv hx
        · have := tk_free x hb hx
          simpa only [List.lookup_cons, beq_false_of_ne hne] using this
      · cases h
    · cases h
  | Γ, .LessThan a b, _, h, hx | Γ, .LessEquals a b, _, h, hx | Γ, .GreaterThan a b, _, h, hx
  | Γ, .GreaterEquals a b, _, h, hx | Γ, .Plus a b, _, h, hx | Γ, .Minus a b, _, h, hx
  | Γ, .Times a b, _, h, hx => by
    simp only [tk, tkII] at h
    split at h
    · next ha hb =>
      simp only [occurs_free, Bool.or_eq_true] at hx
      exact hx.elim (tk_free x ha) (tk_free x hb)
    · cases h
  | Γ, .FunctionInvocation f tps args, _, h, hx => by
    simp only [tk] at h
    split at h
    · next ha =>
      split at h
      · next hc =>
        simp only [occurs_free, Inox.Local.fvs_closed x hc.2, Bool.false_or] at hx
        exact tkL_free x ha hx
      · cases h
    · cases h
  | _, .Lambda _ _, _, h, _ | _, .Application _ _, _, h, _ | _, .UninterpretedCall _ _ _, _, h, _
  | _, .ADT _ _ _, _, h, _ | _, .PropAssume _ _, _, h, _ => by simp [tk] at h
theorem tkB_free {fk : GFK} (x : Id) : ∀ {Γ : List (Id × SK)} {es : List Expr} {n : Nat},
    tkB false fk Γ es = some n → occurs_free_exprs x es = true → (Γ.lookup x).isSome = true
  | _, [], _, _, hx => by simp [occurs_free_exprs] at hx
  | Γ, e :: es, _, h, hx => by
    simp only [tkB] at h
    split at h
    · next he hs =>
      simp only [occurs_free_exprs, Bool.or_eq_true] at hx
      exact hx.elim (tk_free x he) (tkB_free x hs)
    · cases h
theorem tkL_free {fk : GFK} (x : Id) : ∀ {Γ : List (Id × SK)} {es : List Expr} {r : List SK × Nat},
    tkL false fk Γ es = some r → occurs_free_exprs x es = true → (Γ.lookup x).isSome = true
  | _, [], _, _, hx => by simp [occurs_free_exprs] at hx
  | Γ, e :: es, _, h, hx => by
    simp only [tkL] at h
    split at h
    · next he hs =>
      simp only [occurs_free_exprs, Bool.or_eq_true] at hx
      exact hx.elim (tk_free x he) (tkL_free x hs)
    · cases h
end

theorem SK.noAsmV_of_has {S : Safe} : ∀ {k : SK} {v : Value}, k.has v → noAsmV S v = true
  | .int, _, ⟨_, rfl⟩ | .bool, _, ⟨_, rfl⟩ => rfl
  | .nil, _, rfl => rfl
  | .cons k ks, _, ⟨a, as, rfl, ha, hs⟩ => by
    have h1 := SK.noAsmV_of_has (S := S) ha
    have h2 := SK.noAsmV_of_has (S := S) hs
    simp only [noAsmV, noAsmVs] at h1 h2 ⊢
    simp [h1, h2]

theorem tk_mem_of_lookup {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next he =>
      simp only [beq_iff_eq] at he
      cases h; subst he; exact .head _
    · exact .tail _ (tk_mem_of_lookup h)

/-- The functions of `fk` are safe where `fkOk` holds. -/
theorem safeIn_fk {P : Program} {fk : GFK} (h : fkOk false P fk = true) : SafeIn (fkSafe fk) P := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  simp only [SafeIn, safeOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun fd _ => ?_, fun i _ => ?_⟩, fun c _ => ?_⟩
  · obtain ⟨f, _, _, _, _, _⟩ := fd
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    cases hf : (fkSafe fk).fn f
    · exact .inl rfl
    · refine .inr ?_
      simp only [fkSafe, Option.isSome_iff_exists] at hf
      obtain ⟨⟨ks, k, d⟩, hl⟩ := hf
      have := List.all_eq_true.mp h _ (tk_mem_of_lookup hl)
      simp only at this
      split at this
      · next hb =>
        rw [hb]
        simp only [Bool.and_eq_true] at this
        split at this
        · next ht => exact tk_noAsm ht
        · exact absurd this.2 (by simp)
      · cases this
  · obtain ⟨⟩ := i; rfl
  · obtain ⟨⟩ := c; rfl

theorem tk_lookup_zip_none {β : Type} : ∀ {xs : List Id} {ys : List β} {x : Id}, x ∉ xs →
    (xs.zip ys).lookup x = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: xs, k :: ys, x, h => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    have : (x == y) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun e => h (e ▸ List.mem_cons_self)
    rw [this]; exact tk_lookup_zip_none fun hm => h (List.mem_cons_of_mem _ hm)

/-- A closure of a body of the fragment, in an environment of values of the kinds of the variables
that are not parameters, assumes nothing. -/
theorem noAsmV_tk {P : Program} {fk : GFK} (hfk : fkOk false P fk = true) {Γ : List (Id × SK)}
    {ps : List Param} {ks : List SK} {b : Expr} {r : SK × Nat}
    (hb : tk false fk ((param_ids ps).zip ks ++ Γ) b = some r) {e : Env} (hΓ : EnvK Γ e) :
    noAsmV (safeAll P) (.ClosureV ps b e) = true := by
  obtain ⟨tys, bs⟩ := e
  have hle := le_safeAll (safeIn_fk hfk)
  have hf : noAsmFree (fkSafe fk) b (param_ids ps) bs = true := by
    refine (Inox.Joined.noAsmFree_iff b _ bs).2 fun x v hx hs hl => ?_
    have hm := tk_free x hb hx
    have hn : ((param_ids ps).zip ks).lookup x = none :=
      tk_lookup_zip_none fun hm => by simp [Inox.Canon.mem_id_iff.mpr hm] at hs
    rw [List.lookup_append, hn, Option.none_or] at hm
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨w, hw, hkw⟩ := hΓ x k hk
    simp only [env_vars] at hw
    rw [hw] at hl; cases hl
    exact SK.noAsmV_of_has hkw
  simp only [noAsmV, noAsm_mono hle (tk_noAsm hb), noAsmFree_mono hle b _ bs hf, Bool.and_self,
    Bool.or_true]

end Inox.Semantics
