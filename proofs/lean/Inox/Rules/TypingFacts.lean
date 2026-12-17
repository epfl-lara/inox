/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Model
import Inox.Joined.TypingGraphTy

/-!
# The typings of the variables of the query as clauses of the intended model

The query assumes each of its free variables of its type, which the checker reads as the call of
the typing symbol of that type on the variable (`(typing.<T> x)`). In the intended model the
typing symbols are interpreted by `typingGS` (`TysGraph`), and the variables are the lowerings of
values of their types (`TypedVars`), so these calls are `true`: `typedVarClauses` are clauses that
hold in every model where the calls and the variables agree (`typedVarClauses_hold`), for every
type, which the coverage of the facts can take as extra clauses (`X` of `coveredITX`).
-/

namespace Inox.Rules

open SmtEval
open Smtm
open Inox.Bridge
open Inox.Semantics
open Inox.Lowered
open Inox.Joined

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The clause that the typing symbol named `xg.2` holds of the variable `xg.1` of the query: its
call on the variable, where the function of that name is one of `S` that is no predicate and whose
only parameter is of the type of the variable in `Γ`. -/
def typedVarClause (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (xg : Id × Id) :
    Option SmtTerm :=
  match S.find? (fun s => s.name == xg.2), Γ.lookup xg.1 with
  | some s, some A =>
    match s.params.map Prod.snd with
    | [B] => if !s.prop && tyBeq B A then
        some (.Apply (.UConst (nm s.name) (s.toDef D).ty) (.UConst (nm xg.1) (trT D A)))
      else none
    | _ => none
  | _, _ => none

/-- The clauses that the typing symbols hold of the variables of the query that they type. -/
def typedVarClauses (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (Tv : List (Id × Id)) :
    List SmtTerm :=
  Tv.filterMap (typedVarClause D S Γ)

variable [FunTyping] [FunCodes]

/-- The graph interprets each typing symbol `g` of `tys` by `typingGS` of the type `T` at the kind
`k` of its first entry `(g, k, T)`. -/
def TysGraph (G : Graph) (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id)
    (C : Codes) (tys : List (Id × LK × Ty)) : Prop :=
  ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) →
    G g = some (typingGS D O Ps K C (.Env [] []) k T)

/-- Each variable `x` that `Tv` types by the typing symbol `g` has a value in `env`, of its type
in `Γ`, which is the lowering of a value of the type `T` of `g` in `tys`. -/
def TypedVars (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes)
    (Γ : List (Id × Ty)) (env : Env) (tys : List (Id × LK × Ty)) (Tv : List (Id × Id)) : Prop :=
  ∀ xg ∈ Tv, ∀ A, Γ.lookup xg.1 = some A → ∃ w, lookup_var (env_vars env) xg.1 = .Ok w ∧
    HasV D w A ∧ ∃ g0 k T, tys.find? (·.1 == xg.2) = some (g0, k, T) ∧
      TypingOf O Ps K C (.Env [] []) k T w

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The clauses of the typings of the variables of the query hold in the models where the calls
and the variables agree, where the graph interprets the typing symbols by `typingGS` and the
variables are lowerings of values of their types. -/
theorem typedVarClauses_hold {Ps : Program} {K : Id → Option Id} {C : Codes}
    {tys : List (Id × LK × Ty)} {Tv : List (Id × Id)} {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hG : TysGraph G D O Ps K C tys) (hV : TypedVars D O Ps K C Γ env tys Tv)
    (hcalls : CallsOk G O P D S 1 M) (hvars : VarsOk D Γ env M) :
    ∀ c ∈ typedVarClauses D S Γ Tv, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨xg, hxg, hc⟩ := List.mem_filterMap.mp hc
  unfold typedVarClause at hc
  split at hc
  · next s A hs hA =>
    split at hc
    · next B hB =>
      split at hc
      · next hok =>
        cases hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨hprop, hBA⟩ := hok
        have hBA := tyBeq_eq _ _ hBA
        subst hBA
        have hsS := List.mem_of_find?_eq_some hs
        have hname : s.name = xg.2 := by simpa using List.find?_some hs
        obtain ⟨w, hw, hwA, g0, k, T, hT, hty⟩ := hV xg hxg B hA
        have hGg := hG _ _ _ _ hT
        rw [← hname] at hGg
        obtain ⟨v, hv⟩ := hty
        have hcall : fcall G O P 1 s.name [] [] [w] = .Ok (.BoolV true) := by
          rw [fcall_graph hGg (by decide)]
          exact typingGS_of hv
        have hF : List.Forall₂ (HasV D) [w] (s.params.map Prod.snd) := by
          rw [hB]; exact .cons hwA .nil
        have happ := hcalls.1 s hsS hprop [] [w] _ hF hcall
        have hx := hvars xg.1 B hA w hw
        rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) (.UConst (nm xg.1) (trT D B)))
            = spine (.UConst (nm s.name) (s.toDef D).ty) [.UConst (nm xg.1) (trT D B)] from rfl,
          eval_spine M _ _ rfl]
        simp only [List.map_cons, List.map_nil, hx]
        simp only [List.map_cons, List.map_nil] at happ
        rw [happ]
        rfl
      · cases hc
    · cases hc
  · cases hc

end Sound

end Inox.Rules
