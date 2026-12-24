/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Props
public import Inox.Source
public import Inox.Lowered.TypingOf
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Quantifiers where the fields of datatypes are refined

A universal quantifier of the query ranges over the values of the solver, which are all those of
the bridge, and that of the input over the values that the program types. In a program whose
constructors have refined fields, these are the same for the types that reach no refined field:
the primitive types, and the sets, maps and tuples of such types and the datatypes `ns` whose
fields are of such types and not refined (`PlainOn`). `pev_plain` is `pev` for the propositions
whose quantifiers range over these types.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- The fields of the datatypes named in `ns` are not refined: the parameters of their constructors
are their fields. -/
def PlainOn (ns : List Id) (D : List Data) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c d i fs, findCtor D c = some (d, i, fs) → ns.contains d.name = true →
      lookup_ctor cs c = .Ok (.Constructor c d.name (fs.map fun f => .Param f.1 f.2))

theorem ProgPlain.on {D : List Data} {P : Program} (h : ProgPlain D P) (ns : List Id) :
    PlainOn ns D P := by
  cases P
  exact fun c d i fs hc _ => h c d i fs hc

/-- The parameters `ps` are of types that reach no datatype but those of `ns`, whose fields don't
either. -/
def bindsPlain (ns : List Id) (D : List Data) (ps : List Param) : Bool :=
  fieldDataN ns D && (paramPairs ps).all fun p => fieldTyN ns p.2

section Sound
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {D : List Data}
  {S : List Sig} {P : Program} {ns : List Id}

include hO hTW in
/-- The program types the values of the bridge of the types that reach no refined field. -/
theorem typed_plainOn (hD : DataOk D) (hsd : fieldDataN ns D = true) (hPD : ProgData D P)
    (hpl : PlainOn ns D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → fieldTyN ns T = true →
      FragTy D T → HasV D u T → NodupV D u → O.has_type P env u T = true
  | 0, _, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, u, T, env, hk, hs, hT, hv, hn => by
    have ih := typed_plainOn hD hsd hPD hpl k
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | (cases hs; done))
    case IntegerType => exact has_type_of_hasV_prim hO (.inl rfl) hv env
    case BooleanType => exact has_type_of_hasV_prim hO (.inr (.inl rfl)) hv env
    case StringType => exact has_type_of_hasV_prim hO (.inr (.inr (.inr rfl))) hv env
    case BVType => exact has_type_of_hasV_prim hO (.inr (.inr (.inl ⟨_, _, rfl⟩))) hv env
    case RealType => exact (real_has_type_iff hO).mpr hv
    case SetType A =>
      obtain ⟨B, xs, rfl, hB, -, hxs⟩ := hasV_set hv
      simp only [NodupV, nodupVs_iff] at hn
      refine (has_type_set hO hTW).mpr ⟨B, xs, rfl, ?_, fun x hx =>
        ih x A env (set_sizes hk x hx) hs hT.1 (hxs x hx) (hn.2 x hx), 0, ?_⟩
      · rw [resolve_frag hO _ A hT.1, erase_frag hT.1, hB]
      · rw [distinct_of_eq (κ := trV D) hO
          (fun a ha => no_closure_hasV (eqTy_field hs hT.2) (hxs a ha))
          fun a ha b hb => value_eq_hasV hD hO P hPD (eqTy_field hs hT.2) (hxs a ha) (hxs b hb)]
        exact congrArg _ (decide_eq_true hn.1)
    case MapType A B =>
      obtain ⟨A', B', es, d, rfl, hA', hB', -, -, -, hd, hes⟩ := hasV_map hv
      simp only [NodupV, nodupEs_iff] at hn
      obtain ⟨hdz, hesz⟩ := map_sizes hk
      have hks := keys_hasV hes
      refine (has_type_map hO hTW).mpr ⟨A', B', es, d, rfl, ?_, ?_,
        ih d B env hdz hs.2 hT.2.1 hd hn.2.1, fun a b hab => ⟨?_, ?_⟩, 0, ?_⟩
      · rw [resolve_frag hO _ A hT.1, erase_frag hT.1, hA']
      · rw [resolve_frag hO _ B hT.2.1, erase_frag hT.2.1, hB']
      · exact ih a A env (hesz _ hab).1 hs.1 hT.1 (hes _ hab).1 (hn.2.2 _ hab).1
      · exact ih b B env (hesz _ hab).2 hs.2 hT.2.1 (hes _ hab).2 (hn.2.2 _ hab).2
      · rw [distinct_of_eq (κ := trV D) hO
          (fun a ha => no_closure_hasV hT.2.2.2.1 (hks a ha))
          fun a ha b hb => value_eq_hasV hD hO P hPD hT.2.2.2.1 (hks a ha) (hks b hb)]
        exact congrArg _ (decide_eq_true hn.1)
    case TupleType Ts =>
      cases u <;> simp only [HasV] at hv
      rename_i vs
      simp only [NodupV] at hn
      refine (has_type_tuple hO hTW).mpr ⟨vs, rfl, ?_⟩
      have hf := fieldTyN_fields hs hT
      have hz := tup_sizes hk
      have h2 := forall₂_hasV_nodup.mpr ⟨hv.2, hn⟩
      clear hk hv hn hs hT
      induction h2 with
      | nil => exact .nil
      | cons h _ ihs =>
        exact .cons (ih _ _ env (hz _ (.head _)) (hf _ (.head _)).1 (hf _ (.head _)).2 h.1 h.2)
          (ihs (fun T hT => hf T (.tail _ hT)) fun v hv => hz v (.tail _ hv))
    case ADTType s args =>
      cases u <;> simp only [HasV] at hv
      rename_i c tps vs
      obtain ⟨rfl, d, i, fs, hc, rfl, hvs⟩ := hv
      simp only [NodupV] at hn
      cases P with
      | Program fns cs ss is fe ft =>
      obtain ⟨hd, hi⟩ := findCtor_spec hc
      have hf : ∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2 := fun f hf =>
        ⟨fieldTyN_field hsd hd hs (List.mem_of_getElem? hi) hf,
          hD.fields d hd _ (List.mem_of_getElem? hi) f hf⟩
      have hz : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
        have := List.sizeOf_lt_of_mem hv
        simp only [Value.ADTV.sizeOf_spec] at hk
        omega
      refine (has_type_adt hO hTW).mpr ⟨c, [], vs, c, _, d.name, [], none, none, rfl,
        hpl c d i fs hc hs, (hPD.1 c d i fs hc).2, by simp [hO.resolve_all], ?_,
        fun _ h => by cases h⟩
      have h2 := forall₂_hasV_nodup.mpr ⟨hvs, hn⟩
      clear hk hvs hn hs hT hc hi hd
      generalize (Env.Env (bind_types [] [] (env_types env)) [] : Env) = E
      induction fs generalizing vs E with
      | nil => cases h2; trivial
      | cons f fs ihs =>
        cases h2 with
        | cons h h2 =>
          exact ⟨ih _ _ E (hz _ (.head _)) (hf _ (.head _)).1 (hf _ (.head _)).2 h.1 h.2,
            ihs _ (fun g hg => hf g (.tail _ hg)) (fun v hv => hz v (.tail _ hv)) h2 _⟩

include hO hTW in
/-- The agreement of a universal quantifier whose parameters `bindsPlain` accepts. -/
theorem ev_foralls_plain (hS : SigOk D S) (hPD : ProgData D P) (hpl : PlainOn ns D P)
    {Γ : List (Id × Ty)} {ps : List (Id × Ty)} {b : Expr}
    (hok : bindsPlain ns D (ps.map fun p => .Param p.1 p.2) = true) (hne : ps ≠ [])
    (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hR : ∀ p ∈ ps, smtNoReal (trT D p.2) = true)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (ih : ∀ m, Ev G O P D S m (ps ++ Γ) b .BooleanType) {env : Env} (hE : EnvTy D Γ env)
    (hns : partialFns P = true → NSAt G O P D env ps b) :
    QAllAt G O P D S Γ env (ps.map fun p => .Param p.1 p.2) b := by
  simp only [bindsPlain, paramPairs_map, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hsd, hok⟩ := hok
  refine ev_foralls_at hO hS hne hB hR hn (fun env vs h => ?_) (fun env vs h => ?_) hb ih hE hns
  · replace h := (params_have_types_iff hO hTW).mp h
    clear hne hR hn hb ih hok hns
    induction ps generalizing vs env with
    | nil => cases vs <;> simp_all [ParamsTyped]
    | cons p ps ihp =>
      cases vs with
      | nil => simp [ParamsTyped] at h
      | cons v vs =>
        exact .cons (hasV_of_has_typeC hO hTW hS.data hPD (hB p (.head _)) h.1)
          (ihp (fun q hq => hB q (.tail _ hq)) _ _ h.2)
  · refine (params_have_types_iff hO hTW).mpr ?_
    clear hne hR hn hb ih hns
    induction h generalizing env with
    | nil => trivial
    | cons h _ ihp =>
      exact ⟨typed_plainOn hO hTW hS.data hsd hPD hpl _ _ _ env (Nat.lt_succ_self _)
          (hok _ (.head _)) (hB _ (.head _)).ty h.1 h.2,
        ihp (fun q hq => hB q (.tail _ hq)) (fun q hq => hok q (.tail _ hq)) _⟩

/-- `bindsPlain`, or, where `plain` is set, any parameters. -/
def bindsOk (plain : Bool) (ns : List Id) (D : List Data) (ps : List Param) : Bool :=
  plain || bindsPlain ns D ps

include hO hTW in
/-- `pev`, in a program whose fields may be refined, for the propositions whose quantifiers range
over types that reach no refined field. -/
theorem pev_plain (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P) {plain : Bool}
    (hpl : plain = true → ProgPlain D P) (hpn : PlainOn ns D P) (hct : ∀ m, CallTy G O P D S m)
    {Γ : List (Id × Ty)} {e : Expr} {pc : Bool} (h : PTy D S pc Γ e)
    (hk : quantsB (bindsOk plain ns D) e = true) :
    ∀ n env b, EnvTy D Γ env → EnvBd Γ env → ftruth G O P n env e = .Ok b →
      ∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) → (pc = true → ∀ m, PCallsOk G O P D S m M) →
        VarsOk D Γ env M → __smtx_model_eval M (tr D S Γ e) = .Boolean b :=
  fun n env b hE hBd => pev_of hO hty hS hPD hct (fun _ _ _ _ hok hne hB hR hn hq hev hE hns =>
    (Bool.or_eq_true_iff.mp hok).elim
      (fun h => ev_foralls_env hO hS hPD (hpl h) hne hB hR hn hq hev hE hns)
      (fun h => ev_foralls_plain hO hTW hS hPD hpn h hne hB hR hn hq hev hE hns)) h hk
    n env b hE hBd nofun

end Sound

/-! ## The datatypes without refined fields -/

/-- The datatypes of `D` none of whose constructors has a refined field in `R`, and whose fields
are of the types that `fieldTyN` allows over such datatypes. -/
def plainNames (R : List Refinement) (D : List Data) : List Id :=
  let D' := D.filter fun d => d.ctors.all fun c => R.all fun r => r.1 != c.1
  let ns := (List.range (D'.length + 1)).foldl (fun ns _ =>
    (D'.filter fun d => ns.contains d.name &&
      d.ctors.all fun c => c.2.all fun f => fieldTyN ns f.2).map Data.name) (D'.map Data.name)
  ns.filter fun n => D.all fun d => d.name != n || d.ctors.all fun c => R.all fun r => r.1 != c.1

/-- The program of the refinements `R` doesn't refine the fields of `plainNames`. -/
theorem plainOn_programWithR {D : List Data} {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} :
    PlainOn (plainNames R D) D (programWithR D R eqs extra fe) := by
  intro c d i fs hc hn
  rw [lookup_ctor_ofR R hc]
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  have hr : ∀ r ∈ R, r.1 ≠ c := by
    simp only [plainNames, List.contains_iff_mem, List.mem_filter, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne] at hn
    exact ((hn.2 d hd).resolve_left fun h => h rfl) _ (List.mem_of_getElem? hi)
  have hf : ∀ f T, refineTy R c f T = T := fun f T => by
    unfold refineTy
    rw [List.find?_eq_none.mpr fun r hr' => by simp [hr r hr']]
  simp [refineParams, hf]

end Inox.TypedTerms
