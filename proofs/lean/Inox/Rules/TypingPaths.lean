/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.TypingFacts
import Inox.Reached.Sound
import Inox.Lowered.TypingFields

/-!
# The typings of the fields of the variables of the query as clauses of the intended model

A variable of the query that a typing symbol types holds the lowering of a value of its type
(`TypedVars`). Where that type is a datatype, the fields of the value are of the types of the
parameters of its constructor (`Inox.Lowered.typingOf_field`), so the selections of the variable
under the testers of their constructors hold lowerings of values of the types of the fields, and so
on along chains of selections (`typedPath`, `typedPath_sound`). The typing symbol of the type of
the field then holds of the selection, which the clause `(ite guards (typing.T sel) true)` states
(`typedPathClause`), true in every model where the calls and the variables agree
(`typedPathClauses_hold`), for every type of field that mentions no variable in its refinements.

These are the clauses that the unfoldings of the typings of datatypes (`typing result`) need: the
result of the typing of a selection of a typed variable is `true`, and so is the typing of each of
its fields under the tester of its constructor.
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
set_option linter.internalConstructors false

variable [FunTyping] [FunCodes]

/-- The type of the parameter `j` of the fields `fs`. -/
def fieldParamTy (fs : List Param) (j : Nat) : Option Ty :=
  match fs[j]? with
  | some (.Param _ U) => some U
  | none => none

/-- The type of the field `j` of the constructors of the sort `sI` of the input that `K` lowers to
the constructor `c'`, where they all have the same, which mentions no variable in its refinements;
`none` where they don't or there is none. -/
def fieldTyOf (cs : List Constructor) (K : Id → Option Id) (sI c' : Id) (j : Nat) : Option Ty :=
  let cands := cs.filter fun ct => match ct with
    | .Constructor c s _ => K c == some c' && s == sI
  match cands with
  | [] => none
  | .Constructor _ _ fs :: _ => match fieldParamTy fs j with
    | some U =>
      if cands.all (fun ct => match ct with
          | .Constructor _ _ fs' => match fieldParamTy fs' j with
            | some U' => tyBeq U' U
            | none => false) && closedIn 64 [] U then some U else none
    | none => none

/-- The constructor that `lookup_ctor` finds is one of the constructors, of that name. -/
theorem lookup_ctor_found : ∀ {cs : List Constructor} {c c0 s : Id} {fs : List Param},
    lookup_ctor cs c = .Ok (.Constructor c0 s fs) → c0 = c ∧ Constructor.Constructor c0 s fs ∈ cs
  | [], _, _, _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s' fs' :: cs, c, c0, s, fs, h => by
    unfold lookup_ctor at h
    simp only at h
    split at h
    · next hcd =>
      cases h
      exact ⟨hcd.symm, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := lookup_ctor_found h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- The type that `fieldTyOf` gives is that of the field of each of those constructors, and
mentions no variable in its refinements. -/
theorem fieldTyOf_spec {cs : List Constructor} {K : Id → Option Id} {sI c' : Id} {j : Nat}
    {U : Ty} (h : fieldTyOf cs K sI c' j = some U) {c c0 : Id} {fs : List Param}
    (hK : K c = some c') (hc : lookup_ctor cs c = .Ok (.Constructor c0 sI fs)) :
    closedIn 64 [] U = true ∧ ∃ x, fs[j]? = some (.Param x U) := by
  obtain ⟨rfl, hmem⟩ := lookup_ctor_found hc
  unfold fieldTyOf at h
  simp only at h
  split at h
  · cases h
  · next fs0 hcands =>
    split at h
    · next U0 hU0 =>
      split at h
      · next hall =>
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true] at hall
        refine ⟨hall.2, ?_⟩
        have := hall.1 _ (List.mem_filter.mpr ⟨hmem, by simp [hK]⟩)
        simp only at this
        cases hpj : fieldParamTy fs j with
        | none => rw [hpj] at this; cases this
        | some U' =>
          rw [hpj] at this
          have hU := tyBeq_eq _ _ this
          subst hU
          unfold fieldParamTy at hpj
          split at hpj
          · next x U'' hj => cases hpj; exact ⟨x, hj⟩
          · cases hpj
      · cases h
    · cases h

/-- The testers along `t`, a selection of fields of datatypes from a variable of `Γ` that a typing
symbol types in `Tv`, within `n` selectors, with the kind and the type of the input that the value
of `t` is the lowering of a value of, and its type in the query. -/
def typedPath (D : List Data) (cs : List Constructor) (K : Id → Option Id) (Γ : List (Id × Ty))
    (tys : List (Id × LK × Ty)) (Tv : List (Id × Id)) :
    Nat → SmtTerm → Option (List SmtTerm × LK × Ty × Ty)
  | 0, _ => none
  | _ + 1, .UConst s T =>
    match Γ.find? (fun xA => decide (nm xA.1 = s)) with
    | some (x, _) => match Γ.lookup x, Tv.find? (·.1 == x) with
      | some A, some (_, g) => match tys.find? (·.1 == g) with
        | some (_, k, U) => if T = trT D A then some ([], k, U, A) else none
        | none => none
      | _, _ => none
    | none => none
  | n + 1, .Apply (.DtSel s dd i j) t =>
    match typedPath D cs K Γ tys Tv n t, dataOfSort D s dd with
    | some (gs, .any, .ADTType sI [], .ADTType _ []), some d => match d.ctors[i]? with
      | some (c', fs) => match fs[j]? with
        | some (_, Aj) => match fieldTyOf cs K sI c' j with
          | some U => some (gs ++ [.Apply (.DtTester s dd i) t], .any, U, Aj)
          | none => none
        | none => none
      | none => none
    | _, _ => none
  | _ + 1, _ => none

/-- The clause that the typing symbol of the call `(g t)` holds of `t`, a selection of a typed
variable (`typedPath`) of the type of the symbol, under the testers along `t`. -/
def typedPathClause (D : List Data) (S : List Sig) (cs : List Constructor) (K : Id → Option Id)
    (Γ : List (Id × Ty)) (tys : List (Id × LK × Ty)) (Tv : List (Id × Id)) :
    SmtTerm → Option SmtTerm
  | .Apply (.UConst g ty) t => match typedPath D cs K Γ tys Tv 32 t with
    | some (gs, .any, U, A) => match S.find? (fun s => decide (nm s.name = g)) with
      | some s => match s.params.map Prod.snd, tys.find? (·.1 == s.name) with
        | [B], some (_, .any, T) =>
          if !s.prop && tyBeq B A && tyBeq T U && decide (ty = (s.toDef D).ty) then
            some (.ite (andAll gs) (.Apply (.UConst g ty) t) (.Boolean true))
          else none
        | _, _ => none
      | none => none
    | _ => none
  | _ => none

/-- The calls of typing symbols of `ts` (the right sides of definitions `(= tp (typing.T t))`), as
`typedPathClause`s. -/
def typedPathClauses (D : List Data) (S : List Sig) (cs : List Constructor) (K : Id → Option Id)
    (Γ : List (Id × Ty)) (tys : List (Id × LK × Ty)) (Tv : List (Id × Id)) (ts : List SmtTerm) :
    List SmtTerm :=
  (ts.filterMap fun t => match t with
    | .eq _ u => typedPathClause D S cs K Γ tys Tv u
    | _ => none).eraseDups

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A selection of a typed variable under the testers along it holds the lowering of a value of
the type that `typedPath` gives, of its type in the query. -/
theorem typedPath_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {K : Id → Option Id} {C : Codes}
    {tys : List (Id × LK × Ty)} {Tv : List (Id × Id)} {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hV : TypedVars D O (.Program fns cs ss is fe ft) K C Γ env tys Tv)
    (hvars : VarsOk D Γ env M) :
    ∀ (n : Nat) (t : SmtTerm) (gs : List SmtTerm) (k : LK) (U A : Ty),
      typedPath D cs K Γ tys Tv n t = some (gs, k, U, A) →
      (∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      ∃ w, __smtx_model_eval M t = trV D w ∧ HasV D w A ∧
        TypingOf O (.Program fns cs ss is fe ft) K C (.Env [] []) k U w
  | 0, _, _, _, _, _, h, _ => by simp [typedPath] at h
  | n + 1, t, gs, k, U, A, h, hg => by
    cases t with
    | UConst s T =>
      simp only [typedPath] at h
      split at h
      · next x A0 hx =>
        have hxs := List.find?_some hx
        simp only [decide_eq_true_eq] at hxs
        split at h
        · next A x' g hA hxg =>
          split at h
          · next g0 k' U' hT =>
            split at h
            · next hTA =>
              cases h
              have hxg1 : x' = x := by simpa using List.find?_some hxg
              subst hxg1
              have hmem := List.mem_of_find?_eq_some hxg
              obtain ⟨w, hw, hwA, g0', k'', T', hT', hty⟩ := hV (x', g) hmem A hA
              rw [hT] at hT'
              cases hT'
              refine ⟨w, ?_, hwA, hty⟩
              rw [← hxs, hTA]
              exact hvars x' A hA w hw
            · cases h
          · cases h
        · cases h
      · cases h
    | Apply f t0 =>
      cases f with
      | DtSel s dd i j =>
        simp only [typedPath] at h
        split at h
        · next gs0 sI a d hp hds =>
          split at h
          · next c' fs hci =>
            split at h
            · next f Aj hfj =>
              split at h
              · next U0 hU0 =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                have hg0 : ∀ g ∈ gs0, __smtx_model_eval M g = .Boolean true :=
                  fun g hg' => hg g (List.mem_append_left _ hg')
                have htst : __smtx_model_eval M (.Apply (.DtTester s dd i) t0) = .Boolean true :=
                  hg _ (List.mem_append_right _ (List.mem_singleton_self _))
                obtain ⟨w, hw, hwA, hwT⟩ := typedPath_sound hO hTW hD hV hvars n t0 gs0 .any
                  (.ADTType sI []) (.ADTType a []) hp hg0
                obtain ⟨hd, rfl, rfl⟩ := dataOfSort_spec hds
                obtain ⟨c2, vs, d2, i2, fs2, rfl, hc2, -, hvs⟩ := hasV_data hwA
                simp only [__smtx_model_eval, hw] at htst
                obtain ⟨rfl, rfl, hsel⟩ := eval_sel_of_tester (M := M) (j := j) hD hd hc2 hvs htst
                have hcf := (findCtor_spec hc2).2
                rw [hci] at hcf
                cases hcf
                obtain ⟨vj, hvj, hselv⟩ := hsel f _ hfj
                obtain ⟨cI, c'', tps', vs', c0, fields, hweq, hK, hlc, hfields⟩ :=
                  typingOf_field hO hTW hwT
                cases hweq
                obtain ⟨hcl, x, hxj⟩ := fieldTyOf_spec hU0 hK hlc
                refine ⟨vj, ?_, ?_, hfields j x U0 vj 64 hxj hvj hcl⟩
                · simp only [__smtx_model_eval, hw]
                  exact hselv
                · exact Inox.Bridge.forall₂_getElem? hvs hvj (by simp [hfj])
              · cases h
            · cases h
          · cases h
        · cases h
      | _ => simp [typedPath] at h
    | _ => simp [typedPath] at h

/-- The conjunction of Booleans is a Boolean. -/
theorem andAll_bool {M : SmtModel} : ∀ {gs : List SmtTerm},
    (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) →
    ∃ b, __smtx_model_eval M (andAll gs) = .Boolean b
  | [], _ => ⟨true, rfl⟩
  | g :: gs, h => by
    obtain ⟨b1, h1⟩ := h g List.mem_cons_self
    obtain ⟨b2, h2⟩ := andAll_bool (gs := gs) fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    simp only [andAll, __smtx_model_eval, h1, h2, __smtx_model_eval_and]
    exact ⟨_, rfl⟩

/-- The testers along a path are Booleans. -/
theorem typedPath_testers {D : List Data} {cs : List Constructor} {K : Id → Option Id}
    {Γ : List (Id × Ty)} {tys : List (Id × LK × Ty)} {Tv : List (Id × Id)} :
    ∀ (n : Nat) (t : SmtTerm) (gs : List SmtTerm) (k : LK) (U A : Ty),
      typedPath D cs K Γ tys Tv n t = some (gs, k, U, A) →
      ∀ g ∈ gs, ∃ s dd i u, g = .Apply (.DtTester s dd i) u
  | 0, _, _, _, _, _, h => by simp [typedPath] at h
  | n + 1, t, gs, k, U, A, h => by
    cases t with
    | UConst s T =>
      simp only [typedPath] at h
      split at h
      · split at h
        · split at h
          · split at h
            · cases h; intro g hg; cases hg
            · cases h
          · cases h
        · cases h
      · cases h
    | Apply f t0 =>
      cases f with
      | DtSel s dd i j =>
        simp only [typedPath] at h
        split at h
        · next gs0 sI a d hp hds =>
          split at h
          · split at h
            · split at h
              · cases h
                intro g hg
                rcases List.mem_append.mp hg with hg | hg
                · exact typedPath_testers n t0 gs0 _ _ _ hp g hg
                · simp only [List.mem_singleton] at hg
                  exact ⟨s, dd, i, t0, hg⟩
              · cases h
            · cases h
          · cases h
        · cases h
      | _ => simp [typedPath] at h
    | _ => simp [typedPath] at h

/-- The clauses of the typings of the selections of the typed variables hold in the models where
the calls and the variables agree, where the graph interprets the typing symbols by `typingGS` and
the variables are lowerings of values of their types. -/
theorem typedPathClauses_hold (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {K : Id → Option Id} {C : Codes}
    {tys : List (Id × LK × Ty)} {Tv : List (Id × Id)} {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} {ts : List SmtTerm}
    (hG : TysGraph G D O (.Program fns cs ss is fe ft) K C tys)
    (hV : TypedVars D O (.Program fns cs ss is fe ft) K C Γ env tys Tv)
    (hcalls : CallsOk G O P D S 1 M) (hvars : VarsOk D Γ env M) :
    ∀ c ∈ typedPathClauses D S cs K Γ tys Tv ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hc)
  split at hc
  · next _ u =>
    unfold typedPathClause at hc
    split at hc
    · next g ty t0 =>
      split at hc
      · next gs U A hp =>
        split at hc
        · next s hs =>
          split at hc
          · next B g0 T hB hT =>
            split at hc
            · next hok =>
              cases hc
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
              obtain ⟨⟨⟨hprop, hBA⟩, hTU⟩, hty⟩ := hok
              have hBA := tyBeq_eq _ _ hBA
              have hTU := tyBeq_eq _ _ hTU
              subst hBA hTU hty
              have hname : nm s.name = g := by simpa using List.find?_some hs
              subst hname
              have hsS := List.mem_of_find?_eq_some hs
              obtain ⟨b, hb⟩ := andAll_bool (M := M) (gs := gs) fun g hg => by
                obtain ⟨s', dd, i, u', rfl⟩ := typedPath_testers 32 t0 gs _ _ _ hp g hg
                exact ⟨_, rfl⟩
              show __smtx_model_eval_ite _ _ _ = _
              rw [hb]
              cases b
              · rfl
              · obtain ⟨w, hw, hwA, hty⟩ := typedPath_sound hO hTW hD hV hvars 32 t0 gs .any T B
                  hp (andAll_true hb)
                have hGg := hG _ _ _ _ hT
                obtain ⟨v, hv⟩ := hty
                have hcall : fcall G O P 1 s.name [] [] [w] = .Ok (.BoolV true) := by
                  rw [fcall_graph hGg (by decide)]
                  exact typingGS_of hv
                have hF : List.Forall₂ (HasV D) [w] (s.params.map Prod.snd) := by
                  rw [hB]; exact .cons hwA .nil
                have happ := hcalls.1 s hsS hprop [] [w] _ hF hcall
                show __smtx_model_eval M (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) t0) = _
                rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) t0)
                    = spine (.UConst (nm s.name) (s.toDef D).ty) [t0] from rfl,
                  eval_spine M _ _ rfl]
                simp only [List.map_cons, List.map_nil, hw]
                simp only [List.map_cons, List.map_nil] at happ
                rw [happ]
                rfl
            · cases hc
          · cases hc
        · cases hc
      · cases hc
    · cases hc
  · cases hc

end Sound

/-! ## The typings of terms of constructors without fields -/

/-- The application of the value `x` of an application of a constructor to the value `y`. -/
def appVal : Option SmtValue → Option SmtValue → Option SmtValue
  | some (.DtCons s d i), some va => match va with
    | .NotValue => none
    | _ => some (.Apply (.DtCons s d i) va)
  | some (.Apply g w), some va => match va with
    | .NotValue => none
    | _ => some (.Apply (.Apply g w) va)
  | _, _ => none

theorem appVal_eval (M : SmtModel) {x y : Option SmtValue} {v : SmtValue}
    (h : appVal x y = some v) :
    ∃ vf va, x = some vf ∧ y = some va ∧ __smtx_model_eval_apply M vf va = v := by
  rcases x with _ | vf <;> rcases y with _ | va
  · simp [appVal] at h
  · simp [appVal] at h
  · cases vf <;> simp [appVal] at h
  · refine ⟨vf, va, rfl, rfl, ?_⟩
    cases vf <;> simp only [appVal, reduceCtorEq] at h <;>
      (cases va <;> simp_all [__smtx_model_eval_apply])

/-- The value of `t`, a term of literals, applications of constructors and selections of fields
of those, which every model gives it. -/
def litVal : SmtTerm → Option SmtValue
  | .Numeral i => some (.Numeral i)
  | .Boolean b => some (.Boolean b)
  | .DtCons s d i => some (.DtCons s d i)
  | .Apply (.DtSel s d i j) t => match litVal t with
    | some v => match __smtx_apply_head_value v with
      | .DtCons s' d' i' =>
        if decide (SmtTerm.DtCons s' d' i' = .DtCons s d i) then
          some (__smtx_apply_arg_nth_value v j (__smtx_dt_num_sels (__smtx_dd_lookup s d) i))
        else none
      | _ => none
    | none => none
  | .Apply f a => appVal (litVal f) (litVal a)
  | _ => none

theorem litVal_apply {f a : SmtTerm} (hf : Inox.Fresh.plainHead f = true) :
    litVal (.Apply f a) = appVal (litVal f) (litVal a) := by
  cases f <;> first | rfl | simp [Inox.Fresh.plainHead] at hf

/-- The value that `litVal` gives is the value of the term in every model. -/
theorem litVal_eval (M : SmtModel) (t : SmtTerm) {v : SmtValue} (h : litVal t = some v) :
    __smtx_model_eval M t = v := by
  unfold litVal at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · next s d i j t0 =>
    split at h
    · next w hw =>
      split at h
      · next s' d' i' hh =>
        split at h
        · next he =>
          cases h
          simp only [decide_eq_true_eq, SmtTerm.DtCons.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          simp only [__smtx_model_eval, litVal_eval M t0 hw, __smtx_model_eval_dt_sel, hh,
            native_veq, native_ite, decide_true, ↓reduceIte]
        · cases h
      · cases h
    · cases h
  · next f a _ =>
    obtain ⟨vf, va, hf, ha, he⟩ := appVal_eval M h
    have hp : Inox.Fresh.plainHead f = true := by
      cases f <;> first | rfl | simp [litVal] at hf
    rw [Inox.Fresh.eval_apply_plain M hp a, litVal_eval M f hf, litVal_eval M a ha, he]
  · cases h
termination_by sizeOf t

/-- The constructor `c'` of Logos lowers a constructor of the sort `sI` of the input of no fields,
the first of its name, and `sI` has no type parameters and no invariant. -/
def nullaryOf (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id) (sI c' : Id) :
    Bool :=
  match (cs.filter fun ct => match ct with
      | .Constructor c s _ => K c == some c' && s == sI).head? with
  | some (.Constructor c _ _) => match lookup_ctor cs c, lookup_sort ss sI with
    | .Ok (.Constructor _cn s []), .Ok (.Sort _s0 [] none _eqo) => s == sI
    | _, _ => false
  | none => false

/-- The clause that the typing symbol of the call `(g t)` holds of `t`, a term whose value in
every model (`litVal`) is a constructor of no fields of the type of the symbol. -/
def nullaryClause (D : List Data) (S : List Sig) (cs : List Constructor) (ss : List ADTSort)
    (K : Id → Option Id) (tys : List (Id × LK × Ty)) : SmtTerm → Option SmtTerm
  | .Apply (.UConst g ty) t => match litVal t with
    | some (.DtCons s dd i) => match dataOfSort D s dd with
      | some d => match d.ctors[i]? with
        | some (c', _) => match findCtor D c' with
          | some (d', i', fs) =>
            if decide (nm d'.name = s ∧ d'.decl = dd ∧ i' = i) && fs.isEmpty then
              match S.find? (fun s => decide (nm s.name = g)) with
              | some sg => match sg.params.map Prod.snd, tys.find? (·.1 == sg.name) with
                | [B], some (_, .any, .ADTType sI []) =>
                  if !sg.prop && tyBeq B (.ADTType d'.name []) && nullaryOf cs ss K sI c' &&
                      decide (ty = (sg.toDef D).ty) then
                    some (.Apply (.UConst g ty) t)
                  else none
                | _, _ => none
              | none => none
            else none
          | none => none
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- The calls of typing symbols of `ts` (the right sides of definitions `(= tp (typing.T t))`), as
`nullaryClause`s. -/
def nullaryClauses (D : List Data) (S : List Sig) (cs : List Constructor) (ss : List ADTSort)
    (K : Id → Option Id) (tys : List (Id × LK × Ty)) (ts : List SmtTerm) : List SmtTerm :=
  (ts.filterMap fun t => match t with
    | .eq _ u => nullaryClause D S cs ss K tys u
    | _ => none).eraseDups

section Nullary
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A constructor that `nullaryOf` accepts lowers a value of the sort, of no fields. -/
theorem typingOf_nullary (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {K : Id → Option Id} {C : Codes} {sI c' : Id}
    (h : nullaryOf cs ss K sI c' = true) :
    ∃ c, LTyped O (.Program fns cs ss is fe ft) K C (.Env [] []) .any (.ADTType sI [])
      (.ADTV c [] []) (.ADTV c' [] []) := by
  unfold nullaryOf at h
  split at h
  · next c s0 fs0 hhd =>
    have hmem := List.mem_of_mem_head? hhd
    obtain ⟨-, hK⟩ := List.mem_filter.mp hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hK
    split at h
    · next cn s1 s0 eqo hc hs =>
      simp only [beq_iff_eq] at h
      subst h
      refine ⟨c, (has_type_adt hO hTW).mpr ⟨c, [], [], cn, [], s0, [], none, eqo, rfl, hc, hs,
        ?_, trivial, fun f hf => by cases hf⟩, ?_⟩
      · rw [hO.resolve_all]; rfl
      · exact VR.adt hK.1 VRs.nil
    · cases h
  · cases h

/-- The clauses of the typings of terms of constructors of no fields hold in the models where the
calls agree, where the graph interprets the typing symbols by `typingGS`. -/
theorem nullaryClauses_hold (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {K : Id → Option Id} {C : Codes}
    {tys : List (Id × LK × Ty)} {M : SmtModel} {ts : List SmtTerm}
    (hG : TysGraph G D O (.Program fns cs ss is fe ft) K C tys)
    (hcalls : CallsOk G O P D S 1 M) :
    ∀ c ∈ nullaryClauses D S cs ss K tys ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hc)
  split at hc
  · next _ u =>
    unfold nullaryClause at hc
    split at hc
    · next g ty t0 =>
      split at hc
      · next s dd i hlit =>
        split at hc
        · next d hd =>
          split at hc
          · next c' fs0 hci =>
            split at hc
            · next d' i' fs hfc =>
              split at hc
              · next hok =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
                obtain ⟨⟨hn, hdd, hii⟩, rfl⟩ := hok
                split at hc
                · next sg hs =>
                  split at hc
                  · next B g0 sI hB hT =>
                    split at hc
                    · next hok2 =>
                      cases hc
                      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok2
                      obtain ⟨⟨⟨hprop, hBA⟩, hnul⟩, hty⟩ := hok2
                      have hBA := tyBeq_eq _ _ hBA
                      subst hBA hty
                      have hname : nm sg.name = g := by simpa using List.find?_some hs
                      subst hname
                      have hsS := List.mem_of_find?_eq_some hs
                      obtain ⟨cI, hv⟩ := typingOf_nullary hO hTW (fns := fns) (is := is)
                        (fe := fe) (ft := ft) (C := C) hnul
                      have hGg := hG _ _ _ _ hT
                      have hcall : fcall G O P 1 sg.name [] [] [.ADTV c' [] []] =
                          .Ok (.BoolV true) := by
                        rw [fcall_graph hGg (by decide)]
                        exact typingGS_of hv
                      have hwA : HasV D (.ADTV c' [] []) (.ADTType d'.name []) :=
                        hasV_adt hfc (by simp)
                      have hF : List.Forall₂ (HasV D) [.ADTV c' [] []]
                          (sg.params.map Prod.snd) := by
                        rw [hB]; exact .cons hwA .nil
                      have happ := hcalls.1 sg hsS hprop [] [.ADTV c' [] []] _ hF hcall
                      have hw : __smtx_model_eval M t0 = trV D (.ADTV c' [] []) := by
                        rw [litVal_eval M _ hlit]
                        simp only [trV, hfc, trVs]
                        rw [hn, hdd, hii]
                      show __smtx_model_eval M
                        (SmtTerm.Apply (.UConst (nm sg.name) (sg.toDef D).ty) t0) = _
                      rw [show (SmtTerm.Apply (.UConst (nm sg.name) (sg.toDef D).ty) t0)
                          = spine (.UConst (nm sg.name) (sg.toDef D).ty) [t0] from rfl,
                        eval_spine M _ _ rfl]
                      simp only [List.map_cons, List.map_nil, hw]
                      simp only [List.map_cons, List.map_nil] at happ
                      rw [happ]
                      rfl
                    · cases hc
                  · cases hc
                · cases hc
              · cases hc
            · cases hc
          · cases hc
        · cases hc
      · cases hc
    · cases hc
  · cases hc

end Nullary

end Inox.Rules
