/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Joined.ClosedEnv
public import Inox.Lowered.TypingOf
public import Inox.Lowered.ConjunctsSound
public import Inox.Joined.LamTR
public import Inox.Joined.FnTyErase
public import Inox.Joined.ChainLower
import all Inox.FEval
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
# The values of the paths of the input

An expression of the input that selects components of a variable of the input, of tuples and of
values of datatypes, has a value of its type (`depTy`), at any fuel, where the variables that the
type mentions have their values (`depEnv`). A typing symbol of the query of that type holds of its
lowering (`pathTypedAsm`, `depTypedAsm`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

theorem bind_types_zip_nil : ∀ {tparams : List Id} {tps : List Ty} (tenv : List TypeBinding),
    tparams.zip tps = [] → bind_types tparams tps tenv = []
  | [], _, _, _ => by simp [bind_types]
  | _ :: _, [], _, _ => by simp [bind_types]
  | _ :: _, _ :: _, _, h => by simp at h

/-- The sorts of `plainOk` are plain (`Inox.Local.PlainSorts`). -/
theorem plainOk_plain (O : Oracle) (R : InputRead) : Inox.Local.PlainSorts O R.program (plainOk R) := by
  unfold plainOk
  simp only
  split
  · next h => exact Inox.Local.plainSorts_of_check (O := O) h
  · generalize R.program = P
    cases P
    exact ⟨fun _ _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩

/-- Type parameters are bound to the type arguments that they are paired with. -/
theorem bind_types_zip : ∀ (tparams : List Id) (tps : List Ty) (tenv : List TypeBinding),
    bind_types tparams ((tparams.zip tps).map Prod.snd) tenv = bind_types tparams tps tenv
  | [], _, _ => by simp [bind_types]
  | _ :: _, [], _ => by simp [bind_types]
  | _ :: xs, _ :: ts, tenv => by simp [bind_types, bind_types_zip xs ts tenv]

theorem zip_zip_snd : ∀ (tparams : List Id) (tps : List Ty),
    tparams.zip ((tparams.zip tps).map Prod.snd) = tparams.zip tps
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: xs, _ :: ts => by simp [zip_zip_snd xs ts]

theorem lookup_type_bind_none : ∀ (tps : List Id) (args : List Ty) {a : Id},
    (tps.zip args).lookup a = none → lookup_type (bind_types tps args []) a = none
  | [], _, _, _ => by simp [bind_types, lookup_type]
  | _ :: _, [], _, _ => by simp [bind_types, lookup_type]
  | x :: xs, t :: ts, a, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h
    · next hx =>
      have hx : a ≠ x := by simpa using hx
      simp only [bind_types, lookup_type, hx, dite_false]
      exact lookup_type_bind_none xs ts h

/-- A field of the declared type `U`, typed where the type parameters of its datatype are bound
to the type arguments `tps`, is of its type at these type arguments (`fieldTyAt`). -/
theorem fieldTyAt_typed {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {ok : Id → Bool} (hP : Inox.Local.PlainSorts O P ok)
    {tparams : List Id} {tps : List Ty} {E : Env} {u : Value} {U T : Ty}
    (hE : env_types E = bind_types tparams tps [])
    (hT : fieldTyAt ok (tparams.zip tps) U = some T) (hu : O.has_type P E u U = true) :
    ∃ E', env_types E' = [] ∧ O.has_type P E' u T = true := by
  cases U with
  | TypeParameter a =>
    simp only [fieldTyAt] at hT
    cases hl : (tparams.zip tps).lookup a with
    | some T' =>
      rw [hl, Option.getD_some, Option.some.injEq] at hT
      subst hT
      (rw [(hTW.so hO).has_type] at hu <;> try twf)
      simp only [hE, lookup_type_bind [] tparams tps hl] at hu
      exact ⟨_, rfl, hu⟩
    | none =>
      rw [hl, Option.getD_none, Option.some.injEq] at hT
      subst hT
      refine ⟨.Env [] [], rfl, ?_⟩
      (rw [(hTW.so hO).has_type] at hu <;> try twf)
      (rw [(hTW.so hO).has_type] <;> try twf)
      simp only [hE, lookup_type_bind_none tparams tps hl] at hu
      simpa only [env_types, lookup_type] using hu
  | _ =>
    simp only [fieldTyAt] at hT
    split at hT
    · next hz =>
      cases hT
      exact ⟨E, by rw [hE, bind_types_zip_nil _ (List.isEmpty_iff.mp hz)], hu⟩
    · split at hT
      · next hF =>
        cases hT
        obtain ⟨te, w⟩ := E
        simp only [env_types] at hE
        subst hE
        exact ⟨_, rfl, Inox.Local.has_type_argsC hO hTW hP hF hu⟩
      · split at hT
        · next hcl =>
          cases hT
          obtain ⟨te, w⟩ := E
          simp only [env_types] at hE
          subst hE
          refine ⟨.Env [] w, rfl, ?_⟩
          have h1 := Inox.TypeSubst.has_type_bind_types (P := P) hTW tparams ((tparams.zip tps).map Prod.snd)
            (fun U hU => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
              exact pair_closed (List.all_eq_true.mp hcl p hp)) w u
          have hS : Inox.TypeSubst.bindS Inox.TypeSubst.noS
              (bind_types tparams ((tparams.zip tps).map Prod.snd) []) =
              fun a => (tparams.zip tps).lookup a := by
            funext a; rw [Inox.TypeSubst.bindS_bind_types_lookup, zip_zip_snd]
          rw [hS, bind_types_zip] at h1
          exact (h1 _).symm.trans hu
        · cases hT

/-- The component `i` of the values `vs` related to the types `ts`. -/
theorem nth_typed {Q : Value → Ty → Prop} :
    ∀ (vs : List Value) (ts : List Ty), List.Forall₂ Q vs ts → ∀ (i : Int) (T : Ty), 1 ≤ i →
      ts[(i - 1).toNat]? = some T → ∃ w, nth vs i = .Ok w ∧ Q w T
  | [], [], _, i, T, _, h => by simp at h
  | v :: vs, t :: ts, .cons hv hvs, i, T, hi, h => by
    by_cases h1 : i = 1
    · subst h1
      simp only [sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨v, by simp [nth], hv⟩
    · have h2 : (i - 1).toNat = ((i - 1) - 1).toNat + 1 := by omega
      rw [h2, List.getElem?_cons_succ] at h
      obtain ⟨w, hw, hwT⟩ := nth_typed vs ts hvs (i - 1) T (by omega) h
      exact ⟨w, by rw [nth, dite_eq_right h1]; exact hw, hwT⟩

theorem closedTy_some {T T' : Ty} (h : pathClosedTy T = some T') :
    T = T' ∧ closedIn 100 [] T = true := by
  unfold pathClosedTy at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- A value of a type is of the type without the refinements around it. -/
theorem has_type_stripRefs {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} {E : Env} {v : Value} :
    ∀ {T : Ty}, O.has_type P E v T = true → O.has_type P E v (stripRefs T) = true
  | .RefinementType _ B _, h => by
    simp only [stripRefs]
    exact has_type_stripRefs hO hTW ((Inox.Lowered.has_type_ref hO hTW).1 h).1
  | .TupleType _, h | .FunctionType _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .IntegerType, h | .BooleanType, h | .UnitType, h
  | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => h

/-- The type of a field of a sort is the one that each of its constructors gives it. -/
theorem pathSelTy_spec {R : InputRead} {s sel : Id} {tps : List Ty} {T : Ty}
    (h : pathSelTy R s tps sel = some T) {c : Id} {fs : List Param}
    (hc : Constructor.Constructor c s fs ∈ R.ctors) :
    (fieldTy fs sel).bind (fieldTyAt (plainOk R) (sortSub R.sorts s tps)) = some T := by
  unfold pathSelTy at h
  simp only at h
  split at h
  · split at h
    · next hall =>
      cases h
      simp only [Bool.and_eq_true] at hall
      have hf := List.all_eq_true.mp hall.1 _ hc
      simp only [bne_self_eq_false, Bool.false_or, Option.any_eq_true] at hf
      obtain ⟨T', hT', he⟩ := hf
      rw [hT', Inox.Lowered.tyEq_eq _ _ _ he]
    · cases h
  · cases h

open Classical in
/-- The value of the expression `e` of the input where the variables of the input have the values
`bs`, at any fuel, where it has one (the unit value otherwise). -/
noncomputable def inVal (O : Oracle) (R : InputRead) (bs : List Binding) (e : Expr) : Value :=
  if h : ∃ v, ∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) e = .Ok v then
    Classical.choose h
  else .UnitV

/-- The value of `e` is `inVal` where it has one. -/
theorem inVal_eq {O : Oracle} {R : InputRead} {bs : List Binding} {e : Expr} {v : Value}
    (h : ∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) e = .Ok v) :
    inVal O R bs e = v := by
  have hx : ∃ v, ∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) e = .Ok v := ⟨v, h⟩
  unfold inVal
  rw [dite_eq_left hx]
  have h1 := Classical.choose_spec hx ⟨fun _ _ _ => none, fun _ _ => none⟩ noGraph inferInstance 0
  rw [h _ _ inferInstance] at h1
  exact (Result.Ok.inj h1).symm

/-- The values of the variables that the type of a path mentions (`depTy`): the variables of the
input have the values `bs`, and those of `δ` the values of their paths. -/
noncomputable def depEnv (O : Oracle) (R : InputRead) (bs : List Binding) (δ : List (Id × Expr)) :
    List Binding :=
  (δ.map fun d => .Binding d.1 (inVal O R bs d.2)) ++ bs

/-- A value of a type that mentions no variable is of it in every environment of variables. -/
theorem has_type_open {O : Oracle} (hT : O.Answered) {P : Program} {v : Value}
    {T : Ty} {E : List Binding} (hc : closedIn 100 [] T = true)
    (ht : O.has_type P (.Env [] []) v T = true) : O.has_type P (.Env [] E) v T = true := by
  have := hT.respecting _ _ (sq_has_type_closed (P := P) (v := v) (tys := []) (E := []) (E' := E) hc)
  simp only [Oracle.answer] at this
  rw [← this]; exact ht

theorem nth_succ_of_getElem? : ∀ (vs : List Value) (m : Nat) (v : Value), vs[m]? = some v →
    nth vs (1 + m) = .Ok v
  | [], _, _, h => by simp at h
  | w :: vs, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [nth]
  | w :: vs, m + 1, v, h => by
    rw [List.getElem?_cons_succ] at h
    have h1 : ¬ (1 + ((m + 1 : Nat) : Int)) = 1 := by omega
    rw [nth, dite_eq_right h1, ← nth_succ_of_getElem? vs m v h]
    congr 1
    omega

/-- A component of a value of a dependent tuple is of its type where the parameters of the
components before it have their values, which `f` gives the selections of (`sigDeps`). -/
theorem sigma_comp {O : Oracle} {P : Program} {a : Expr} {f : Expr → Value} :
    ∀ {ps : List Param} {U : Ty} {vs : List Value} {E : List Binding} {k : Int} {j : Nat} {T : Ty},
      SigmaTyped O P (.Env [] E) vs ps U →
      (∀ (m : Nat) v, vs[m]? = some v → f (.TupleSelect a (k + m)) = v) →
      (param_types ps ++ [U])[j]? = some T →
      ∃ v, vs[j]? = some v ∧ O.has_type P
        (.Env [] (((sigDeps a j k ps).map fun d => .Binding d.1 (f d.2)) ++ E)) v T = true
  | [], U, [v], E, k, j, T, h, _, hT => by
    cases j with
    | zero =>
      simp only [param_types, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hT
      subst hT
      exact ⟨v, rfl, by simpa [sigDeps, SigmaTyped] using h⟩
    | succ j => simp [param_types] at hT
  | [], _, [], _, _, _, _, h, _, _ | [], _, _ :: _ :: _, _, _, _, _, h, _, _
  | _ :: _, _, [], _, _, _, _, h, _, _ => by simp [SigmaTyped] at h
  | .Param x t :: ps, U, v :: vs, E, k, j, T, h, hf, hT => by
    simp only [SigmaTyped, env_bind] at h
    have h0 : f (.TupleSelect a k) = v := by simpa using hf 0 v rfl
    cases j with
    | zero =>
      simp only [param_types, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hT
      subst hT
      exact ⟨v, rfl, by simpa [sigDeps] using h.1⟩
    | succ j =>
      simp only [param_types, List.cons_append, List.getElem?_cons_succ] at hT
      obtain ⟨w, hw, hwT⟩ := sigma_comp (a := a) (f := f) (k := k + 1) h.2 (fun m w hw => by
        have := hf (m + 1) w (by rw [List.getElem?_cons_succ]; exact hw)
        rw [← this]; congr 2; push_cast; omega) hT
      refine ⟨w, by rw [List.getElem?_cons_succ]; exact hw, ?_⟩
      simp only [sigDeps, List.map_append, List.map_cons, List.map_nil, h0, List.append_assoc,
        List.cons_append, List.nil_append]
      exact hwT

/-- What `depTy` says of a selection of a component of a tuple. -/
theorem depTy_tuple {R : InputRead} {n : Nat} {a : Expr} {i : Int} {T : Ty}
    {δ : List (Id × Expr)} (h : depTy R (n + 1) (.TupleSelect a i) = some (T, δ)) :
    1 ≤ i ∧ ∃ Ta δa ts, depTy R n a = some (Ta, δa) ∧ partTys (stripRefs Ta) = some ts ∧
      ts[(i - 1).toNat]? = some T ∧ δ = compDeps a i (stripRefs Ta) ++ δa := by
  simp only [depTy] at h
  split at h
  · next Ta δa ha =>
    split at h
    · next ts hts =>
      split at h
      · next hi =>
        obtain ⟨U, hU, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hi, Ta, δa, ts, ha, hts, hU, rfl⟩
      · cases h
    · cases h
  · cases h

/-- What `depTy` says of a selection of a field of a value of a datatype. -/
theorem depTy_field {R : InputRead} {n : Nat} {a : Expr} {sel : Id} {T : Ty}
    {δ : List (Id × Expr)} (h : depTy R (n + 1) (.ADTSelector a sel) = some (T, δ)) :
    δ = [] ∧ closedIn 100 [] T = true ∧ ∃ Ta δa s tps, depTy R n a = some (Ta, δa) ∧
      stripRefs Ta = .ADTType s tps ∧ closedIn 100 [] (.ADTType s tps) = true ∧
      pathSelTy R s tps sel = some T := by
  simp only [depTy] at h
  split at h
  · next s tps hs =>
    obtain ⟨⟨Ta, δa⟩, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hs, hc⟩ := closedTy_some hs
    obtain ⟨U, hU, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨U', hU', hUc⟩ := Option.bind_eq_some_iff.mp hU
    obtain ⟨rfl, hcU⟩ := closedTy_some hUc
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hcU, Ta, δa, s, tps, ha, hs, by rw [← hs]; exact hc, hU'⟩
  · cases h

/-- What has a type of `depTy` is a path of the variables of the input. -/
theorem depTy_pathOn {R : InputRead} : ∀ n p T δ, depTy R n p = some (T, δ) →
    pathOn (R.vars.map Prod.fst) p = true
  | 0, _, _, _, h => by simp [depTy] at h
  | n + 1, p, T, δ, h => by
    cases p with
    | Variable x =>
      simp only [depTy] at h
      obtain ⟨T0, hx, -⟩ := Option.map_eq_some_iff.mp h
      simp only [pathOn, List.contains_iff_mem]
      exact List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hx, rfl⟩
    | TupleSelect a i =>
      obtain ⟨-, Ta, δa, ts, ha, -⟩ := depTy_tuple h
      simp only [pathOn]
      exact depTy_pathOn n a _ _ ha
    | ADTSelector a sel =>
      obtain ⟨-, -, Ta, δa, s, tps, ha, -⟩ := depTy_field h
      simp only [pathOn]
      exact depTy_pathOn n a _ _ ha
    | _ => simp [depTy] at h

/-- What `pathTy` says. -/
theorem pathTy_some {R : InputRead} {n : Nat} {p : Expr} {T : Ty} (h : pathTy R n p = some T) :
    closedIn 100 [] T = true ∧ ∃ δ, depTy R n p = some (T, δ) := by
  obtain ⟨⟨T', δ⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, hc⟩ := closedTy_some h
  exact ⟨hc, δ, hd⟩

/-- A path of the input (`depTy`) has a value of its type, at any fuel, where the variables of the
input have values of their types and those that the type mentions have their values. -/
theorem depTy_eval {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true) :
    ∀ n p T δ, depTy R n p = some (T, δ) →
      ∃ v, (∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) p = .Ok v) ∧
        O.has_type R.program (.Env [] (depEnv O R bs δ)) v T = true
  | 0, _, _, _, h => by simp [depTy] at h
  | n + 1, e, T, δ, h => by
    cases e with
    | Variable x =>
      simp only [depTy] at h
      obtain ⟨T0, hx, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, hv, hvT⟩ := hV x T0 hx
      exact ⟨v, fun A G hG fuel => by simpa [fevalA, env_vars] using hv, by simpa [depEnv] using hvT⟩
    | TupleSelect a i =>
      obtain ⟨hi, Ta, δa, ts, ha, hts, hT, rfl⟩ := depTy_tuple h
      obtain ⟨va, hva, hvaT⟩ := depTy_eval hO hTW hV n a _ _ ha
      replace hvaT := has_type_stripRefs hO hTW hvaT
      cases hTa : stripRefs Ta <;> rw [hTa] at hts hvaT <;>
        simp only [partTys, reduceCtorEq, Option.some.injEq] at hts
      · subst hts
        obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hvaT
        obtain ⟨w, hw, hwT⟩ := nth_typed vs _ hvs i T hi hT
        exact ⟨w, fun A G hG fuel => by simp [fevalA, hva A G hG fuel, hw],
          by simpa [compDeps] using hwT⟩
      · subst hts
        obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hvaT
        have hn : ∀ (m : Nat) v, vs[m]? = some v →
            ∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) (.TupleSelect a (1 + m)) = .Ok v :=
          fun m v hm A G hG fuel => by simp [fevalA, hva A G hG fuel, nth_succ_of_getElem? vs m v hm]
        obtain ⟨w, hw, hwT⟩ := sigma_comp (a := a) (f := inVal O R bs) (k := 1) hvs
          (fun m v hm => inVal_eq (hn m v hm)) hT
        have he : i = 1 + ((i - 1).toNat : Int) := by omega
        refine ⟨w, fun A G hG fuel => ?_, ?_⟩
        · rw [he]; exact hn _ w hw A G hG fuel
        · simpa only [depEnv, compDeps, List.map_append, List.append_assoc] using hwT
    | ADTSelector a sel =>
      obtain ⟨rfl, hc, Ta, δa, s, tps, ha, hs, hcs, hT⟩ := depTy_field h
      obtain ⟨va, hva, hvaT⟩ := depTy_eval hO hTW hV n a _ _ ha
      replace hvaT := has_type_stripRefs hO hTW hvaT
      rw [hs] at hvaT
      replace hvaT := has_type_closed hO hTW hcs hvaT
      obtain ⟨c, vtps, vs, fs, tparams, rfl, hlc, hσ, hps⟩ :=
        Inox.Joined.has_type_adt hO hTW hvaT
      have hf := pathSelTy_spec hT (Inox.Simplified.lookup_ctor_mem hlc).1
      cases hU : fieldTy fs sel with
      | none => simp [hU] at hf
      | some U =>
        simp only [hU, Option.bind_some] at hf
        obtain ⟨w, E1, hw, hE1, hwU⟩ := select_field_ty hO hTW hps hU
        rw [hσ] at hf
        obtain ⟨⟨ts, E2⟩, hE2, hwT⟩ :=
          fieldTyAt_typed hO hTW (plainOk_plain O R) (by rw [hE1]; rfl) hf hwU
        simp only [env_types] at hE2
        subst hE2
        refine ⟨w, fun A G hG fuel => ?_, has_type_open hTW hc (has_type_closed hO hTW hc hwT)⟩
        simp only [fevalA, hva A G hG fuel, Graph.Reads.sel]
        simp only [InputRead.program, hlc, hw]
    | _ => simp [depTy] at h

/-- A path of the input of a type that mentions no variable (`pathTy`) has a value of its type, at
any fuel, where the variables of the input have values of their types. -/
theorem pathTy_eval {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true)
    (n : Nat) (p : Expr) (T : Ty) (h : pathTy R n p = some T) : closedIn 100 [] T = true ∧
      ∃ v, (∀ A (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) p = .Ok v) ∧
        O.has_type R.program (.Env [] []) v T = true := by
  obtain ⟨hc, δ, hd⟩ := pathTy_some h
  obtain ⟨v, hv, hvT⟩ := depTy_eval hO hTW hV n p T δ hd
  exact ⟨hc, v, hv, has_type_closed hO hTW hc hvT⟩

/-- A path of the variables `xs` has one value where these have the same values. -/
theorem pathOn_eval {O : Oracle} {P : Program} {xs : List Id} {A : Asm} {G : Graph} {fuel : Int}
    {ts : List TypeBinding} {bs bs' : List Binding}
    (h : ∀ x ∈ xs, lookup_var bs' x = lookup_var bs x) :
    ∀ e, pathOn xs e = true → fevalA A G O P fuel (.Env ts bs') e = fevalA A G O P fuel (.Env ts bs) e
  | .Variable x, he => by
    simp only [fevalA, env_vars]
    exact h x (by simpa [pathOn] using he)
  | .TupleSelect a i, he => by
    simp only [fevalA, pathOn_eval h a (by simpa only [pathOn] using he)]
  | .ADTSelector a s, he => by
    simp only [fevalA, pathOn_eval h a (by simpa only [pathOn] using he)]

theorem inVal_congr {O : Oracle} {R : InputRead} {bs bs' : List Binding} {e : Expr}
    (h : ∀ A G fuel, fevalA A G O R.program fuel (.Env [] bs') e =
      fevalA A G O R.program fuel (.Env [] bs) e) : inVal O R bs' e = inVal O R bs e := by
  have hP : (fun v : Value => ∀ (A : Asm) (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs') e = .Ok v) =
      fun v : Value => ∀ (A : Asm) (G : Graph), G.Reads → ∀ fuel, fevalA A G O R.program fuel (.Env [] bs) e = .Ok v :=
    funext fun v => by simp only [h]
  classical
  exact congrArg (fun P : Value → Prop =>
    if h : ∃ v, P v then Classical.choose h else Value.UnitV) hP

theorem lookup_app_ok {vs ws : List Binding} {x : Id} {v : Value} :
    lookup_var vs x = .Ok v → lookup_var (vs ++ ws) x = .Ok v := by
  induction vs with
  | nil => intro h; cases h
  | cons b vs ih =>
    obtain ⟨y, w⟩ := b
    intro h
    simp only [List.cons_append, lookup_var] at h ⊢
    split
    · next hx => rw [dite_eq_left hx] at h; exact h
    · next hx => rw [dite_eq_right hx] at h; exact ih h

/-- The variables that `depsScoped` allows a type to mention have the same values where more
variables are bound after those of the input. -/
theorem depEnv_append {O : Oracle} {R : InputRead} {bs W : List Binding} {T : Ty}
    {δ : List (Id × Expr)} (hs : depsScoped R T δ = true)
    (hb : ∀ x ∈ R.vars.map Prod.fst, ∃ v, lookup_var bs x = .Ok v) :
    ∀ z ∈ fvT T, lookup_var (depEnv O R (bs ++ W) δ) z = lookup_var (depEnv O R bs δ) z := by
  simp only [depsScoped, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_append] at hs
  obtain ⟨hδ, hT⟩ := hs
  have hv : ∀ x ∈ R.vars.map Prod.fst, lookup_var (bs ++ W) x = lookup_var bs x := fun x hx => by
    obtain ⟨v, hv⟩ := hb x hx
    rw [hv, lookup_app_ok hv]
  have key : ∀ δ' : List (Id × Expr), (∀ d ∈ δ', pathOn (R.vars.map Prod.fst) d.2 = true) →
      ∀ z, z ∈ δ'.map Prod.fst ∨ z ∈ R.vars.map Prod.fst →
        lookup_var (depEnv O R (bs ++ W) δ') z = lookup_var (depEnv O R bs δ') z := by
    intro δ'
    induction δ' with
    | nil => intro _ z hz; exact hv z (hz.elim (fun h => by cases h) id)
    | cons d δ' ih =>
      intro hd z hz
      have he : inVal O R (bs ++ W) d.2 = inVal O R bs d.2 :=
        inVal_congr fun A G fuel => pathOn_eval hv _ (hd d (.head _))
      simp only [depEnv, List.map_cons, List.cons_append, lookup_var, he]
      split
      · rfl
      · next hne =>
        refine ih (fun d' hd' => hd d' (.tail _ hd')) z (hz.imp_left fun h => ?_)
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hne
        · exact h
  exact fun z hz => key δ hδ z (hT z hz)

/-- The variables of `depEnv` that `δ` doesn't bind have the values `bs`. -/
theorem lookup_depEnv {O : Oracle} {R : InputRead} {bs : List Binding} {x : Id} :
    ∀ {δ : List (Id × Expr)}, (∀ d ∈ δ, d.1 ≠ x) →
      lookup_var (depEnv O R bs δ) x = lookup_var bs x
  | [], _ => rfl
  | d :: δ, h => by
    simp only [depEnv, List.map_cons, List.cons_append, lookup_var]
    rw [dite_eq_right (fun he => h d List.mem_cons_self he.symm)]
    exact lookup_depEnv fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem depsOn_lookup {O : Oracle} {R : InputRead} {bs : List Binding} {δ : List (Id × Expr)}
    (h : depsOn R δ = true) : ∀ x ∈ R.vars.map Prod.fst,
      lookup_var (depEnv O R bs δ) x = lookup_var bs x := fun x hx =>
  lookup_depEnv fun d hd he => by
    have := List.all_eq_true.mp h d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', he] at this
    rw [List.contains_iff_mem.mpr hx] at this
    exact absurd this.1.1 (by simp)

/-- An expression over the variables of `δ` (`depsOn`) has the value of the expression with their
paths in their place (`depSubst`). -/
theorem depSubst_eval {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true)
    {fuel : Int} : ∀ (δ : List (Id × Expr)) (e e' : Expr), depsOn R δ = true →
      depSubst δ e = some e' →
      feval noGraph O R.program fuel (.Env [] (depEnv O R bs δ)) e =
        feval noGraph O R.program fuel (.Env [] bs) e'
  | [], e, e', _, h => by
    simp only [depSubst, Option.some.injEq] at h
    subst h; rfl
  | (x, p) :: δ, e, e', hd, h => by
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    simp only [depsOn, List.all_cons, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨-, hp⟩, ht⟩, hδ⟩ := hd
    obtain ⟨⟨T, δ'⟩, hT⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨v, hv, -⟩ := depTy_eval hO hTW hV 1000 p T δ' hT
    rw [← depSubst_eval hO hTW hV δ e1 e' (by simpa only [depsOn] using hδ) h2]
    refine Inox.Simplified.subst_eval (env := .Env [] (depEnv O R bs δ)) (vw := inVal O R bs p)
      ?_ _ _ _ h1
    rw [pathOn_eval (depsOn_lookup (by simpa only [depsOn] using hδ)) p hp, inVal_eq hv]
    exact hv _ _ inferInstance _

/-- The refinements of the types of the paths of the input (`pathTypings`) hold, with enough fuel,
where the variables of the input have values of their types. -/
theorem pathTypings_hold {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hRH : RefsHeld O R.program) {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true) :
    ∀ e ∈ pathTypings R, ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) e = .Ok (.BoolV true) := by
  intro e he
  simp only [pathTypings, List.mem_flatMap] at he
  obtain ⟨⟨x, T0⟩, -, p, -, he⟩ := he
  split at he
  · next T δ hT =>
    split at he
    · next hall =>
      obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp he
      simp only [List.all_eq_true, Bool.and_eq_true] at hall
      obtain ⟨⟨hp, hδ⟩, hall⟩ := hall
      obtain ⟨e1, hs, hs'⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨v, hv, hvT⟩ := depTy_eval hO hTW hV 1000 p T δ hT
      obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW (refsOn_noGraph (fn := false) hO hTW hRH) 100 T hvT
        (ok := fun _ => true) (fun _ _ => rfl) r hr
      obtain rfl := holds_bool
        (boolExpr_eval hO (hall r hr) (Inox.Truth.feval_sound_guarded hO hTW hf0)) hw
      refine ⟨f0, fun m hm => ?_⟩
      rw [← depSubst_eval hO hTW hV δ e1 e hδ hs', ← Inox.Simplified.subst_eval
        ((pathOn_eval (depsOn_lookup hδ) p hp).trans (hv _ noGraph inferInstance m)) _ _ _ hs]
      exact (Inox.FMono.feval_mono_all hO hm _ _).ok hf0
    · simp at he
  · simp at he

/-- What `pathLowers` says. -/
theorem pathLowers_spec {L : Link} {S : LSig} {Γ : Id → Option (Expr × LK)} {ok : LK → Bool}
    {p e : Expr} (h : pathLowers L S Γ ok p e = true) :
    ∃ k, Inox.Lowered.lower S L.lamCode 1000 Γ p = some (e, k) ∧ ok k = true := by
  unfold pathLowers at h
  split at h
  · next e' k hl =>
    simp only [Bool.and_eq_true] at h
    rw [Inox.Lowered.exprEq_eq _ _ _ h.1] at hl
    exact ⟨k, hl, h.2⟩
  · cases h

/-- The values that the kind of a typing symbol relates (`symKind`), at one of the kinds like it. -/
theorem vk_of_symKind {K : CMap} {C : Codes} {CT : DCodes} {a b : LK} (h : symKind a b = true)
    {v v' : Value} (hv : VK K C b v v' CT) : ∃ a', a.like a' = true ∧ VK K C a' v v' CT := by
  unfold symKind at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨a, Inox.Lowered.like_refl a, vk_sub h hv⟩
  · exact ⟨b, h, hv⟩

/-- What `pathTypedIn` says: `e` is the lowering of a path of the variables, of the type of the typing
symbol `g`. -/
theorem pathTypedIn_spec {R : InputRead} {ok : Ty → LK → Bool} {L : Link} {S : LSig}
    {Γ : Id → Option (Expr × LK)} {g : Id} {e : Expr} (h : pathTypedIn R ok L S Γ g e = true) :
    ∃ g0 k T p k', L.tys.find? (·.1 == g) = some (g0, k, T) ∧ pathTy R 1000 p = some T ∧
      Inox.Lowered.lower S L.lamCode 1000 Γ p = some (e, k') ∧ symKind k k' = true ∧
      ok T k' = true := by
  unfold pathTypedIn at h
  split at h
  · next g0 k T hf =>
    obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Option.any_eq_true] at hp
    obtain ⟨⟨T', hT', he⟩, hl⟩ := hp
    cases Inox.Lowered.tyEq_eq _ _ _ he
    obtain ⟨k', hl, hk⟩ := pathLowers_spec hl
    rw [Bool.and_eq_true] at hk
    exact ⟨g0, k, _, p, k', hf, hT', hl, hk.1, hk.2⟩
  · cases h

theorem depsEq_eq : ∀ {a b : List (Id × Expr)}, depsEq a b = true → a = b
  | [], [], _ => rfl
  | (x, e) :: a, (y, f) :: b, h => by
    simp only [depsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Inox.Lowered.exprEq_eq _ _ _ h.1.2, depsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [depsEq] at h

/-- What `depTypedIn` says: `e` is the lowering of a path of the type of the typing symbol `g`, which
mentions the variables of `δ`. -/
theorem depTypedIn_spec {R : InputRead} {ok : Ty → LK → Bool} {L : Link} {S : LSig}
    {Γ : Id → Option (Expr × LK)} {g : Id} {e : Expr} (h : depTypedIn R ok L S Γ g e = true) :
    L.tys.find? (·.1 == g) = none ∧ ∃ g0 k T δ p k',
      L.tysD.find? (·.1 == g) = some (g0, k, T, δ) ∧ depTy R 1000 p = some (T, δ) ∧
      Inox.Lowered.lower S L.lamCode 1000 Γ p = some (e, k') ∧ symKind k k' = true ∧
      ok T k' = true := by
  unfold depTypedIn at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨h0, h⟩ := h
  split at h
  · next g0 k T δ hf =>
    obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Option.any_eq_true] at hp
    obtain ⟨⟨⟨T', δ'⟩, hT', he, hd⟩, hl⟩ := hp
    cases Inox.Lowered.tyEq_eq _ _ _ he
    cases depsEq_eq hd
    obtain ⟨k', hl, hk⟩ := pathLowers_spec hl
    rw [Bool.and_eq_true] at hk
    exact ⟨h0, g0, k, _, _, p, k', hf, hT', hl, hk.1, hk.2⟩
  · cases h

/-- What `depTypedAsm` says: `e` is the lowering of a path of the input, of the type of the typing
symbol `g`, which mentions variables of the input and those of `δ`. -/
theorem depTypedAsm_spec {R : InputRead} {L : Link} {g : Id} {e : Expr}
    (h : depTypedAsm R L g e = true) :
    L.tys.find? (·.1 == g) = none ∧ ∃ g0 k T δ p k',
      L.tysD.find? (·.1 == g) = some (g0, k, T, δ) ∧ depTy R 1000 p = some (T, δ) ∧
      Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) p = some (e, k') ∧
      symKind k k' = true ∧ L.fnKindOk R T k' = true ∧ depsScoped R T δ = true := by
  unfold depTypedAsm at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h0, g0, k, T, δ, p, k', hf, h1, h2, h3, h4⟩ := depTypedIn_spec h.2
  exact ⟨h0, g0, k, T, δ, p, k', hf, h1, h2, h3, h4, by simpa [hf] using h.1⟩

/-- What `witTypedAsm` says. -/
theorem witTypedAsm_spec {R : InputRead} {L : Link} {g : Id} {e : Expr}
    (h : witTypedAsm R L g e = true) :
    ∃ y T, (y, T) ∈ L.wkeys R ∧ adtWitOk R L y = true ∧ closedIn 100 [] T = true ∧
      (pathTypedIn (R.only y T) (L.fnKindOk R) L (L.sig R) (L.witCtx R y T) g e = true ∨
        R.vars.lookup y = none ∧
          depTypedIn (R.only y T) (L.fnKindOk R) L (L.sig R) (L.witCtx R y T) g e = true) := by
  obtain ⟨⟨y, T⟩, hm, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨y, T, hm, h.1.1, h.1.2, h.2⟩

theorem self_mem_condsOf {a : Expr} (h : ∀ es, a = .And es → False) : a ∈ condsOf a := by
  cases a <;> simp_all [condsOf]

/-- The conjuncts that `hd` accepts of the conditions of the assumptions of `q` that `guardStrip`
removes, at most `n` deep, and those of the conditions of negated implications. -/
def stripGuards (hd : Expr → Bool) : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .Assume a b => (condsOf a).filter hd ++ stripGuards hd n b
    | .Not (.Implies a b) => (condsOf a).filter hd ++ stripGuards hd n b
    | _ => []

/-- Where each of finitely many expressions eventually holds, they all eventually do. -/
theorem ev_all {Q : Int → Expr → Prop} :
    ∀ l : List Expr, (∀ e ∈ l, ∃ N : Int, ∀ m, N ≤ m → Q m e) →
      ∃ N : Int, ∀ m, N ≤ m → ∀ e ∈ l, Q m e
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | e :: l, h => by
    obtain ⟨N1, h1⟩ := h e (List.mem_cons_self ..)
    obtain ⟨N2, h2⟩ := ev_all l fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max N1 N2, fun m hm e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1 m (le_trans (le_max_left _ _) hm)
    · exact h2 m (le_trans (le_max_right _ _) hm) e' he'

/-- An assumption whose condition is `true` evaluates as its body. -/
theorem fevalA_assume_of_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {q b : Expr} (hq : feval_boolA A G O P n env q = .Ok true) :
    fevalA A G O P n env (.Assume q b) = fevalA A G O P n env b := by
  simp [fevalA, hq]

/-- An assumption that evaluates to `v` has a condition that is `true` and a body that evaluates
to `v`. -/
theorem fevalA_assume_inv {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {a b : Expr} {v : Value} (h : fevalA A G O P n env (.Assume a b) = .Ok v) :
    fevalA A G O P n env a = .Ok (.BoolV true) ∧ fevalA A G O P n env b = .Ok v := by
  simp only [fevalA] at h
  unfold feval_boolA at h
  cases ha : fevalA A G O P n env a with
  | Ok va =>
    rw [ha] at h
    cases va with
    | BoolV ba =>
      cases ba with
      | true => simp only [↓reduceDIte] at h; exact ⟨rfl, h⟩
      | false => simp at h
    | _ => simp at h
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

/-- The expressions of a conjunction whose conjunction `restOf` is `true` are `true`. -/
theorem restOf_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} :
    ∀ {l : List Expr} {a : Expr}, restOf l = some a → fevalA A G O P n env a = .Ok (.BoolV true) →
      ∀ e ∈ l, fevalA A G O P n env e = .Ok (.BoolV true)
  | [], _, h, _ => by simp [restOf] at h
  | [x], _, h, ha => by
    simp only [restOf, Option.some.injEq] at h
    subst h
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ha
  | x :: y :: l, _, h, ha => by
    simp only [restOf, Option.some.injEq] at h
    subst h
    simp only [fevalA] at ha
    exact Inox.Lowered.feval_and_all_true ha

/-- An implication is `true` where its condition is `false`, and is its conclusion where its
condition is `true`. -/
theorem feval_boolA_implies {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    (a b : Expr) :
    feval_boolA A G O P n env (.Implies a b) =
      match feval_boolA A G O P n env a with
      | .Ok true => feval_boolA A G O P n env b
      | .Ok false => .Ok true
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  conv_lhs => unfold feval_boolA
  simp only [fevalA]
  cases feval_boolA A G O P n env a with
  | Ok c =>
    cases c <;> simp
    cases feval_boolA A G O P n env b <;> rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- A negation that evaluates has an operand that evaluates to a Boolean. -/
theorem fevalA_not_inv' {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {x : Expr} {v : Value} (h : fevalA A G O P n env (.Not x) = .Ok v) :
    ∃ c, feval_boolA A G O P n env x = .Ok c ∧ v = .BoolV (!c) := by
  simp only [fevalA] at h
  cases hx : feval_boolA A G O P n env x with
  | Ok c => rw [hx] at h; cases h; exact ⟨c, rfl, rfl⟩
  | Stuck => rw [hx] at h; cases h
  | OutOfFuel => rw [hx] at h; cases h

/-- A negation evaluates to the negation of its Boolean operand. -/
theorem fevalA_not_of_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {x : Expr} {c : Bool} (h : feval_boolA A G O P n env x = .Ok c) :
    fevalA A G O P n env (.Not x) = .Ok (.BoolV (!c)) := by
  simp only [fevalA, h]

/-- An expression that evaluates as another wherever that one evaluates is a Boolean as it is. -/
theorem feval_boolA_of_refines {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {x x' : Expr}
    (h : ∀ v, fevalA A G O P n env x' = .Ok v → fevalA A G O P n env x = .Ok v) :
    ∀ c, feval_boolA A G O P n env x' = .Ok c → feval_boolA A G O P n env x = .Ok c := by
  intro c hc
  unfold feval_boolA at hc ⊢
  cases hx : fevalA A G O P n env x' with
  | Ok v => rw [hx] at hc; rw [h v hx]; exact hc
  | Stuck => rw [hx] at hc; cases hc
  | OutOfFuel => rw [hx] at hc; cases hc

/-- A negated implication evaluates as one whose conclusion evaluates as it wherever that one
evaluates. -/
theorem not_implies_refines {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {a b b' : Expr}
    (h : ∀ v, fevalA A G O P n env b' = .Ok v → fevalA A G O P n env b = .Ok v) :
    ∀ v, fevalA A G O P n env (.Not (.Implies a b')) = .Ok v →
      fevalA A G O P n env (.Not (.Implies a b)) = .Ok v := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := fevalA_not_inv' hv
  refine fevalA_not_of_bool ?_
  rw [feval_boolA_implies] at hc ⊢
  split at hc
  · exact feval_boolA_of_refines h c hc
  · exact hc
  · cases hc
  · cases hc

/-- A negated implication whose condition is `true` evaluates as the negation of an expression
that evaluates as its conclusion wherever that one evaluates. -/
theorem not_implies_true_refines {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {a b b' : Expr}
    (ha : feval_boolA A G O P n env a = .Ok true)
    (h : ∀ v, fevalA A G O P n env b' = .Ok v → fevalA A G O P n env b = .Ok v) :
    ∀ v, fevalA A G O P n env (.Not b') = .Ok v →
      fevalA A G O P n env (.Not (.Implies a b)) = .Ok v := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := fevalA_not_inv' hv
  refine fevalA_not_of_bool ?_
  rw [feval_boolA_implies, ha]
  exact feval_boolA_of_refines h c hc

/-- Where the conjuncts of `a` that `hd` accepts are `true`, the condition `a` of an assumption is
`true` where what `guardRest` leaves of it is. -/
theorem guardRest_true' {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {hd : Expr → Bool} {a : Expr}
    (H : ∀ e ∈ (condsOf a).filter hd, fevalA A G O P n env e = .Ok (.BoolV true))
    {o : Option Expr} (h : guardRest hd a = o)
    (ho : ∀ a', o = some a' → fevalA A G O P n env a' = .Ok (.BoolV true)) :
    fevalA A G O P n env a = .Ok (.BoolV true) := by
  unfold guardRest at h
  split at h
  · rename_i es
    simp only [fevalA]
    apply Inox.Lowered.feval_and_true
    intro e he
    by_cases hh : hd e = true
    · exact H e (List.mem_filter.mpr ⟨by simpa [condsOf] using he, hh⟩)
    · have hm : e ∈ es.filter (fun e => !hd e) := List.mem_filter.mpr ⟨he, by simpa using hh⟩
      cases hr : restOf (es.filter fun e => !hd e) with
      | none =>
        have : es.filter (fun e => !hd e) = [] := by
          revert hr; cases es.filter (fun e => !hd e) with
          | nil => intro; rfl
          | cons x l => cases l <;> simp [restOf]
        rw [this] at hm; cases hm
      | some a' => exact restOf_true hr (ho a' (h ▸ hr)) e hm
  · next hna =>
    split at h
    · next hh => exact H _ (List.mem_filter.mpr ⟨self_mem_condsOf hna, hh⟩)
    · exact ho _ h.symm

/-- The conjuncts that `stripGuards` collects are accepted by `hd`. -/
theorem stripGuards_hd {hd : Expr → Bool} : ∀ k q e, e ∈ stripGuards hd k q → hd e = true
  | 0, _, _, h => by simp [stripGuards] at h
  | k + 1, q, e, h => by
    unfold stripGuards at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · exact (List.mem_filter.mp h).2
      · exact stripGuards_hd k _ e h
    · rcases List.mem_append.mp h with h | h
      · exact (List.mem_filter.mp h).2
      · exact stripGuards_hd k _ e h
    · cases h

/-- Where the conjuncts that `guardStrip` removes are `true`, an expression evaluates as what
`guardStrip` leaves of it. -/
theorem guardStrip_eval' {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {hd : Expr → Bool} :
    ∀ k q v, (∀ e ∈ stripGuards hd k q, fevalA A G O P n env e = .Ok (.BoolV true)) →
      fevalA A G O P n env (guardStrip hd k q) = .Ok v → fevalA A G O P n env q = .Ok v
  | 0, q, v, _, h => by simpa [guardStrip] using h
  | k + 1, q, v, H, h => by
    unfold guardStrip at h
    split at h
    · rename_i a b
      have H1 : ∀ e ∈ (condsOf a).filter hd, fevalA A G O P n env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_left _ he)
      have H2 : ∀ e ∈ stripGuards hd k b, fevalA A G O P n env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_right _ he)
      split at h
      · next hr =>
        rw [fevalA_assume_of_true (by
          simp [feval_boolA, guardRest_true' H1 hr (fun _ h => by cases h)])]
        exact guardStrip_eval' k b v H2 h
      · next a' hr =>
        obtain ⟨ha', hb⟩ := fevalA_assume_inv h
        rw [fevalA_assume_of_true (by
          simp [feval_boolA, guardRest_true' H1 hr (fun _ h => by cases h; exact ha')])]
        exact guardStrip_eval' k b v H2 hb
    · rename_i a b
      have H1 : ∀ e ∈ (condsOf a).filter hd, fevalA A G O P n env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_left _ he)
      have H2 : ∀ e ∈ stripGuards hd k b, fevalA A G O P n env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_right _ he)
      split at h
      · next hr =>
        exact not_implies_true_refines (by
          simp [feval_boolA, guardRest_true' H1 hr (fun _ h => by cases h)])
          (fun w hw => guardStrip_eval' k b w H2 hw) v h
      · exact not_implies_refines (fun w hw => guardStrip_eval' k b w H2 hw) v h
    · exact h

/-- The types of the witnesses refine no other. -/
theorem baseTy_witTy (T : Ty) : baseTy (witTy (baseTy T)) = witTy (baseTy T) := by
  have h := baseTy_baseTy T
  revert h
  generalize baseTy T = U
  intro h
  unfold witTy
  split <;> first | rfl | exact h

/-- An expression holds where the one that `iteTrue` takes of it does. -/
theorem iteTrue_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {e : Expr} (h : feval_boolA A G O P n env (iteTrue e) = .Ok true) :
    feval_boolA A G O P n env e = .Ok true := by
  unfold iteTrue at h
  split at h
  · rename_i t f
    have hi : fevalA A G O P n env (.IfExpr (.BooleanLiteral true) t f) = fevalA A G O P n env t := by
      simp [fevalA, feval_boolA]
    unfold feval_boolA at h ⊢
    rw [hi]
    exact h
  · exact h

/-- An expression that is `true` as a Boolean evaluates to `true`. -/
theorem fevalA_of_boolA {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {e : Expr} (h : feval_boolA A G O P n env e = .Ok true) :
    fevalA A G O P n env e = .Ok (.BoolV true) := by
  unfold feval_boolA at h
  cases hv : fevalA A G O P n env e with
  | Ok v =>
    rw [hv] at h
    cases v <;> simp at h
    subst h
    rfl
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h

theorem params_have_types_single {O : Oracle} (hTW : O.Answered)
    {P : Program} {env : Env} {v : Value} {x : Id} {T : Ty}
    (hv : O.has_type P env v T = true) :
    O.params_have_types P env [v] [.Param x T] = true := by
  have hd : O.DetC QEquiv.SQ (.has_type P env v T) true :=
    hTW.true_detC (.has_type P env v T) (by simp [Question.IsExt]) hv
  have ht : O.DetC QEquiv.SQ (.params_have_types P (env_bind env x v) [] []) true :=
    hTW.step (q := .params_have_types P (env_bind env x v) [] []) fun _ _ => by simp [Oracle.rhsWith]
  exact hTW.answer_of_step (q := .params_have_types P env [v] [.Param x T]) fun qa hqa => by
    simp only [Oracle.rhsWith, hqa.2 _ _ hd, hqa.2 _ _ ht, Bool.and_self]

theorem named_single {cg : Wits} {y : Id} {T : Ty} {v : Value} {p : Id × Value}
    (hp : p ∈ named cg [(y, y)] [.Param y T] [v]) : p = (y, v) := by
  simp only [named, List.append_nil] at hp
  cases hw : witVar cg [(y, y)] y T with
  | none => simp [hw] at hp
  | some w =>
    simp only [hw, Option.map_some, Option.toList_some, List.mem_singleton] at hp
    subst hp
    obtain ⟨y1, k⟩ := w
    obtain rfl : y = y1 := by simpa [List.lookup] using (witVar_cases hw).1
    rfl

theorem lookup_single_append (y : Id) (v : Value) (bs : List Binding) :
    lookup_var (append_env [.Binding y v] bs) y = .Ok v := by
  simp [append_env, lookup_var]

mutual
/-- A plain type (`Inox.Local.plainTy`) has no refinement and no dependency. -/
theorem erase_of_plainTy {ok bd : Id → Bool} :
    ∀ {T : Ty}, Inox.Local.plainTy ok bd T = true → erase T = T
  | .TupleType ts, h => by
    simp only [Inox.Local.plainTy] at h
    simp only [erase, erase_all_of_plainTys h]
  | .SetType _, h | .BagType _, h => by
    simp only [Inox.Local.plainTy] at h
    simp only [erase, erase_of_plainTy h]
  | .MapType _ _, h => by
    simp only [Inox.Local.plainTy, Bool.and_eq_true] at h
    simp only [erase, erase_of_plainTy h.1, erase_of_plainTy h.2]
  | .ADTType _ [], _ => by simp [erase, erase_all]
  | .ADTType _ (t :: ts), h => by
    simp only [Inox.Local.plainTy, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at h
    simp only [erase, erase_all_of_plainTys h.2]
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h
  | .PropType, h => by simp [Inox.Local.plainTy, Inox.Local.primTy] at h
theorem erase_all_of_plainTys {ok bd : Id → Bool} :
    ∀ {Ts : List Ty}, Inox.Local.plainTys ok bd Ts = true → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [Inox.Local.plainTys, Bool.and_eq_true] at h
    simp only [erase_all, erase_of_plainTy h.1, erase_all_of_plainTys h.2]
end

/-- The type without the refinements around it has the erasure of the type. -/
theorem erase_stripRefs : ∀ T : Ty, erase (stripRefs T) = erase T
  | .RefinementType _ B _ => by simp only [stripRefs, erase, erase_stripRefs B]
  | .TupleType _ | .FunctionType _ _ | .PiType _ _ | .SigmaType _ _ | .IntegerType | .BooleanType
  | .UnitType | .CharType | .RealType | .StringType | .BVType _ _ | .FPType _ _
  | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _
  | .PropType => rfl

end Inox.Joined
