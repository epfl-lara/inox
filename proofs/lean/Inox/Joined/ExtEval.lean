/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormData
public import Inox.Joined.AnswerAsm
public import Inox.Joined.Evaluates
public import Inox.Joined.ExtCanon
public import Inox.Joined.Held
public import Inox.Joined.Never
public import Inox.Joined.StepCtx
public import Inox.Steps.Drop
public import Inox.Steps.RenameLam
public import Inox.Quotient.ValueEq
public import Inox.Unguarded
public import Inox.CheckEquiv
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Function values that differ, and that are equal

Where functions are compared by their values, two of them differ where one has a value at an
argument that the other doesn't have there, or both have values that differ. `differ` finds such
an argument for functions of any types: it tries a few values of the types of the parameters
(`samples`), among them the integers around the literals of the two bodies, constructions of data,
and constant functions, and evaluates the bodies at these (`ClosedEval.ceval`,
`ClosedEval.hasV`, `ClosedEval.neverV`), whose results may be functions or data that holds
functions, which it compares in turn. `alike` finds that two are equal: their results are, whatever
their arguments are, or they are the same up to names and have results of a first-order type. The
answers hold for the semantics' extensional equality (`differ_sound`, `alike_sound`), which goes by
the equality of a sort that has its own (`quotEq`).

`extDec` decides a constraint by such comparisons, of function values and of data that holds them
and of memberships in sets of these, under any connectives, and by `neverIs` where these decide it
(`extDec_sound`).
-/

namespace Inox.ClosedEval

open Inox.Semantics Inox.Simplified Inox.Closures Inox.Joined Inox.TypeSubst Inox.Bridge

/-! ## Values of a type -/

/-- The choices of one value for each name, at most `k` of them. -/
def choices (k : Nat) : List (Id × List CVal) → List CEnv
  | [] => [.nil]
  | (x, cs) :: rest =>
    let gs := choices k rest
    (cs.flatMap fun c => gs.map (.cons x c)).take k

/-- What is known of some values of the type, found at a depth of at most `n`, where `is` are the
integers among them. -/
def samples (cs : List Constructor) (ss : List ADTSort) (is : List Int) : Nat → Ty → List CVal
  | 0, _ => []
  | n + 1, T =>
    let unk := if inhabitedR true false cs ss noQe n [] true T then [.unk] else []
    match T with
    | .IntegerType => is.map fun i => .lit (.IntV i)
    | .BooleanType => [.lit (.BoolV false), .lit (.BoolV true)]
    | .RealType => is.map fun i => .lit (.RealV i 1)
    | .StringType => [.lit (.StringV []), .lit (.StringV [97])]
    | .BVType s w => (is.filter fun i => value_in_range (.BVV s w i)).map fun i => .lit (.BVV s w i)
    | .TupleType Ts => (choices 40 (Ts.map fun T => ("", samples cs ss is n T))).map .tup
    | .FunctionType Ts U => if Inox.Lowered.tyEq 0 (erase U) U && declared_type ss U then
        (samples cs ss is n U).map fun c => .clo (constParams Ts) (.Variable constVar) (.cons constVar c .nil)
      else []
    | .ADTType s args => if args.all (closedIn 1000 []) then match lookup_sort ss s with
        | .Ok (.Sort _ tparams none eq) => if eq.isNone && tparams.length == args.length then
            cs.flatMap fun | .Constructor c _ _ => match lookup_ctor cs c with
              | .Ok (.Constructor _ s' fs) => if s' == s then
                  (choices 20 (fs.map fun
                    | .Param x F => (x, samples cs ss is n (dsubst (bindS noS (bind_types tparams args [])) F)))).map
                      (.adt c)
                else []
              | _ => []
          else unk
        | _ => unk
      else []
    | _ => unk

/-! ## Types that are ground without their refinements -/

open Inox.Local (tyGround tysGround)

theorem grounds_append : ∀ {ts us : List Ty}, tysGround (append_types ts us) = true →
    tysGround ts = true ∧ tysGround us = true
  | [], _, h => ⟨rfl, h⟩
  | t :: ts, us, h => by
    simp only [append_types, tysGround, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, (grounds_append h.2).1⟩, (grounds_append h.2).2⟩

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
/-- A type that is ground without its refinements and its dependencies is resolved to one that is
the same without these. -/
theorem erase_resolve_ground (tys : List TypeBinding) : ∀ {t : Ty}, tyGround (erase t) = true →
    erase (O.resolve tys t) = erase t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    rw [hO.resolve]
  | .TypeParameter _, h | .PropType, h => by simp [erase, tyGround] at h
  | .TupleType ts, h => by
    simp only [erase, tyGround] at h; rw [hO.resolve]; simp only [erase, erase_resolve_all_ground tys h]
  | .SetType u, h | .BagType u, h => by
    simp only [erase, tyGround] at h; rw [hO.resolve]; simp only [erase, erase_resolve_ground tys h]
  | .MapType u w, h => by
    simp only [erase, tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp only [erase, erase_resolve_ground tys h.1, erase_resolve_ground tys h.2]
  | .FunctionType ts u, h => by
    simp only [erase, tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp only [erase, erase_resolve_all_ground tys h.1, erase_resolve_ground tys h.2]
  | .ADTType s ts, h => by
    simp only [erase, tyGround] at h; rw [hO.resolve]; simp only [erase, erase_resolve_all_ground tys h]
  | .RefinementType x u p, h => by
    simp only [erase] at h; rw [hO.resolve]; simp only [erase, erase_resolve_ground tys h]
  | .PiType ps u, h => by
    simp only [erase, tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp only [erase, erase_resolve_params_ground tys h.1, erase_resolve_ground tys h.2]
  | .SigmaType ps u, h => by
    simp only [erase, tyGround] at h
    have h := grounds_append h
    simp only [tysGround, Bool.and_true] at h
    rw [hO.resolve]; simp only [erase, erase_resolve_params_ground tys h.1, erase_resolve_ground tys h.2]
/-- `erase_resolve_ground` of each type. -/
theorem erase_resolve_all_ground (tys : List TypeBinding) : ∀ {ts : List Ty},
    tysGround (erase_all ts) = true → erase_all (O.resolve_all tys ts) = erase_all ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [erase_all, tysGround, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [erase_all, erase_resolve_ground tys h.1, erase_resolve_all_ground tys h.2]
/-- `erase_resolve_ground` of the type of each parameter. -/
theorem erase_resolve_params_ground (tys : List TypeBinding) : ∀ {ps : List Param},
    tysGround (erase_params ps) = true → erase_params (O.resolve_params tys ps) = erase_params ps
  | [], _ => by rw [hO.resolve_params]
  | .Param x t :: ps, h => by
    simp only [erase_params, tysGround, Bool.and_eq_true] at h
    rw [hO.resolve_params]
    simp only [erase_params, erase_resolve_ground tys h.1, erase_resolve_params_ground tys h.2]
end

end

/-! ## Values that are equal -/

/-- Whether the sort of the constructor `c` has no equality of its own. -/
def noSortEq (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ _ eq) => eq.isNone
    | _ => true
  | _ => true

/-- The body of a lambda with its captures replaced by the scalars that these are, where that is
known. -/
def closedBody (ps : List Param) (b : Expr) (g : CEnv) : Expr :=
  if Inox.Scoped.inScope (param_ids ps) b then b
  else (msubst ((param_ids ps).map (fun x => (x, .Variable x)) ++ g.lits) 100 b).getD b

/-- Whether two constructions of a sort with its own equality, a quotient, are equal by it, if its
definition is found to evaluate at their fields. -/
def quotEq (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (c : Id) (g h : CEnv) : Option Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ _ (some f)) => match g, h, lookup_fun fns f with
      | .cons _ a .nil, .cons _ b .nil, .Ok (.FunDef _ _ [x, y] _ _ body) =>
        let r := (CEnv.cons x a (.cons y b .nil)).over .nil
        if hasV fns cs ss 100 r body then match ceval fns cs 100 r body with
          | .lit (.BoolV r) => some r
          | _ => none
        else none
      | _, _, _ => none
    | _ => none
  | _ => none

/-- Nothing is known of the values of `xs`. -/
def unknowns (xs : List Id) : CEnv := xs.foldr (fun x g => .cons x .unk g) .nil

mutual
/-- Whether the values that `c` and `c'` represent are extensionally equal, as found `n` deep: scalars
that are the same, constructions of such values, or that the equality of their sort relates, and
closures whose results are such values, or that none has, whatever their arguments are, or that
capture nothing but scalars (`closedBody`) and are the same up to the names of their parameters, and
whose results are of a first-order type. `gt` gives the types of the functions that a body calls. -/
def alike (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) : Nat → CVal → CVal → Bool
  | 0, _, _ => false
  | _ + 1, .lit v, .lit w => match litE v, litE w with
    | some a, some b => Inox.Lowered.exprEq 10 a b
    | _, _ => false
  | n + 1, .adt c g, .adt d h => noSortEq cs ss c && d == c && alikeF fns cs ss gt n g h ||
    quotEq fns cs ss c g h == some true
  | n + 1, .tup g, .tup h => alikeF fns cs ss gt n g h
  | n + 1, .clo ps b0 g, .clo ps' b0' g' =>
    let b := closedBody ps b0 g
    let b' := closedBody ps' b0' g'
    let r := (unknowns (param_ids ps)).over g
    let r' := (unknowns (param_ids ps')).over g'
    Inox.Local.tysGround (erase_all (param_types ps)) &&
    ((param_ids ps).length == (param_ids ps').length &&
      (neverV fns cs 100 r b0 && neverV fns cs 100 r' b0' ||
        hasV fns cs ss 100 r b0 && hasV fns cs ss 100 r' b0' &&
          alike fns cs ss gt n (ceval fns cs 100 r b0) (ceval fns cs 100 r' b0')) ||
    Inox.Scoped.inScope (param_ids ps) b && Inox.Scoped.inScope (param_ids ps') b' &&
      (Inox.Steps.RenameLam.lamRenS [] ps b ps' b' ||
        Inox.Lowered.exprEq 1000 (.Lambda ps b) (.Lambda ps' b')) &&
      (erase_all (param_types ps)).all (ctxTy fns cs ss) &&
      (tcE cs ss (gt b) [] ((param_ids ps).zip (param_types ps)) b).any fun U =>
        foTy ss (foSorts cs ss) (erase U) && foKeys cs ss (erase U))
  | _, _, _ => false
termination_by n => (n, 0)
/-- Whether the values of the fields at each place are extensionally equal. -/
def alikeF (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (n : Nat) : CEnv → CEnv → Bool
  | .nil, .nil => true
  | .cons _ c g, .cons _ d h => alike fns cs ss gt n c d && alikeF fns cs ss gt n g h
  | _, _ => false
termination_by g => (n, sizeOf g)
end

/-! ## Values that differ -/

/-- The integers that are tried as arguments of closures: those around the literals of their bodies and of
what they capture, and a few small ones. -/
def argInts : CVal → List Int
  | .clo _ b g => intLits 100 b ++ g.lits.flatMap fun p => intLits 2 p.2
  | _ => []

/-- The values under other names. -/
def CEnv.rename : CEnv → List Id → CEnv
  | .cons _ c g, x :: xs => .cons x c (g.rename xs)
  | _, _ => .nil

mutual
/-- Whether the values that `c` and `c'` represent differ, as found `n` deep. -/
def differ (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Nat → CVal → CVal → Bool
  | 0, _, _ => false
  | _ + 1, .lit v, .lit w => match litE v, litE w with
    | some a, some b => !Inox.Lowered.exprEq 10 a b
    | _, _ => false
  | n + 1, .adt c g, .adt d h => noSortEq cs ss c && (d != c || differF fns cs ss n g h) ||
      quotEq fns cs ss c g h == some false
  | n + 1, .tup g, .tup h => differF fns cs ss n g h
  | n + 1, .clo ps b g, .clo ps' b' g' => Inox.Local.tysGround (erase_all (param_types ps)) &&
      let is := ((argInts (.clo ps b g) ++ argInts (.clo ps' b' g')).flatMap fun i => [i, i + 1, i - 1]) ++
        [0, 1, -1, 2, -2]
      (choices 400 (ps.map fun | .Param x T => (x, samples cs ss is.eraseDups 4 (erase T)))).any fun a =>
        let a' := a.rename (param_ids ps')
        let r := a.over g
        let r' := a'.over g'
        (param_ids ps).length == (param_ids ps').length &&
        (hasV fns cs ss 100 r b && neverV fns cs 100 r' b' ||
          hasV fns cs ss 100 r' b' && neverV fns cs 100 r b ||
          (hasV fns cs ss 100 r b || hasV fns cs ss 100 r' b') &&
            differ fns cs ss n (ceval fns cs 100 r b) (ceval fns cs 100 r' b'))
  | _, _, _ => false
termination_by n => (n, 0)
/-- Whether the values of two fields at one place differ. -/
def differF (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (n : Nat) : CEnv → CEnv → Bool
  | .cons _ c g, .cons _ d h => differ fns cs ss n c d || differF fns cs ss n g h
  | _, _ => false
termination_by g => (n, sizeOf g)
end

section
variable {O : Oracle} {P : Program}

/-- `g` gives each name one of its values. -/
def Chosen : List (Id × List CVal) → CEnv → Prop
  | [], .nil => True
  | (x, cs) :: rest, .cons y c g => y = x ∧ c ∈ cs ∧ Chosen rest g
  | _, _ => False

theorem choices_chosen {k : Nat} : ∀ {l : List (Id × List CVal)} {g : CEnv}, g ∈ choices k l → Chosen l g
  | [], g, h => by simp only [choices, List.mem_singleton] at h; subst h; trivial
  | (x, cs) :: rest, g, h => by
    simp only [choices] at h
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp (List.mem_of_mem_take h)
    obtain ⟨g', hg, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, hc, choices_chosen hg⟩

/-- `Inox.Joined.inhab_fields` for values that are represented. -/
theorem chosen_fields (hTW : O.Answered) {S : Ty → List CVal}
    (ih : ∀ T c, c ∈ S T → ∃ v, InhabR O P true T v ∧ Rep c v) {σ σ' : Id → Option Ty} {tys : List TypeBinding}
    (hE : ERc σ tys) (hσ : ∀ x, (σ' x).map erase = (σ x).map erase) :
    ∀ (fs : List Param) (g : CEnv), Chosen (fs.map fun | .Param x F => (x, S (dsubst σ F))) g →
      ∃ vs, RepF g vs ∧ TCVLA (.admitted O P) P (erase_all ((param_types fs).map (Inox.Joined.esubst σ'))) vs ∧
        (∀ w, O.DetC QEquiv.SQ (.params_have_types P (.Env tys w) vs fs) true) ∧
        (∀ qa, O.ConsistentC qa → ∀ n, List.Forall₂ (sameR (O.withAnswers qa) P n) vs vs) ∧
        noAsmVs (safeAll P) vs = true
  | [], .nil, _ => ⟨[], trivial, .nil, fun w => hTW.step fun _ _ => by simp only [Oracle.rhsWith],
      fun _ _ _ => .nil, by simp [noAsmVs]⟩
  | [], .cons _ _ _, h => h.elim
  | _ :: _, .nil, h => h.elim
  | .Param x F :: fs, .cons y c g, h => by
    obtain ⟨-, hc, h⟩ := h
    obtain ⟨v, ⟨⟨h1, h2⟩, s1, a1⟩, r1⟩ := ih _ _ hc
    obtain ⟨vs, r2, h3, h4, s2, a2⟩ := chosen_fields hTW ih hE hσ fs g h
    refine ⟨v :: vs, ⟨r1, r2⟩, .cons ?_ h3, fun w => ?_, fun qa hq n => .cons (s1 rfl qa hq n) (s2 qa hq n),
      by simp only [noAsmVs, a1, a2, Bool.and_self]⟩
    · change TCV O P (erase (Inox.Joined.esubst σ' F)) v
      rw [Inox.Joined.esubst, erase_tsubst_dsubst hσ]; exact h1
    · have ht : O.DetC QEquiv.SQ (.has_type P (.Env tys w) v F) true :=
        hTW.true_detC _ (by simp [Question.IsExt])
          ((has_type_dsubst hTW hE w v F).trans (hTW.detC _ _ (h2 w)))
      exact hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ ht, hqa.2 _ _ (h4 _), Bool.and_self]

/-- The chosen values are of the types. -/
theorem chosen_tys (hTW : O.Answered) {S : Ty → List CVal}
    (ih : ∀ T c, c ∈ S T → ∃ v, InhabR O P true T v ∧ Rep c v) :
    ∀ (Ts : List Ty) (g : CEnv), Chosen (Ts.map fun T => ("", S T)) g →
      ∃ vs, RepF g vs ∧ TCVLA (.admitted O P) P (erase_all Ts) vs ∧
        (∀ E, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs Ts) true) ∧
        (∀ qa, O.ConsistentC qa → ∀ n, List.Forall₂ (sameR (O.withAnswers qa) P n) vs vs) ∧
        noAsmVs (safeAll P) vs = true
  | [], .nil, _ => ⟨[], trivial, .nil, fun _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith],
      fun _ _ _ => .nil, by simp [noAsmVs]⟩
  | [], .cons _ _ _, h => h.elim
  | _ :: _, .nil, h => h.elim
  | T :: Ts, .cons y c g, h => by
    obtain ⟨-, hc, h⟩ := h
    obtain ⟨v, ⟨⟨h1, h2⟩, s1, a1⟩, r1⟩ := ih _ _ hc
    obtain ⟨vs, r2, h3, h4, s2, a2⟩ := chosen_tys hTW ih Ts g h
    exact ⟨v :: vs, ⟨r1, r2⟩, .cons h1 h3, fun E => hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ (h2 E), hqa.2 _ _ (h4 E), Bool.and_self],
      fun qa hq n => .cons (s1 rfl qa hq n) (s2 qa hq n), by simp only [noAsmVs, a1, a2, Bool.and_self]⟩

/-- Each of `samples` represents a value of the type. -/
theorem samples_typed (hO : O.Sound) (hTW : O.Answered) (hC : O.AdmitsConsts P) {is : List Int} :
    ∀ (n : Nat) (T : Ty) (c : CVal), c ∈ samples (pCs P) (pSs P) is n T →
      ∃ v, InhabR O P true T v ∧ Rep c v
  | 0, _, _, h => by simp [samples] at h
  | n + 1, T, c, h => by
    have ih := samples_typed hO hTW hC (is := is) n
    have scalar : ∀ v, baseV (erase T) v = true →
        (∀ E, O.Det (.has_type P (.Env [] E) v T) true) → noAsmV (safeAll P) v = true →
          InhabR O P true T v :=
      fun v hb ht ha => ⟨⟨.base hb, fun _ => hTW.detC_of_det (ht _)⟩, fun _ qa _ _ =>
        sameR_base (Oracle.soundRest_withAnswers hO.toSoundRest qa) hb, ha⟩
    have unk : c ∈ (if inhabitedR true false (pCs P) (pSs P) noQe n [] true T then [CVal.unk] else []) →
        ∃ v, InhabR O P true T v ∧ Rep c v := by
      intro h
      split at h
      · next hi =>
        obtain ⟨v, hv⟩ := inhabitedR_typed hO hTW (fun _ => hC) (pt := false) (by simp) noQe_ok n [] true T hi
        cases List.mem_singleton.mp h
        exact ⟨v, hv, by simp [Rep]⟩
      · cases h
    unfold samples at h
    dsimp only at h
    split at h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      exact ⟨.IntV i, scalar _ rfl (fun _ => Oracle.Det.int) (by simp [noAsmV]), rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        exact ⟨.BoolV _, scalar _ rfl (fun _ => Oracle.Det.bool) (by simp [noAsmV]), rfl⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      have hr : value_in_range (.RealV i 1) = true := by
        have hg1 : gcd (1 : Int) 0 = 1 := by unfold gcd; simp
        have hg : gcd (Inox.Semantics.abs i) 1 = 1 := by unfold gcd; simp [hg1, Int.emod_one]
        simp only [value_in_range, hg]; decide
      exact ⟨.RealV i 1, scalar _ (by simpa only [erase, baseV] using hr) (fun _ => Oracle.Det.leaf fun _ _ => by
        simpa [Oracle.rhsWith, prim_has_type, value_in_range] using hr) (by simp [noAsmV]), rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨.StringV [], scalar _ (by simp [erase, baseV, value_in_range, valid_chars])
          (fun _ => Oracle.Det.leaf fun _ _ => rfl) (by simp [noAsmV]), rfl⟩
      · exact ⟨.StringV [97], scalar _ (by simp [erase, baseV, value_in_range, valid_chars])
          (fun _ => Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type, valid_chars])
          (by simp [noAsmV]), rfl⟩
    · next s w =>
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hr := (List.mem_filter.mp hi).2
      exact ⟨.BVV s w i, scalar _ (by simp only [erase, baseV, beq_self_eq_true, Bool.true_and]; exact hr)
        (fun _ => Oracle.Det.leaf fun _ _ => by
          simp [value_in_range] at hr
          simp [Oracle.rhsWith, prim_has_type, hr]) (by simp [noAsmV]), rfl⟩
    · next Ts =>
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      obtain ⟨vs, hr, h1, h2, hs, ha⟩ := chosen_tys hTW ih Ts g (choices_chosen hg)
      refine ⟨.TupleV vs, ⟨⟨.tuple h1, fun E => hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ (h2 E)]⟩, fun _ qa hq n => ?_,
        by simp only [noAsmV, ha]⟩, vs, rfl, hr⟩
      have hS := sameUpto_sameR (P := P) (Oracle.soundRest_withAnswers hO.toSoundRest qa)
      by_cases hn : 0 < n
      · exact (hS.tuple hn).2 (hs qa hq n)
      · exact hS.zero (by omega)
    · next Ts U =>
      split at h
      · next hU =>
        rw [Bool.and_eq_true] at hU
        obtain ⟨c', hc, rfl⟩ := List.mem_map.mp h
        obtain ⟨v, hv, hr⟩ := ih U c' hc
        exact ⟨constV Ts v, inhabR_constV hO hTW hC Ts (Inox.Lowered.tyEq_eq _ _ _ hU.1) hU.2 hv,
          _, _, rfl, ⟨v, by simp [lookup_var], hr⟩, trivial⟩
      · cases h
    · next s args =>
      split at h
      swap
      · cases h
      next hc =>
      split at h
      · next s0 tparams eq hs =>
        split at h
        swap
        · exact unk h
        next hq =>
        rw [Bool.and_eq_true, beq_iff_eq] at hq
        obtain ⟨⟨c1, s1, fs1⟩, -, hf⟩ := List.mem_flatMap.mp h
        dsimp only at hf
        split at hf
        · next c' s' fs hk =>
          split at hf
          swap
          · cases hf
          next hss =>
          cases beq_iff_eq.mp hss
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
          have hE := erc_bind_types erc_nil tparams args
            fun U hU => pair_closed (List.all_eq_true.mp hc U hU)
          obtain ⟨vs, hr, h1, h2, hsm, ha⟩ := chosen_fields hTW ih
            (σ' := fun x => (tparams.zip (erase_all args)).lookup x) hE
            (zip_erase_lookup tparams args) fs g (choices_chosen hg)
          obtain rfl := Option.isNone_iff_eq_none.mp hq.1
          refine ⟨.ADTV c1 (erase_all args) vs, ⟨⟨.adt (hA := ⟨trivial⟩) (Fs := _) ?_ h1 (fun hq' => ?_) rfl, fun E => ?_⟩,
            fun _ qa hq n => sameR_adt ?_ (hsm qa hq n), by simp only [noAsmV, ha]⟩, _, _, rfl, hr⟩
          · simp only [ctorTys]
            rw [hk, hs]
            simp [erase_all_len, hq.2]
          · simp [sortEq, hs] at hq'
          · obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
            simp only [pCs, pSs] at hk hs
            exact hTW.step fun qa hqa => by
              simp only [Oracle.rhsWith, hk, hs, env_types, Inox.Bridge.resolve_all_empty hO,
                hqa.2 _ _ (h2 []), decide_true, Bool.and_self]
          · obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
            simp only [pCs, pSs] at hk hs
            simp only [sort_equality, hk, hs]
        · cases hf
      · exact unk h
    · exact unk h

/-- The chosen arguments represent values of the types of the parameters. -/
theorem chosen_args (hTW : O.Answered) {S : Ty → List CVal}
    (ih : ∀ T c, c ∈ S T → ∃ v, InhabR O P true T v ∧ Rep c v) :
    ∀ (ps : List Param) (g : CEnv), Chosen (ps.map fun | .Param x T => (x, S (erase T))) g →
      g.names = param_ids ps ∧ ∃ vs, RepF g vs ∧
        O.DetC QEquiv.SQ (.have_types P (.Env [] []) vs (erase_all (param_types ps))) true
  | [], .nil, _ => ⟨rfl, [], trivial, hTW.step fun _ _ => by simp only [Oracle.rhsWith, param_types, erase_all]⟩
  | [], .cons _ _ _, h => h.elim
  | _ :: _, .nil, h => h.elim
  | .Param x T :: ps, .cons y c g, h => by
    obtain ⟨rfl, hc, h⟩ := h
    obtain ⟨v, ⟨⟨_, h2⟩, _⟩, r1⟩ := ih _ _ hc
    obtain ⟨hn, vs, r2, h4⟩ := chosen_args hTW ih ps g h
    exact ⟨by simp only [CEnv.names, param_ids, hn], v :: vs, ⟨r1, r2⟩, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, param_types, erase_all, hqa.2 _ _ (h2 []), hqa.2 _ _ h4, Bool.and_self]⟩

theorem rename_rep : ∀ {g : CEnv} {vs : List Value} {xs : List Id}, RepF g vs →
    g.names.length = xs.length → (g.rename xs).names = xs ∧ RepF (g.rename xs) vs
  | .nil, [], [], _, _ => ⟨rfl, trivial⟩
  | .nil, [], _ :: _, _, h => by simp [CEnv.names] at h
  | .nil, _ :: _, _, h, _ => h.elim
  | .cons _ _ _, [], _, h, _ => h.elim
  | .cons _ _ _, _ :: _, [], _, h => by simp [CEnv.names] at h
  | .cons y c g, v :: vs, x :: xs, h, hl => by
    obtain ⟨hn, hr⟩ := rename_rep (xs := xs) h.2 (by simpa [CEnv.names] using hl)
    exact ⟨by simp only [CEnv.rename, CEnv.names, hn], h.1, hr⟩

/-- The scalars that `litE` reads are extensionally equal only where they are the same. -/
theorem ext_lits (hO : O.Sound) (hEC : O.ExtCoherent) {v w : Value} {a b : Expr} (hv : litE v = some a)
    (hw : litE w = some b) (h : O.ext_equal P v w = true) : v = w := by
  rw [ext_rhs hEC] at h
  cases v <;> simp only [litE, reduceCtorEq] at hv <;> cases w <;> simp only [litE, reduceCtorEq] at hw <;>
    simp only [Oracle.rhsWith, hO.value_eq, decide_eq_true_eq, Result.Ok.injEq, exists_const,
      reduceCtorEq] at h <;> exact h

/-- What a closure gives at arguments that `a` represents, under the names of its parameters. -/
theorem clo_has (hO : O.Sound) (hD : Decides O P) {ps : List Param} {b : Expr} {g a : CEnv}
    {tys : List TypeBinding} {vars : List Binding} {vs : List Value} (hg : RepE g vars) (ha : RepF a vs)
    (hn : a.names = param_ids ps) :
    (hasV (pFs P) (pCs P) (pSs P) 100 (a.over g) b = true → ∃ x, Has O P (.ClosureV ps b (.Env tys vars)) vs x) ∧
    (neverV (pFs P) (pCs P) 100 (a.over g) b = true → ∀ x, ¬ Has O P (.ClosureV ps b (.Env tys vars)) vs x) ∧
    ∀ x, Has O P (.ClosureV ps b (.Env tys vars)) vs x → Rep (ceval (pFs P) (pCs P) 100 (a.over g) b) x := by
  obtain ⟨fns, cs, ss, is, eqm, ft, hP⟩ : ∃ fns cs ss is eqm ft, P = .Program fns cs ss is eqm ft := by
    cases P; exact ⟨_, _, _, _, _, _, rfl⟩
  rw [show pFs P = fns by rw [hP]; rfl, show pCs P = cs by rw [hP]; rfl, show pSs P = ss by rw [hP]; rfl]
  obtain ⟨bs, hbs, hr⟩ := repE_over ha hg
  rw [hn] at hbs
  have key : ∀ x, Has O P (.ClosureV ps b (.Env tys vars)) vs x →
      ∃ n, feval noGraph O P n (.Env tys (append_env bs vars)) b = .Ok x := by
    rintro x ⟨n, hx⟩
    have hx := fapply_of_apply hO hD hx
    rw [fapplyA_closure] at hx
    split at hx
    · cases hx
    · simp only [hbs] at hx
      exact ⟨_, hx⟩
  refine ⟨fun h => ?_, fun h x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨v, hv⟩ := hasV_sound hO hP 100 _ b tys _ hr h
    obtain ⟨m, hm⟩ := hv.feval hO (answerAsm O.answer P)
    refine ⟨v, max m 0 + 1, ?_⟩
    rw [apply.eq_def]
    dsimp only
    rw [dite_eq_right (by omega)]
    simp only [hbs]
    have := eval_withAnswers_eq (O := O) (P := P) O.answer (max m 0 + 1 - 1) (.Env tys (append_env bs vars)) b
    rw [hm _ (by omega)] at this
    exact this
  · obtain ⟨n, hn⟩ := key x hx
    exact neverV_sound hO hP 100 _ b n tys _ x hr h hn
  · obtain ⟨n, hn⟩ := key x hx
    exact ceval_sound hO hP 100 _ b n tys _ x hr hn

theorem noSortEq_ok {c : Id} (h : noSortEq (pCs P) (pSs P) c = true) : sort_equality P c = none := by
  obtain ⟨_, cs, ss, _, _, _⟩ := P
  simp only [noSortEq, pCs, pSs] at h
  simp only [sort_equality]
  split at h
  · next hk =>
    split at h
    · next hs => simp only [hk, hs]; exact Option.isNone_iff_eq_none.mp h
    · simp only [hk]
  · next hk =>
    split
    · next hk' => exact absurd hk' (hk _ _ _)
    · rfl

theorem append_nil : ∀ bs : List Binding, append_env bs [] = bs
  | [] => by simp [append_env]
  | .Binding _ _ :: bs => by simp only [append_env, append_nil bs]

theorem progFuns_eq : ∀ P : Program, progFuns P = pFs P
  | .Program .. => rfl

theorem quotEq_sound (hO : O.Sound) (hEC : O.ExtCoherent) {c d : Id} {g h : CEnv} {t t' : List Ty}
    {vs vs' : List Value} {r : Bool} (hq : quotEq (pFs P) (pCs P) (pSs P) c g h = some r)
    (hg : RepF g vs) (hh : RepF h vs') : O.ext_equal P (.ADTV c t vs) (.ADTV d t' vs') = r := by
  obtain ⟨fns, cs, ss, is, eqm, ft, hP⟩ : ∃ fns cs ss is eqm ft, P = .Program fns cs ss is eqm ft := by
    cases P; exact ⟨_, _, _, _, _, _, rfl⟩
  rw [show pFs P = fns by rw [hP]; rfl, show pCs P = cs by rw [hP]; rfl, show pSs P = ss by rw [hP]; rfl] at hq
  unfold quotEq at hq
  split at hq
  swap
  · cases hq
  next hc =>
  split at hq
  swap
  · cases hq
  next f hs =>
  split at hq
  swap
  · cases hq
  next _ a _ b _ tps x y _ _ body hf =>
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next hv =>
  split at hq
  swap
  · cases hq
  next r' hr =>
  cases hq
  have hse : sort_equality P c = some f := by rw [hP]; simp only [sort_equality, hc, hs]
  match vs, vs', hg, hh with
  | [v], [w], hg, hh =>
  simp only [RepF, and_true] at hg hh
  obtain ⟨bs, hbs, hE⟩ := repE_over (a := .cons x a (.cons y b .nil)) (vs := [v, w]) (g := .nil) (vars := [])
    ⟨hg, hh, trivial⟩ (by simp [RepE])
  obtain ⟨u, hu⟩ := hasV_sound hO hP 100 _ body (bind_types tps t []) _ hE hv
  have hrep := hu.rep hO hP hE 100
  rw [hr] at hrep
  simp only [Rep] at hrep
  subst hrep
  obtain ⟨m, hm⟩ := hu.feval hO (answerAsm O.unguarded.answer P)
  -- the equality evaluates to the Boolean
  have hcall : call O P false (max m 0 + 1) f t [] [v, w] = .Ok (.BoolV r) := by
    have he : eval O P false (max m 0 + 1 - 1) (.Env (bind_types tps t []) (append_env bs [])) body =
        .Ok (.BoolV r) := by
      rw [← eval_with_answer, eval_with_congr (qa' := O.unguarded.answer) (fun h => Bool.noConfusion h),
        eval_with_false_true (unguarded_answer_holds P), Inox.QEquiv.eval_with_eq, eval_withAnswers_eq]
      exact hm _ (by omega)
    rw [append_nil] at he
    rw [hP] at he ⊢
    rw [call.eq_def, dite_eq_right (by omega)]
    simp only [CEnv.names] at hbs
    simp only [hf, hbs]
    exact he
  have uniq : ∀ n u, call O P false n f t [] [v, w] = .Ok u → u = .BoolV r := fun n u hu => by
    have h1 := (call_mono_all (O := O) (P := P) (g := false) hO (Int.le_max_left n (max m 0 + 1)) f t [] [v, w]).ok hu
    have h2 := (call_mono_all (O := O) (P := P) (g := false) hO (Int.le_max_right n (max m 0 + 1)) f t [] [v, w]).ok hcall
    rw [h1] at h2; cases h2; rfl
  rw [Bool.eq_iff_iff, ext_rhs hEC]
  simp only [Oracle.rhsWith, hse, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, e, E, hn⟩)
    · cases uniq n _ (Inox.Quotient.ve_adt_quot' hO.toSoundRest hse hn); rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
      cases uniq n _ hn.1
  · rintro rfl
    exact .inl ⟨_, Inox.Quotient.ve_adt_quot hO.toSoundRest hse hcall⟩

/-- The parameters of a closure of a lambda that captures nothing are all that its results depend on. -/
theorem clo_run (hO : O.Sound) {ps : List Param} {b : Expr} (hs : Inox.Scoped.inScope (param_ids ps) b = true)
    {tys tys' : List TypeBinding} {vars vars' : List Binding} {n : Int} {vs : List Value} {x : Value}
    (h : apply O P true n (.ClosureV ps b (.Env tys vars)) vs = .Ok x) :
    apply O P true n (.ClosureV ps b (.Env tys' vars')) vs = .Ok x := by
  rw [apply.eq_def] at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  next hn =>
  rw [dite_eq_right hn]
  split at h
  · next bs hbs =>
    refine (Inox.Scoped.eval_scoped hO hs (fun x hx => ?_) x).1 h
    refine Inox.Scoped.lookup_append_eq (X := []) (by simp) bs x ?_
    rw [Inox.Scoped.bind_all_keys hbs]; simpa using hx
  · cases h
  · cases h

theorem params_len : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp only [param_ids, param_types, List.length_cons, params_len ps]

theorem lookup_var_self {x : Id} {e : Expr} {l : List (Id × Expr)} : ∀ ids : List Id,
    (ids.map (fun x => (x, Expr.Variable x)) ++ l).lookup x = some e →
      e = .Variable x ∨ x ∉ ids ∧ l.lookup x = some e
  | [], h => .inr ⟨by simp, h⟩
  | y :: ids, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons] at h
    split at h
    · next hxy => cases beq_iff_eq.mp hxy; cases h; exact .inl rfl
    · next hxy =>
      refine (lookup_var_self ids h).imp id fun h => ⟨?_, h.2⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by simpa using hxy, h.1⟩

/-- A closure has the results of its closed body. -/
theorem closed_run {ps : List Param} {b : Expr} {g : CEnv} {tys : List TypeBinding}
    {vars : List Binding} (hg : RepE g vars) (n : Int) (vs : List Value) :
    apply O P true n (.ClosureV ps b (.Env tys vars)) vs =
      apply O P true n (.ClosureV ps (closedBody ps b g) (.Env tys vars)) vs := by
  unfold closedBody
  split
  · rfl
  generalize hr : msubst ((param_ids ps).map (fun x => (x, .Variable x)) ++ g.lits) 100 b = r
  rcases r with _ | b'
  · rfl
  rw [apply.eq_def, apply.eq_def O P true n (.ClosureV ps _ _)]
  dsimp only [Option.getD]
  split
  · rfl
  split
  · next bs hbs =>
    have key := msubst_runs (O := O) (P := P) (A := answerAsm O.answer P) (fuel := n - 1)
      (env := .Env tys (append_env bs vars)) (env' := .Env tys (append_env bs vars)) (fun y w hy => by
        rcases lookup_var_self _ hy with rfl | ⟨hn, hy⟩
        · rfl
        · obtain ⟨z, hz, hl⟩ := lits_lookup hg hy
          rw [litE_runs hl, fevalA]
          simp only [env_vars]
          rw [Inox.Steps.Drop.lookup_append_out bs vars y (by rw [Inox.Scoped.bind_all_keys hbs]; exact hn), hz])
      100 _ _ hr
    simp only [← eval_withAnswers_eq] at key
    exact key
  · rfl
  · rfl

/-- The results of a closure of a lambda that captures nothing are of the type of its body. -/
theorem clo_typed (hO : O.Sound) (hTW : O.Answered) {gt : List (Callee × List Ty × List Ty × Ty)}
    (hG : GTSub P gt) {ps : List Param} {b : Expr} (hs : Inox.Scoped.inScope (param_ids ps) b = true)
    (hT : (erase_all (param_types ps)).all (ctxTy (progFuns P) (pCs P) (pSs P)) = true) {U : Ty}
    (hU : tcE (pCs P) (pSs P) gt [] ((param_ids ps).zip (param_types ps)) b = some U)
    {env : Env} {n : Int} {vs : List Value} {x : Value}
    (hvs : O.have_types P (.Env [] []) vs (erase_all (param_types ps)) = true)
    (h : apply O P true n (.ClosureV ps b env) vs = .Ok x) : TCW O P (erase U) x := by
  obtain ⟨tys, vars⟩ := env
  have h := clo_run hO hs (tys' := []) (vars' := []) h
  have hv : TCWL O P (erase_all (param_types ps)) vs := by
    have := tcvl_of_types (A := .none O) (P := P) (tenv := []) hTW (env := .Env [] []) (xs := vs)
      (Ts := erase_all (param_types ps)) (fun x _ T hT' h => by
        rw [QEquiv.resolveT_nil]
        exact tcv_of_ctxTy hO hTW (List.all_eq_true.mp hT T hT') h) (by
        simp only [openAns, decide_eq_true_eq]
        intro hd
        exact absurd ((hTW.detC _ _ hd).symm.trans hvs) (by simp))
    rwa [QEquiv.resolveA_nil, erase_all_erase_all] at this
  rw [apply.eq_def] at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · next bs hbs =>
    have hE := evalOk_of_sound (P := P) hO
    have := tcv_eval_sub hE.rest hE.call _ hG (σ := []) (Γ := (param_ids ps).zip (param_types ps) ++ [])
      (by rw [List.append_nil]; exact hU) (ctxV_bind ctxV_nil hv hbs) (CtxBound.bind (params_len ps) hbs fun x _ _ => by simp [ibVarTy, lookup_var]) tyAgree_nil h
    exact this
  · cases h
  · cases h

theorem unknowns_rep : ∀ {xs : List Id} {vs : List Value}, vs.length = xs.length →
    RepF (unknowns xs) vs ∧ (unknowns xs).names = xs
  | [], [], _ => ⟨trivial, rfl⟩
  | x :: xs, v :: vs, h => by
    obtain ⟨h1, h2⟩ := unknowns_rep (xs := xs) (vs := vs) (by simpa using h)
    exact ⟨⟨trivial, h1⟩, congrArg (x :: ·) h2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

mutual
/-- The values that two representations of `alike` represent are extensionally equal. -/
theorem alike_sound (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent) (hE : IsExt P)
    (hD : Decides O P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) :
    ∀ (n : Nat) (c c' : CVal) (v v' : Value), alike (pFs P) (pCs P) (pSs P) gt n c c' = true →
      Rep c v → Rep c' v' → O.ext_equal P v v' = true
  | 0, _, _, _, _, h => by simp [alike] at h
  | n + 1, .lit w, .lit w', v, v', h => by
    intro hr hr'
    simp only [Rep] at hr hr'
    subst hr hr'
    simp only [alike] at h
    split at h
    · next a b ha hb =>
      cases Inox.Lowered.exprEq_eq _ _ _ h
      have : v = v' := by
        have h1 := litE_eval (O := O) (P := P) ha 0 (.Env [] [])
        rw [litE_eval hb] at h1
        cases h1; rfl
      subst this
      rw [ext_rhs hEC]
      cases v <;> simp only [litE, reduceCtorEq] at ha <;> simp [Oracle.rhsWith, hO.value_eq]
    · cases h
  | n + 1, .adt c g, .adt d g', v, v', h => by
    intro hr hr'
    obtain ⟨tps, vs, rfl, hr⟩ := hr
    obtain ⟨tps', vs', rfl, hr'⟩ := hr'
    simp only [alike, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | h
    swap
    · exact quotEq_sound hO hEC (h) hr hr'
    exact (ext_adt hEC (noSortEq_ok h.1.1)).2 ⟨h.1.2, alikeF_sound hO hTW hEC hE hD hG n g g' vs vs' h.2 hr hr'⟩
  | n + 1, .tup g, .tup g', v, v', h => by
    intro hr hr'
    obtain ⟨vs, rfl, hr⟩ := hr
    obtain ⟨vs', rfl, hr'⟩ := hr'
    simp only [alike] at h
    rw [ext_tuple hEC]
    exact alikeF_sound hO hTW hEC hE hD hG n g g' vs vs' h hr hr'
  | n + 1, .clo ps b0 g, .clo ps' b0' g', v, v', h => by
    intro hr hr'
    obtain ⟨tys, vars, rfl, hg⟩ := hr
    obtain ⟨tys', vars', rfl, hg'⟩ := hr'
    simp only [alike, Bool.and_eq_true] at h
    obtain ⟨hT, h⟩ := h
    rw [ext_equal_closure hO hE (hEC.out P _ _), env_types, erase_resolve_all_ground hO _ hT]
    intro vs hvs
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨hl, h⟩ := (Bool.and_eq_true _ _).mp h
      have hn : vs.length = (param_ids ps).length := by
        rw [params_len, ← Inox.QEquiv.erase_all_length' (param_types ps)]
        exact Inox.Simplified.have_types_length hO hvs
      obtain ⟨u1, u2⟩ := unknowns_rep hn
      obtain ⟨u1', u2'⟩ := unknowns_rep (hn.trans (beq_iff_eq.mp hl))
      obtain ⟨h1, h2, h3⟩ := clo_has hO hD (ps := ps) (b := b0) (tys := tys) hg u1 u2
      obtain ⟨h1', h2', h3'⟩ := clo_has hO hD (ps := ps') (b := b0') (tys := tys') hg' u1' u2'
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨⟨h, h'⟩, ha⟩
      · exact .inl ⟨h2 h.1, h2' h.2⟩
      · obtain ⟨x, hx⟩ := h1 h
        obtain ⟨y, hy⟩ := h1' h'
        exact .inr ⟨x, y, hx, hy, alike_sound hO hTW hEC hE hD hG n _ _ x y ha (h3 x hx) (h3' y hy)⟩
    have run := fun n vs => closed_run (O := O) (P := P) (b := b0) (tys := tys) hg (ps := ps) n vs
    have run' := fun n vs => closed_run (O := O) (P := P) (b := b0') (tys := tys') hg' (ps := ps') n vs
    generalize closedBody ps b0 g = b at h run
    generalize closedBody ps' b0' g' = b' at h run'
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hs, hs'⟩, hren⟩, hT'⟩, h⟩ := h
    obtain ⟨U, hU, hF⟩ := (Option.any_eq_true _ _).mp h
    -- both have the same results
    have same : ∀ x, Has O P (.ClosureV ps b0 (.Env tys vars)) vs x ↔
        Has O P (.ClosureV ps' b0' (.Env tys' vars')) vs x := by
      intro x
      simp only [Has, run, run']
      rcases Bool.or_eq_true _ _ ▸ hren with hren | hren
      · refine exists_congr fun n => ?_
        have key := Inox.Steps.RenameLam.apply_lamRenS (O := O) (P := P) (qa := O.answer) (n := n) hO hren
          (tys := []) (V := []) (by simp) vs x
        simp only [apply_with_answer', capture] at key
        exact ⟨fun h => clo_run hO hs' (key.1 (clo_run hO hs h)), fun h => clo_run hO hs (key.2 (clo_run hO hs' h))⟩
      · cases Inox.Lowered.exprEq_eq _ _ _ hren
        exact exists_congr fun n => ⟨clo_run hO hs, clo_run hO hs⟩
    by_cases hx : ∃ x, Has O P (.ClosureV ps b0 (.Env tys vars)) vs x
    · obtain ⟨x, hx⟩ := hx
      refine .inr ⟨x, x, hx, (same x).1 hx, ?_⟩
      obtain ⟨n, hn⟩ := hx
      rw [run] at hn
      have hv := tcv_valTy (clo_typed hO hTW (hG b) hs (progFuns_eq P ▸ hT') hU hvs hn)
      exact (ext_canonD hO hEC _ (erase U) x x (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        (Bool.and_eq_true_iff.1 hF).1 (.of_foKeys (Bool.and_eq_true_iff.1 hF).2) hv hv).2 rfl
    · exact .inl ⟨fun x h => hx ⟨x, h⟩, fun x h => hx ⟨x, (same x).2 h⟩⟩
  | _ + 1, .unk, _, _, _, h => by simp [alike] at h
  | _ + 1, .lit _, .unk, _, _, h | _ + 1, .lit _, .clo _ _ _, _, _, h | _ + 1, .lit _, .adt _ _, _, _, h
  | _ + 1, .adt _ _, .unk, _, _, h | _ + 1, .adt _ _, .clo _ _ _, _, _, h | _ + 1, .adt _ _, .lit _, _, _, h
  | _ + 1, .clo _ _ _, .unk, _, _, h | _ + 1, .clo _ _ _, .lit _, _, _, h
  | _ + 1, .clo _ _ _, .adt _ _, _, _, h | _ + 1, .tup _, .unk, _, _, h | _ + 1, .tup _, .lit _, _, _, h
  | _ + 1, .tup _, .clo _ _ _, _, _, h | _ + 1, .tup _, .adt _ _, _, _, h | _ + 1, .lit _, .tup _, _, _, h
  | _ + 1, .clo _ _ _, .tup _, _, _, h | _ + 1, .adt _ _, .tup _, _, _, h => by simp [alike] at h
theorem alikeF_sound (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent) (hE : IsExt P)
    (hD : Decides O P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) :
    ∀ (n : Nat) (g g' : CEnv) (vs vs' : List Value), alikeF (pFs P) (pCs P) (pSs P) gt n g g' = true →
      RepF g vs → RepF g' vs' → all_ext_equal O P vs vs' = true
  | _, .nil, .nil, [], [], _ => fun _ _ => by simp [all_ext_equal]
  | _, .nil, _, _ :: _, _, _ => fun h => h.elim
  | _, .nil, .nil, [], _ :: _, _ => fun _ h => h.elim
  | _, .nil, .cons _ _ _, _, _, h | _, .cons _ _ _, .nil, _, _, h => by simp [alikeF] at h
  | _, .cons _ _ _, .cons _ _ _, [], _, _ => fun h => h.elim
  | _, .cons _ _ _, .cons _ _ _, _ :: _, [], _ => fun _ h => h.elim
  | n, .cons _ c g, .cons _ d g', v :: vs, v' :: vs', h => by
    intro hr hr'
    simp only [alikeF, Bool.and_eq_true] at h
    exact all_ext_cons.2 ⟨alike_sound hO hTW hEC hE hD hG n c d v v' h.1 hr.1 hr'.1,
      alikeF_sound hO hTW hEC hE hD hG n g g' vs vs' h.2 hr.2 hr'.2⟩
end

mutual
/-- The values that two representations of `differ` represent aren't extensionally equal. -/
theorem differ_sound (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent) (hD : Decides O P)
    (hC : O.AdmitsConsts P) : ∀ (n : Nat) (c c' : CVal) (v v' : Value),
      differ (pFs P) (pCs P) (pSs P) n c c' = true → Rep c v → Rep c' v' → O.ext_equal P v v' ≠ true
  | 0, _, _, _, _, h => by simp [differ] at h
  | n + 1, .lit w, .lit w', v, v', h => by
    intro hr hr' he
    simp only [Rep] at hr hr'
    subst hr hr'
    simp only [differ] at h
    split at h
    · next a b ha hb =>
      cases ext_lits hO hEC ha hb he
      rw [ha] at hb; cases hb
      simp [show Inox.Lowered.exprEq 10 a a = true from Inox.exprBeq_refl a] at h
    · cases h
  | n + 1, .adt c g, .adt d g', v, v', h => by
    intro hr hr' he
    obtain ⟨tps, vs, rfl, hr⟩ := hr
    obtain ⟨tps', vs', rfl, hr'⟩ := hr'
    simp only [differ, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with h | h
    swap
    · exact absurd (quotEq_sound hO hEC h hr hr') (by rw [he]; decide)
    obtain ⟨hcd, he⟩ := (ext_adt hEC (noSortEq_ok h.1)).1 he
    exact h.2.elim (fun h => h hcd) fun h => differF_sound hO hTW hEC hD hC n g g' vs vs' h hr hr' he
  | n + 1, .tup g, .tup g', v, v', h => by
    intro hr hr' he
    obtain ⟨vs, rfl, hr⟩ := hr
    obtain ⟨vs', rfl, hr'⟩ := hr'
    simp only [differ] at h
    rw [ext_tuple hEC] at he
    exact differF_sound hO hTW hEC hD hC n g g' vs vs' h hr hr' he
  | n + 1, .clo ps b g, .clo ps' b' g', v, v', h => by
    intro hr hr' he
    obtain ⟨tys, vars, rfl, hr⟩ := hr
    obtain ⟨tys', vars', rfl, hr'⟩ := hr'
    simp only [differ, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hT, a, ha, hl, h⟩ := h
    have hE : IsExt P := by
      obtain ⟨_, _, _, _, eq, _⟩ := P
      cases eq
      · rw [ext_rhs hEC] at he; simp [Oracle.rhsWith] at he
      · rfl
    have he := (ext_equal_closure hO hE (hEC.out P _ _)).1 he
    rw [env_types, erase_resolve_all_ground hO _ hT] at he
    have ha := choices_chosen ha
    obtain ⟨hn, vs, hav, hty⟩ := chosen_args (S := samples (pCs P) (pSs P) _ 4) hTW
      (samples_typed hO hTW hC 4) ps a ha
    obtain ⟨hn', ha'⟩ := rename_rep (xs := param_ids ps') hav (by rw [hn]; exact beq_iff_eq.mp hl)
    obtain ⟨h1, h2, h3⟩ := clo_has hO hD (ps := ps) (b := b) (tys := tys) hr hav hn
    obtain ⟨h1', h2', h3'⟩ := clo_has hO hD (ps := ps') (b := b') (tys := tys') hr' ha' hn'
    have he := he vs (hTW.detC _ _ hty)
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨x, hx⟩ := h1 h.1
      rcases he with he | ⟨_, c, _, hc, _⟩
      · exact he.1 x hx
      · exact h2' h.2 c hc
    · obtain ⟨x, hx⟩ := h1' h.1
      rcases he with he | ⟨c, _, hc, _, _⟩
      · exact he.2 x hx
      · exact h2 h.2 c hc
    · rcases he with he | ⟨x, y, hx, hy, he⟩
      · rcases h.1 with h | h
        · obtain ⟨x, hx⟩ := h1 h; exact he.1 x hx
        · obtain ⟨x, hx⟩ := h1' h; exact he.2 x hx
      · exact differ_sound hO hTW hEC hD hC n _ _ x y h.2 (h3 x hx) (h3' y hy) he
  | n + 1, .unk, _, _, _, h => by simp [differ] at h
  | n + 1, .lit _, .unk, _, _, h | n + 1, .lit _, .clo _ _ _, _, _, h | n + 1, .lit _, .adt _ _, _, _, h
  | n + 1, .adt _ _, .unk, _, _, h | n + 1, .adt _ _, .clo _ _ _, _, _, h | n + 1, .adt _ _, .lit _, _, _, h
  | n + 1, .clo _ _ _, .unk, _, _, h | n + 1, .clo _ _ _, .lit _, _, _, h
  | n + 1, .clo _ _ _, .adt _ _, _, _, h | n + 1, .tup _, .unk, _, _, h | n + 1, .tup _, .lit _, _, _, h
  | n + 1, .tup _, .clo _ _ _, _, _, h | n + 1, .tup _, .adt _ _, _, _, h | n + 1, .lit _, .tup _, _, _, h
  | n + 1, .clo _ _ _, .tup _, _, _, h | n + 1, .adt _ _, .tup _, _, _, h => by simp [differ] at h
termination_by n => (n, 0)
theorem differF_sound (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent) (hD : Decides O P)
    (hC : O.AdmitsConsts P) (n : Nat) : ∀ (g g' : CEnv) (vs vs' : List Value),
      differF (pFs P) (pCs P) (pSs P) n g g' = true → RepF g vs → RepF g' vs' →
        all_ext_equal O P vs vs' ≠ true
  | .nil, _, _, _, h | .cons _ _ _, .nil, _, _, h => by simp [differF] at h
  | .cons _ _ _, .cons _ _ _, [], _, _ => fun h => h.elim
  | .cons _ _ _, .cons _ _ _, _ :: _, [], _ => fun _ h => h.elim
  | .cons _ c g, .cons _ d g', v :: vs, v' :: vs', h => by
    intro hr hr' he
    simp only [differF, Bool.or_eq_true] at h
    rw [all_ext_cons] at he
    rcases h with h | h
    · exact differ_sound hO hTW hEC hD hC n c d v v' h hr.1 hr'.1 he.1
    · exact differF_sound hO hTW hEC hD hC n g g' vs vs' h hr.2 hr'.2 he.2
termination_by g => (n, sizeOf g)
end

end

/-! ## Constraints that such comparisons decide -/

/-- The elements that a set is built of, if it is a set of these. -/
def elemsOf : Expr → Option (List Expr)
  | .FiniteSet es _ => some es
  | .SetAdd s e => (elemsOf s).map (e :: ·)
  | .SetUnion s t => (elemsOf s).bind fun es => (elemsOf t).map (es ++ ·)
  | _ => none

/-- Whether the conjunction holds or fails, given what is known of its operands. -/
def allDec (rs : List (Option Bool)) : Option Bool :=
  if rs.any (· == some false) then some false else if rs.all (· == some true) then some true else none

/-- The other Boolean. -/
def notDec : Option Bool → Option Bool := Option.map (!·)

section
variable (tot fe : Bool) (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef)
  (cs : List Constructor) (ss : List ADTSort)

/-- Whether two values are extensionally equal, if it is found, given what is known of these. `fe`
says that the program compares functions by their values. -/
def cmpDec (c c' : CVal) : Option Bool :=
  if differ fns cs ss 4 c c' then some false
  else if fe && alike fns cs ss gt 4 c c' then some true else none

/-- What the constraint is wherever it is decided, if it is found, `n` deep, where `g` gives what is
known of the values of its variables. `tot` says that functions are total. -/
def extDec : Nat → CEnv → Expr → Option Bool
  | 0, _, _ => none
  | n + 1, g, e => match e with
    | .Not a | .PropNot a => notDec (extDec n g a)
    | .Assume _ a | .PropAssume _ a => extDec n g a
    | .Let x v a => extDec n ((CEnv.cons x (ceval fns cs 300 g v) .nil).over g) a
    | .And es | .PropAnd es => allDec (es.map (extDec n g))
    | .Or es | .PropOr es => notDec (allDec (es.map fun e => notDec (extDec n g e)))
    | .Implies a b | .PropImplies a b => notDec (allDec [extDec n g a, notDec (extDec n g b)])
    | .IfExpr c a b | .PropIf c a b => match extDec n g c with
      | some true => extDec n g a
      | some false => extDec n g b
      | none => match extDec n g a, extDec n g b with
        | some x, some y => if x == y then some x else none
        | _, _ => none
    | .ExtEquals a b => cmpDec fe gt fns cs ss (ceval fns cs 300 g a) (ceval fns cs 300 g b)
    | .ExtElementOfSet a s => match elemsOf s with
      | some es =>
        let c := ceval fns cs 300 g a
        if es.all fun e => differ fns cs ss 4 c (ceval fns cs 300 g e) then some false
        else if fe && es.any fun e => match ceval fns cs 300 g e with
          | .clo ps b h => alike fns cs ss gt 4 c (.clo ps b h)
          | _ => false then some true
        else none
      | none => none
    | e => if neverIs tot fns cs ss 1000 true e then some false
      else if neverIs tot fns cs ss 1000 false e then some true else none
end

section
variable {O : Oracle} {P : Program}

theorem notDec_some {r : Option Bool} {b : Bool} (h : notDec r = some b) : r = some (!b) := by
  obtain ⟨c, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Bool.not_not]

theorem allDec_some {f : Expr → Option Bool} {es : List Expr} {b c : Bool} {A : Expr → Bool → Prop}
    (hf : ∀ e ∈ es, ∀ x y, f e = some x → A e y → y = x) (h : allDec (es.map f) = some b)
    (hA : if c then ∀ e ∈ es, A e true else ∃ e ∈ es, A e false) : c = b := by
  unfold allDec at h
  split at h
  · next h0 =>
    cases h
    obtain ⟨r, hr, h0⟩ := List.any_eq_true.mp h0
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    cases c
    · rfl
    · simp only [ite_true] at hA
      cases hf e he _ _ (beq_iff_eq.mp h0) (hA e he)
  · split at h
    · next h0 =>
      cases h
      cases c
      · simp only [Bool.false_eq_true, ite_false] at hA
        obtain ⟨e, he, hA⟩ := hA
        cases hf e he _ _ (beq_iff_eq.mp (List.all_eq_true.mp h0 _ (List.mem_map_of_mem he))) hA
      · rfl
    · cases h

theorem impDec_some {p q : Option Bool} {b c : Bool} (h : allDec [p, notDec q] = some (!b))
    (hc : (c = true ∧ ∀ x, p = some x → false = x) ∨
      ((∀ x, p = some x → true = x) ∧ ∀ x, q = some x → c = x)) : c = b := by
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> cases b <;> cases c <;>
    simp [allDec, notDec] at h hc ⊢

theorem set_insert_keeps {fuel : Int} {xs ys : List Value} {v : Value}
    (h : set_insert O P fuel xs v = .Ok ys) :
    (∀ x ∈ xs, x ∈ ys) ∧ (contains_function v = true → v ∈ ys) := by
  unfold set_insert at h
  split at h
  · cases h; exact ⟨fun x hx => .tail _ hx, fun _ => .head _⟩
  · next hc =>
    refine ⟨?_, fun h => absurd h hc⟩
    split at h
    · split at h <;> cases h
      · exact fun x hx => hx
      · exact fun x hx => .tail _ hx
    · cases h
    · cases h

theorem set_insert_all_keeps {fuel : Int} : ∀ {vs xs ys : List Value},
    set_insert_all O P fuel xs vs = .Ok ys →
      (∀ x ∈ xs, x ∈ ys) ∧ ∀ v ∈ vs, contains_function v = true → v ∈ ys
  | [], xs, ys, h => by
    simp only [set_insert_all, Result.Ok.injEq] at h; subst h; exact ⟨fun _ h => h, by simp⟩
  | v :: vs, xs, ys, h => by
    simp only [set_insert_all] at h
    split at h
    · next zs hs =>
      obtain ⟨h1, h2⟩ := set_insert_keeps hs
      obtain ⟨h3, h4⟩ := set_insert_all_keeps h
      refine ⟨fun x hx => h3 x (h1 x hx), fun w hw hc => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h3 _ (h2 hc)
      · exact h4 w hw hc
    · cases h
    · cases h

theorem list_vals {A : Asm} {fuel : Int} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    feval_listA A noGraph O P fuel env es = .Ok vs →
      (∀ v ∈ vs, ∃ e ∈ es, fevalA A noGraph O P fuel env e = .Ok v) ∧
      ∀ e ∈ es, ∃ v ∈ vs, fevalA A noGraph O P fuel env e = .Ok v
  | [], _, h => by rw [feval_listA] at h; cases h; simp
  | a :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        obtain ⟨h1, h2⟩ := list_vals hws
        refine ⟨fun w hw => ?_, fun e he => ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨a, .head _, hv⟩
          · obtain ⟨e, he, h⟩ := h1 w hw; exact ⟨e, .tail _ he, h⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨v, .head _, hv⟩
          · obtain ⟨w, hw, h⟩ := h2 e he; exact ⟨w, .tail _ hw, h⟩
      · cases h
      · cases h
    · cases h
    · cases h

theorem feval_setA_ok {A : Asm} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (h : feval_setA A noGraph O P fuel env e = .Ok v) :
    ∃ B xs, v = .SetV B xs ∧ fevalA A noGraph O P fuel env e = .Ok (.SetV B xs) := by
  rw [feval_setA] at h
  split at h
  · next hv =>
    split at h
    · cases h; exact ⟨_, _, rfl, hv⟩
    · cases h
  · cases h
  · cases h

/-- The values of a set of `elemsOf` are values of its elements, and the function values of these
are among them. -/
theorem elemsOf_vals {A : Asm} {fuel : Int} {env : Env} : ∀ {s : Expr} {es : List Expr} {B : Ty} {xs : List Value},
    elemsOf s = some es → fevalA A noGraph O P fuel env s = .Ok (.SetV B xs) →
      (∀ x ∈ xs, ∃ e ∈ es, fevalA A noGraph O P fuel env e = .Ok x) ∧
      ∀ e ∈ es, ∃ v, fevalA A noGraph O P fuel env e = .Ok v ∧ (contains_function v = true → v ∈ xs) := by
  intro s
  induction s using elemsOf.induct with
  | case1 es' B' =>
    intro es B xs h hv
    simp only [elemsOf, Option.some.injEq] at h
    subst h
    rw [fevalA] at hv
    split at hv
    · next vs hvs =>
      split at hv
      · next ys hys =>
        cases hv
        obtain ⟨h1, h2⟩ := list_vals hvs
        refine ⟨fun x hx => ?_, fun e he => ?_⟩
        · rcases Inox.InputNorm.set_insert_all_mem hys x hx with h | h
          · exact h1 x h
          · cases h
        · obtain ⟨v, hv, h⟩ := h2 e he
          exact ⟨v, h, (set_insert_all_keeps hys).2 v hv⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | case2 s a ih =>
    intro es B xs h hv
    simp only [elemsOf] at h
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨B1, xs1, rfl, hw'⟩ := feval_setA_ok hw
      obtain ⟨h1, h2⟩ := ih hs hw'
      split at hv
      · next v hv1 =>
        split at hv
        · next ys hys =>
          cases hv
          refine ⟨fun x hx => ?_, fun e he => ?_⟩
          · rcases Inox.InputNorm.set_insert_mem hys x hx with rfl | h
            · exact ⟨a, .head _, hv1⟩
            · obtain ⟨e, he, h⟩ := h1 x h; exact ⟨e, .tail _ he, h⟩
          · rcases List.mem_cons.mp he with rfl | he
            · exact ⟨v, hv1, (set_insert_keeps hys).2⟩
            · obtain ⟨v', hv', h⟩ := h2 e he
              exact ⟨v', hv', fun hc => (set_insert_keeps hys).1 _ (h hc)⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | case3 s t ihs ihu =>
    intro es B xs h hv
    simp only [elemsOf] at h
    obtain ⟨es1, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es2, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨B1, xs1, rfl, hw'⟩ := feval_setA_ok hw
      obtain ⟨h1, h2⟩ := ihs hs hw'
      split at hv
      · next u hu =>
        obtain ⟨B2, xs2, rfl, hu'⟩ := feval_setA_ok hu
        obtain ⟨h3, h4⟩ := ihu ht hu'
        split at hv
        · next ys hys =>
          cases hv
          simp only [set_elems] at hys
          refine ⟨fun x hx => ?_, fun e he => ?_⟩
          · rcases Inox.InputNorm.set_insert_all_mem hys x hx with h | h
            · obtain ⟨e, he, h⟩ := h3 x h; exact ⟨e, List.mem_append_right _ he, h⟩
            · obtain ⟨e, he, h⟩ := h1 x h; exact ⟨e, List.mem_append_left _ he, h⟩
          · rcases List.mem_append.mp he with he | he
            · obtain ⟨v, hv, h⟩ := h2 e he
              exact ⟨v, hv, fun hc => (set_insert_all_keeps hys).1 _ (h hc)⟩
            · obtain ⟨v, hv, h⟩ := h4 e he
              exact ⟨v, hv, fun hc => (set_insert_all_keeps hys).2 _ (h hc) hc⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | case4 s h1 h2 h3 =>
    intro es B xs h
    unfold elemsOf at h
    split at h
    · exact absurd rfl (h1 _ _)
    · exact absurd rfl (h2 _ _)
    · exact absurd rfl (h3 _ _)
    · cases h

/-- A constraint that `extDec` decides has no other truth. -/
theorem extDec_sound (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hEC : O.ExtCoherent)
    (hC : O.AdmitsConsts P) {tot fe : Bool} (hT : tot = !partialFns P) (hE : fe = true → IsExt P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) :
    ∀ (n : Nat) (g : CEnv) (e : Expr) (b : Bool), extDec tot fe gt (pFs P) (pCs P) (pSs P) n g e = some b →
      ∀ fuel vars r, RepE g vars → ftruth noGraph O P fuel (.Env [] vars) e = .Ok r → r = b
  | 0, _, _, _, h => by simp [extDec] at h
  | n + 1, g, e, b, h => by
    intro fuel vars r hg hr
    have ih := extDec_sound hO hR hTW hEC hC hT hE hG n
    have hA := Inox.FLocal.asmC_local (G := noGraph) (O := O) (P := P)
    have hD := decides hO hR hTW P
    have rep : ∀ e v, feval noGraph O P fuel (.Env [] vars) e = .Ok v →
        Rep (ceval (pFs P) (pCs P) 300 g e) v := by
      intro e v hv
      obtain ⟨fns, cs, ss, is, eqm, ft, hP⟩ :
          ∃ fns cs ss is eqm ft, P = .Program fns cs ss is eqm ft := by
        cases P; exact ⟨_, _, _, _, _, _, rfl⟩
      rw [show pFs P = fns by rw [hP]; rfl, show pCs P = cs by rw [hP]; rfl]
      exact ceval_sound hO hP 300 g e fuel [] vars v hg hv
    have all : ∀ {es : List Expr} {b c : Bool}, allDec (es.map (extDec tot fe gt (pFs P) (pCs P) (pSs P) n g)) = some b →
        (if c then ∀ e ∈ es, ftruth noGraph O P fuel (.Env [] vars) e = .Ok true
          else ∃ e ∈ es, ftruth noGraph O P fuel (.Env [] vars) e = .Ok false) → c = b :=
      fun h hA => allDec_some (A := fun e r => ftruth noGraph O P fuel (.Env [] vars) e = .Ok r)
        (fun e _ x y hx hy => ih g e x hx fuel vars y hg hy) h hA
    have any : ∀ {es : List Expr} {b c : Bool},
        notDec (allDec (es.map fun e => notDec (extDec tot fe gt (pFs P) (pCs P) (pSs P) n g e))) = some b →
        (if c then ∃ e ∈ es, ftruth noGraph O P fuel (.Env [] vars) e = .Ok true
          else ∀ e ∈ es, ftruth noGraph O P fuel (.Env [] vars) e = .Ok false) → c = b := by
      intro es b c h hA
      have := allDec_some (c := !c) (A := fun e r => ftruth noGraph O P fuel (.Env [] vars) e = .Ok (!r))
        (fun e _ x y hx hy => by
          have := ih g e _ (notDec_some hx) fuel vars _ hg hy
          simpa using this) (notDec_some h) (by cases c <;> simpa using hA)
      simpa using this
    have imp : ∀ {l r : Expr} {b c : Bool},
        notDec (allDec [extDec tot fe gt (pFs P) (pCs P) (pSs P) n g l, notDec (extDec tot fe gt (pFs P) (pCs P) (pSs P) n g r)]) = some b →
        ((c = true ∧ ftruth noGraph O P fuel (.Env [] vars) l = .Ok false) ∨
          (ftruth noGraph O P fuel (.Env [] vars) l = .Ok true ∧
            ftruth noGraph O P fuel (.Env [] vars) r = .Ok c)) → c = b := by
      intro l r b c h hc
      have h := notDec_some h
      have hl := fun x y (hx : extDec tot fe gt (pFs P) (pCs P) (pSs P) n g l = some x) hy => ih g l x hx fuel vars y hg hy
      have hr := fun x y (hx : extDec tot fe gt (pFs P) (pCs P) (pSs P) n g r = some x) hy => ih g r x hx fuel vars y hg hy
      exact impDec_some h (hc.imp (fun h => ⟨h.1, fun x hx => hl x _ hx h.2⟩)
        fun h => ⟨fun x hx => hl x _ hx h.1, fun x hx => hr x _ hx h.2⟩)
    have ite : ∀ {c x y : Expr} {b : Bool}, (match extDec tot fe gt (pFs P) (pCs P) (pSs P) n g c with
          | some true => extDec tot fe gt (pFs P) (pCs P) (pSs P) n g x
          | some false => extDec tot fe gt (pFs P) (pCs P) (pSs P) n g y
          | none => match extDec tot fe gt (pFs P) (pCs P) (pSs P) n g x, extDec tot fe gt (pFs P) (pCs P) (pSs P) n g y with
            | some x, some y => if x == y then some x else none
            | _, _ => none) = some b → ∀ {t r : Bool},
        ftruth noGraph O P fuel (.Env [] vars) c = .Ok t →
        ftruth noGraph O P fuel (.Env [] vars) (if t then x else y) = .Ok r → r = b := by
      intro c x y b h t r ht hr
      split at h
      · next hc => cases ih g c _ hc fuel vars _ hg ht; exact ih g x _ h fuel vars _ hg hr
      · next hc => cases ih g c _ hc fuel vars _ hg ht; exact ih g y _ h fuel vars _ hg hr
      · split at h
        · next p q hx hy =>
          split at h
          · next hpq =>
            cases beq_iff_eq.mp hpq
            cases h
            cases t
            · exact ih g y _ hy fuel vars _ hg hr
            · exact ih g x _ hx fuel vars _ hg hr
          · cases h
        · cases h
    unfold extDec at h
    split at h
    · simpa using ih g _ _ (notDec_some h) fuel vars _ hg (ftruth_not hr)
    · next a =>
      rw [ftruthA] at hr
      split at hr
      · next c hc => cases hr; simpa using ih g _ _ (notDec_some h) fuel vars _ hg hc
      · cases hr
      · cases hr
    · exact ih g _ _ h fuel vars _ hg (ftruth_assume hO hA hr).2
    · exact ih g _ _ h fuel vars _ hg (ftruth_propAssume hO hA hr).2
    · next x v a =>
      obtain ⟨w, hw, hr⟩ := ftruth_let hO hA hr
      obtain ⟨bs, hb, hr'⟩ := repE_over (a := .cons x (ceval (pFs P) (pCs P) 300 g v) .nil) (vs := [w])
        (by simp only [RepF]; exact ⟨rep _ _ hw, trivial⟩) hg
      simp only [CEnv.names, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact ih _ _ _ h fuel _ _ hr' (by simpa only [append_env, env_bind] using hr)
    · have hw := Inox.FMono.ftruth_bool hr fun v hv => by
        rw [fevalA] at hv; exact (feval_andA_bool hv).imp fun _ h => h.1
      rw [fevalA] at hw
      obtain ⟨c, hc, h2⟩ := feval_andA_bool hw
      cases hc
      exact all h h2
    · rw [ftruthA] at hr
      exact all h (ftruth_allA_parts hr)
    · have hw := Inox.FMono.ftruth_bool hr fun v hv => by
        rw [fevalA] at hv; exact (feval_orA_bool hv).imp fun _ h => h.1
      rw [fevalA] at hw
      obtain ⟨c, hc, h2⟩ := feval_orA_bool hw
      cases hc
      exact any h h2
    · rw [ftruthA] at hr
      exact any h (ftruth_anyA_parts hr)
    · exact imp h (ftruth_implies hr)
    · exact imp h (ftruth_propImplies hr)
    · obtain ⟨t, ht, hr⟩ := ftruth_ite hO hA hr
      exact ite h (feval_boolA_ftruth ht) hr
    · obtain ⟨t, ht, hr⟩ := ftruth_propIf hr
      exact ite h ht hr
    · next x y =>
      rw [ftruthA] at hr
      split at hr
      · next v hv =>
        split at hr
        · next w hw =>
          split at hr
          · cases hr
            unfold cmpDec at h
            split at h
            · next hd =>
              cases h
              exact Bool.eq_false_iff.mpr (differ_sound hO hTW hEC hD hC 4 _ _ v w hd (rep _ _ hv) (rep _ _ hw))
            · split at h
              · next ha =>
                cases h
                rw [Bool.and_eq_true] at ha
                exact alike_sound hO hTW hEC (hE ha.1) hD hG 4 _ _ v w ha.2 (rep _ _ hv) (rep _ _ hw)
              · cases h
          · cases hr
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    · next x s =>
      split at h
      swap
      · cases h
      next es hes =>
      rw [ftruthA] at hr
      split at hr
      · next v hv =>
        split at hr
        · next B xs hxs =>
          split at hr
          · cases hr
            obtain ⟨h1, h2⟩ := elemsOf_vals hes hxs
            dsimp only at h
            split at h
            · next hd =>
              cases h
              refine Bool.eq_false_iff.mpr fun hm => ?_
              obtain ⟨w, hw, he⟩ := ext_member_iff.1 (by simpa using hm)
              obtain ⟨e, he', hw⟩ := h1 w hw
              exact differ_sound hO hTW hEC hD hC 4 _ _ v w (List.all_eq_true.mp hd e he') (rep _ _ hv) (rep _ _ hw) he
            · split at h
              · next ha =>
                cases h
                rw [Bool.and_eq_true] at ha
                obtain ⟨e, he, hal⟩ := List.any_eq_true.mp ha.2
                obtain ⟨w, hw, hin⟩ := h2 e he
                have hre := rep _ _ hw
                split at hal
                · next ps b h' hc =>
                  rw [hc] at hre
                  have hx := alike_sound hO hTW hEC (hE ha.1) hD hG 4 _ _ v w hal (rep _ _ hv) hre
                  obtain ⟨tys, vars', rfl, -⟩ := hre
                  exact ext_member_true (hin (by simp [contains_function])) hx
                · cases hal
              · cases h
          · cases hr
        · cases hr
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    · split at h
      · next hn =>
        cases h
        cases r
        · rfl
        · exact absurd hr (neverIs_sound hO hTW hC hT 1000 true _ hn fuel vars)
      · split at h
        · next hn =>
          cases h
          cases r
          · exact absurd hr (neverIs_sound hO hTW hC hT 1000 false _ hn fuel vars)
          · rfl
        · cases h

end

end Inox.ClosedEval
