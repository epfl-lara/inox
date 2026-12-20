/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.TypingGuards
import Inox.Lowered.GuardTotal
import Inox.Lowered.CheckSound
import Inox.Lowered.Lower
import Inox.Joined.TypingGraphTy
import Inox.Joined.Witnesses
import Inox.Source

/-!
# The typing symbols of refined integers agree with their guards

The intended graph interprets the typing symbol of a refined type `T` of integers by the typing of
`T` in the input (`typingGS`): at an integer `n`, it is whether `n` satisfies the predicates of
the refinements of `T`. The guard of the symbol is the conjunction of the lowerings of these
predicates at the parameter `x` of the symbol (`typingGuardOk`). Where the predicates are of the
fragment of `tk`, they never run out of fuel, so the guard has a value only where they all do, or
one that is false does: the symbol is what the guard evaluates to (`guard_agree`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Lowered
open Inox.Bridge

/-- The type `T` is that of the integers, refined. -/
def intRef : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .IntegerType => true
  | n + 1, .RefinementType _ B _ => intRef n B
  | _ + 1, _ => false

/-- The lowerings `τs` of the predicates of the refinements `rs` at the variable `x` of the
integers, in order, of the fragment of `tk`. -/
def typingGuardsOk (S : LSig) (fk : GFK) (x : Id) : List (Id × Ty × Expr) → List Expr → Bool
  | [], [] => true
  | (y, _, p) :: rs, τ :: τs =>
    lowersCheck S 1000 [] (bindCtx (fun _ => none) y (some (.Variable x, .int))) p τ .prim &&
      (match tk fk [(y, .int)] p with | some (.bool, _) => true | _ => false) &&
      typingGuardsOk S fk x rs τs
  | _, _ => false

/-- The guard `g` of the typing symbol of the refined type `T` of integers, at its parameter `x`:
the conjunction of the lowerings of the predicates of the refinements of `T`, innermost first. -/
def typingGuardOk (S : LSig) (fk : GFK) (x : Id) (T : Ty) (g : Expr) : Bool :=
  intRef 100 T && match g with
  | .And τs => typingGuardsOk S fk x (refsOf 100 T) τs
  | _ => false

/-- The guard of the typing symbol of `T` at `x`, computed by the lowering. -/
def guardOf (S : LSig) (lc : List Param → Expr → Option Id) (x : Id) (T : Ty) : Option Expr :=
  ((refsOf 100 T).mapM fun r =>
    (lower S lc 1000 [] (bindCtx (fun _ => none) r.1 (some (.Variable x, .int))) r.2.2).map (·.1)).map
    .And

section
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)

include hO hTW in
/-- A value of a refined type of integers is an integer that satisfies the predicates of the
refinements. -/
theorem has_type_intRef {Ps : Program} {v : Value} :
    ∀ (n : Nat) (T : Ty), intRef n T = true →
      (O.has_type Ps (.Env [] []) v T = true ↔ (∃ i, v = .IntV i) ∧
        ∀ r ∈ refsOf n T, O.holds Ps (.Env [] [.Binding r.1 v]) r.2.2 = true)
  | 0, _, h => by simp [intRef] at h
  | n + 1, T, h => by
    cases T
    case IntegerType =>
      rw [has_type_prim hO hTW (.inl rfl)]
      simp only [refsOf, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      constructor
      · intro hv; cases v <;> simp [prim_has_type] at hv ⊢
      · rintro ⟨i, rfl⟩; simp [prim_has_type]
    case RefinementType y U p =>
      simp only [intRef] at h
      rw [has_type_ref hO hTW, has_type_intRef n U h]
      simp only [refsOf, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨⟨hi, hr⟩, hp⟩
        refine ⟨hi, fun r hr' => ?_⟩
        rcases hr' with hr' | rfl
        · exact hr r hr'
        · exact hp
      · rintro ⟨hi, hr⟩
        exact ⟨⟨hi, fun r hr' => hr r (.inl hr')⟩, hr _ (.inr rfl)⟩
    all_goals simp [intRef] at h

open Classical in
include hO hTW in
/-- The typing symbol of a refined type of integers, at an integer, is its typing. -/
theorem typingGS_intRef {D : List Data} {Ps : Program} {K : Id → Option Id} {C : Codes}
    {n : Nat} {T : Ty} (hT : intRef n T = true) (i : Int) :
    typingGS D O Ps K C (.Env [] []) .int T [.IntV i] =
      .Ok (.BoolV (O.has_type Ps (.Env [] []) (.IntV i) T)) := by
  simp only [typingGS]
  congr 2
  cases hb : O.has_type Ps (.Env [] []) (.IntV i) T
  · apply decide_eq_false
    rintro ⟨v', hv', v, hty, hvk⟩
    obtain ⟨⟨j, rfl⟩, -⟩ := (has_type_intRef hO hTW n T hT).mp hty
    cases hvk with
    | prim _ =>
      simp only [trV, Smtm.SmtValue.Numeral.injEq] at hv'
      subst hv'
      rw [hb] at hty; cases hty
  · apply decide_eq_true
    exact ⟨.IntV i, rfl, .IntV i, hb, .prim rfl⟩

end

/-- A conjunction of Booleans, with values of its operands. -/
theorem and_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ {es : List Expr} {b : Bool}, feval_andA A G O P m env es = .Ok (.BoolV b) →
      (es = [] ∧ b = true) ∨ ∃ e es', es = e :: es' ∧ ∃ c, fevalA A G O P m env e = .Ok (.BoolV c) ∧
        (c = false ∧ b = false ∨ c = true ∧ feval_andA A G O P m env es' = .Ok (.BoolV b))
  | [], b, h => by
    rw [feval_andA] at h
    simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
    exact .inl ⟨rfl, h.symm⟩
  | e :: es, b, h => by
    rw [feval_andA, feval_boolA] at h
    refine .inr ⟨e, es, rfl, ?_⟩
    cases he : fevalA A G O P m env e with
    | Ok v =>
      rw [he] at h
      cases v <;> simp only [reduceCtorEq] at h
      case BoolV c =>
        refine ⟨c, rfl, ?_⟩
        cases c
        · simp only [Bool.false_eq_true, dite_false, Result.Ok.injEq, Value.BoolV.injEq] at h
          exact .inl ⟨rfl, h.symm⟩
        · simp only [dite_true] at h
          exact .inr ⟨rfl, h⟩
    | Stuck => rw [he] at h; cases h
    | OutOfFuel => rw [he] at h; cases h

section
variable {G : Graph} {O : Oracle} {P Ps : Program} {S : LSig} {C : Codes}
  {Cd : Id → Value → Prop} {CT : DCodes}

/-- The lowering evaluates as the expression does, where the expression has a value. -/
def LowEval (G : Graph) (O : Oracle) (P Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop :=
  ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers S [] Γ e e' k →
    ∀ B env env', EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT → LamTy S env →
    ∀ fuel v, feval noGraph O Ps fuel env e = .Ok v →
      ∃ v', VK S.ctors C k v v' CT ∧ ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v'

/-- The lowering gets stuck where the expression does. -/
def LowStuck (G : Graph) (O : Oracle) (P Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop :=
  ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers S [] Γ e e' k →
    ∀ B env env', EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT → LamTy S env →
    ∀ fuel, feval noGraph O Ps fuel env e = .Stuck → ∃ m, feval G O P m env' e' = .Stuck

variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
  (hLE : LowEval G O P Ps S C Cd CT) (hLS : LowStuck G O P Ps S C Cd CT)
  {fk : GFK} (hfk : fkOk Ps fk = true)

include hO hTW hLE hLS hfk in
/-- A predicate of the fragment holds as its lowering, at an integer, evaluates. -/
theorem pred_agree {x y : Id} {p τ : Expr} {n0 : Nat}
    (hl : lowersCheck S 1000 [] (bindCtx (fun _ => none) y (some (.Variable x, .int))) p τ .prim = true)
    (hk : tk fk [(y, .int)] p = some (.bool, n0)) {i : Int} {env' : Env}
    (hx : lookup_var (env_vars env') x = .Ok (.IntV i)) {m : Int} {c : Bool}
    (hm : feval G O P m env' τ = .Ok (.BoolV c)) :
    O.holds Ps (.Env [] [.Binding y (.IntV i)]) p = c := by
  have hL := (lowers_sound S 1000).1 _ _ _ _ _ hl
  have hE : EnvOk G O P S.ctors C S.kinds Cd 0 (bindCtx (fun _ => none) y (some (.Variable x, .int)))
      (env_bind (.Env [] []) y (.IntV i)) env' CT :=
    envOk_letIn (fun _ _ _ h => by cases h) (.int i) (VR.prim rfl)
      (fun _ _ => by rw [fevalA]; exact hx)
  have hEK : EnvK [(y, .int)] (env_bind (.Env [] []) y (.IntV i)) := by
    intro z k hz
    by_cases hzy : z = y
    · subst hzy
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hz
      subst hz
      exact ⟨_, by simp [env_bind, env_vars, lookup_var], i, rfl⟩
    · have : (z == y) = false := by simpa using hzy
      simp [List.lookup_cons, this] at hz
  have hp := lowered_agree (G := G) (P := P) hO hfk hk hEK
    (fun fuel r hv => by
      obtain ⟨v', hvk, B', hB'⟩ := hLE hL 0 _ env' hE (.inl rfl) fuel _ hv
      rw [vr_bool hvk] at hB'
      exact ⟨B', hB'⟩)
    (fun fuel hs => hLS hL 0 _ env' hE (.inl rfl) fuel hs) hm
  exact holds_of_feval hO hTW hp

include hO hTW hLE hLS hfk in
/-- The predicates of the refinements all hold exactly where the conjunction of their lowerings
evaluates to `true`. -/
theorem guards_agree {x : Id} {i : Int} {env' : Env}
    (hx : lookup_var (env_vars env') x = .Ok (.IntV i)) {m : Int} :
    ∀ (rs : List (Id × Ty × Expr)) (τs : List Expr), typingGuardsOk S fk x rs τs = true →
      ∀ {b : Bool}, feval_andA (asmC G O P) G O P m env' τs = .Ok (.BoolV b) →
        decide (∀ r ∈ rs, O.holds Ps (.Env [] [.Binding r.1 (.IntV i)]) r.2.2 = true) = b
  | [], [], _, b, h => by
    rcases and_ok h with ⟨-, rfl⟩ | ⟨_, _, h', -⟩
    · simp
    · cases h'
  | (y, U, p) :: rs, τ :: τs, hg, b, h => by
    simp only [typingGuardsOk, Bool.and_eq_true] at hg
    obtain ⟨⟨hl, hk⟩, hg⟩ := hg
    obtain ⟨n0, hk⟩ : ∃ n0, tk fk [(y, .int)] p = some (.bool, n0) := by
      revert hk; cases tk fk [(y, .int)] p with
      | none => intro h; cases h
      | some q => obtain ⟨k, n0⟩ := q; cases k <;> intro h <;> first | exact ⟨n0, rfl⟩ | cases h
    rcases and_ok h with ⟨h', -⟩ | ⟨e, es, he, c, hc, hr⟩
    · cases h'
    · simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hp := pred_agree hO hTW hLE hLS hfk hl hk hx hc
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, hr⟩
      · apply decide_eq_false
        intro hall
        have := hall _ List.mem_cons_self
        rw [hp] at this; cases this
      · rw [← guards_agree hx rs τs hg hr]
        simp only [List.mem_cons, forall_eq_or_imp, hp, true_and]
  | [], _ :: _, hg, _, _ => by simp [typingGuardsOk] at hg
  | _ :: _, [], hg, _, _ => by simp [typingGuardsOk] at hg

include hO hTW hLE hLS hfk in
/-- The typing symbol of a refined type of integers is what its guard evaluates to. -/
theorem guard_agree {D : List Data} {K : Id → Option Id} {C' : Codes} {sym x : Id} {T : Ty}
    {g : Expr} (hg : typingGuardOk S fk x T g = true)
    (hG : G sym = some (typingGS D O Ps K C' (.Env [] []) .int T)) {n : Int} {tys : List TypeBinding}
    {vars : List Binding} {m : Int} {b : Bool} (tenv : List TypeBinding)
    (hm : feval G O P m (.Env tys (.Binding x (.IntV n) :: vars)) g = .Ok (.BoolV b)) :
    ∃ k, fcall G O P k sym [] tenv [.IntV n] = .Ok (.BoolV b) := by
  simp only [typingGuardOk, Bool.and_eq_true] at hg
  obtain ⟨hT, hg⟩ := hg
  obtain ⟨τs, rfl⟩ : ∃ τs, g = .And τs := by
    cases g <;> first | exact ⟨_, rfl⟩ | cases hg
  simp only at hg
  rw [fevalA] at hm
  have hb := guards_agree hO hTW hLE hLS hfk (x := x) (i := n)
    (env' := .Env tys (.Binding x (.IntV n) :: vars)) (by simp [env_vars, lookup_var]) _ _ hg hm
  refine ⟨1, ?_⟩
  unfold fcallA
  rw [dif_neg (by omega), hG]
  simp only
  rw [typingGS_intRef hO hTW hT n]
  congr 2
  rw [← hb]
  cases hty : O.has_type Ps (.Env [] []) (.IntV n) T
  · symm; apply decide_eq_false
    intro hall
    have := (has_type_intRef hO hTW 100 T hT).mpr ⟨⟨n, rfl⟩, hall⟩
    rw [hty] at this; cases this
  · symm; apply decide_eq_true
    exact ((has_type_intRef hO hTW 100 T hT).mp hty).2

end

section
variable {G : Graph} {O : Oracle} {P Ps : Program}

/-- The typing symbol of a refined type of integers has a Boolean value at every integer, with any
fuel and in any environment of types. -/
theorem typing_total (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {D : List Data}
    {K : Id → Option Id} {C' : Codes} {sym : Id} {T : Ty} (hT : intRef 100 T = true)
    (hG : G sym = some (typingGS D O Ps K C' (.Env [] []) .int T)) (n : Int)
    (tenv : List TypeBinding) :
    ∃ b : Bool, ∀ k : Int, 0 < k → fcall G O P k sym [] tenv [.IntV n] = .Ok (.BoolV b) := by
  refine ⟨O.has_type Ps (.Env [] []) (.IntV n) T, fun k hk => ?_⟩
  unfold fcallA
  rw [dif_neg (by omega), hG]
  simp only
  exact typingGS_intRef hO hTW hT n

end

/-! ## The guards of the typing symbols -/

/-- The kind of the fragment of a type. -/
def skOf : Ty → Option SK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | _ => none

/-- One pass over the functions `fs`: those of the fragment whose calls the bodies of `fk` may
make, added with the bound of their fuel. -/
def fkStep (fs : List FunDef) (fk : GFK) : GFK :=
  fs.foldl (fun acc fd => match fd with
    | .FunDef f _ params ptys _ body =>
      if (acc.lookup f).isSome then acc else
      match ptys.mapM skOf with
      | some ks =>
        if params.length = ks.length then
          match tk acc (params.zip ks) body with
          | some (k, n) => acc ++ [(f, ks, k, n + 1)]
          | none => acc
        else acc
      | none => acc) fk

/-- The functions of the program of the fragment, as many passes as there are functions, so that
each one that only calls those of the fragment is found; checked by `fkOk`. -/
def fkOf (P : Program) : GFK :=
  match P with
  | .Program fs _ _ _ _ _ =>
    let fk := Nat.repeat (fkStep fs) fs.length []
    if fkOk P fk then fk else []

theorem fkOf_ok (P : Program) : fkOk P (fkOf P) = true := by
  unfold fkOf
  split
  next fs _ _ _ _ _ =>
    simp only
    split
    · assumption
    · rfl

/-- The guards of the typing symbols of `tys` of refined types of integers, each at the parameter
of its function `s` of `Ss`, which takes one integer and gives a Boolean: those whose guard is of
the fragment and of the type of Booleans. -/
def guardsOf (S : LSig) (lc : List Param → Expr → Option Id) (fk : GFK) (D : List Data)
    (Ss : List Sig) (tys : List (Id × LK × Ty)) : List (Id × Id × Expr) :=
  ((tys.map (·.1)).eraseDups).filterMap fun g =>
    match tys.find? (·.1 == g) with
    | some (_, .int, T) =>
      match Ss.find? (·.name == g) with
      | some s =>
        match s.params, s.ret with
        | [(x, .IntegerType)], .BooleanType =>
          match guardOf S lc x T with
          | some gd =>
            if typingGuardOk S fk x T gd && (match infer D Ss [(x, .IntegerType)] gd with
                | some .bool => true | _ => false) then some (g, x, gd) else none
          | none => none
        | _, _ => none
      | none => none
    | _ => none

section
variable {G : Graph} {O : Oracle} {P Ps : Program} {S : LSig} {C : Codes}
  {Cd : Id → Value → Prop} {CT : DCodes}

/-- The typing symbols of `guardsOf` agree with their guards, where the graph interprets each
symbol by `typingGS` of the type of its first entry of `tys`. -/
theorem typingGuards_of (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hLE : LowEval G O P Ps S C Cd CT) (hLS : LowStuck G O P Ps S C Cd CT)
    {D D' : List Data} (hD : DataOk D) (hF : FoData D) {K : Id → Option Id} {C' : Codes}
    {tys : List (Id × LK × Ty)}
    (hTG : ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS D' O Ps K C' (.Env [] []) k T))
    (lc : List Param → Expr → Option Id) (Ss : List Sig) :
    Inox.Rules.TypingGuards G O P D Ss (guardsOf S lc (fkOf Ps) D Ss tys) := by
  intro q hq
  obtain ⟨g, -, hq⟩ := List.mem_filterMap.mp hq
  repeat' (split at hq <;> try (cases hq; done))
  case h_2.isTrue => rename_i h; simp at h
  case h_1.isTrue =>
  rename_i _ g0 T hf _ s hs _ _ x hpar hret _ gd hgd _ hinf hck
  simp only [Option.some.injEq] at hq
  subst hq
  simp only [Bool.and_true] at hck
  refine ⟨⟨s, List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs, hpar, hret⟩,
    infer_sound hD hF Ss _ gd .bool hinf, ?_⟩
  intro n tenv
  refine ⟨fun tys' vars m b hm =>
    guard_agree hO hTW hLE hLS (fkOf_ok Ps) hck (hTG g g0 .int T hf) tenv hm, ?_⟩
  simp only [typingGuardOk, Bool.and_eq_true] at hck
  exact typing_total hO hTW hck.1 (hTG g g0 .int T hf) n tenv

end

end Inox.Joined
