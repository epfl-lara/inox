/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InlineBody
public import Inox.Joined.NamedLams
public import Inox.NameLets
public import Inox.Joined.ExtEval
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
# Inputs whose lets are variables

The input `R.nameLet d` has the variable of a let of the constraints of `R` as a variable of its own, a
constraint that it equals the expression that the let binds to it, and the bodies of such lets in their
places. The program may not compare function values: where the variable holds one, no constraint says what it
is, but the link does (`Link.lets`, `fnLets`). Every solution of `R` extends to one of it (`inputSolution_nameLet`), so that `R` has no solution
where it has none (`no_solution_nameLets`). So a lambda that captures the variable of a let captures a
variable of the input, as the lambda of the query captures a constant that the solver defines.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.TypedTerms Inox.FMono

/-- The variable `x` that lets bind to the expression `e`, of the type `T`, whose values are or hold function values
if `fn`. -/
structure NamedLet where
  x : Id
  e : Expr
  T : Ty
  fn : Bool := false

/-- The variable in the place of the lets. -/
def NamedLet.naming (d : NamedLet) : Naming := { x := d.x, lam := d.e, out := true }

/-- The input with the variable of `d`, which equals its expression unless they are or hold function values, in the place of its lets in the
constraints, after their simplifications. -/
def InputRead.nameLet (R : InputRead) (d : NamedLet) : InputRead :=
  { R.addVars [d.x] [d.T] with
    query := (R.query.map fun q => d.naming.lets (R.steppedOf q)) ++
      if d.fn then [] else [.Equals (.Variable d.x) d.e] }

/-- `nameLet` of each of `ds`, one after the other. -/
def InputRead.nameLets (R : InputRead) (ds : List NamedLet) : InputRead := ds.foldl InputRead.nameLet R

/-- The variables of `ds` whose values are or hold function values, with their expressions. -/
def fnLets (ds : List NamedLet) : List (Id × Expr) := (ds.filter (·.fn)).map fun d => (d.x, d.e)

theorem fnLets_cons (d : NamedLet) (ds : List NamedLet) : fnLets (d :: ds) = fnLets [d] ++ fnLets ds := by
  simp only [fnLets, ← List.map_append, ← List.filter_append, List.singleton_append]

/-- The values of `e` are of the type `T` for the semantics, as `L` finds of the expressions that conditionals choose
from and that tuples, constructions without an invariant, and the literals, updates and merges of maps are made of,
and of the function values that are applied to such, and the tuples, maps and datatypes that components are of, which are
of the types that `I` gives, up to the depth `n`. -/
def builtTy (L : Expr → Ty → Bool) (I : Expr → Option Ty) (cs : List Constructor) (ss : List ADTSort) : Nat → Expr → Ty → Bool
  | 0, e, T => L e T
  | n + 1, e, T => L e T || match e, T with
    | .IfExpr _ a b, T => builtTy L I cs ss n a T && builtTy L I cs ss n b T
    | .Tuple es, .TupleType Ts => es.length == Ts.length && (es.zip Ts).all fun p => builtTy L I cs ss n p.1 p.2
    | .ADT c tps es, .ADTType s Us => Inox.Closures.noInvCtor cs ss c && ebeqs tps Us && Us.all (closedIn 1000 []) &&
      match lookup_ctor cs c, lookup_sort ss s with
      | .Ok (.Constructor _ s' fs), .Ok (.Sort _ xs _ _) => s' == s && es.length == fs.length &&
        (es.zip fs).all fun
          | (e, .Param _ F) => closedIn 1000 [] F &&
            builtTy L I cs ss n e (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types xs Us [])) F)
      | _, _ => false
    | .FiniteMap ps d K V, .MapType K' V' => ebeq K K' && ebeq V V' && builtTy L I cs ss n d V &&
      ps.all fun | .ExprPair k v => builtTy L I cs ss n k K && builtTy L I cs ss n v V
    | .MapUpdated m k v, .MapType K V => builtTy L I cs ss n m (.MapType K V) && builtTy L I cs ss n k K &&
      builtTy L I cs ss n v V
    | .MapMerge a m m', .MapType K V => builtTy L I cs ss n a (.SetType K) && builtTy L I cs ss n m (.MapType K V) &&
      builtTy L I cs ss n m' (.MapType K V)
    | .Application f es, T => match I f with
      | some (.FunctionType Ts U) => ebeq U T && es.length == Ts.length && builtTy L I cs ss n f (.FunctionType Ts U) &&
        (es.zip Ts).all fun p => builtTy L I cs ss n p.1 p.2
      | _ => false
    | .TupleSelect a i, T => match I a with
      | some (.TupleType Ts) => decide (1 ≤ i) && Ts[(i - 1).toNat]?.any (ebeq · T) && builtTy L I cs ss n a (.TupleType Ts)
      | _ => false
    | .MapApply a _, T => match I a with
      | some (.MapType K V) => ebeq V T && builtTy L I cs ss n a (.MapType K V)
      | _ => false
    | .ADTSelector a f, T => match I a with
      | some (.ADTType s As) => (semFieldTy cs ss s As f).any (ebeq · T) && sameClosed [] T T &&
        builtTy L I cs ss n a (.ADTType s As)
      | _ => false
    | _, _ => false

section
variable {O : Oracle} {P : Program} {G : Graph} {A : Asm} {m : Int} {env : Env}

/-- What evaluation keeps of the values of a list of expressions. -/
theorem listA_forall₂ : ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P m env es = .Ok vs →
    List.Forall₂ (fun e v => fevalA A G O P m env e = .Ok v) es vs
  | [], vs, h => by rw [feval_listA] at h; cases h; exact .nil
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws => cases h; exact .cons hv (listA_forall₂ hws)
      · cases h
      · cases h
    · cases h
    · cases h

/-- The entries of the literal of a map have the property that its keys and values have, and its keys are distinct. -/
theorem map_entriesA_all (hO : O.Sound) {p q : Value → Prop} : ∀ {ps : List ExprPair} {acc xs : List MapEntry},
    feval_map_entriesA A G O P m env acc ps = .Ok xs →
      (∀ k v, ExprPair.ExprPair k v ∈ ps → (∀ w, fevalA A G O P m env k = .Ok w → p w) ∧
        ∀ w, fevalA A G O P m env v = .Ok w → q w) →
      (∀ k w, MapEntry.MapEntry k w ∈ acc → p k ∧ q w) → Inox.Lowered.Dist O P (map_keys acc) →
        (∀ k w, MapEntry.MapEntry k w ∈ xs → p k ∧ q w) ∧ Inox.Lowered.Dist O P (map_keys xs)
  | [], acc, xs, h, _, ha, hd => by rw [feval_map_entriesA] at h; cases h; exact ⟨ha, hd⟩
  | .ExprPair k v :: ps, acc, xs, h, hp, ha, hd => by
    rw [feval_map_entriesA] at h
    split at h
    · next kv hk =>
      split at h
      · next vv hv =>
        split at h
        · next acc2 h2 =>
          obtain ⟨h1, h3⟩ := hp k v (.head _)
          exact map_entriesA_all hO h (fun k v hm => hp k v (.tail _ hm))
            (all_map_put_kv (p := fun k w => p k ∧ q w) h2 ha ⟨h1 _ hk, h3 _ hv⟩) (Inox.Lowered.dist_map_put hO hd h2)
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h

/-- The arguments of a constructor whose fields are of closed types are of these types. -/
theorem paramsTyped_of (hTW : O.TypingWF P) {xs : List Id} {Us : List Ty} (hU : ∀ U ∈ Us, closedIn 1000 [] U = true)
    {Q : Expr → Value → Prop} {E : List Binding} : ∀ {es : List Expr} {fs : List Param} {vs : List Value} {w : List Binding},
    es.length = fs.length → List.Forall₂ Q es vs →
      (∀ e x F v, (e, Param.Param x F) ∈ es.zip fs → Q e v → closedIn 1000 [] F = true ∧ O.has_type P (.Env [] E) v
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types xs Us [])) F) = true) →
      Inox.Lowered.ParamsTyped O P (.Env (bind_types xs Us []) w) vs fs
  | [], [], vs, w, _, h, _ => by cases h; trivial
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp at h
  | e :: es, .Param x F :: fs, vs, w, hl, h, ht => by
    cases h with
    | cons he h =>
    obtain ⟨hF, h1⟩ := ht e x F _ (.head _) he
    refine ⟨?_, paramsTyped_of hTW hU (by simpa using hl) h fun e x F v hm => ht e x F v (.tail _ hm)⟩
    rw [← h1]
    exact Inox.TypeSubst.has_type_dsubst_closed hTW.toAnswered (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil xs Us
      fun U hm => pair_closedIn (hU U hm)) w E _ F (pair_closedIn hF)

/-- The values of the expressions of `builtTy` are of the type, if those of `L` are. -/
theorem builtTy_sound (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF P) (hft : TotalFns P) {bs : List Binding}
    {L : Expr → Ty → Bool} {I : Expr → Option Ty}
    (hL : ∀ (E : List Binding) e T v, L e T = true → feval noGraph O P m (.Env [] bs) e = .Ok v →
      O.has_type P (.Env [] E) v T = true) :
    ∀ (n : Nat) (E : List Binding) (e : Expr) (T : Ty) (v : Value), builtTy L I (pCs P) (pSs P) n e T = true →
      feval noGraph O P m (.Env [] bs) e = .Ok v → O.has_type P (.Env [] E) v T = true
  | 0, E, e, T, v, h, hv => hL E e T v h hv
  | n + 1, E, e, T, v, h, hv => by
    have ihE := builtTy_sound hO hRsp hTW hft (I := I) hL n
    have ih := ihE E
    have hA := hTW.toAnswered
    unfold builtTy at h
    rcases (Bool.or_eq_true ..).mp h with h | h
    · exact hL E e T v h hv
    split at h
    · next c a b T _ =>
      simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ _ _ h.1 hv
        · exact ih _ _ _ h.2 hv
      · cases hv
      · cases hv
    · next es Ts _ =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        cases hv
        refine (Inox.Lowered.has_type_tuple hO hA).mpr ⟨vs, rfl, ?_⟩
        have hf := listA_forall₂ hvs
        refine List.forall₂_iff_zip.mpr ⟨hf.length_eq.symm.trans h.1, fun {v T} hm => ?_⟩
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
        simp only [List.length_zip] at hi
        have hi' : i < es.length := by have := hf.length_eq; omega
        simp only [List.getElem_zip, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ih _ _ _ (h.2 (es[i], Ts[i]) (List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega,
          by simp only [List.getElem_zip]⟩)) (hf.get hi' (by omega))
      · cases hv
      · cases hv
    · next c tps es s Us _ =>
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨hinv, htp⟩, hU⟩, h⟩ := h
      obtain rfl := ebeqs_sound htp
      split at h
      swap
      · cases h
      next c0 s' fs s0 xs inv eq hc hs =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨rfl, hl⟩, hfs⟩ := h
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
        rw [Inox.Closures.construct_noinv' hO (show Program.Program fns cs ss is eqs ft = _ from rfl) hinv] at hv
        cases hv
        have hi : inv = none := by
          simp only [Inox.Closures.noInvCtor, pCs, pSs] at hinv hc hs
          rw [hc] at hinv
          dsimp only at hinv
          rw [hs] at hinv
          cases inv with
          | none => rfl
          | some _ => simp at hinv
        subst hi
        refine (Inox.Lowered.has_type_adt hO hA).mpr ⟨c, _, vs, c0, fs, s0, xs, none, eq, rfl, hc, hs, rfl,
          paramsTyped_of (E := E) hTW hU hl (listA_forall₂ hvs) (fun e x F v hm he => ?_), fun f hf => by cases hf⟩
        have := hfs _ hm
        simp only [Bool.and_eq_true] at this
        exact ⟨this.1, ih _ _ _ this.2 he⟩
      · cases hv
      · cases hv
    · next ps d K V K' V' _ =>
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨hK, hV⟩, hd⟩, hp⟩ := h
      obtain rfl := ebeq_sound hK
      obtain rfl := ebeq_sound hV
      rw [fevalA] at hv
      split at hv
      · next xs hxs =>
        split at hv
        · next d' hd' =>
          cases hv
          obtain ⟨h1, h2⟩ := map_entriesA_all hO (p := fun k => O.has_type P (.Env [] E) k K = true)
            (q := fun w => O.has_type P (.Env [] E) w V = true) hxs (fun k v hm => by
              have := hp _ hm
              simp only [Bool.and_eq_true] at this
              exact ⟨fun w hw => ih _ _ _ this.1 hw, fun w hw => ih _ _ _ this.2 hw⟩)
            (fun _ _ hm => by cases hm) Inox.Lowered.dist_nil
          exact (Inox.Lowered.has_type_map hO hA).mpr ⟨_, _, xs, d', rfl, rfl, rfl, ih _ _ _ hd hd', h1, h2⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next a k w K V _ =>
      simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · next m1 h1 =>
        obtain ⟨kt, vt, xs, d, rfl, e1, e2, hd, hx, hD⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ h.1.1 h1)
        split at hv
        · next k1 hk =>
          split at hv
          · next w1 hw =>
            dsimp only at hv
            split at hv
            · next ys hys =>
              cases hv
              exact (Inox.Lowered.has_type_map hO hA).mpr ⟨kt, vt, ys, d, rfl, e1, e2, hd,
                all_map_put_kv (p := fun k w => O.has_type P (.Env [] E) k K = true ∧ O.has_type P (.Env [] E) w V = true)
                  hys hx ⟨ih _ _ _ h.1.2 hk, ih _ _ _ h.2 hw⟩, Inox.Lowered.dist_map_put hO hD hys⟩
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next a m1 m2 K V _ =>
      simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · next ks hks =>
        obtain ⟨B, us, rfl, hks'⟩ := Inox.ClosedEval.feval_setA_ok hks
        obtain ⟨_, _, e0, -, hu, -⟩ := (Inox.Lowered.has_type_set hO hA).mp (ih _ _ _ h.1.1 hks')
        cases e0
        split at hv
        · next v1 h1 =>
          obtain ⟨_, _, xs, d1, rfl, -, -, hd1, hx, -⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ h.1.2 h1)
          split at hv
          · next v2 h2 =>
            obtain ⟨kt, vt, ys, d, rfl, e1, e2, hd, hy, hD⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ h.2 h2)
            dsimp only at hv
            split at hv
            · next rest hr =>
              split at hv
              · next zs hz =>
                cases hv
                exact (Inox.Lowered.has_type_map hO hA).mpr ⟨kt, vt, zs, d, rfl, e1, e2, hd,
                  all_map_take hO.toSoundRest hd1 (fun k w hm => (hx k w hm).2) hz hu
                    (all_map_without_kv (p := fun k w => O.has_type P (.Env [] E) k K = true ∧
                      O.has_type P (.Env [] E) w V = true) hr hy),
                  Inox.Lowered.dist_map_take hO
                    (Inox.Lowered.dist_sublist hO (Inox.Lowered.map_without_keys_sublist hr) hD) hz⟩
              · cases hv
              · cases hv
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next T f es _ =>
      split at h
      swap
      · cases h
      next Ts U _ =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨hU, hl⟩, hf⟩, hes⟩ := h
      obtain rfl := ebeq_sound hU
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        split at hv
        · next xs hxs =>
          have hx : O.have_types P (.Env [] E) xs Ts = true := by
            have hf' := listA_forall₂ hxs
            refine (Inox.Lowered.have_types_iff hO hA).mpr (List.forall₂_iff_zip.mpr ⟨hf'.length_eq.symm.trans hl,
              fun {v T} hm => ?_⟩)
            obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
            simp only [List.length_zip] at hi
            have hi' : i < es.length := by have := hf'.length_eq; omega
            simp only [List.getElem_zip, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ih _ _ _ (hes (es[i], Ts[i]) (List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega,
              by simp only [List.getElem_zip]⟩)) (hf'.get hi' (by omega))
          obtain ⟨ps, body, ⟨tys, vars⟩, rfl, -, hfh, hfr, -⟩ := (Inox.Lowered.has_type_fn hO hA).mp (ih _ _ _ hf hw)
          obtain ⟨l, r, hr⟩ := terminates_apply hO hA hft hfr hx
          have ht := Inox.Lowered.function_has_type_apply hO hA hfh hr hx
          have hr' : fapplyA (asmC noGraph O P) noGraph O P l (.ClosureV ps body (.Env tys vars)) xs = .Ok r := by
            rw [apply] at hr
            rw [fapplyA_closure]
            split at hr
            · cases hr
            · next hl0 =>
              rw [dite_eq_right hl0]
              split at hr
              · next bs' hbs' =>
                rw [hbs']
                exact Inox.Complete.feval_of_eval hO hRsp hTW hr
              · cases hr
              · cases hr
          obtain rfl := Inox.FMono.fapply_ok_unique hO hv hr'
          exact ht
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next T a i _ =>
      split at h
      swap
      · cases h
      next Ts _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
      obtain ⟨⟨hi, U, hU, hUT⟩, ha⟩ := h
      obtain rfl := ebeq_sound hUT
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        obtain ⟨xs, rfl, hx⟩ := (Inox.Lowered.has_type_tuple hO hA).mp (ih _ _ _ ha hw)
        obtain ⟨r, hr, ht⟩ := nth_comp_typed hx hi hU
        rw [show nth xs i = .Ok v from hv] at hr
        cases hr
        exact ht
      · cases hv
      · cases hv
    · next T a b _ =>
      split at h
      swap
      · cases h
      next K V _ =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hV, ha⟩ := h
      obtain rfl := ebeq_sound hV
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, -⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ ha hw)
        split at hv
        · next k _ =>
          rcases Inox.Bridge.map_get_val hO.toSoundRest (show O.map_get P m xs k d = .Ok v from hv) with rfl | ⟨x, hx⟩
          · exact hd
          · exact (hxs _ _ hx).2
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next T a f _ =>
      split at h
      swap
      · cases h
      next s As _ =>
      simp only [Bool.and_eq_true, Option.any_eq_true] at h
      obtain ⟨⟨⟨U, hU, hUT⟩, hc⟩, ha⟩ := h
      obtain rfl := ebeq_sound hUT
      rw [has_type_sameClosed hTW hc E []]
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        refine semFieldTy_sound hO hTW hU (ihE [] _ _ _ ha hw) ?_
        dsimp only [noGraph] at hv
        split at hv
        · next c vtps xs =>
          obtain ⟨_, cs, _, _, _, _⟩ := P
          dsimp only at hv
          split at hv
          · next q hq =>
            obtain ⟨k, s', fs⟩ := q
            exact ⟨_, _, _, _, _, _, rfl, hq, hv⟩
          · cases hv
          · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases h

end

/-- Where functions are total, the values of `e` are of the type `T`: the type that the variables of `R` give it
(`hasTyE`), a type without function values (`shB`), such as that of a literal, or that of a lambda whose body always has a
value (`namedTyOk`). -/
def letLeaf (R : InputRead) (e : Expr) (T : Ty) : Bool :=
  let : ByResults := ⟨false, [], []⟩
  (hasTyE R.funs R.ctors R.sorts (instL (lamGtU R e)) 1000 [] (sideTys R e) (sideKnownL R noCond e)
      (sideCtx R e) e).any (ebeq T) && sameClosed [] T T && sideVars R e &&
    (tcE R.ctors R.sorts (instL (lamGtU R e)) [] (sideCtx R e) e).isSome || shB R.program T && sideTy R noCond e T ||
  match e, T with
  | .Lambda ps b, .FunctionType Ts U => namedTyOk R ⟨"", ps, b, Ts, U⟩
  | _, _ => false

/-- The type of `e`, by those of the variables of `R`. -/
def letTy (R : InputRead) (e : Expr) : Option Ty := (tcE R.ctors R.sorts (R.stepGt e) [] (sideCtx R e) e).map erase

/-- The expression of `d` has a value of its type wherever the constraints of `R` hold, as `val` says, also for the semantics as `ty`
says if it is or holds function values (`d.fn`), and its variable is fresh for `R`. -/
def nameLetBy (ty val : Bool) (R : InputRead) (d : NamedLet) : Bool :=
  val && Inox.Lowered.tyEq 1000 (erase d.T) d.T &&
    (if d.fn then ty else shB R.program d.T && (foTy R.sorts (foSorts R.ctors R.sorts) d.T &&
      foKeys R.ctors R.sorts d.T)) &&
    !(R.vars.map Prod.fst).contains d.x && (R.funTys.lookup d.x).isNone &&
    R.query.all (fun q => !occurs_free d.x q && !occurs_free d.x (R.steppedOf q)) &&
    R.vars.all (fun q => !occurs_free_type d.x (R.tyOf q.1 q.2))

/-- The semantics gives the values of the expression of `d`, which are or hold function values, the type of `d`: where functions are partial, one
whose function values are type-checked closures (`typedPart`), and where they are total, what the parts of the
expression have (`builtTy`) of the types that `L` gives them. -/
def fnTypedBy (L : Expr → Ty → Bool) (R : InputRead) (d : NamedLet) : Bool :=
  if R.total then builtTy L (letTy R) R.ctors R.sorts 1000 d.e d.T else typedPart R.ctors R.sorts d.T

/-- `nameLetBy` of each definition, in the input with the variables of those before it, whose types the semantics
gives as `L` finds in it. -/
def nameLetsBy (L : InputRead → Expr → Ty → Bool) (R : InputRead) : List NamedLet → Bool
  | [] => true
  | d :: ds => nameLetBy (fnTypedBy (L R) R d) (@sideTy ⟨false, [], []⟩ R noCond d.e d.T) R d && nameLetsBy L (R.nameLet d) ds

/-- The variable `x` for the value of `e`, of its type. -/
def letOf (R : InputRead) (x : Id) (e : Expr) : Option NamedLet := (letTy R e).map fun T =>
  ⟨x, e, T, !(shB R.program T && foTy R.sorts (foSorts R.ctors R.sorts) T && foKeys R.ctors R.sorts T)⟩

/-- The body `b` of a function of the parameters `xs` at the type arguments `tps`. -/
def bodyInst (R : InputRead) (tparams : List Id) (tps : List Ty) (xs : List Id) (b : Expr) : Option Expr :=
  if tps.isEmpty then some b else
    (inlE R.funs R.ctors R.sorts (fun _ => true) 1000 (some (tparams.zip tps)) (xs.map fun x => (x, x)) b).bind fun b' =>
      if (fvE b').all fun x => decide (x ∈ xs) then some b' else none

/-- The variables that the value of `e` is that of an expression of, with this expression: the parameters of the
function that `e` calls, with the arguments, or the variable of the let `e`. The function is none of `fs`, and is added to them. -/
def bodyOver (R : InputRead) (fs : List Id) (e : Expr) : Option (List Id × List NamedLet × Expr) :=
  match e with
  | .FunctionInvocation f tps args => match lookup_fun R.funs f with
    | .Ok (.FunDef _ tparams xs _ _ b) =>
      if !fs.contains f && xs.length == args.length && decide xs.Nodup && args.all (sideVars R) &&
          (fvE b).all fun x => decide (x ∈ xs) then
        (bodyInst R tparams tps xs b).bind fun b => ((xs.zip args).mapM fun p => letOf R p.1 p.2).map (f :: fs, ·, b)
      else none
    | _ => none
  | .Let x a b =>
    if sideVars R a && (fvE b).all fun z => z == x || (R.vars.map Prod.fst).contains z then
      (letOf R x a).map fun d => (fs, [d], b)
    else none
  | _ => none

/-- `letLeaf`, also of calls and of lets, `n` deep: their values are those of the bodies, over variables that have the
values of the arguments. The bodies of the functions `fs` are not read. -/
def letTyped : Nat → List Id → InputRead → Expr → Ty → Bool
  | 0, _, R, e, T => letLeaf R e T
  | n + 1, fs, R, e, T => letLeaf R e T || match bodyOver R fs e with
    | some (fs', ds, b) => nameLetsBy (letTyped n fs) R ds &&
      builtTy (letTyped n fs' (R.nameLets ds)) (letTy (R.nameLets ds)) R.ctors R.sorts 1000 b T
    | none => false

/-- The expression `e` in the lets `ts`. -/
def inLets (ts : List (Id × Expr)) (e : Expr) : Expr := ts.foldr (fun p e => .Let p.1 p.2 e) e

/-- The lambdas of `e` that no other lambda of `e` is around, `n` deep. -/
def outerLams : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => if e matches .Lambda _ _ then [e] else (kidsAt e).1.flatMap fun a => outerLams n a.2

/-- `e` with the expressions of `ts` in it, `n` deep, replaced by their variables. -/
def putVars (ts : List (Id × Expr)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match ts.find? fun t => Inox.Lowered.exprEq 1000 t.2 e with
    | some t => .Variable t.1
    | none => let (as, f) := kidsAt e; f (as.map fun a => putVars ts n a.2)

/-- Lets of the lambdas in `t` that no others are around, of their types, as variables of `R`. -/
def lamArgLets (R : InputRead) (t : Expr) : List NamedLet :=
  let ls := (outerLams 1000 t).foldl (fun l t => if l.any (Inox.Lowered.exprEq 1000 t) then l else l ++ [t]) []
  ls.zipIdx.filterMap fun (l, j) => letOf R ("fun$" ++ toString j) l

/-- The expression `e` over the variables of `R` type checks at the type `T`. -/
def typedAt (R : InputRead) (e : Expr) (T : Ty) : Bool :=
  sideVars R e && match tcE R.ctors R.sorts (instL (lamGtU R e)) [] (sideCtx R e) e with
    | some U => Inox.Lowered.tyEq 100 (erase U) T &&
      lamsPure R.ctors R.sorts (instL (lamGtU R e)) [] (sideCtx R e) e
    | none => false

/-- The expression `t` has a value of the type `T` in the solutions of `R`: by the types of the variables (`sideTy`), also as
`letTyped` says that the lambdas in it are of their types, so that the function values that `R` types have values at them. -/
def valuedAt (R : InputRead) (t : Expr) (T : Ty) : Bool :=
  @sideTy ⟨false, [], []⟩ R noCond t T || (typedAt R t T && (fvE t).all (fun x => (R.vars.map Prod.fst).contains x)) &&
    let ds := lamArgLets R t
    let ts := ds.map fun d => (d.x, d.e)
    let t' := putVars ts 1000 t
    let e := inLets ts (.Let "value$" t' (.BooleanLiteral true))
    let e' := inLets ts (.Let "value$" t (.BooleanLiteral true))
    nameLetsBy (letTyped 100 []) R ds && @sideTy ⟨false, [], []⟩ (R.nameLets ds) noCond t' T &&
      ds.all (fun d => (fvE d.e).all fun x => (R.vars.map Prod.fst).contains x) &&
      ds.all (fun d => !(R.vars.map Prod.fst).contains d.x && !occurs_free d.x t) &&
      (fvE t').all (fun x => (R.vars.map Prod.fst ++ ds.map (·.x)).contains x) &&
      let base := ds.map (fun _ => 2) ++ [1, 0, 1]
      let ss : List Inox.Simplified.Step := ds.flatMap fun d => (usesAt d.x 1000 base t').map fun q => ⟨"expand", q, d.e⟩
      asmsInvsFixed R.program &&
        exprBeq (stepsPartialXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.varFacts ss e) e'

/-- `fnTypedBy`, by the types that the variables of `R` give the expressions, or as lambdas whose bodies always have
values (`letTyped`). -/
def fnLetTyped (R : InputRead) (d : NamedLet) : Bool := fnTypedBy (letTyped 100 [] R) R d

/-- The expression of `d` has a value of its type, with function values if `d.fn`, wherever the constraints of `R` hold,
and its variable is fresh for `R`. -/
def nameLetCheck (R : InputRead) (d : NamedLet) : Bool :=
  nameLetBy (fnLetTyped R d) (valuedAt R d.e d.T) R d

/-- `nameLetCheck` of each definition, in the input with the variables of those before it. -/
def nameLetsCheck (R : InputRead) : List NamedLet → Bool
  | [] => true
  | d :: ds => nameLetCheck R d && nameLetsCheck (R.nameLet d) ds

section
variable {O : Oracle}

/-- The values of an expression of `letLeaf` are of its type. -/
theorem letLeaf_sound (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingFull R.program) (htot : R.total = true) {vs : List Value}
    (h : InputSolution O R vs) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {m : Int}
    {E : List Binding} (e : Expr) (T : Ty) (v : Value) (hd : letLeaf R e T = true)
    (hv : feval noGraph O R.program m (.Env [] bs) e = .Ok v) : O.has_type R.program (.Env [] E) v T = true := by
  unfold letLeaf at hd
  extract_lets inst at hd
  rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
  · rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
    swap
    · obtain ⟨hs, hty⟩ := Bool.and_eq_true_iff.mp hd
      obtain ⟨w, m', hw', ht⟩ := side_value hO hRsp hTW h hbs noCond_holds (fun on => by cases on) hty
      have e1 := Inox.Bridge.val_le hO (le_max_left m m') hv
      have e2 := Inox.Bridge.val_le hO (le_max_right m m') hw'
      rw [e1] at e2
      cases e2
      exact (has_type_sh_tcv hO hTW hs E v).2 ht.1
    simp only [Bool.and_eq_true, Option.any_eq_true] at hd
    obtain ⟨⟨⟨⟨T, hT, hTT⟩, hc⟩, hvs⟩, -⟩ := hd
    obtain rfl := ebeq_sound hTT
    obtain ⟨gt, hgt, hA, hin⟩ := lamGtU_ext (instsOf_ok hO hTW.toTypingWF) e
    obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hvs
    obtain ⟨w, m', hm', hw⟩ := hasTyE_sound (A := .none O) (evalOk_of_sound hO) ⟨_, gtOk_of_instances_ok hgt, hA⟩ _ tyAgree_nil
      (.inl fun _ _ _ => trivial) _ _ _ e bs hT ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self
      (fun x T a hx ha => (hV x T a hx ha).weak) hB (sideKnownL_ok hO hRsp hTW (fun h => by cases h) h hbs noCond_holds e)
      (sideTys_ok hO hTW htot h hbs e)
    have hw' := Inox.Complete.feval_of_eval hO hRsp hTW hm'
    have e1 := Inox.Bridge.val_le hO (le_max_left m m') hv
    have e2 := Inox.Bridge.val_le hO (le_max_right m m') hw'
    rw [e1] at e2
    cases e2
    rwa [has_type_sameClosed hTW hc [] E] at hw
  · split at hd
    swap
    · cases hd
    next ps b Ts U =>
    obtain ⟨w, hw, hwt⟩ := named_value hO hRsp hTW h hbs hd
    rw [hw m] at hv
    cases hv
    exact hwt E

/-- `L` tells the types of the values of expressions wherever the constraints of an input of the program `P` hold. -/
def TypesOf (O : Oracle) (P : Program) (L : InputRead → Expr → Ty → Bool) : Prop :=
  ∀ (R : InputRead), R.program = P → R.total = true → InterpsOk O R → ∀ (vs : List Value), InputSolution O R vs →
    ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ (m : Int) (E : List Binding) (e : Expr) (T : Ty) (v : Value),
      L R e T = true → feval noGraph O P m (.Env [] bs) e = .Ok v → O.has_type P (.Env [] E) v T = true

/-- The values of an expression of `fnTypedBy` are of its type. -/
theorem fnTypedBy_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Expr → Ty → Bool} {d : NamedLet} (hd : fnTypedBy L R d = true) (hE : erase d.T = d.T) {bs : List Binding}
    {v : Value} {m : Int} (hL : R.total = true → ∀ (E : List Binding) e T v, L e T = true →
      feval noGraph O R.program m (.Env [] bs) e = .Ok v → O.has_type R.program (.Env [] E) v T = true)
    (hv : feval noGraph O R.program m (.Env [] bs) d.e = .Ok v) (ht : TCV O R.program d.T v)
    (E : List Binding) : O.has_type R.program (.Env [] E) v d.T = true := by
  unfold fnTypedBy at hd
  split at hd
  · next htot =>
    exact builtTy_sound (P := R.program) hO hRsp hTW (by simp [TotalFns, InputRead.program, htot]) (hL htot) _ _ _ _ _ hd hv
  · next hpart =>
    exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hpart]) hd hE E ht

theorem varsAgree {R : InputRead} {vs : List Value} {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    {e : Expr} (h : ∀ z, occurs_free z e = true → z ∈ R.vars.map Prod.fst) (cs : List Binding) :
    Inox.Local.Agree e bs (bs ++ cs) := fun z hz => by
  obtain ⟨v, hv⟩ := lookup_bind_all_mem hbs z (h z hz)
  rw [hv, lookup_append_of_ok hv]

/-- `inputSolution_nameLetBy`, of the values that `sideTy` tells of. -/
theorem sideVal_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} {T : Ty}
    (he : @sideTy ⟨false, [], []⟩ R noCond e T = true) :
    (∀ z, occurs_free z e = true → z ∈ R.vars.map Prod.fst) ∧
      ∃ v m, feval noGraph O R.program m (.Env [] bs) e = .Ok v ∧ TCV O R.program T v := by
  refine ⟨fun z hz => ?_, ?_⟩
  · have h1 := List.all_eq_true.mp (@sideTy_vars ⟨false, [], []⟩ _ _ _ _ he) z (fvE_sound _ hz)
    split at h1
    · next hz' =>
      obtain ⟨p, hp, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup hz')
      cases he
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · cases h1
  · let : ByResults := ⟨false, [], []⟩
    obtain ⟨v, m, hv, ht⟩ := side_value hO hRsp hTW h hbs noCond_holds (fun on => by cases on) he
    exact ⟨v, m, hv, ht.1⟩

/-- Every solution of `R` extends to one of the input where a variable names a let of `nameLetBy`: the
variable has the value that the let binds to it. -/
theorem inputSolution_nameLetBy (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLet} {ty val : Bool}
    (hd : nameLetBy ty val R d = true) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hty : ty = true → erase d.T = d.T → ∀ v m, feval noGraph O R.program m (.Env [] bs) d.e = .Ok v → TCV O R.program d.T v →
      ∀ E, O.has_type R.program (.Env [] E) v d.T = true)
    (hval : val = true → (∀ z, occurs_free z d.e = true → z ∈ R.vars.map Prod.fst) ∧
      ∃ v m, feval noGraph O R.program m (.Env [] bs) d.e = .Ok v ∧ TCV O R.program d.T v) :
    ∃ v cs, InputSolution O (R.nameLet d) (vs ++ [v]) ∧
      bind_all ((R.nameLet d).vars.map Prod.fst) (vs ++ [v]) = .Ok (bs ++ cs) ∧
      ∀ cs', LetAt O R.program (bs ++ cs ++ cs') (d.x, d.e) := by
  have hsd := hty
  simp only [nameLetBy, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hd
  obtain ⟨⟨⟨⟨⟨⟨hty, hE⟩, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hd
  have hE := Inox.Lowered.tyEq_eq _ _ _ hE
  obtain ⟨hvars, v, m, hv, ht⟩ := hval hty
  have h1 : d.x ∉ R.vars.map Prod.fst := by simpa using h1
  have hfr : FreshFor R [d.x] := fun w hw => by
    rw [List.mem_singleton.mp hw]; exact ⟨h1, h2, fun q hq => (h3 q hq).1, h4⟩
  obtain ⟨⟨hvs, -⟩, hbs'⟩ := inputSolution_addTyped hTW h (ws := [d.x])
    (Ts := [d.T]) (xs := [v]) rfl
    (.cons ⟨fun hf => by
      rw [sigPlain_erased hE hf]
      exact ofTy_of_valTy_erase d.T _ (by rw [hE]; exact tcv_valTy ht),
      fun E => by
        split at hk
        · exact hsd hk hE v m hv ht E
        · exact (has_type_sh_tcv hO hTW (Bool.and_eq_true_iff.mp hk).1 E v).2 ht⟩ .nil) hfr hbs
  -- the variable and the expression have the value in the extended environment
  have hx : lookup_var (bs ++ zipBinds [d.x] [v]) d.x = .Ok v := by
    rw [lookup_append_of_ne (keys_bind_all hbs _ h1)]
    simp [zipBinds, lookup_var]
  have he : ∀ {n : Int} {cs : List Binding}, m ≤ n → feval noGraph O R.program n (.Env [] (bs ++ cs)) d.e = .Ok v :=
    fun hn => by
      rw [← Inox.FLocal.feval_local (varsAgree hbs hvars _) _]
      exact Inox.Bridge.val_le hO hn hv
  refine ⟨v, _, ⟨hvs, _, hbs', fun q hq => ?_⟩, hbs', fun cs' => ⟨m, v, ?_, ?_⟩⟩
  rotate_left
  · exact lookup_append_of_ok hx
  · rw [List.append_assoc]; exact he le_rfl
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := stepped_hold hO hEC hRsp hTW h hbs hq0
    replace hn := (ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n m) _ _).ok hn
    have hN : d.naming.HoldsUp noGraph O R.program [] (bs ++ zipBinds [d.x] [v]) :=
      ⟨m, fun n hn => ⟨v, hx, fun k hk => by
        rcases hk with rfl | hk
        · exact he hn
        · cases hk⟩⟩
    show ∃ n, ftruth noGraph O R.program n _ _ = _
    refine (Naming.lets_truth hO hN _ _).1 ⟨max n m, ?_⟩
    rw [← hn]
    refine ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) _ [] _ _
      fun z hz => ?_).symm
    have hzx : z ∉ [d.x] := fun hm => by
      rw [List.mem_singleton.mp hm, (h3 _ hq0).2] at hz; cases hz
    exact (lookup_append_fresh hbs (lookup_zipBinds_not hzx)).symm
  · split at hq
    · cases hq
    next hf =>
    rw [ite_eq_right hf] at hk
    have hfo := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).2
    rw [List.mem_singleton.mp hq]
    refine ⟨m, ?_⟩
    show ftruth noGraph O R.program _ _ _ = _
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, he le_rfl, fevalA, env_vars, hx]
    simp only [value_eq_canonD (P := R.program) (T := d.T) hO.toSoundRest hfo.1 (.of_foKeys hfo.2) (tcv_valTy ht) (tcv_valTy ht),
      decide_true]
    rfl

theorem nameLets_program : ∀ (ds : List NamedLet) (R : InputRead),
    (R.nameLets ds).program = R.program ∧ (R.nameLets ds).total = R.total
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => nameLets_program ds (R.nameLet d)

/-- The values of the variables `xs` are those of `args` where a call of a function of these parameters evaluates its body. -/
theorem lookup_args {P : Program} {m : Int} {bs E : List Binding} : ∀ {xs : List Id} {args : List Expr} {ws : List Value}
    {l : List Binding}, xs.length = args.length → feval_list noGraph O P m (.Env [] bs) args = .Ok ws →
    bind_all xs ws = .Ok l → (∀ p ∈ xs.zip args, ∀ v, feval noGraph O P m (.Env [] bs) p.2 = .Ok v →
      lookup_var E p.1 = .Ok v) → ∀ x ∈ xs, lookup_var E x = lookup_var l x
  | [], _, _, _, _, _, _, _, x, hx => by cases hx
  | _ :: _, [], _, _, hl, _, _, _, _, _ => by simp at hl
  | y :: xs, a :: args, ws, l, hl, hws, hb, h, x, hx => by
    rw [feval_listA] at hws
    split at hws
    rotate_left
    · cases hws
    · cases hws
    next v hv =>
    split at hws
    rotate_left
    · cases hws
    · cases hws
    next ws' hws' =>
    cases hws
    simp only [bind_all] at hb
    split at hb
    rotate_left
    · cases hb
    · cases hb
    next l' hl' =>
    cases hb
    by_cases hxy : x = y
    · subst hxy
      rw [h _ (.head _) v hv]
      simp [lookup_var]
    · rw [lookup_args (Nat.succ.inj hl) hws' hl' (fun p hp => h p (.tail _ hp)) x
        ((List.mem_cons.mp hx).resolve_left hxy)]
      simp [lookup_var, hxy]

/-- Every solution of `R` extends to one of the input where variables name the lets of `nameLetsBy`, each of which has the
value of its expression. -/
theorem inputSolution_nameLetsBy (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    {L : InputRead → Expr → Ty → Bool} : ∀ (ds : List NamedLet) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R],
    O.TypingWF R.program → TypesOf O R.program L → ∀ {vs : List Value}, InputSolution O R vs → nameLetsBy L R ds = true →
    ∀ {bs : List Binding}, bind_all (R.vars.map Prod.fst) vs = .Ok bs →
    ∃ vs' cs, InputSolution O (R.nameLets ds) vs' ∧ InterpsOk O (R.nameLets ds) ∧
      bind_all ((R.nameLets ds).vars.map Prod.fst) vs' = .Ok (bs ++ cs) ∧
      ∀ d ∈ ds, ∀ cs', LetAt O R.program (bs ++ cs ++ cs') (d.x, d.e)
  | [], R, _, hI, _, _, vs, h, _, bs, hbs => ⟨vs, [], h, hI, by rw [List.append_nil]; exact hbs, fun _ hd => by cases hd⟩
  | d :: ds, R, hK, hI, hTW, hL, vs, h, hd, bs, hbs => by
    simp only [nameLetsBy, Bool.and_eq_true] at hd
    obtain ⟨v, cs, h1, h2, h3⟩ := inputSolution_nameLetBy hO hEC hRsp hTW h hd.1 hbs (fun hf hE v m hv ht E =>
      fnTypedBy_ok hO hRsp hTW hf hE (fun htot E e T v => hL R rfl htot hI vs h bs hbs m E e T v) hv ht E)
      (sideVal_ok hO hRsp hTW h hbs)
    have : KeepsAdmitted O (R.nameLet d).program := hK
    have : InterpsOk O (R.nameLet d) := ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
    obtain ⟨vs', cs', h4, h5, h6, h7⟩ := inputSolution_nameLetsBy hO hEC hRsp ds (R := R.nameLet d) hTW hL h1 hd.2 h2
    refine ⟨vs', cs ++ cs', h4, h5, by rw [← List.append_assoc]; exact h6, fun d' hd' cs2 => ?_⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · have := h3 (cs' ++ cs2)
      simpa only [List.append_assoc] using this
    · have : LetAt O R.program (bs ++ cs ++ cs' ++ cs2) (d'.x, d'.e) := h7 d' hd' cs2
      simpa only [List.append_assoc] using this

theorem letOf_eq {R : InputRead} {x : Id} {e : Expr} {d : NamedLet} (h : letOf R x e = some d) : d.x = x ∧ d.e = e := by
  obtain ⟨T, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl⟩

/-- The body at the type arguments has the values that it has where they are bound. -/
theorem bodyInst_val (hO : O.Sound) {R : InputRead} {tparams xs : List Id} {tps : List Ty} {b b' : Expr}
    (h : bodyInst R tparams tps xs b = some b') (hfv : ∀ x ∈ fvE b, x ∈ xs) {m : Int} {l : List Binding} {v : Value}
    (hv : feval noGraph O R.program m (.Env (bind_types tparams tps []) l) b = .Ok v) :
    (∀ x ∈ fvE b', x ∈ xs) ∧ feval noGraph O R.program m (.Env [] l) b' = .Ok v := by
  unfold bodyInst at h
  split at h
  · next ht =>
    cases h
    obtain rfl : tps = [] := List.isEmpty_iff.mp ht
    refine ⟨hfv, ?_⟩
    cases tparams <;> simpa [bind_types] using hv
  · obtain ⟨b1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    split at h2
    swap
    · cases h2
    next hc =>
    cases h2
    refine ⟨fun x hx => of_decide_eq_true (List.all_eq_true.mp hc x hx), ?_⟩
    have hs : SameVars (xs.map fun x => (x, x)) l l := fun x y hxy => by
      obtain ⟨l1, l2, he, -⟩ := List.lookup_eq_some_iff.mp hxy
      obtain ⟨z, -, hz⟩ := List.mem_map.mp (he ▸ List.mem_append_right l1 (.head l2) : (x, y) ∈ xs.map fun x => (x, x))
      cases hz
      rfl
    exact (inlE_le hO ⟨_, _, _, rfl⟩ (fun _ h => by cases h) 1000 _ b (Nat.lt_succ_self _) h1 (Int.le_refl m)
      (tyRel_bind hO (τ := none) (t1 := []) (t2 := []) rfl rfl) hs).ok hv

/-- The values of an expression of `letTyped` are of its type. -/
theorem letTyped_sound (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {P : Program} [hK : KeepsAdmitted O P]
    (hTW : O.TypingFull P) : ∀ (n : Nat) (fs : List Id), TypesOf O P (letTyped n fs)
  | 0, fs => fun R hP htot hI vs h bs hbs m E e T v hd hv => by
    subst hP
    exact letLeaf_sound hO hRsp hTW htot h hbs e T v hd hv
  | n + 1, fs => fun R hP htot hI vs h bs hbs m E e T v hd hv => by
    subst hP
    unfold letTyped at hd
    rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
    · exact letLeaf_sound hO hRsp hTW htot h hbs e T v hd hv
    split at hd
    swap
    · cases hd
    next fs' ds b hb =>
    obtain ⟨hds, hd⟩ := Bool.and_eq_true_iff.mp hd
    obtain ⟨vs', cs, h1, h2, h3, h4⟩ := inputSolution_nameLetsBy hO hEC hRsp ds hTW (letTyped_sound hO hEC hRsp hTW n fs) h hds hbs
    have hp := nameLets_program ds R
    -- the body has the value of the expression over the variables
    have key : ∃ k, feval noGraph O R.program k (.Env [] (bs ++ cs)) b = .Ok v := by
      unfold bodyOver at hb
      split at hb
      · next f args =>
        split at hb
        swap
        · cases hb
        next g xs _ _ b' hf =>
        split at hb
        swap
        · cases hb
        next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨⟨-, hlen⟩, hnd⟩, hav⟩, hfv⟩ := hc
        obtain ⟨b1, hb1, hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨ds', hm, he⟩ := Option.map_eq_some_iff.mp hb
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        rw [fevalA] at hv
        split at hv
        rotate_left
        · cases hv
        · cases hv
        next ws hws =>
        rw [fcallA] at hv
        split at hv
        · cases hv
        simp only [noGraph, InputRead.program, hf] at hv
        split at hv
        rotate_left
        · cases hv
        · cases hv
        next l hl =>
        obtain ⟨hfv, hv⟩ := bodyInst_val hO hb1 (fun x hx => hfv x hx) hv
        refine ⟨m - 1, ?_⟩
        rw [← hv]
        refine Inox.FLocal.feval_local (fun z hz => ?_) _
        refine lookup_args hlen hws hl (fun p hp v hv => ?_) z (hfv z (fvE_sound _ hz))
        obtain ⟨d, hd, hpd⟩ := Inox.TypedTerms.mapM_mem hm p hp
        obtain ⟨hx, he⟩ := letOf_eq hpd
        obtain ⟨k, w, h5, h6⟩ := h4 d hd []
        rw [List.append_nil] at h5 h6
        rw [hx] at h5
        simp only [he] at h6
        rw [← Inox.FLocal.feval_local (side_agree hbs (hav _ (List.of_mem_zip hp).2) _) _] at h6
        have e1 := Inox.Bridge.val_le hO (le_max_left m k) hv
        have e2 := Inox.Bridge.val_le hO (le_max_right m k) h6
        rw [e1] at e2
        cases e2
        exact h5
      · next x a b' =>
        split at hb
        swap
        · cases hb
        next hc =>
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
        obtain ⟨d, hpd, he⟩ := Option.map_eq_some_iff.mp hb
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        obtain ⟨hx, he⟩ := letOf_eq hpd
        obtain ⟨k, w, h5, h6⟩ := h4 d (.head _) []
        rw [List.append_nil] at h5 h6
        rw [hx] at h5
        simp only [he] at h6
        rw [← Inox.FLocal.feval_local (side_agree hbs hc.1 _) _] at h6
        rw [fevalA] at hv
        split at hv
        rotate_left
        · cases hv
        · cases hv
        next w' hw' =>
        have e1 := Inox.Bridge.val_le hO (le_max_left m k) hw'
        have e2 := Inox.Bridge.val_le hO (le_max_right m k) h6
        rw [e1] at e2
        cases e2
        refine ⟨m, ?_⟩
        rw [← hv]
        refine Inox.FLocal.feval_local (fun z hz => ?_) _
        by_cases hzx : z = x
        · subst hzx
          rw [h5]
          simp [lookup_var]
        · obtain ⟨u, hu⟩ := lookup_bind_all_mem hbs z ((hc.2 z (fvE_sound _ hz)).resolve_left hzx)
          rw [lookup_append_of_ok hu]
          simp [lookup_var, hzx, hu]
      · cases hb
    obtain ⟨k, hk⟩ := key
    have hP' : (R.nameLets ds).program = R.program := hp.1
    refine builtTy_sound (P := R.program) (m := k) (bs := bs ++ cs) hO hRsp hTW (by simp [TotalFns, InputRead.program, htot])
      (fun E e T v => letTyped_sound hO hEC hRsp hTW n fs' (R.nameLets ds) hP' (hp.2.trans htot) h2 vs' h1 _ h3 k E e T v)
      _ _ _ _ _ hd hk

/-- Lets of expressions of the variables `X`, which are none of those that they bind, hold where their body does with the
values of the expressions. -/
theorem inLets_hold (hO : O.Sound) {P : Program} {X : List Id} {bs B : List Binding} {b : Expr}
    {n : Int} (hb : ftruth noGraph O P n (.Env [] B) b = .Ok true) : ∀ (ts : List (Id × Expr)),
    (∀ p ∈ ts, (∃ m v, lookup_var B p.1 = .Ok v ∧ feval noGraph O P m (.Env [] bs) p.2 = .Ok v) ∧
      (∀ z, occurs_free z p.2 = true → z ∈ X) ∧ p.1 ∉ X) →
    ∀ vars : List Binding, (∀ z ∈ X, lookup_var vars z = lookup_var bs z) →
      (∀ z, occurs_free z b = true → z ∈ ts.map Prod.fst ∨ lookup_var vars z = lookup_var B z) →
      ∃ n, ftruth noGraph O P n (.Env [] vars) (inLets ts b) = .Ok true
  | [], _, vars, _, hv => ⟨n, by
      rw [← hb]
      exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) _ [] _ _ fun z hz =>
        (hv z hz).resolve_left (by simp)⟩
  | p :: ts, hts, vars, hX, hv => by
    obtain ⟨⟨m, v, hl, hm⟩, hfv, hx⟩ := hts p (.head _)
    have hval : ∀ k, m ≤ k → feval noGraph O P k (.Env [] vars) p.2 = .Ok v := fun k hk => by
      rw [Inox.FLocal.feval_local (v2 := bs) (fun z hz => hX z (hfv z hz)) k]
      exact Inox.Bridge.val_le hO hk hm
    refine (Alike.let_body hO hval).truthOf _ (inLets_hold hO hb ts (fun q hq => hts q (.tail _ hq)) _
      (fun z hz => ?_) fun z hz => ?_)
    · have : z ≠ p.1 := fun e => hx (e ▸ hz)
      simp only [lookup_var, this, dite_false]
      exact hX z hz
    · by_cases he : z = p.1
      · subst he
        exact .inr (by simp only [lookup_var, dite_true]; exact hl.symm)
      · refine (hv z hz).imp (fun h => ?_) fun h => ?_
        · simpa [he] using h
        · simp only [lookup_var, he, dite_false]
          exact h

/-- What lets that hold say of their body: it holds in an environment that only gives their variables other values. -/
theorem inLets_body (hO : O.Sound) {P : Program} {b : Expr} : ∀ (ts : List (Id × Expr)) {n : Int}
    {vars : List Binding}, ftruth noGraph O P n (.Env [] vars) (inLets ts b) = .Ok true →
    ∃ vars', ftruth noGraph O P n (.Env [] vars') b = .Ok true ∧
      ∀ z, z ∉ ts.map Prod.fst → lookup_var vars' z = lookup_var vars z
  | [], _, vars, h => ⟨vars, h, fun _ _ => rfl⟩
  | p :: ts, n, vars, h => by
    obtain ⟨w, -, h⟩ := ftruth_let hO Inox.FLocal.asmC_local h
    obtain ⟨vars', h1, h2⟩ := inLets_body hO ts h
    refine ⟨vars', h1, fun z hz => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    rw [h2 z hz.2]
    simp only [lookup_var, hz.1, dite_false]

/-- The values of an expression of `typedAt` in the solutions of the input are of the type. -/
theorem typedAt_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} {T : Ty} (he : typedAt R e T = true) {m : Int} {v : Value}
    (hm : feval noGraph O R.program m (.Env [] bs) e = .Ok v) : TCV O R.program T v := by
  simp only [typedAt, Bool.and_eq_true] at he
  obtain ⟨hv, ht⟩ := he
  split at ht
  rotate_left
  · cases ht
  next U hU₀ =>
  simp only [Bool.and_eq_true] at ht
  obtain ⟨ht, hp⟩ := ht
  obtain ⟨gt, hgt, hA, hin⟩ := lamGtU_ext (instsOf_ok hO hTW) e
  have hU := tcE_mono hA _ _ _ hU₀
  replace hp := lamsPure_mono (P := R.program) hA hU₀ hp
  rw [← Inox.Lowered.tyEq_eq _ _ _ ht]
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hv
  have hGT := gtOk_of_instances_ok hgt
  have : CollsOk (.admitted O R.program) (O.withAnswers O.answer) R.program :=
    KeepsAdmitted.collsWith hTW.consistentC
  exact eval_with_tcva hO O.answer hGT hU (KeepsAdmitted.lamsOk hO hGT hp) hV hB
    tyAgree_nil (.inr tysOk_nil) (n := m) (tys := []) (by
      rw [eval_with_answer]; exact Inox.Truth.feval_sound_guarded hO hTW hm)

/-- An expression of `valuedAt` has a value of the type in the solutions of the input. -/
theorem valuedAt_ok (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingFull R.program) {vs : List Value}
    (h : InputSolution O R vs) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {t : Expr} {T : Ty}
    (ht : valuedAt R t T = true) :
    (∀ z, occurs_free z t = true → z ∈ R.vars.map Prod.fst) ∧
      ∃ v m, feval noGraph O R.program m (.Env [] bs) t = .Ok v ∧ TCV O R.program T v := by
  rcases Bool.or_eq_true _ _ ▸ ht with ht | ht
  · exact sideVal_ok hO hRsp hTW h hbs ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at ht
  obtain ⟨⟨htc, hfv⟩, ht⟩ := ht
  have hfv : ∀ z, occurs_free z t = true → z ∈ R.vars.map Prod.fst := fun z hz => by
    simpa using List.all_eq_true.mp hfv z (fvE_sound _ hz)
  refine ⟨hfv, ?_⟩
  extract_lets ds ts t' e e' base ss at ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hds, hs⟩, hf1⟩, hf2⟩, hf3⟩, hfix, hst⟩ := ht
  have := Follow.asmsSim_of_fixed hfix
  obtain ⟨vs', cs, hsol, hI, hbs', hL⟩ := inputSolution_nameLetsBy hO hEC hRsp ds hTW
    (letTyped_sound hO hEC hRsp hTW 100 []) h hds hbs
  have hP : (R.nameLets ds).program = R.program := (nameLets_program ds R).1
  have : KeepsAdmitted O (R.nameLets ds).program := hP ▸ inferInstance
  obtain ⟨-, w, m, hw, hwT⟩ := sideVal_ok hO hRsp (hP ▸ hTW) hsol hbs' hs
  rw [hP] at hw hwT
  -- the lets hold
  have hb : ∃ n, ftruth noGraph O R.program n (.Env [] (bs ++ cs)) (.Let "value$" t' (.BooleanLiteral true)) = .Ok true :=
    (Alike.let_body hO fun k hk => Inox.Bridge.val_le hO hk hw).truthOf _ ⟨0, by simp [ftruthA, fevalA]⟩
  obtain ⟨n, hb⟩ := hb
  have hagree : ∀ z ∈ R.vars.map Prod.fst, lookup_var (bs ++ cs) z = lookup_var bs z := fun z hz => by
    obtain ⟨v, hv⟩ := lookup_bind_all_mem hbs z hz
    rw [hv, lookup_append_of_ok hv]
  obtain ⟨n1, h1⟩ := inLets_hold (X := R.vars.map Prod.fst) (bs := bs) hO hb ts (fun p hp => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      have hfd : ∀ z, occurs_free z d.e = true → z ∈ R.vars.map Prod.fst := fun z hz => by
        simpa using List.all_eq_true.mp (List.all_eq_true.mp hf1 d hd) z (fvE_sound _ hz)
      refine ⟨?_, hfd, ?_⟩
      · obtain ⟨m, v, h1, h2⟩ := hL d hd []
        rw [List.append_nil] at h1 h2
        exact ⟨m, v, h1, by rw [← h2]; exact Inox.FLocal.feval_local (fun z hz => (hagree z (hfd z hz)).symm) m⟩
      · have := List.all_eq_true.mp hf2 d hd
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        simpa using this.1) bs (fun _ _ => rfl) fun z hz => by
      have hz : occurs_free z t' = true := by
        simp only [occurs_free, Bool.or_false, Bool.and_false] at hz; simpa using hz
      have := List.all_eq_true.mp hf3 z (fvE_sound _ hz)
      rcases List.mem_append.mp (List.contains_iff_mem.mp this) with hz | hz
      · exact .inr (hagree z hz).symm
      · refine .inl ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
        exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
  -- and also with the lambdas in place
  have hs := h
  obtain ⟨hvs, bs', hbs2, -⟩ := hs
  rw [hbs] at hbs2; cases hbs2
  rw [bindsOf_eq hbs] at hvs
  have hr : Inox.Closures.RefinesH O R.program (CtxH O R.program R.ctx) R.varFacts e
      (stepsPartialXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.varFacts ss e) :=
    stepsPartialXC_refines (P := R.program) hO hTW hRsp rfl
      (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
      (fun h => by simp [InputRead.program, Inox.Closures.funEq, h])
      (fun h => by simp [InputRead.program, h, partialFns]) (stepGt_sub hO hTW)
      (stepEv_refines hO hEC hRsp R hTW InterpsOk.noOpaque InterpsOk.consts (stepGt_sub hO hTW)) R.ctx R.varFacts _ e
  obtain ⟨k, hk⟩ := hr _ _ _ (varFacts_hold (E := fun _ => bs) hO hTW hvs hbs _)
    (ctx_hold (E := fun _ => bs) hO hTW hvs hbs) h1
  rw [exprBeq_eq _ _ hst] at hk
  obtain ⟨vars, h3, h4⟩ := inLets_body hO ts hk
  obtain ⟨v, hv, -⟩ := ftruth_let hO Inox.FLocal.asmC_local h3
  have hv : feval noGraph O R.program k (.Env [] bs) t = .Ok v := by
    rw [← hv]
    refine Inox.FLocal.feval_local (fun z hz => (h4 z fun hm => ?_).symm) k
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    have := List.all_eq_true.mp hf2 d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [this.2] at hz
    cases hz
  exact ⟨v, k, hv, typedAt_ok hO hTW h hbs htc hv⟩

/-- Every solution of `R` extends to one of the input where a variable names a let of `nameLetCheck`: the
variable has the value that the let binds to it. -/
theorem inputSolution_nameLet (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [hI : InterpsOk O R] (hTW : O.TypingFull R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLet}
    (hd : nameLetCheck R d = true) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∃ v cs, InputSolution O (R.nameLet d) (vs ++ [v]) ∧
      bind_all ((R.nameLet d).vars.map Prod.fst) (vs ++ [v]) = .Ok (bs ++ cs) ∧
      ∀ cs', LetAt O R.program (bs ++ cs ++ cs') (d.x, d.e) :=
  inputSolution_nameLetBy hO hEC hRsp hTW h hd hbs (fun hf hE _ m hv ht E =>
    fnTypedBy_ok hO hRsp hTW hf hE
      (fun htot E e T _ => letTyped_sound hO hEC hRsp hTW 100 [] R rfl htot hI vs h bs hbs m E e T _) hv ht E)
    (valuedAt_ok hO hEC hRsp hTW h hbs)

theorem nameLets_interps (is : List Interpretation) : ∀ (ds : List NamedLet) (R : InputRead),
    InputRead.nameLets { R with interps := is } ds = { R.nameLets ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => nameLets_interps is ds (R.nameLet d)

theorem letLeaf_interps (R : InputRead) (is : List Interpretation) : letLeaf { R with interps := is } = letLeaf R := by
  funext e T
  unfold letLeaf
  simp only [namedTyOk_interps]
  rfl

theorem nameLetsBy_interps (is : List Interpretation) {L : InputRead → Expr → Ty → Bool}
    (hL : ∀ R, L { R with interps := is } = L R) : ∀ (ds : List NamedLet) (R : InputRead),
    nameLetsBy L { R with interps := is } ds = nameLetsBy L R ds
  | [], _ => rfl
  | d :: ds, R => by
    simp only [nameLetsBy]
    rw [← nameLetsBy_interps is hL ds (R.nameLet d), hL]
    rfl

theorem letTyped_interps (is : List Interpretation) : ∀ (n : Nat) (fs : List Id) (R : InputRead),
    letTyped n fs { R with interps := is } = letTyped n fs R
  | 0, _, R => letLeaf_interps R is
  | n + 1, fs, R => by
    funext e T
    have h1 : bodyOver { R with interps := is } fs e = bodyOver R fs e := rfl
    simp only [letTyped, letLeaf_interps, h1]
    refine congrArg (letLeaf R e T || ·) ?_
    split
    · next fs' ds b _ =>
      rw [nameLetsBy_interps is (letTyped_interps is n fs), nameLets_interps, letTyped_interps is n]
      rfl
    · rfl

theorem valuedAt_interps (R : InputRead) (is : List Interpretation) :
    valuedAt { R with interps := is } = valuedAt R := by
  funext t T
  have h1 : lamArgLets { R with interps := is } t = lamArgLets R t := rfl
  have h2 : ∀ ds, nameLetsBy (letTyped 100 []) { R with interps := is } ds = nameLetsBy (letTyped 100 []) R ds :=
    fun ds => nameLetsBy_interps is (letTyped_interps is 100 []) ds R
  have h3 : ∀ ds, InputRead.nameLets { R with interps := is } ds = { R.nameLets ds with interps := is } :=
    fun ds => nameLets_interps is ds R
  unfold valuedAt
  simp only [h1, h2, h3]
  generalize letTyped 100 [] = L
  rfl

theorem nameLetCheck_interps (R : InputRead) (is : List Interpretation) (d : NamedLet) :
    nameLetCheck { R with interps := is } d = nameLetCheck R d := by
  unfold nameLetCheck fnLetTyped
  rw [letTyped_interps, valuedAt_interps]
  generalize letTyped 100 [] R = L
  generalize valuedAt R = V
  rfl

theorem nameLetsCheck_interps (is : List Interpretation) : ∀ (ds : List NamedLet) (R : InputRead),
    nameLetsCheck { R with interps := is } ds = nameLetsCheck R ds
  | [], _ => rfl
  | d :: ds, R => by
    simp only [nameLetsCheck, nameLetCheck_interps]
    rw [← nameLetsCheck_interps is ds (R.nameLet d)]
    rfl

theorem nameLets_len : ∀ (ds : List NamedLet) (R : InputRead),
    R.vars.length ≤ (R.nameLets ds).vars.length
  | [], _ => le_rfl
  | d :: ds, R => (show R.vars.length ≤ (R.nameLet d).vars.length by
      simp [InputRead.nameLet, InputRead.addVars]).trans (nameLets_len ds (R.nameLet d))

/-- `R` has no solution, whatever the interpretations of its uninterpreted functions, where the input
with variables in the place of the lets of `nameLetsCheck` has none whose variables of `fnLets` have the values of
their expressions, as those of `ls` do. The function values of the first `n`
variables of `R` are of `CallsTyped`. -/
theorem no_solution_nameLets (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P) {n : Nat}
    {Qv : List Interpretation → Prop} :
    ∀ (ds : List NamedLet) {R : InputRead} {ls : List (Id × Expr)}, nameLetsCheck R ds = true → n ≤ R.vars.length →
      (∀ (is : List Interpretation), InterpsOk O { R.nameLets ds with interps := is } →
        KeepsAdmitted O ({ R.nameLets ds with interps := is } : InputRead).program → Qv is →
        ∀ vs, InputRead.CallsTyped O { R.nameLets ds with interps := is } n
            (InputRead.bindsOf { R.nameLets ds with interps := is } vs) →
          (∀ bs, bind_all ((R.nameLets ds).vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ ls ++ fnLets ds,
            LetAt O ({ R.nameLets ds with interps := is } : InputRead).program (bs ++ cs) p) →
          ¬ InputSolution O { R.nameLets ds with interps := is } vs) →
      ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
        KeepsAdmitted O ({ R with interps := is } : InputRead).program → Qv is →
        ∀ vs, InputRead.CallsTyped O { R with interps := is } n
            (InputRead.bindsOf { R with interps := is } vs) →
          (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ ls,
            LetAt O ({ R with interps := is } : InputRead).program (bs ++ cs) p) →
          ¬ InputSolution O { R with interps := is } vs
  | [], _, ls, _, _, h => fun is hit hKA hq vs hcalls hls =>
    h is hit hKA hq vs hcalls fun bs hbs cs p hp => hls bs hbs cs p (by
      simpa only [fnLets, List.filter_nil, List.map_nil, List.append_nil] using hp)
  | d :: ds, R, ls, hd, hn, h => fun is hit hKA hq vs hcalls hls hs => by
    simp only [nameLetsCheck, Bool.and_eq_true] at hd
    obtain ⟨-, bs, hbs, -⟩ := id hs
    obtain ⟨v, cs, hv, hbs', hlet⟩ := inputSolution_nameLet hO hEC hRsp (R := { R with interps := is }) (hTW _) hs
      (d := d) (by rw [nameLetCheck_interps]; exact hd.1) hbs
    have hvars : (R.nameLet d).vars = R.vars ++ [(d.x, d.T)] := rfl
    refine no_solution_nameLets hO hEC hRsp hTW ds (R := R.nameLet d) (ls := ls ++ fnLets [d]) hd.2
      (by rw [hvars, List.length_append]; omega) (fun is hit hKA hq vs hc hl => h is hit hKA hq vs hc fun bs hb cs p hp =>
        hl bs hb cs p (by rwa [List.append_assoc, ← fnLets_cons]))
      is ⟨hit.typed, hit.fit, hit.noOpaque, hit.lams, hit.consts⟩ hKA hq _ ?_ (fun bs2 hbs2 cs2 p hp => ?_) hv
    swap
    · rw [show bs2 = bs ++ cs from (Result.Ok.inj (hbs'.symm.trans hbs2)).symm]
      rcases List.mem_append.mp hp with hp | hp
      · rw [List.append_assoc]; exact hls bs hbs _ p hp
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hp
        obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hd').1
        exact hlet cs2
    rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    rw [show InputRead.bindsOf { R.nameLet d with interps := is } (vs ++ [v]) = bs ++ cs from bindsOf_eq hbs']
    refine callsTyped_vars (R := { R with interps := is }) rfl rfl rfl rfl rfl ?_ hbs hcalls
    show (R.nameLet d).vars.take n = R.vars.take n
    rw [hvars, List.take_append_of_le_length hn]

end

end Inox.Joined
