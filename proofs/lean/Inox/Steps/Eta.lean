/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# `eta` at any type arguments

The construction `C(e.f1, …, e.fn)` of the fields of `e`, in their order, is `e` wherever `e` is a
construction of `C` at the same type arguments. `Simplified.etaCheck` takes this step for a variable
whose type has no type arguments. Here, `e` is any expression, and the check tells from the code
that each of its values is such a construction (`builtE`): from the constructions in its branches,
from the lets, the types and the kinds of its variables, and from the bodies of the functions that
it calls, at their type arguments. The type arguments are compared after the types that the type
parameters have there (`Fact.tyArgs`), so that the step is also taken in a function of type
parameters. The step keeps the value (`etaE_refines`), also of a sort with an invariant, which the
value satisfies, and it keeps the failures where the sort has none (`etaE_equiv`).
-/

namespace Inox.Steps.Eta

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The type without the refinements around it. -/
def unrefined : Ty → Ty
  | .RefinementType _ T _ => unrefined T
  | T => T

/-- The types of the type parameters that the facts give. -/
def typesOf : List Fact → List (Id × Ty)
  | [] => []
  | .tyArgs Θ :: _ => Θ
  | _ :: Fs => typesOf Fs

/-- What the type arguments `tps` are where the facts `Fs` hold, if these tell. -/
def argsAt (Fs : List Fact) (tps : List Ty) : Option (List Ty) :=
  if boundTys (typesOf Fs) tps then some (tysAt (typesOf Fs) tps) else none

/-- Whether the values of the type `T` are constructions of `c` with `m` fields, at the erased type
arguments `E`: the type is of the sort of `c`, which has no other
constructor. -/
def builtTy (cs : List Constructor) (c : Id) (E : List Ty) (m : Nat) (T : Ty) : Bool :=
  match unrefined T with
  | .ADTType s tps' =>
    tysBeq (erase_all tps') E && cs.all fun
      | .Constructor d s' fs => s' != s || (d == c && fs.length == m)
  | _ => false

/-- Whether the values of the kind `k` are constructions of `c` with `m` fields, at the erased type
arguments `E`. -/
def builtK (cs : List Constructor) (K : KindTab) (c : Id) (E : List Ty) (m : Nat) : LK → Bool
  | .data s =>
    tysBeq (K.targs s) E && cs.all fun
      | .Constructor d _ _ =>
        match K.kinds d (K.targs s) with
        | some (s', ks) => s' != s || (d == c && ks.length == m)
        | none => true
  | _ => false

/-- The calls of a function that are assumed to give constructions: those at the given type
arguments, if any are, whose arguments are constructions where the list says so. -/
abbrev Calls := Id × Option (List Ty) × List Bool

/-- Whether the arguments that `M` asks for are among those of `M'`. -/
def maskLe : List Bool → List Bool → Bool
  | [], _ => true
  | a :: M, [] => !a && maskLe M []
  | a :: M, b :: M' => (!a || b) && maskLe M M'

/-- Whether the call of `f` at the type arguments `θ`, of arguments that are constructions where `M`
says so, is one of `B`. -/
def isCall (f : Id) (θ : Option (List Ty)) (M : List Bool) (B : Calls) : Bool :=
  B.1 == f && maskLe B.2.2 M && match B.2.1, θ with
    | none, _ => true
    | some θ1, some θ => tysBeq θ1 θ
    | _, _ => false

/-- Whether each value of `e` is a construction of `c` with `m` fields at the erased type arguments
`E`, where the facts `Fs` hold and those of the variables `V` are, as told from the code: from the
bodies of the functions `fns` also, where the calls `B` give such constructions, `n` deep. -/
def builtE (fns : List FunDef) (cs : List Constructor) (c : Id) (E : List Ty) (m : Nat) :
    Nat → List Calls → List (Id × Bool) → List Fact → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, B, V, Fs, e =>
    match e with
    | .ADT d tps' es => d == c && es.length == m && (argsAt Fs tps').any fun θ => tysBeq (erase_all θ) E
    | .IfExpr _ a b => builtE fns cs c E m n B V Fs a && builtE fns cs c E m n B V Fs b
    | .Let x v b => builtE fns cs c E m n B ((x, false) :: V) (letFacts Fs x v) b
    | .Assume _ b | .PropAssume _ b => builtE fns cs c E m n B V Fs b
    | .Variable x => V.lookup x == some true || Fs.any fun
      | .binds y v => y == x && builtE fns cs c E m n B V Fs v
      | .typed y T => y == x && builtTy cs c E m T
      | .kinded K xs => (xs.lookup x).any (builtK cs K c E m)
      | _ => false
    | .FunctionInvocation f θ es =>
      let M := es.map fun
        | .Variable x => builtE fns cs c E m n B V Fs (.Variable x)
        | .ADT d θ as => builtE fns cs c E m n B V Fs (.ADT d θ as)
        | _ => false
      B.any (isCall f (argsAt Fs θ) M) ||
      match lookup_fun fns f with
      | .Ok (.FunDef _ tparams params _ _ body) =>
        builtE fns cs c E m n ((f, argsAt Fs θ, M) :: B) (params.zip M)
          [.tyArgs (((argsAt Fs θ).map (tparams.zip ·)).getD [])] body
      | _ => false
    | _ => false

/-- The value `v` is a construction of `c` with `m` fields at the erased type arguments `E`. -/
def Built (c : Id) (E : List Ty) (m : Nat) (v : Value) : Prop :=
  ∃ vs, v = .ADTV c E vs ∧ vs.length = m

/-- The values `vs` are such constructions where `M` says so. -/
def MaskOk (c : Id) (E : List Ty) (m : Nat) : List Bool → List Value → Prop
  | b :: M, v :: vs => (b = true → Built c E m v) ∧ MaskOk c E m M vs
  | _, _ => True

theorem MaskOk.le {c : Id} {E : List Ty} {m : Nat} : ∀ {M M' : List Bool} {vs : List Value},
    maskLe M M' = true → MaskOk c E m M' vs → MaskOk c E m M vs
  | [], _, _, _, _ => by simp [MaskOk]
  | _ :: _, _, [], _, _ => by simp [MaskOk]
  | a :: M, [], v :: vs, h, _ => by
    simp only [maskLe, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun ha => (by rw [h.1] at ha; cases ha), MaskOk.le h.2 (by simp [MaskOk])⟩
  | a :: M, b :: M', v :: vs, h, hv => by
    simp only [maskLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun ha => hv.1 (h.1.resolve_left (by simp [ha])), MaskOk.le h.2 hv.2⟩

theorem MaskOk.bind {c : Id} {E : List Ty} {m : Nat} : ∀ {ids : List Id} {M : List Bool}
    {vs : List Value} {bs : List Binding}, MaskOk c E m M vs → bind_all ids vs = .Ok bs →
      ∀ x, (ids.zip M).lookup x = some true → ∀ w, lookup_var bs x = .Ok w → Built c E m w
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, hb, _, _ => by simp [bind_all] at hb
  | y :: ids, b :: M, v :: vs, bs, hm, hb, x, h => by
    rw [bind_all] at hb
    split at hb
    · next bs' hb' =>
      cases hb
      intro w hw
      rw [List.zip_cons_cons, List.lookup_cons] at h
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, Option.some.injEq] at h
        simp only [lookup_var, dite_eq_ite, ite_true, Result.Ok.injEq] at hw
        exact hw ▸ hm.1 h
      · rw [show (x == y) = false by simp [hxy]] at h
        simp only [lookup_var, hxy, dite_false] at hw
        exact MaskOk.bind hm.2 hb' x h w hw
    · cases hb
    · cases hb

section
variable {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor} {c : Id} {E : List Ty}
  {m : Nat}

theorem ofTys_len {ss : List ADTSort} : ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
    vs.length = fs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [ofTys_len h]

theorem substParams_len (σ : List (Id × Ty)) : ∀ fs, (substParams σ fs).length = fs.length
  | [] => rfl
  | .Param _ _ :: fs => by simp [substParams, substParams_len σ fs]

theorem ofTy_unrefined {ss : List ADTSort} : ∀ {T : Ty} {v : Value}, OfTy cs ss T v →
    OfTy cs ss (unrefined T) v
  | _, _, .refine h => by rw [unrefined]; exact ofTy_unrefined h
  | _, _, h@(.int _) | _, _, h@(.bool _) | _, _, h@(.real _) | _, _, h@(.bv _)
  | _, _, h@(.char _) | _, _, h@.unit | _, _, h@(.str _) | _, _, h@(.fp _ _ _) | _, _, h@(.rm _)
  | _, _, h@(.tuple ..) | _, _, h@(.adt ..) | _, _, h@(.tparam ..) | _, _, h@.fn | _, _, h@.pi | _, _, h@.prop => h
  | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h | .SigmaType _ _, _, h => h

theorem typesOf_ok {n : Int} {env : Env} : ∀ {Fs : List Fact},
    (∀ f ∈ Fs, f.Holds (A := As) O P n env) → TyOk O (typesOf Fs) env
  | [], _ => tyOk_nil O env
  | f :: Fs, h => by
    have ih := typesOf_ok fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hf := h f List.mem_cons_self
    cases f <;> first | exact ih | exact hf

theorem argsAt_ok (hO : O.Sound) {n : Int} {env : Env} {Fs : List Fact} {tps θ : List Ty}
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O P n env) (h : argsAt Fs tps = some θ) :
    O.resolve_all (env_types env) tps = θ := by
  unfold argsAt at h
  split at h
  · next hb => cases h; exact resolve_tysAt hO (typesOf_ok hF) hb
  · cases h

theorem builtTy_ok {ss : List ADTSort} {T : Ty}
    (h : builtTy cs c E m T = true) {v : Value} (hv : OfTy cs ss T v) : Built c E m v := by
  unfold builtTy at h
  have hv := ofTy_unrefined hv
  split at h
  · next s tps' hT =>
    rw [hT] at hv
    simp only [Bool.and_eq_true] at h
    cases hv with
    | @adt d _ _ fs vs _ _ _ hl hs hln hvs vtps he =>
      have hm := List.all_eq_true.mp h.2 _ (lookup_ctor_mem hl).1
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hm⟩ := hm
      refine ⟨vs, ?_, by rw [ofTys_len hvs, substParams_len]; exact hm⟩
      rw [← he, tysBeq_eq _ _ h.1]
  · cases h

theorem has_tuple_len {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → vs.length = ks.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by cases h with | tupleCons _ hr => simp [has_tuple_len hr]

theorem builtK_ok {K : KindTab} {Cd : Vals} {k : LK}
    (hK : ∀ c s tps ks, K.kinds c tps = some (s, ks) → K.targs s = tps ∧
      ∃ s' fs, lookup_ctor cs c = .Ok (.Constructor c s' fs))
    (h : builtK cs K c E m k = true) {v : Value} (hv : Has K.kinds Cd k v) : Built c E m v := by
  unfold builtK at h
  split at h
  · next s =>
    simp only [Bool.and_eq_true] at h
    cases hv with
    | @data _ d tps' ks vs hk hvs hd =>
      obtain ⟨ht, s', fs, hl⟩ := hK _ _ _ _ hk
      have hm := List.all_eq_true.mp h.2 _ (lookup_ctor_mem hl).1
      simp only [ht, hk, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hm⟩ := hm
      refine ⟨vs, ?_, by rw [has_tuple_len hvs]; exact hm⟩
      rw [← tysBeq_eq _ _ h.1, ht]
  · cases h

theorem list_len {fuel : Int} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    feval_listA As noGraph O P fuel env es = .Ok vs → vs.length = es.length
  | [], _, h => by rw [feval_listA] at h; cases h; rfl
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · next hr => cases h; simp [list_len hr]
      · cases h
      · cases h
    · cases h
    · cases h

/-- The calls `B` give constructions, with the fuel `n` at most. -/
def CallsOk (As : Asm) (O : Oracle) (P : Program) (c : Id) (E : List Ty) (m : Nat) (n : Int)
    (B : Calls) : Prop :=
  ∀ j, j ≤ n → ∀ θ tenv vs v, (∀ θ', B.2.1 = some θ' → O.resolve_all tenv θ = θ') →
    MaskOk c E m B.2.2 vs → fcallA As noGraph O P j B.1 θ tenv vs = .Ok v → Built c E m v

theorem maskOk_list {fuel : Int} {env : Env} (f : Expr → Bool) : ∀ {es : List Expr} {vs : List Value},
    (∀ e ∈ es, f e = true → ∀ v, fevalA As noGraph O P fuel env e = .Ok v → Built c E m v) →
      feval_listA As noGraph O P fuel env es = .Ok vs → MaskOk c E m (es.map f) vs
  | [], _, _, _ => by simp [MaskOk]
  | e :: es, vs, h, hv => by
    rw [feval_listA] at hv
    split at hv
    · next v hv1 =>
      split at hv
      · next vs hvs =>
        cases hv
        exact ⟨fun he => h e List.mem_cons_self he v hv1,
          maskOk_list f (fun a ha => h a (List.mem_cons_of_mem _ ha)) hvs⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv

theorem builtE_ok (hO : O.Sound) (hA : Inox.FLocal.ALocal As) {fns : List FunDef} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) :
    ∀ (n : Nat) (B : List Calls) (V : List (Id × Bool)) (Fs : List Fact) (e : Expr),
      builtE fns cs c E m n B V Fs e = true →
      ∀ (fuel : Int), (∀ b ∈ B, CallsOk As O P c E m fuel b) →
      ∀ (env : Env) (v : Value), (∀ f ∈ Fs, f.Holds (A := As) O P fuel env) →
        (∀ x, V.lookup x = some true → ∀ w, lookup_var (env_vars env) x = .Ok w → Built c E m w) →
        fevalA As noGraph O P fuel env e = .Ok v → Built c E m v
  | 0, _, _, _, _, h => by simp [builtE] at h
  | n + 1, B, V, Fs, e, h => by
    have ih := builtE_ok hO hA hP n
    intro fuel hB env v hF hV hv
    unfold builtE at h
    split at h
    · next d tps' es =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
      obtain ⟨⟨rfl, hl⟩, θ, ht, hE⟩ := h
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        refine ⟨vs, ?_, (list_len hvs).trans hl⟩
        rw [fconstruct_ok hv, argsAt_ok hO hF ht, tysBeq_eq _ _ hE]
      · cases hv
      · cases hv
    · simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ _ _ _ h.1 fuel hB env v hF hV hv
        · exact ih _ _ _ _ h.2 fuel hB env v hF hV hv
      · cases hv
      · cases hv
    · next x a b =>
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        refine ih _ _ _ _ h fuel hB _ v (letFacts_hold hA hw hF) (fun y hy u hu => ?_) hv
        rw [List.lookup_cons] at hy
        by_cases hxy : y = x
        · subst hxy; simp at hy
        · rw [show (y == x) = false by simp [hxy]] at hy
          cases env
          simp only [env_bind, env_vars, lookup_var, hxy, dite_false] at hu
          exact hV y hy u hu
      · cases hv
      · cases hv
    · rw [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ _ _ _ h fuel hB env v hF hV hv
        · cases hv
      · cases hv
      · cases hv
    · exact ih _ _ _ _ h fuel hB env v hF hV (Inox.FMono.feval_propAssume_body hv)
    · next x =>
      rw [fevalA] at hv
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact hV x (beq_iff_eq.mp h) v hv
      obtain ⟨f, hf, hq⟩ := List.any_eq_true.mp h
      clear h
      have hf := hF f hf
      cases f <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
      case binds y a =>
        obtain ⟨rfl, hq⟩ := hq
        obtain ⟨w, hw, ha⟩ := hf
        rw [hv] at hw
        cases hw
        exact ih _ _ _ _ hq fuel hB env v hF hV ha
      case typed y T =>
        obtain ⟨rfl, hq⟩ := hq
        obtain ⟨w, hw, ha⟩ := hf
        rw [hv] at hw
        cases hw
        subst hP
        exact builtTy_ok hq ha
      case kinded K xs =>
        obtain ⟨k, hk, hq⟩ := Option.any_eq_true _ _ |>.mp hq
        obtain ⟨Cd, hxs, -, hK⟩ := hf
        obtain ⟨w, hw, ha⟩ := hxs _ (Inox.Simplified.mem_of_lookup hk)
        rw [hv] at hw
        cases hw
        subst hP
        exact builtK_ok hK hq ha
    · next f θ es =>
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        dsimp only at h
        generalize hM : List.map _ es = M at h
        have hMv : MaskOk c E m M vs := by
          subst hM
          refine maskOk_list _ (fun a _ ha w hw => ?_) hvs
          split at ha
          · exact ih _ _ _ _ ha fuel hB env w hF hV hw
          · exact ih _ _ _ _ ha fuel hB env w hF hV hw
          · cases ha
        rcases Bool.or_eq_true_iff.mp h with h | h
        · obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
          simp only [isCall, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨hf, hle⟩, ht⟩ := h
          refine hB b hb fuel (Int.le_refl _) θ _ vs v (fun θ' hθ => ?_) (hMv.le hle) (hf ▸ hv)
          rw [hθ] at ht
          split at ht
          · next h1 => cases h1
          · next h1 h2 =>
            cases h1
            rw [tysBeq_eq _ _ ht]
            exact argsAt_ok hO hF h2
          · cases ht
        · split at h
          · next g tparams params pts rt body hl =>
            -- the calls of the function, by induction on the fuel
            have key : ∀ (k : Nat) (i : Int), i.toNat ≤ k → i ≤ fuel →
                CallsOk As O P c E m i (f, argsAt Fs θ, M) := by
              intro k
              induction k with
              | zero =>
                intro i hi _ j hj θ tenv vs v _ _ h
                subst hP
                rw [fcallA] at h
                split at h
                · cases h
                · omega
              | succ k ihk =>
                intro i hi hif j hj θ1 tenv vs v ht hMv hcl
                subst hP
                rw [fcallA] at hcl
                split at hcl
                · cases hcl
                · next hpos =>
                  simp only [hl] at hcl
                  split at hcl
                  · next bs hbs =>
                    refine ih _ _ _ _ h (j - 1) (fun b hb => ?_)
                      (.Env (bind_types tparams θ1 tenv) bs) v (fun g hg => ?_) (hMv.bind hbs) hcl
                    · rcases List.mem_cons.mp hb with rfl | hb
                      · exact ihk (j - 1) (by omega) (by omega)
                      · exact fun l hl => hB b hb l (by omega)
                    · cases List.mem_singleton.mp hg
                      cases hθ : argsAt Fs θ with
                      | none => exact tyOk_nil O _
                      | some θ' => exact tyOk_bind hO (ht θ' hθ)
                  · cases hcl
                  · cases hcl
            refine key fuel.toNat fuel (Nat.le_refl _) (Int.le_refl _) fuel (Int.le_refl _) _ _ _ _
              (fun θ' hθ => argsAt_ok hO hF hθ) hMv hv
          · cases h
      · cases hv
      · cases hv
    · cases h

/-- Whether `e` selects the field `p` of `a`. -/
def isSelOf (a : Expr) (p : Param) (e : Expr) : Bool :=
  match e with
  | .ADTSelector a' f => f == fieldName p && exprEq 1000 a' a
  | _ => false

/-- Whether the sort `s` has no invariant. -/
def noInvAt (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ none _) => true
  | _ => false

/-- `eta`: the construction of the fields of `t'`, in their order, is `t'`, where each value of `t'`
is a construction of the same constructor at the same type arguments. If `part`, the sort has no
invariant. -/
def etaE (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .ADT c tps es =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s fs) =>
      (!part || noInvAt ss s) && !fs.isEmpty && decide (fs.map fieldName).Nodup &&
        es.length == fs.length && (es.zip fs).all (fun (e, p) => isSelOf t' p e) &&
        (argsAt Fs tps).any fun θ => builtE fns cs c (erase_all θ) fs.length 100 [] [] Fs t'
    | _ => false
  | _ => false

/-- The fields of a construction, selected in their order, are its arguments. -/
theorem sels_list {fuel : Int} {env : Env} {a : Expr} {all : List Param} {vs0 : List Value}
    {ts : List Ty} {s : Id} (hP : ctorsOf P = cs) (hl : lookup_ctor cs c = .Ok (.Constructor c s all))
    (ha : fevalA As noGraph O P fuel env a = .Ok (.ADTV c ts vs0)) :
    ∀ (es : List Expr) (fs : List Param) (vs : List Value), es.length = fs.length →
      vs.length = fs.length → ((es.zip fs).all fun (e, p) => isSelOf a p e) = true →
      (fs.map fieldName).Nodup →
      (∀ x, x ∈ fs.map fieldName → select_field all vs0 x = select_field fs vs x) →
      feval_listA As noGraph O P fuel env es = .Ok vs
  | [], [], [], _, _, _, _, _ => by rw [feval_listA]
  | [], [], _ :: _, _, h, _, _, _ => by simp at h
  | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _, _ => by simp at h
  | e :: es, p :: fs, v :: vs, h1, h2, h3, h4, h5 => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h3
    simp only [List.map_cons, List.nodup_cons] at h4
    have ht := sels_list hP hl ha es fs vs (by simpa using h1) (by simpa using h2) h3.2 h4.2
      fun x hx => by
        rw [h5 x (List.mem_cons_of_mem _ hx)]
        obtain ⟨f, T⟩ := p
        rw [select_field, dite_eq_right]
        rintro rfl; exact h4.1 hx
    have he : fevalA As noGraph O P fuel env e = .Ok v := by
      have hs := h3.1
      unfold isSelOf at hs
      split at hs
      · next a' f =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨rfl, hs⟩ := hs
        rw [exprEq_eq _ _ _ hs, fevalA, ha]
        obtain ⟨f, T⟩ := p
        have : select_field all vs0 f = .Ok v :=
          (h5 f List.mem_cons_self).trans (by simp [select_field])
        cases P
        simp only [ctorsOf] at hP
        subst hP
        simp only [fieldName]
        simp only [hl, this]
      · cases hs
    rw [feval_listA, he]
    simp only [ht]

theorem etaE_both (hO : O.Sound) (hA : Inox.FLocal.ALocal As) {fns : List FunDef} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {part : Bool} {Fs : List Fact} {t t' : Expr}
    (h : etaE fns cs ss part Fs t t' = true) :
    Refines (A := As) O P Fs t t' ∧ (part = true → Equiv (A := As) O P Fs t t') := by
  unfold etaE at h
  split at h
  swap
  · cases h
  next c tps es =>
  split at h
  swap
  · cases h
  next c0 s fs hl =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hi, hne⟩, hnd⟩, hln⟩, hs⟩, θ, ht, hb⟩ := h
  obtain ⟨-, s1, fs1, hc0⟩ := lookup_ctor_mem hl
  cases hc0
  -- where `t'` has a value, the arguments have those of its fields
  have key : ∀ fuel env w, (∀ f ∈ Fs, f.Holds (A := As) O P fuel env) →
      fevalA As noGraph O P fuel env t' = .Ok w → ∃ vs,
        w = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs ∧
          feval_listA As noGraph O P fuel env es = .Ok vs := by
    intro fuel env w hF hw
    obtain ⟨vs, rfl, hvl⟩ := builtE_ok hO hA hP _ _ _ _ _ hb fuel (fun _ h => by cases h) env w hF
      (fun _ h => by simp at h) hw
    rw [argsAt_ok hO hF ht]
    exact ⟨vs, rfl, sels_list (by rw [hP]; rfl) hl hw es fs vs hln hvl hs hnd fun _ _ => rfl⟩
  -- the first argument has a value only where `t'` does
  obtain ⟨e0, es', he⟩ : ∃ e0 es', es = .ADTSelector t' e0 :: es' := by
    cases fs with
    | nil => simp at hne
    | cons p fs =>
      cases es with
      | nil => simp at hln
      | cons e es =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hs
        have hs := hs.1
        unfold isSelOf at hs
        split at hs
        · next a' f _ =>
          simp only [Bool.and_eq_true] at hs
          exact ⟨f, es, by rw [exprEq_eq _ _ _ hs.2]⟩
        · cases hs
  refine ⟨fun fuel env v hF hv => ?_, fun hp fuel env hF => ?_⟩
  · rw [fevalA] at hv
    cases hw : fevalA As noGraph O P fuel env t' with
    | Ok w =>
      obtain ⟨vs, rfl, hvs⟩ := key fuel env w hF hw
      simp only [hvs] at hv
      rw [fconstruct_ok hv]
    | Stuck => rw [he, feval_listA, fevalA, hw] at hv; cases hv
    | OutOfFuel => rw [he, feval_listA, fevalA, hw] at hv; cases hv
  · cases hw : fevalA As noGraph O P fuel env t' with
    | Ok w =>
      obtain ⟨vs, rfl, hvs⟩ := key fuel env w hF hw
      rw [fevalA]
      simp only [hvs]
      have hi := hi.resolve_left (by simp [hp])
      unfold noInvAt at hi
      subst hP
      rw [fconstructA]
      simp only [hl]
      split at hi
      · next hsrt => simp only [hsrt]
      · cases hi
    | Stuck => rw [fevalA, he, feval_listA, fevalA, hw]
    | OutOfFuel => rw [fevalA, he, feval_listA, fevalA, hw]

end

end Inox.Steps.Eta
