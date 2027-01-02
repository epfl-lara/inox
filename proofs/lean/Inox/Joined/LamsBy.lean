/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CheckedInv
public import Inox.Joined.HeldIn
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.EvalAdmitted
public import Inox.Lams
import all Inox.Semantics

@[expose] public section

/-!
# Evaluation makes closures of lambdas of a predicate

`Ask.lamsBy C` asks what the semantics asks (`Ask.admitted`), and that closures are of lambdas
`Lambda ps b` of which `C ps b` holds. Where `C` holds of the lambdas in the bodies of the lambdas
of which it holds, and of the lambdas in the bodies of the functions and of the interpretations of
the program (`LamIn`), evaluation keeps it, as it keeps what `Ask.admitted` asks: the instances
`EvalAdmits (.lamsBy C O P) P` and `CollsOk (.lamsBy C O P) O P` give `apply_tcv` and
`eval_with_tcva` of it. The values of type-checked closures whose closures at any depth, captured
values too (`HeldIn`), are of `C` are values of `TCVA (.lamsBy C O P)` (`tcva_lamsBy`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- What the semantics asks of the parts of the values (`Ask.admitted`), and that closures are of
lambdas of `C`. -/
def Ask.lamsBy (C : List Param → Expr → Prop) (O : Oracle) (P : Program) : Ask := fun T v =>
  Ask.admitted O P T v ∧ ∀ ps b e, v = .ClosureV ps b e → C ps b

section
variable {C : List Param → Expr → Prop} {O : Oracle} {P : Program}

theorem ibVarTy_filterBy (f : Id → Bool) : ∀ (Γ : List (Id × Ty)) (x : Id),
    ibVarTy (Γ.filter fun p => f p.1) x = if f x then ibVarTy Γ x else none
  | [], x => by simp [ibVarTy]
  | (y, U) :: Γ, x => by
    by_cases hxy : x = y
    · subst hxy
      by_cases hf : f x <;> simp [List.filter, hf, ibVarTy, ibVarTy_filterBy f Γ x]
    · by_cases hf : f y <;> simp [List.filter, hf, ibVarTy, hxy, ibVarTy_filterBy f Γ x]

theorem ibVarTy_filter_pos (f : Id → Bool) (Γ : List (Id × Ty)) {x : Id} (h : f x = true) :
    ibVarTy (Γ.filter fun p => f p.1) x = ibVarTy Γ x := by
  rw [ibVarTy_filterBy]; simp [h]

theorem ibVarTy_filter_some (f : Id → Bool) (Γ : List (Id × Ty)) {x : Id} {T : Ty}
    (h : ibVarTy (Γ.filter fun p => f p.1) x = some T) : f x = true ∧ ibVarTy Γ x = some T := by
  rw [ibVarTy_filterBy] at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem ibVarTy_zip_isSome {x : Id} : ∀ {ids : List Id} {Ts : List Ty}, mem_id x ids = true →
    ids.length = Ts.length → (ibVarTy (ids.zip Ts) x).isSome = true
  | [], _, h, _ => by simp [mem_id] at h
  | _ :: _, [], _, h => by simp at h
  | y :: ids, T :: Ts, h, hl => by
    simp only [mem_id, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [List.zip_cons_cons, ibVarTy]
    split
    · rfl
    · next hxy => exact ibVarTy_zip_isSome (h.resolve_left hxy) (by simpa using hl)

theorem length_erase_all' : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, length_erase_all' ts]

theorem length_param_types' : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simpa [param_ids, param_types] using length_param_types' ps

/-- The context of the free variables of the lambda types its body alike. -/
theorem ibVarTy_lam_filter {ps : List Param} {b : Expr} {Ts : List Ty} (hl : (param_ids ps).length = Ts.length)
    (Γ : List (Id × Ty)) {x : Id} (hx : occurs_free x b = true) :
    ibVarTy ((param_ids ps).zip Ts ++ Γ) x =
      ibVarTy ((param_ids ps).zip Ts ++ Γ.filter fun p => occurs_free p.1 (.Lambda ps b)) x := by
  rw [ibVarTy_append, ibVarTy_append, ibVarTy_filterBy (fun y => occurs_free y (.Lambda ps b))]
  split
  · rfl
  · next hf =>
    have hm : mem_id x (param_ids ps) = true := by
      cases h : mem_id x (param_ids ps) with
      | true => rfl
      | false => exact absurd (by simp [occurs_free, h, hx]) hf
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (ibVarTy_zip_isSome hm hl)
    rw [hT]; rfl

end

section
variable {C : List Param → Expr → Prop} {O : Oracle} {P : Program}

theorem lamsBy_admitted {T : Ty} {v : Value} (h : TCVA (.lamsBy C O P) P T v) : TCV O P T v :=
  tcva_mono (fun _ _ h => h.1) h

theorem lamsByL_admitted {Ts : List Ty} {vs : List Value} (h : TCVLA (.lamsBy C O P) P Ts vs) :
    TCVL O P Ts vs := tcvla_mono (fun _ _ h => h.1) h

/-- What `Ask.lamsBy` asks of a value that isn't a closure. -/
theorem lamsBy_of {T : Ty} {v : Value} (h : Ask.admitted O P T v) (hv : ∀ ps b e, v ≠ .ClosureV ps b e) :
    Ask.lamsBy C O P T v := ⟨h, fun ps b e e' => (hv ps b e e').elim⟩

/-- What `Ask.lamsBy` asks of closures. -/
theorem cloAsk_lamsBy {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env} :
    CloAsk (.lamsBy C O P) Ts U (.ClosureV ps b e) ↔ CloAsk (.admitted O P) Ts U (.ClosureV ps b e) ∧ C ps b := by
  refine ⟨fun h => ⟨h.imp (·.1) (·.1), h.elim (·.2 _ _ _ rfl) (·.2 _ _ _ rfl)⟩, fun ⟨h, hC⟩ => ?_⟩
  exact h.imp (fun h => ⟨h, fun _ _ _ e => by cases e; exact hC⟩) fun h => ⟨h, fun _ _ _ e => by cases e; exact hC⟩

mutual
/-- The values of type-checked closures whose closures are of `C` at any depth are of `TCVA (.lamsBy C)`. -/
theorem tcva_lamsBy (hO : O.SoundRest) : ∀ {T : Ty} {v : Value}, TCVA (.admitted O P) P T v → DeepBy C v →
    TCVA (.lamsBy C O P) P T v
  | _, _, .base h, _ => .base h
  | _, _, .tuple h, hd => .tuple (tcvla_lamsBy hO h fun x hx => hd.part (.tuple hx (.refl _)))
  | _, _, .adt (hA := h1) hF h heq hta, hd =>
    .adt (hA := ⟨lamsBy_of h1.out fun _ _ _ e => by cases e⟩) hF
      (tcvla_lamsBy hO h fun x hx => hd.part (.adt hx (.refl _))) heq hta
  | _, _, .prop (e := e) Γ hfv hbd hval, hd =>
    .prop (Γ.filter fun p => occurs_free p.1 e)
      (fun z hz => by rw [ibVarTy_filter_pos (fun y => occurs_free y e) Γ (fvE_complete e hz)]; exact hfv z hz)
      (fun x hx => by rw [ibVarTy_filter_pos (fun y => occurs_free y e) Γ hx]; exact hbd x hx)
      fun x T a hx ha => by
        obtain ⟨hf, hx⟩ := ibVarTy_filter_some (fun y => occurs_free y e) Γ hx
        exact tcva_lamsBy hO (hval x T a hx ha) (hd.part (.prop hf ha (.refl _)))
  | _, _, .set (hA := h1) h hok, hd =>
    .set (hA := ⟨lamsBy_of h1.out fun _ _ _ e => by cases e⟩)
      (tcvea_lamsBy hO h fun x hx => hd.part (.set hx (.refl _))) hok
  | _, _, .bag (hA := h1) h ht, hd =>
    .bag (hA := ⟨lamsBy_of h1.out fun _ _ _ e => by cases e⟩)
      (tcvba_lamsBy hO h fun x k hx => hd.part (.bag hx (.refl _))) ht
  | _, _, .map (hA := h1) h hdv hok, hd =>
    .map (hA := ⟨lamsBy_of h1.out fun _ _ _ e => by cases e⟩)
      (tcvma_lamsBy hO h (fun x w hx => hd.part (.mapKey hx (.refl _)))
        fun x w hx => hd.part (.mapValue hx (.refl _)))
      (tcva_lamsBy hO hdv (hd.part (.mapDefault (.refl _)))) hok
  | _, _, .refine h, hd => .refine (tcva_lamsBy hO h hd)
  | _, _, @TCVA.clo _ _ ps b _ _ GT hGT σ Γ _ hb' hbd hval hag h1, hd => by
    have hl : (param_ids ps).length = (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))).length := by
      rw [length_erase_all', List.length_map, length_param_types']
    exact .clo (hA := ⟨cloAsk_lamsBy.2 ⟨h1.out, hd ps b _ (.refl _)⟩⟩) GT hGT σ
      (Γ.filter fun p => occurs_free p.1 (.Lambda ps b))
      (by rw [← hb']; exact (tcE_free_congr hO fun x hx => (ibVarTy_lam_filter hl Γ hx).symm))
      (fun x hx => by
        rw [ibVarTy_filter_pos (fun y => occurs_free y (.Lambda ps b)) Γ hx]; exact hbd x hx)
      (fun x T a hx ha => by
        obtain ⟨hf, hx⟩ := ibVarTy_filter_some (fun y => occurs_free y (.Lambda ps b)) Γ hx
        exact tcva_lamsBy hO (hval x T a hx ha) (hd.part (.clo hf ha (.refl _)))) hag
theorem tcvla_lamsBy (hO : O.SoundRest) : ∀ {Ts : List Ty} {xs : List Value}, TCVLA (.admitted O P) P Ts xs →
    (∀ x ∈ xs, DeepBy C x) → TCVLA (.lamsBy C O P) P Ts xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hd => .cons (tcva_lamsBy hO h (hd _ (.head _)))
    (tcvla_lamsBy hO t fun x hx => hd x (.tail _ hx))
theorem tcvea_lamsBy (hO : O.SoundRest) : ∀ {T : Ty} {xs : List Value}, TCVEA (.admitted O P) P T xs →
    (∀ x ∈ xs, DeepBy C x) → TCVEA (.lamsBy C O P) P T xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hd => .cons (tcva_lamsBy hO h (hd _ (.head _)))
    (tcvea_lamsBy hO t fun x hx => hd x (.tail _ hx))
theorem tcvba_lamsBy (hO : O.SoundRest) : ∀ {T : Ty} {xs : List BagEntry}, TCVBA (.admitted O P) P T xs →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → DeepBy C x) → TCVBA (.lamsBy C O P) P T xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hd => .cons (tcva_lamsBy hO h (hd _ _ (.head _)))
    (tcvba_lamsBy hO t fun x k hx => hd x k (.tail _ hx))
theorem tcvma_lamsBy (hO : O.SoundRest) : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA (.admitted O P) P K V xs →
    (∀ x w, MapEntry.MapEntry x w ∈ xs → DeepBy C x) → (∀ x w, MapEntry.MapEntry x w ∈ xs → DeepBy C w) →
    TCVMA (.lamsBy C O P) P K V xs
  | _, _, _, .nil, _, _ => .nil
  | _, _, _, .cons h hv t, hk, hw => .cons (tcva_lamsBy hO h (hk _ _ (.head _)))
    (tcva_lamsBy hO hv (hw _ _ (.head _)))
    (tcvma_lamsBy hO t (fun x w hx => hk x w (.tail _ hx)) fun x w hx => hw x w (.tail _ hx))
end

end

section
variable {C : List Param → Expr → Prop} {O : Oracle} {P : Program}

mutual
/-- The closures that a value of `TCVA (.lamsBy C)` holds, at any depth, are of `C`. -/
theorem deepBy_of_tcva : ∀ {T : Ty} {v : Value}, TCVA (.lamsBy C O P) P T v → DeepBy C v
  | T, _, .base h, ps, b, e, hu => by
    cases hu <;> cases T <;> simp [baseV] at h
  | _, _, .tuple h, ps, b, e, hu => by
    cases hu with
    | tuple hx hu => exact tcvla_deepBy h _ hx ps b e hu
  | _, _, .adt (hA := _) _ h _ _, ps, b, e, hu => by
    cases hu with
    | adt hx hu => exact tcvla_deepBy h _ hx ps b e hu
  | _, _, .prop _ hfv _ hval, ps, b, e, hu => by
    cases hu with
    | prop hf ha hu =>
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (hfv _ (fvE_sound _ hf))
      exact deepBy_of_tcva (hval _ T _ hT ha) ps b e hu
  | _, _, .set (hA := _) h _, ps, b, e, hu => by
    cases hu with
    | set hx hu => exact tcvea_deepBy h _ hx ps b e hu
  | _, _, .bag (hA := _) h _, ps, b, e, hu => by
    cases hu with
    | bag hx hu => exact tcvba_deepBy h _ _ hx ps b e hu
  | _, _, .map (hA := _) h hd _, ps, b, e, hu => by
    cases hu with
    | mapKey hx hu => exact (tcvma_deepBy h _ _ hx).1 ps b e hu
    | mapValue hx hu => exact (tcvma_deepBy h _ _ hx).2 ps b e hu
    | mapDefault hu => exact deepBy_of_tcva hd ps b e hu
  | _, _, .refine h, ps, b, e, hu => deepBy_of_tcva h ps b e hu
  | _, _, @TCVA.clo _ _ _ _ _ _ _ _ _ _ _ _ hbd hval _ h1, ps, b, e, hu => by
    cases hu with
    | refl => exact (cloAsk_lamsBy.1 h1.out).2
    | clo hf ha hu =>
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ((hbd _ hf).2 ⟨_, ha⟩)
      exact deepBy_of_tcva (hval _ T _ hT ha) ps b e hu
theorem tcvla_deepBy : ∀ {Ts : List Ty} {xs : List Value}, TCVLA (.lamsBy C O P) P Ts xs →
    ∀ x ∈ xs, DeepBy C x
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h t, _, .head _ => deepBy_of_tcva h
  | _, _, .cons _ t, x, .tail _ hx => tcvla_deepBy t x hx
theorem tcvea_deepBy : ∀ {T : Ty} {xs : List Value}, TCVEA (.lamsBy C O P) P T xs →
    ∀ x ∈ xs, DeepBy C x
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h t, _, .head _ => deepBy_of_tcva h
  | _, _, .cons _ t, x, .tail _ hx => tcvea_deepBy t x hx
theorem tcvba_deepBy : ∀ {T : Ty} {xs : List BagEntry}, TCVBA (.lamsBy C O P) P T xs →
    ∀ x k, BagEntry.BagEntry x k ∈ xs → DeepBy C x
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons h t, _, _, .head _ => deepBy_of_tcva h
  | _, _, .cons _ t, x, k, .tail _ hx => tcvba_deepBy t x k hx
theorem tcvma_deepBy : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA (.lamsBy C O P) P K V xs →
    ∀ x w, MapEntry.MapEntry x w ∈ xs → DeepBy C x ∧ DeepBy C w
  | _, _, _, .nil, _, _, h => by cases h
  | _, _, _, .cons h hv t, _, _, .head _ => ⟨deepBy_of_tcva h, deepBy_of_tcva hv⟩
  | _, _, _, .cons _ _ t, x, w, .tail _ hx => tcvma_deepBy t x w hx
end

end


section
variable {C : List Param → Expr → Prop} {O : Oracle} {P : Program}

/-- `LamsOk` of `Ask.lamsBy C`, where the lambdas of the expression are of `C`. -/
theorem lamsOk_lamsBy {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr}
    (h : LamsOk (.admitted O P) P GT σ Γ e) (hC : ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → C ps b) :
    LamsOk (.lamsBy C O P) P GT σ Γ e :=
  ⟨fun Δ ps b hm U hb tys vs hag hTI hbd hv =>
    cloAsk_lamsBy.2 ⟨h.lams Δ ps b hm U hb tys vs hag hTI hbd fun x T a hx ha =>
      lamsBy_admitted (hv x T a hx ha), hC Δ ps b hm⟩,
    fun Δ p hp tys => (h.asms Δ p hp tys).imp fun h => absurd h not_asksNoClo_admitted⟩

/-- `lamsOk_lamsBy`, at a root. -/
theorem lamsAt_lamsBy {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs0 : List Binding} {e : Expr}
    (h : LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e) (hC : ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → C ps b) :
    LamsAt (.lamsBy C O P) P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun Δ ps b hm U hb hag vs hbd hv hR =>
    cloAsk_lamsBy.2 ⟨h.lams Δ ps b hm U hb hag vs hbd (fun x T a hx ha =>
      lamsBy_admitted (hv x T a hx ha)) hR, hC Δ ps b hm⟩,
    fun Δ p hp => (h.asms Δ p hp).imp fun h => absurd h not_asksNoClo_admitted⟩

/-- The lambdas of `C` are closed under the lambdas of their bodies, and the bodies of the functions of the
program have lambdas of `C` only. -/
structure LamsClosedL (C : List Param → Expr → Prop) (P : Program) : Prop where
  body : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {ps qs : List Param}
    {b c : Expr}, C ps b → LamIn P GT σ Γ b Δ qs c → C qs c
  fn : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {g nm : Id}
    {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr} {qs : List Param} {c : Expr},
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) → LamIn P GT σ Γ body Δ qs c → C qs c

/-- `LamsClosedL`, and the bodies of the interpretations of the program have lambdas of `C` only. -/
structure LamsClosedBy (C : List Param → Expr → Prop) (P : Program) : Prop extends LamsClosedL C P where
  interp : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {f f' : Id}
    {tps us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty} {body : Expr} {qs : List Param}
    {c : Expr}, lookup_interpretation (pIs P) f tps = .Ok (.Interpretation f' us ps pts r body) →
      LamIn P GT σ Γ body Δ qs c → C qs c

/-- **Evaluation makes closures of lambdas of `C`** in the bodies of closures and of functions, where these
are closed (`LamsClosedL`). -/
theorem evalLams_lamsBy [EvalLams (.admitted O P) P] (hC : LamsClosedL C P) : EvalLams (.lamsBy C O P) P where
  apply hGT hb hbd hv hag hA := lamsAt_lamsBy (EvalLams.apply hGT hb hbd
    (fun x T a hx ha => lamsBy_admitted (hv x T a hx ha)) hag (cloAsk_lamsBy.1 hA).1) fun _ _ _ hm =>
      hC.body (cloAsk_lamsBy.1 hA).2 hm
  call hGT q hq g hg _ _ _ _ _ _ hf := lamsOk_lamsBy (EvalLams.call hGT q hq g hg _ _ _ _ _ _ hf)
    fun _ _ _ hm => hC.fn hf hm

/-- **Evaluation makes closures of lambdas of `C`**, where these are closed (`LamsClosedBy`). -/
theorem evalAdmits_lamsBy [EvalAdmits (.admitted O P) P] (hC : LamsClosedBy C P) :
    EvalAdmits (.lamsBy C O P) P where
  toEvalLams := evalLams_lamsBy hC.toLamsClosedL
  interp hGT q hq f hf _ _ _ _ _ _ hl :=
    lamsOk_lamsBy (EvalAdmits.interp hGT q hq f hf _ _ _ _ _ _ hl) fun _ _ _ hm => hC.interp hl hm

/-- The operations on collections keep `Ask.lamsBy C` as they keep `Ask.admitted`. -/
theorem collsOk_lamsBy {O' : Oracle} (hC : CollsOk (.admitted O P) O' P) : CollsOk (.lamsBy C O P) O' P where
  adt hm hF hx heq := ⟨hC.adt hm hF (lamsByL_admitted hx) heq, fun _ _ _ e => by cases e⟩
  setNil T t := ⟨hC.setNil T t, fun _ _ _ e => by cases e⟩
  setInsert hx ha hv h := ⟨hC.setInsert (fun x hm => lamsBy_admitted (hx x hm)) ha.1 (lamsBy_admitted hv) h,
    fun _ _ _ e => by cases e⟩
  setFilter hx ha h := ⟨hC.setFilter (fun x hm => lamsBy_admitted (hx x hm)) ha.1 h, fun _ _ _ e => by cases e⟩
  bagNil h := ⟨hC.bagNil h, fun _ _ _ e => by cases e⟩
  bagSet hx ha hv h := ⟨hC.bagSet (fun x k hm => lamsBy_admitted (hx x k hm)) ha.1 (lamsBy_admitted hv) h,
    fun _ _ _ e => by cases e⟩
  mapNil K V k t d := ⟨hC.mapNil K V k t d, fun _ _ _ e => by cases e⟩
  mapPut hx ha hv hw h := ⟨hC.mapPut (fun x w hm => ⟨lamsBy_admitted (hx x w hm).1,
    lamsBy_admitted (hx x w hm).2⟩) ha.1 (lamsBy_admitted hv) (lamsBy_admitted hw) h, fun _ _ _ e => by cases e⟩
  mapWithout hx ha h := ⟨hC.mapWithout (fun x w hm => ⟨lamsBy_admitted (hx x w hm).1,
    lamsBy_admitted (hx x w hm).2⟩) ha.1 h, fun _ _ _ e => by cases e⟩

end

end Inox.Joined

namespace Inox.Joined
open Inox.Semantics Inox.Lams

theorem mem_exprsLams {t : List Param → Expr → Option Ty} {ctx : List Param} {x : Entry} :
    ∀ {es : List Expr} {a : Expr}, a ∈ es → x ∈ exprLams t ctx a → x ∈ exprsLams t ctx es
  | _ :: _, _, .head _, h => by rw [exprsLams]; exact List.mem_append_left _ h
  | _ :: _, _, .tail _ ha, h => by rw [exprsLams]; exact List.mem_append_right _ (mem_exprsLams ha h)

theorem mem_pairsLams {t : List Param → Expr → Option Ty} {ctx : List Param} {x : Entry} :
    ∀ {es : List ExprPair} {a : Expr}, a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) →
      x ∈ exprLams t ctx a → x ∈ pairsLams t ctx es
  | [], _, h, _ => by simp at h
  | .ExprPair p q :: es, a, ha, h => by
    rw [pairsLams, pairLams]
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ (mem_pairsLams ha h)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The lambdas of the children that evaluation comes to are lambdas of the expression. -/
theorem exprLams_kid {t : List Param → Expr → Option Ty} {ctx : List Param} {x : Entry} {e a : Expr}
    (ha : a ∈ valKids e) (h : x ∈ exprLams t ctx a) : x ∈ exprLams t ctx e := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    first
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp [exprLams, h])
    | (rcases ha with rfl | rfl | rfl <;> simp [exprLams, h])
    | (rcases ha with rfl | rfl <;> simp [exprLams, h])
    | (subst ha; simp [exprLams, h])
    | (rcases ha with rfl | ha
       · simp [exprLams, h]
       · rw [exprLams]; exact List.mem_append_right _ (mem_exprsLams ha h))
    | (rw [exprLams]; first
        | exact List.mem_append_right _ (mem_exprsLams ha h)
        | exact mem_exprsLams ha h
        | exact List.mem_append_left _ (mem_exprsLams ha h)
        | exact mem_pairsLams ha h
        | exact List.mem_append_left _ (mem_pairsLams ha h))
    | (rcases ha with rfl | ha
       · rw [exprLams]; simp [h]
       · rw [exprLams]; simp [mem_pairsLams ha h])

/-- The lambdas that evaluating an expression comes to (`LamIn`) are lambdas of it (`exprLams`). -/
theorem exprLams_of_lamIn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {t : List Param → Expr → Option Ty} {Γ Δ : List (Id × Ty)} {e : Expr} {qs : List Param} {c : Expr}
    (h : LamIn P GT σ Γ e Δ qs c) : ∀ ctx, ∃ ctx', (qs, c, ctx') ∈ exprLams t ctx e := by
  induction h with
  | lam => exact fun ctx => ⟨ctx, by rw [exprLams]; exact List.mem_cons_self⟩
  | kid ha _ ih => exact fun ctx => let ⟨c', hc⟩ := ih ctx; ⟨c', exprLams_kid ha hc⟩
  | @letV _ _ y a _ _ _ _ _ _ ih => exact fun ctx => let ⟨c', hc⟩ := ih (letCtx ctx y (t ctx a))
      ⟨c', by rw [exprLams]; exact List.mem_append_right _ hc⟩
  | letA _ ih => exact fun ctx => let ⟨c', hc⟩ := ih ctx
      ⟨c', by rw [exprLams]; exact List.mem_append_left _ hc⟩

end Inox.Joined
