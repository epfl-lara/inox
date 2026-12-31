/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Built
public import Inox.Quotient.RespRep
public import Inox.Quotient.Congruent
public import Inox.Quotient.Same
import all Inox.Semantics

@[expose] public section

/-!
# Bodies with results that the program finds equal

`BuiltWith` with results that the program finds equal (`Veq`), for bodies whose results are of a
shape (`builtVeq_of`): the results of the bodies of a shape at related arguments are alike, which
is more than `BuiltChosen` gives, as these results may hold representations, such as those of the
functions that build values of quotients.

The context of a body has the variables of its reads (`readCtx`), each with the type of a
representation that its read gives, or hidden where it has none: the evaluations where the reads
are of no representation have no result.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The context of a body whose variables `rs` stand for reads, in front of the context `Γ` of
the parameters: the variable of each read with a type `some T` has this type, and that of each read
without one is hidden. -/
def readCtx : List (Id × Expr × Id) → List (Option ST) → List (Id × ST) → List (Id × ST)
  | r :: rs, some T :: os, Γ => (r.1, T) :: readCtx rs os Γ
  | r :: rs, none :: os, Γ => (readCtx rs os Γ).filter fun p => p.1 != r.1
  | _, _, Γ => Γ

theorem look_filter_ne {z x : Id} : ∀ {Γ : List (Id × ST)},
    look (Γ.filter fun p => p.1 != z) x = if x = z then none else look Γ x
  | [] => by simp [look]
  | (y, T) :: Γ => by
    by_cases hy : y = z
    · subst hy
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [look_filter_ne]
      by_cases hx : x = y <;> simp [look, hx]
    · have : (y != z) = true := by simpa using hy
      simp only [List.filter_cons, this, ite_true, look]
      rw [look_filter_ne]
      by_cases hx : x = z
      · subst hx; simp [Ne.symm hy]
      · simp [hx]

/-- The read `r` gives the representation of the type `T`, from an expression over the parameters,
or it reads nothing, as an evaluation with its value then has none. -/
def ReadTyped (D : Rules) (O : Oracle) (P : Program) (tys : List TypeBinding) (Γ : List (Id × ST))
    (r : Id × Expr × Id) (T : ST) : Prop :=
  (∃ s θ sel g, T = .rep g θ ∧ J D O P tys Γ r.2.1 (.sh (.adt s θ)) ∧ ReadSel P r.2.2 sel ∧
    RepSel P s sel g) ∨ ∀ sel, ¬ ReadSel P r.2.2 sel

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop} {A : Id → Option (List Ty)}
  {F : Value → Prop} {ch : Value → Value}

variable (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A F)
include hO hL h

/-- **`BuiltWith` with results that the program finds equal**, of bodies that are checked at a shape
where the variables of the reads are representations or hidden, on values related to themselves or
of the classes of such values. -/
theorem builtVeq_of (hch : Choice O P D.F Rep ch) {I : Value → Prop} {Bs : List Built}
    (hB : ∀ B ∈ Bs, ∃ g tparams params ptypes r body Os Ts S,
      lookup_fun (funs P) B.fn = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = B.targs.length ∧
        List.Forall₂ (fun r o => ∀ T, o = some T →
          ReadTyped D O P (bind_types tparams B.targs B.tenv) (params.zip Ts) r T) B.reads Os ∧
        J D O P (bind_types tparams B.targs B.tenv) (readCtx B.reads Os (params.zip Ts)) B.body (.sh S) ∧
        ∀ vs, TypedArgs O P B.fn B.targs B.tenv vs → (∀ v ∈ vs, Within I v) →
          Near D O P Rep Te Ts vs) :
    BuiltWith (fun v w => Veq O P v w true) O P Rep ch A Bs F I := by
  have cc := calls_class hO hL h hch
  intro B hm
  obtain ⟨g, tparams, params, ptypes, r, body, Os, Ts, S, hf, hl, hR, hj, hv⟩ := hB B hm
  refine ⟨g, tparams, params, ptypes, r, body, hf, hl, fun vs bs ht hI hbs rs hrs bl bm hl hm => ?_⟩
  obtain ⟨us, hs, hu, hr⟩ := hv vs ht hI
  -- the values of one read are related
  have hone : ∀ (rd : Id × Expr × Id) (T : ST) (p : Value × Value),
      ReadTyped D O P (bind_types tparams B.targs B.tenv) (params.zip Ts) rd T →
      ReadAs O P Rep ch (classGraph O P ch A F) (bind_types tparams B.targs B.tenv) bs rd p.1 p.2 →
      R D O P Rep Te T p.1 p.2 ∧ R D O P Rep Te T p.2 p.1 := by
    intro rd T p h1 h2
    obtain ⟨n0, c, θ', x, g', sel', e4', e5, e6, e7, e8⟩ := h2
    rcases h1 with ⟨s, θ, sel, g, rfl, hj_a, e2, e3⟩ | hn
    swap
    · exact absurd e6 (hn _)
    cases readSel_unique e2 e6
    have hgood_a : Good O P D.F Rep (.adt s θ) (.ADTV c θ' [x]) := by
      rcases hu with rfl | hc
      · obtain ⟨b1, h4, he⟩ := (EnvR.nil (D := D) (O := O) (P := P) (Rep := Rep) (Te := Te)).bind
          hr hbs
        rw [hbs] at h4; cases h4
        rw [append_env_nil, List.append_nil] at he
        obtain ⟨w, -, hrw⟩ := (fundamental hO hL h.ok cc n0 hj_a (h.refl _) he).1 _ e4'
        exact (r_sh.1 hrw).1
      · have code := classGraph_code (A := A) hch hc.2 (h.fnClass hc)
        obtain ⟨bu, hbu, eu⟩ := (bindSame_class code (bind_types tparams B.targs B.tenv) _ hs).1
          bs hbs
        obtain ⟨vu, hvu, hsv⟩ := (eu n0 _).1 _ e4'
        obtain ⟨b1, h4, he⟩ := (EnvR.nil (D := D) (O := O) (P := P) (Rep := Rep) (Te := Te)).bind
          hr hbu
        rw [hbu] at h4; cases h4
        rw [append_env_nil, List.append_nil] at he
        obtain ⟨w, -, hrw⟩ := (fundamental hO hL h.ok cc n0 hj_a (h.refl _) he).1 _ hvu
        exact (good_class hc.2.code.oracle hc.2.rep hsv).2 (r_sh.1 hrw).1
    have ha := alike_chosen hch e3 hgood_a
    obtain ⟨c', d', x', y, e11, e12, e13, e14, r⟩ := r_rep_of hO e3
      (.sh ha : R D O P Rep Te _ _ _)
    cases e11
    rw [(e3 _ e13).1] at e5; cases e5
    rw [e12, readRep_of e3 e14] at e7; cases e7
    have sy : ∀ {x y}, RepR O P Rep g' θ' x y → RepR O P Rep g' θ' y x := fun ⟨a, b, n, c⟩ =>
      ⟨b, a, hL.symm _ _ _ _ _ n (e3 _ e13).1 a b c⟩
    have tr : ∀ {x y z}, RepR O P Rep g' θ' x y → RepR O P Rep g' θ' y z → RepR O P Rep g' θ' x z :=
      fun ⟨a, b, n, c⟩ ⟨_, a', n', c'⟩ => ⟨a, a', hL.trans _ _ _ _ _ _ n n' (e3 _ e13).1 a b a' c c'⟩
    exact ⟨.rep (tr (sy r) e8), .rep (tr (sy e8) r)⟩
  -- the environments of the reads and the parameters at `us` are related
  have henv : ∀ (reads : List (Id × Expr × Id)) (os : List (Option ST)) (ps : List (Value × Value)),
      List.Forall₂ (fun r o => ∀ T, o = some T →
        ReadTyped D O P (bind_types tparams B.targs B.tenv) (params.zip Ts) r T) reads os →
      List.Forall₂ (fun r p => ReadAs O P Rep ch (classGraph O P ch A F)
        (bind_types tparams B.targs B.tenv) bs r p.1 p.2) reads ps →
      ∀ {c c' : List Binding}, bind_all (reads.map (·.1) ++ params) (ps.map (·.1) ++ us) = .Ok c →
        bind_all (reads.map (·.1) ++ params) (ps.map (·.2) ++ us) = .Ok c' →
        EnvR D O P Rep Te (readCtx reads os (params.zip Ts)) c c' ∧
          EnvR D O P Rep Te (readCtx reads os (params.zip Ts)) c' c := by
    intro reads os ps h1 h2
    induction h1 generalizing ps with
    | nil =>
      cases h2
      intro c c' hc hc'
      simp only [List.map_nil, List.nil_append] at hc hc'
      rw [hc] at hc'; cases hc'
      obtain ⟨b1, h4, he⟩ := (EnvR.nil (D := D) (O := O) (P := P) (Rep := Rep) (Te := Te)).bind
        hr hc
      rw [hc] at h4; cases h4
      rw [append_env_nil, List.append_nil] at he
      exact ⟨he, he⟩
    | @cons rd o reads os ho _ ih =>
      cases h2 with
      | @cons _ p _ ps hp h2 =>
      intro c c' hc hc'
      simp only [List.map_cons, List.cons_append, bind_all] at hc hc'
      split at hc <;> cases hc
      next c0 hc0 =>
      split at hc' <;> cases hc'
      next c0' hc0' =>
      obtain ⟨i1, i2⟩ := ih ps h2 hc0 hc0'
      have look_of : ∀ x T, look (readCtx (rd :: reads) (o :: os) (params.zip Ts)) x = some T →
          (x = rd.1 ∧ o = some T) ∨ (x ≠ rd.1 ∧ look (readCtx reads os (params.zip Ts)) x = some T) := by
        intro x T hx
        cases o with
        | some U =>
          simp only [readCtx, look] at hx
          by_cases e : x = rd.1
          · simp only [e, ite_true, Option.some.injEq] at hx; exact .inl ⟨e, by rw [hx]⟩
          · simp only [e, ite_false] at hx; exact .inr ⟨e, hx⟩
        | none =>
          simp only [readCtx] at hx
          rw [look_filter_ne] at hx
          by_cases e : x = rd.1
          · simp [e] at hx
          · simp only [e, ite_false] at hx; exact .inr ⟨e, hx⟩
      refine ⟨⟨.cons ⟨_, _, _, rfl, rfl⟩ i1.1, fun x T v w hx hv hw => ?_⟩,
        ⟨.cons ⟨_, _, _, rfl, rfl⟩ i2.1, fun x T v w hx hv hw => ?_⟩⟩
      · rcases look_of x T hx with ⟨rfl, rfl⟩ | ⟨e, hx⟩
        · simp only [lookup_var, dite_true, Result.Ok.injEq] at hv hw
          subst hv hw
          exact (hone rd T p (ho T rfl) hp).1
        · simp only [lookup_var, e, dite_false] at hv hw
          exact i1.2 x T v w hx hv hw
      · rcases look_of x T hx with ⟨rfl, rfl⟩ | ⟨e, hx⟩
        · simp only [lookup_var, dite_true, Result.Ok.injEq] at hv hw
          subst hv hw
          exact (hone rd T p (ho T rfl) hp).2
        · simp only [lookup_var, e, dite_false] at hv hw
          exact i2.2 x T v w hx hv hw
  -- the evaluations in related environments are alike
  have go : ∀ {c c' : List Binding},
      EnvR D O P Rep Te (readCtx B.reads Os (params.zip Ts)) c c' → ∀ n v,
      feval (classGraph O P ch A F) O P n (.Env (bind_types tparams B.targs B.tenv) c) B.body = .Ok v →
      ∃ m w, feval (classGraph O P ch A F) O P m (.Env (bind_types tparams B.targs B.tenv) c') B.body =
        .Ok w ∧ Veq O P v w true := by
    intro c c' he n v hn
    obtain ⟨w, hw, hr⟩ := (fundamental hO hL h.ok cc n hj (h.refl _) he).1 v hn
    obtain ⟨m, hm⟩ := hw.at
    exact ⟨m, w, hm, (r_sh.1 hr).2.2⟩
  -- those at values of their classes
  have hlen : us.length = vs.length := (sames_length hs).symm
  have key : ∀ {X Y : List Value} {b b' : List Binding},
      (∀ {c c'}, bind_all (B.reads.map (·.1) ++ params) (X ++ us) = .Ok c →
        bind_all (B.reads.map (·.1) ++ params) (Y ++ us) = .Ok c' →
        EnvR D O P Rep Te (readCtx B.reads Os (params.zip Ts)) c c') →
      bind_all (B.reads.map (·.1) ++ params) (X ++ vs) = .Ok b →
      bind_all (B.reads.map (·.1) ++ params) (Y ++ vs) = .Ok b' → ∀ n v,
      feval (classGraph O P ch A F) O P n (.Env (bind_types tparams B.targs B.tenv) b) B.body = .Ok v →
      ∃ m w, feval (classGraph O P ch A F) O P m (.Env (bind_types tparams B.targs B.tenv) b') B.body =
        .Ok w ∧ Veq O P v w true := by
    intro X Y b b' hE h2 h3 n v hn
    rcases hu with rfl | hc
    · exact go (hE h2 h3) n v hn
    · have code := classGraph_code (A := A) hch hc.2 (h.fnClass hc)
      obtain ⟨b1, h4, e1⟩ := (bindSame_class code (bind_types tparams B.targs B.tenv) _
        (sames_append X hs)).1 b h2
      obtain ⟨v1, hv1, s1⟩ := (e1 _ _).1 v hn
      obtain ⟨b2, h5, e2⟩ := (bindSame_class code (bind_types tparams B.targs B.tenv) _
        (sames_append Y hs)).1 b' h3
      obtain ⟨m, w1, hw1, hw⟩ := go (hE h4 h5) _ v1 hv1
      obtain ⟨b3, h6, e3⟩ := (bindSame_class code (bind_types tparams B.targs B.tenv) _
        (sames_append Y hs)).2 b2 h5
      rw [h3] at h6; cases h6
      obtain ⟨w, hw2, s2⟩ := (e3 _ _).1 w1 hw1
      exact ⟨m, w, hw2, (veq_class code.oracle s1 (.symm s2)).2 hw⟩
  exact ⟨key (fun hc hc' => (henv _ _ rs hR hrs hc hc').1) hl hm,
    key (fun hc hc' => (henv _ _ rs hR hrs hc' hc).2) hm hl⟩

end

variable {dc : Decls} {P : Program}
open Inox.Semantics.Intended (resolveA)

/-- `builtVeq_of` for the functions without type parameters whose bodies pass the check at a shape,
with the reads typed as `ReadTyped` says, in a program that the check accepts. -/
theorem builtVeq_of_check {O : Oracle} {P0 : Program} {F I : Value → Prop}
    {Rep : Id → List Ty → Value → Prop} {vars : List (Id × Ty)} {qs : List Expr} {ch : Value → Value}
    {Bs : List Built} (hc : dc.check P vars qs = true)
    (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hD : dc.Laws P O Rep) (hF : dc.Fns P O Rep F)
    (hA : dc.qfn = true → ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O))
    (hR : ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O) I)
    (hQ : HasQuotients P) (hch : Choice O P (fieldShapes P) Rep ch)
    (hb : ∀ B ∈ Bs, ∃ g params ptypes r body Os S,
      lookup_fun (funs P) B.fn = .Ok (.FunDef g [] params ptypes r body) ∧ B.targs = [] ∧
        (erase_all (subst_types (zip_params [] []) ptypes)).all (okB dc.E dc.data) = true ∧
        List.Forall₂ (fun rd o => ∀ T, o = some T → ReadTyped (dc.rules P O) O P []
          (params.zip (stA dc.E (erase_all (subst_types (zip_params [] []) ptypes)))) rd T) B.reads Os ∧
        J (dc.rules P O) O P [] (readCtx B.reads Os
          (params.zip (stA dc.E (erase_all (subst_types (zip_params [] []) ptypes))))) B.body (.sh S)) :
    BuiltWith (fun v w => Veq O P v w true) O P Rep ch dc.A Bs F I := by
  have hck := checked_prog_classes hc hO hT hL hS hD hF hA hQ
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, c3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  refine builtVeq_of hO hL hck hch fun B hm => ?_
  obtain ⟨g, params, ptypes, r, body, Os, S, hf, h0, h2, hRd, hj⟩ := hb B hm
  have hbt : bind_types ([] : List Id) B.targs B.tenv = [] := by rw [h0]; rfl
  refine ⟨g, [], params, ptypes, r, body, Os,
    stA dc.E (erase_all (subst_types (zip_params [] []) ptypes)), S, hf, by rw [h0]; rfl,
    by rw [hbt]; exact hRd, by rw [hbt]; exact hj, fun vs ht hI => ?_⟩
  have e : erase_all (resolveA (bind_types ([] : List Id) ([] : List Ty) []) ptypes) =
      erase_all (subst_types (zip_params [] []) ptypes) := by
    rw [← QEquiv.erase_subst_resolveA _ hO.toSoundRest, env_subst_closed hO.toSoundRest]
  have ht' : ∃ bs, O.have_types P (.Env (bind_types ([] : List Id) ([] : List Ty) []) bs) vs ptypes = true := by
    cases P with
    | Program fs cs ss is eqm ft =>
    obtain ⟨g', tparams', params', ptypes', r', body', bs, e1, -, e2⟩ := ht
    simp only [funs] at hf
    rw [hf] at e1; cases e1
    rw [hbt] at e2
    exact ⟨bs, e2⟩
  obtain ⟨bs, ht'⟩ := ht'
  have hW : ∀ c s θ ts, ctorSort P c = some s → (s, θ) ∈ dc.data → fieldTys P c θ = some ts →
      (dc.rules P O).FT c θ = some (stA dc.E ts) := fun c s θ ts hs hm h => by
    simp only [Decls.rules, ft_data hs hm (dataOk_beq (c3 _ hm)), fieldTysB_eq, h, Option.map_some]
  rw [← e] at h2 ⊢
  exact rl_near_types hO hL hS (sortsCmp_ok c1 c2) (sortsOk_ok c3) rfl hW hQ hR hT
    (env := .Env (bind_types [] [] []) bs) (fun t ht => okB_ok (List.all_eq_true.1 h2 t ht)) ht' hI

/-- `ReadTyped` in type environments that give types the same meaning. -/
theorem readTyped_sameTys {O : Oracle} (hO : O.Sound) {tys tys' : List TypeBinding} (h : SameTys O tys tys')
    {Γ : List (Id × ST)} {r : Id × Expr × Id} {T : ST} (hr : ReadTyped (dc.rules P O) O P tys Γ r T) :
    ReadTyped (dc.rules P O) O P tys' Γ r T := by
  rcases hr with ⟨s, θ, sel, g, e1, e2, e3, e4⟩ | hn
  · exact .inl ⟨s, θ, sel, g, e1, j_sameTys hO h e2, e3, e4⟩
  · exact .inr hn

/-- **`builtVeq_of` for the functions whose bodies pass the check at a shape at an instance `θ` of their
type parameters**, with the reads typed as `ReadTyped` says, at the type arguments that resolve to `θ`, in a
program that the check accepts. -/
theorem builtVeq_of_check_at {O : Oracle} {P0 : Program} {F I : Value → Prop}
    {Rep : Id → List Ty → Value → Prop} {vars : List (Id × Ty)} {qs : List Expr} {ch : Value → Value}
    {Bs : List Built} (hc : dc.check P vars qs = true)
    (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hD : dc.Laws P O Rep) (hF : dc.Fns P O Rep F)
    (hA : dc.qfn = true → ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O))
    (hR : ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O) I)
    (hQ : HasQuotients P) (hch : Choice O P (fieldShapes P) Rep ch)
    (hb : ∀ B ∈ Bs, ∃ g tparams params ptypes r body θ Os S,
      lookup_fun (funs P) B.fn = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = B.targs.length ∧ O.resolve_all B.tenv B.targs = θ ∧
        (erase_all (subst_types (zip_params tparams θ) ptypes)).all (okB dc.E dc.data) = true ∧
        List.Forall₂ (fun rd o => ∀ T, o = some T → ReadTyped (dc.rules P O) O P (bind_types tparams θ [])
          (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes)))) rd T) B.reads Os ∧
        J (dc.rules P O) O P (bind_types tparams θ []) (readCtx B.reads Os
          (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes))))) B.body (.sh S)) :
    BuiltWith (fun v w => Veq O P v w true) O P Rep ch dc.A Bs F I := by
  have hck := checked_prog_classes hc hO hT hL hS hD hF hA hQ
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, c3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  refine builtVeq_of hO hL hck hch fun B hm => ?_
  obtain ⟨g, tparams, params, ptypes, r, body, θ, Os, S, hf, hl, hθ, h2, hRd, hj⟩ := hb B hm
  have hs : SameTys O (bind_types tparams θ []) (bind_types tparams B.targs B.tenv) :=
    sameTys_bind hO (by rw [hθ, resolveAll_nil hO.toSoundRest])
  have e : erase_all (resolveA (bind_types tparams B.targs B.tenv) ptypes) =
      erase_all (subst_types (zip_params tparams θ) ptypes) := by
    have e1 : resolveA (bind_types tparams B.targs B.tenv) ptypes = resolveA (bind_types tparams θ []) ptypes := by
      have := hs.all hO ptypes
      rw [Inox.Semantics.Intended.soundRest_resolve_all_eq hO.toSoundRest] at this
      exact this.symm
    rw [e1, ← QEquiv.erase_subst_resolveA _ hO.toSoundRest, env_subst_closed hO.toSoundRest]
  refine ⟨g, tparams, params, ptypes, r, body, Os,
    stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes)), S, hf, hl,
    hRd.imp fun _ _ h T hT => readTyped_sameTys hO hs (h T hT), j_sameTys hO hs hj, fun vs ht hI => ?_⟩
  have ht' : ∃ bs, O.have_types P (.Env (bind_types tparams B.targs B.tenv) bs) vs ptypes = true := by
    cases P with
    | Program fs cs ss is eqm ft =>
    obtain ⟨g', tparams', params', ptypes', r', body', bs, e1, -, e2⟩ := ht
    simp only [funs] at hf
    rw [hf] at e1; cases e1
    exact ⟨bs, e2⟩
  obtain ⟨bs, ht'⟩ := ht'
  have hW : ∀ c s θ ts, ctorSort P c = some s → (s, θ) ∈ dc.data → fieldTys P c θ = some ts →
      (dc.rules P O).FT c θ = some (stA dc.E ts) := fun c s θ ts hs hm h => by
    simp only [Decls.rules, ft_data hs hm (dataOk_beq (c3 _ hm)), fieldTysB_eq, h, Option.map_some]
  rw [← e] at h2 ⊢
  exact rl_near_types hO hL hS (sortsCmp_ok c1 c2) (sortsOk_ok c3) rfl hW hQ hR hT
    (env := .Env (bind_types tparams B.targs B.tenv) bs) (fun t ht => okB_ok (List.all_eq_true.1 h2 t ht)) ht' hI

/-- `builtVeq_of_check` where the congruent function values of `F` are related to themselves, under
what `assumption_of_check_congruent_at` asks. -/
theorem builtVeq_of_check_congruent {O : Oracle} {P0 : Program} {F I : Value → Prop}
    {Rep : Id → List Ty → Value → Prop} {vars : List (Id × Ty)} {qs : List Expr} {ch : Value → Value}
    {Bs : List Built} (hc : dc.check P vars qs = true) (hq : dc.qfn = false)
    (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hD : (dc.congruent O P Rep F).Laws P O Rep)
    (hF : (dc.rules P O).Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w)
    (hop : dc.opq = false) (hC : ∀ v, F v → ∃ ps b e, v = .ClosureV ps b e)
    (hU : HasQuotients P → ∀ f θ Ts U i, dc.uint f θ = some (Ts, U) →
      lookup_interpretation (interps P) f θ = .Ok i →
        dc.opq = false ∧ CongruentIn O P Rep F Ts U (Inox.Joined.interpClo i))
    (hI : HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u → admitted O P T v = true →
      I v → (cmpA dc.E false ts = true ∧ cmpT dc.E false u = true ∧
          ∃ w, Classes.Same v w ∧ (w = v ∨ (dc.rules P O).Coded O P Rep) ∧ F w ∧
            CongruentFn O P Rep (shapeA ts) (shapeT u) w) ∨
        NearV ((dc.rules P O).Coded O P Rep) ((dc.congruent O P Rep F).rules P O) O P Rep (SameTys O)
          (.fn (stA dc.E ts) (stT dc.E u)) v)
    (hQ : HasQuotients P) (hch : Choice O P (fieldShapes P) Rep ch)
    (hb : ∀ B ∈ Bs, ∃ g tparams params ptypes r body θ Os S,
      lookup_fun (funs P) B.fn = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = B.targs.length ∧ O.resolve_all B.tenv B.targs = θ ∧
        (erase_all (subst_types (zip_params tparams θ) ptypes)).all (okB dc.E dc.data) = true ∧
        List.Forall₂ (fun rd o => ∀ T, o = some T → ReadTyped ((dc.congruent O P Rep F).rules P O) O P
          (bind_types tparams θ [])
          (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes)))) rd T) B.reads Os ∧
        J ((dc.congruent O P Rep F).rules P O) O P (bind_types tparams θ []) (readCtx B.reads Os
          (params.zip (stA dc.E (erase_all (subst_types (zip_params tparams θ) ptypes))))) B.body (.sh S)) :
    BuiltWith (fun v w => Veq O P v w true) O P Rep ch dc.A Bs F I := by
  refine builtVeq_of_check_at (dc := dc.congruent O P Rep F) (by rw [Decls.check_fn]; exact hc) hO hT hL hS
    hD (.congruent hF hop hC hU) (fun h => absurd h (by simp [hq])) (fun hQ T v ts u hT' ha hv => ?_) hQ hch hb
  rcases hI hQ T v ts u hT' ha hv with ⟨h1, h2, w, h3, h4, h5, h6⟩ | h
  · exact ⟨w, h3, h4, .opq (.inr ⟨h5, _, _, stA_map h1, stT_cmp h2, h6⟩)⟩
  · exact h

end Inox.Quotient
