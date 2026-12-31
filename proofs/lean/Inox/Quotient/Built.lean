/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Decide
import all Inox.Semantics

@[expose] public section


/-!
# The reads of values of quotients that are built in place

Where a function is called on a value that is built from a representation, the solver unfolds the
body of the function with this representation for the reads of the parameter, and not with that of
the chosen member of the class. `BuiltWith` says that this makes no difference, for a list of
functions (`Built`), each with a body where the reads of parameters are variables of their own:
with any representations of the classes of the arguments for these variables, the evaluation where
the reads are of the chosen members has a result where it has one with the representations of the
chosen members, and the two can't be told apart.

It is a condition apart from `QuotientAssumption`, whose evaluations only read the chosen members.
`builtChosen_of` derives it, with any choice of members, from the laws of the program and a
check of the bodies where the variables of the reads are representations. The check rejects the bodies whose
results hold representations, and those that capture the variables of the reads in lambdas or
quantifiers. `built_of_check` decides it (`Decls.builtOk`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-- The part of the value `v` that the selections of the fields of the list give, one after the other. -/
def fieldAt (P : Program) : List Id → Value → Option Value
  | [], v => some v
  | s :: ss, v => match selectField P v s with
    | .Ok w => fieldAt P ss w
    | _ => none

/-- A function `fn` of the program, at the type arguments `targs` in the types `tenv` of the type
parameters of the caller, and its body where the variables `z` of
`reads` stand for the calls `g(a)` of read functions on expressions `a` over the parameters, such as
parameters or their fields, for each `(z, a, g)`. -/
structure Built where
  fn : Id
  targs : List Ty
  tenv : List TypeBinding := []
  reads : List (Id × Expr × Id)
  body : Expr

/-- The expression that `r` reads has, on the graph `G` and in the environment of `tys` and `bs`, a value
whose chosen member has the representation `l`, and `m` is one of its class. -/
def ReadAs (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (ch : Value → Value) (G : Graph)
    (tys : List TypeBinding) (bs : List Binding) (r : Id × Expr × Id) (l m : Value) : Prop :=
  ∃ n c θ x g sel, feval G O P n (.Env tys bs) r.2.1 = .Ok (.ADTV c θ [x]) ∧
    sort_equality P c = some g ∧
    ReadSel P r.2.2 sel ∧ readRep P sel (ch (.ADTV c θ [x])) = .Ok l ∧ RepR O P Rep g θ x m

/-- The bodies of `Bs` have the same results, up to `E`, with the
representations of the chosen members for the variables of their reads and with any others of the
same classes, one for each variable. The other reads are of the members that `ch` chooses, and the
functions `A` and the function values `F` are answered by their results. The function values of the
arguments are of `I`. -/
def BuiltWith (E : Value → Value → Prop) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (ch : Value → Value) (A : Id → Option (List Ty)) (Bs : List Built)
    (F : Value → Prop := fun _ => False) (I : Value → Prop := fun _ => True) : Prop :=
  ∀ B ∈ Bs, ∃ g tparams params ptypes r body,
    lookup_fun (funs P) B.fn = .Ok (.FunDef g tparams params ptypes r body) ∧
      tparams.length = B.targs.length ∧
      ∀ vs bs, TypedArgs O P B.fn B.targs B.tenv vs → (∀ v ∈ vs, Within I v) →
        bind_all params vs = .Ok bs →
        ∀ rs : List (Value × Value), List.Forall₂ (fun r p => ReadAs O P Rep ch (classGraph O P ch A F)
            (bind_types tparams B.targs B.tenv) bs r p.1 p.2) B.reads rs →
          ∀ bl bm, bind_all (B.reads.map (·.1) ++ params) (rs.map (·.1) ++ vs) = .Ok bl →
            bind_all (B.reads.map (·.1) ++ params) (rs.map (·.2) ++ vs) = .Ok bm →
            (∀ n v, feval (classGraph O P ch A F) O P n (.Env (bind_types tparams B.targs B.tenv) bl)
                B.body = .Ok v →
              ∃ m w, feval (classGraph O P ch A F) O P m (.Env (bind_types tparams B.targs B.tenv) bm)
                B.body = .Ok w ∧ E v w) ∧
            ∀ n w, feval (classGraph O P ch A F) O P n (.Env (bind_types tparams B.targs B.tenv) bm)
                B.body = .Ok w →
              ∃ m v, feval (classGraph O P ch A F) O P m (.Env (bind_types tparams B.targs B.tenv) bl)
                B.body = .Ok v ∧ E w v

/-- `BuiltWith`, with results that programs can't tell apart. -/
abbrev BuiltChosen (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (ch : Value → Value) (A : Id → Option (List Ty)) (Bs : List Built)
    (F : Value → Prop := fun _ => False) (I : Value → Prop := fun _ => True) : Prop :=
  BuiltWith (SameV O P) O P Rep ch A Bs F I

/-! ## Lists of values -/

theorem sames_append (xs : List Value) {vs ws : List Value} (h : Classes.Sames vs ws) :
    Classes.Sames (xs ++ vs) (xs ++ ws) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact .cons (.refl x) ih

theorem sames_length {vs ws : List Value} (h : Classes.Sames vs ws) : vs.length = ws.length := by
  induction h with
  | step h => exact Equivalent.values_length h
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2

theorem RL.append {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
    {Te : List TypeBinding → List TypeBinding → Prop} {Ts Us : List ST} {xs ys as bs : List Value}
    (h : RL D O P Rep Te Ts xs ys) (h' : RL D O P Rep Te Us as bs) :
    RL D O P Rep Te (Ts ++ Us) (xs ++ as) (ys ++ bs) := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

/-- The type and the value of a parameter are at the same position. -/
theorem look_bind {x : Id} {T : ST} {v : Value} : ∀ {ids : List Id} {Ts : List ST}
    {vs : List Value} {bs : List Binding}, vs.length = Ts.length → look (ids.zip Ts) x = some T →
      bind_all ids vs = .Ok bs → lookup_var bs x = .Ok v →
        ∃ i : Nat, Ts[i]? = some T ∧ vs[i]? = some v
  | [], _, _, _, _, h, _, _ => by simp [look] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [look] at h
  | _ :: _, _ :: _, [], _, hl, _, _, _ => by simp at hl
  | y :: ids, U :: Ts, u :: vs, bs, hl, h1, h2, h3 => by
    rw [bind_all] at h2
    split at h2 <;> cases h2
    next bs' hb =>
    simp only [List.zip_cons_cons, look] at h1
    rw [lookup_var] at h3
    by_cases e : x = y
    · simp only [e, ite_true, dite_true, Option.some.injEq, Result.Ok.injEq] at h1 h3
      exact ⟨0, by simp [h1], by simp [h3]⟩
    · simp only [e, ite_false, dite_false] at h1 h3
      obtain ⟨i, h4, h5⟩ := look_bind (by simpa using hl) h1 hb h3
      exact ⟨i + 1, by simpa using h4, by simpa using h5⟩

/-! ## Two evaluations with the reads of the chosen members -/

/-- Values of the same class satisfy the same invariants. -/
theorem pos_class {O : Oracle} {P : Program} (hR : O.Respects) {F : Id → List Ty → Option (List Shape)}
    {S : Shape} {v w : Value} (h : Classes.Same v w) : Pos O P F S v ↔ Pos O P F S w := by
  induction h with
  | step h => exact ⟨fun hv => pos_ev hR hv h, fun hw => pos_ev hR hw (Equivalent.eqv_symm h)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2

/-- Values of the same class are good alike. -/
theorem good_class {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
    {Rep : Id → List Ty → Value → Prop} (hR : O.Respects) (hs : RespRep P Rep)
    {S : Shape} {v w : Value} (h : Classes.Same v w) :
    Good O P F Rep S v ↔ Good O P F Rep S w :=
  and_congr (hasS_class hR hs h) (pos_class hR h)

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop} {A : Id → Option (List Ty)}
  {F : Value → Prop} {ch : Value → Value}

/-- A value of a quotient is equal to the chosen member of its class. -/
theorem alike_chosen {s sel g : Id} {θ : List Ty} {v : Value}
    (hch : Choice O P D.F Rep ch) (hs : RepSel P s sel g)
    (hv : Good O P D.F Rep (.adt s θ) v) : Alike O P D.F Rep (.adt s θ) v (ch v) := by
  obtain ⟨m1, m2⟩ := hch.mem _ _ _ hv.1
  refine ⟨hv, ⟨m1, ?_⟩, m2⟩
  generalize ch v = z at m1
  cases m1 with
  | adt h1 h2 => rw [(hs _ h1).1] at h2; cases h2
  | quot h1 h2 _ => exact .quot h2

variable (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A F)
include hO hL h

/-- The results with the reads of the chosen members are related, on related arguments. -/
theorem calls_class (hch : Choice O P D.F Rep ch) :
    Calls D O P Rep Te (classGraph O P ch A F) (classGraph O P ch A F) := by
  have c1 := calls_actual hO hL h hch
  have ans : ∀ {f θ n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body},
      A f = some θ → lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
      (D.Body f (bind_types tparams tps tys) Ts U ∨ D.Law f (bind_types tparams tps tys) Ts U) →
      RL D O P Rep Te Ts vs vs' → fcall (classGraph O P ch A F) O P n f tps tys vs = .Ok v →
      ∃ w, Ev (fun m => fcall (classGraph O P ch A F) O P m f tps' tys' vs') w ∧
        R D O P Rep Te U v w := by
    intro f θ n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hA hf hE hr hv
    obtain ⟨-, m, hm⟩ := (classGraph_answered (readFn_none h hE) hA hO).1 hv
    have ht : D.Body f (bind_types tparams θ []) Ts U ∨ D.Law f (bind_types tparams θ []) Ts U :=
      hE.imp (fun h' => ((h.inst hA hf).1 h').2) fun h' => ((h.inst hA hf).2 h').2
    obtain ⟨w, hw, r⟩ := calls_ok hO hL h.ok (calls_self hO hL h) f hf ht (h.refl _) hr hm
    exact ⟨w, ⟨1, fun m hm => (classGraph_answered (readFn_none h hE) hA hO).2
      ⟨by omega, hw.at⟩⟩, r⟩
  refine ⟨fun hc => ⟨(c1.code hc).1, (c1.code hc).1⟩, fun f => ?_, fun f => ?_, c1.ctor, c1.con,
    fun hc hv => build_class hO h hc hv, .inr fun hi hr hv => ⟨?_, ?_⟩, ?_,
    ⟨unints_classGraph O P ch A F, unints_classGraph O P ch A F⟩,
    clo_class hO hL h hch (.inr rfl) (.inr rfl), ?_, ?_,
    fun h => ⟨sel_classGraph_none h, sel_classGraph_none h⟩,
    fun hq => ⟨select_classGraph_plain hq _ _, select_classGraph_plain hq _ _⟩⟩
  · intro n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hf hE ht hr hv
    rcases h.answered hE with hA | hH
    · obtain ⟨θ, hA⟩ := Option.ne_none_iff_exists'.1 hA
      exact ans hA hf (.inr hE) hr hv
    · obtain ⟨w, hw, r⟩ := calls_ok hO hL h.ok (calls_self hO hL h) f hf (.inr hE) ht hr
        ((fcall_heldBy hH _ _ _ _).symm.trans hv)
      obtain ⟨N, hN⟩ := hw
      exact ⟨w, ⟨N, fun m hm => (fcall_heldBy hH _ _ _ _).trans (hN m hm)⟩, r⟩
  · cases hr : readFn P f with
    | some sel => exact .inl fun _ hE _ _ _ => absurd hE ((h.noRead hr).2 _ _ _).1
    | none =>
      cases hA : A f with
      | none => exact .inr ⟨classGraph_none' hr hA, classGraph_none' hr hA⟩
      | some θ => exact .inl fun hf hE _ hr hv => ans hA hf (.inl hE) hr hv
  · exact (inv_unfolded hO hL h hch (Asm.Le.refl _) hi (r_left hO hL h.sort h.refl hr) hv).2
  · exact (inv_unfolded hO hL h hch (Asm.Le.refl _) hi hr hv).2
  · intro hn Ts U f f' vs vs' n v ha hf hr hv
    by_cases hF : F f
    · obtain ⟨-, m, hm⟩ := (classGraph_applied hO hF).1 hv
      exact apply_ok hO (calls_chosen hO hL h hch) (Asm.Le.refl _)
        (fun _ => fundamental hO hL h.ok (calls_chosen hO hL h hch) _) hn hf hr hm
    · have hF' : F f' := by
        rcases ha with ⟨hD, -⟩ | ha | ha
        · exact absurd (h.fnAns hn hD) hF
        · exact absurd (by simp [classGraph, resultApps, hF]) ha
        · by_contra hF; exact ha (by simp [classGraph, resultApps, hF])
      obtain ⟨w, hw, r⟩ := apply_ok hO c1 (Asm.Le.refl _)
        (fun _ => fundamental hO hL h.ok c1 _) hn hf hr hv
      exact ⟨w, ⟨1, fun m hm => (classGraph_applied hO hF').2 ⟨by omega, hw.at⟩⟩, r⟩
  · intro f sel s g θ a b n tps tys tps' tys' x hf hs hr hx
    obtain ⟨c, d, x', y, rfl, rfl, hc, hd, -⟩ := r_rep_of hO hs hr
    have hab := r_sh.1 hr
    have ha := alike_chosen hch hs hab.1
    have hb := alike_chosen hch hs hab.2.1
    obtain ⟨c', d', z, z', e1, e2, hc', hd', r⟩ := r_rep_of hO hs
      (.sh (alike_trans hO hL (alike_symm hO hL ha) (alike_trans hO hL hab hb)) : R D O P Rep Te _ _ _)
    have hn : 0 < n := by
      rcases Int.lt_or_le 0 n with hn | hn
      · exact hn
      · rw [fcallA] at hx; simp [hn] at hx
    rw [call_readGraph hf hn, readChosen, readRep_of hs hc] at hx
    dsimp only at hx
    rw [e1, readRep_of hs hc'] at hx
    cases hx
    refine ⟨z', ⟨1, fun m hm => ?_⟩, r⟩
    dsimp only
    rw [call_readGraph hf (by omega), readChosen, readRep_of hs hd]
    dsimp only
    rw [e2]; exact readRep_of hs hd'
  · intro sel s g θ a b x hs hr hx
    obtain ⟨c, d, x', y, rfl, rfl, hc, hd, -⟩ := r_rep_of hO hs hr
    have hab := r_sh.1 hr
    have ha := alike_chosen hch hs hab.1
    have hb := alike_chosen hch hs hab.2.1
    obtain ⟨c', d', z, z', e1, e2, hc', hd', r⟩ := r_rep_of hO hs
      (.sh (alike_trans hO hL (alike_symm hO hL ha) (alike_trans hO hL hab hb)) : R D O P Rep Te _ _ _)
    rw [select_classGraph (isRep_of_repSel hs hc), selChosen, readRep_of hs hc] at hx
    dsimp only at hx
    rw [e1, readRep_of hs hc'] at hx
    cases hx
    refine ⟨z', ?_, r⟩
    rw [select_classGraph (isRep_of_repSel hs hd), selChosen, readRep_of hs hd]
    dsimp only
    rw [e2]; exact readRep_of hs hd'

/-- `BuiltChosen` holds of bodies that are checked where the variables of the reads are
representations and the read expressions themselves type-check over the parameters, on values
related to themselves, or of the classes of such values. -/
theorem builtChosen_of (hch : Choice O P D.F Rep ch) {I : Value → Prop} {Bs : List Built}
    (hT : ∀ a b, Te a b → SameTys O a b)
    (hF : ∀ c θ Ts, D.FT c θ = some Ts → ∀ T ∈ Ts, T.Plain) (hC : ∀ T, D.Cap T → T.Plain)
    (hB : ∀ B ∈ Bs, ∃ g tparams params ptypes r body Rs Ts U,
      lookup_fun (funs P) B.fn = .Ok (.FunDef g tparams params ptypes r body) ∧
        tparams.length = B.targs.length ∧
        List.Forall₂ (fun r R => ∃ s θ sel g, R = ST.rep g θ ∧
          J D O P (bind_types tparams B.targs B.tenv) (params.zip Ts) r.2.1 (.sh (.adt s θ)) ∧
            ReadSel P r.2.2 sel ∧ RepSel P s sel g) B.reads Rs ∧
        J D O P (bind_types tparams B.targs B.tenv) ((B.reads.map (·.1) ++ params).zip (Rs ++ Ts))
          B.body U ∧ U.Plain ∧
        ∀ vs, TypedArgs O P B.fn B.targs B.tenv vs → (∀ v ∈ vs, Within I v) →
          Near D O P Rep Te Ts vs) :
    BuiltChosen O P Rep ch A Bs F I := by
  have cc := calls_class hO hL h hch
  intro B hm
  obtain ⟨g, tparams, params, ptypes, r, body, Rs, Ts, U, hf, hl, hR, hj, hU, hv⟩ := hB B hm
  refine ⟨g, tparams, params, ptypes, r, body, hf, hl, fun vs bs ht hI hbs rs hrs bl bm hl hm => ?_⟩
  obtain ⟨us, hs, hu, hr⟩ := hv vs ht hI
  -- the representations of the variables of the reads are related
  have hrep : RL D O P Rep Te Rs (rs.map (·.1)) (rs.map (·.2)) ∧
      RL D O P Rep Te Rs (rs.map (·.2)) (rs.map (·.1)) := by
    clear hl hm hj
    generalize B.reads = reads at hR hrs
    induction hR generalizing rs with
    | nil => cases hrs; exact ⟨.nil, .nil⟩
    | cons h1 _ ih =>
      cases hrs with
      | cons h2 h3 =>
      obtain ⟨r1, r2⟩ := ih _ h3
      obtain ⟨s, θ, sel, g, rfl, hj_a, e2, e3⟩ := h1
      obtain ⟨n0, c, θ', x, g', sel', e4', e5, e6, e7, e8⟩ := h2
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
      have sy : ∀ {x y}, RepR O P Rep g θ x y → RepR O P Rep g θ y x := fun ⟨a, b, n, c⟩ =>
        ⟨b, a, hL.symm _ _ _ _ _ n (e3 _ e13).1 a b c⟩
      have tr : ∀ {x y z}, RepR O P Rep g θ x y → RepR O P Rep g θ y z → RepR O P Rep g θ x z :=
        fun ⟨a, b, n, c⟩ ⟨_, a', n', c'⟩ => ⟨a, a', hL.trans _ _ _ _ _ _ n n' (e3 _ e13).1 a b a' c c'⟩
      exact ⟨.cons (.rep (tr (sy r) e8)) r1, .cons (.rep (tr (sy e8) r)) r2⟩
  -- the evaluations at values related to themselves
  have go : ∀ {xs ys : List Value} {b b' : List Binding}, RL D O P Rep Te Rs xs ys →
      bind_all (B.reads.map (·.1) ++ params) (xs ++ us) = .Ok b →
      bind_all (B.reads.map (·.1) ++ params) (ys ++ us) = .Ok b' → ∀ n v,
      feval (classGraph O P ch A F) O P n (.Env (bind_types tparams B.targs B.tenv) b) B.body = .Ok v →
      ∃ m w, feval (classGraph O P ch A F) O P m (.Env (bind_types tparams B.targs B.tenv) b') B.body =
        .Ok w ∧ SameV O P v w := by
    intro xs ys b b' h1 h2 h3 n v hn
    obtain ⟨b1, h4, he⟩ := (EnvR.nil (D := D) (O := O) (P := P) (Rep := Rep) (Te := Te)).bind
      (h1.append hr) h2
    rw [h3] at h4; cases h4
    rw [append_env_nil, append_env_nil, List.append_nil] at he
    obtain ⟨w, hw, hr⟩ := (fundamental hO hL h.ok cc n hj (h.refl _) he).1 v hn
    obtain ⟨m, hm⟩ := hw.at
    exact ⟨m, w, hm, r_same hO hL hT hF hC hr hU⟩
  -- those at values of their classes
  have key : ∀ {xs ys : List Value} {b b' : List Binding}, RL D O P Rep Te Rs xs ys →
      bind_all (B.reads.map (·.1) ++ params) (xs ++ vs) = .Ok b →
      bind_all (B.reads.map (·.1) ++ params) (ys ++ vs) = .Ok b' → ∀ n v,
      feval (classGraph O P ch A F) O P n (.Env (bind_types tparams B.targs B.tenv) b) B.body = .Ok v →
      ∃ m w, feval (classGraph O P ch A F) O P m (.Env (bind_types tparams B.targs B.tenv) b') B.body =
        .Ok w ∧ SameV O P v w := by
    intro xs ys b b' h1 h2 h3 n v hn
    rcases hu with rfl | hc
    · exact go h1 h2 h3 n v hn
    · have code := classGraph_code (A := A) hch hc.2 (h.fnClass hc)
      obtain ⟨b1, h4, e1⟩ := (bindSame_class code (bind_types tparams B.targs B.tenv) _
        (sames_append xs hs)).1 b h2
      obtain ⟨v1, hv1, s1⟩ := (e1 _ _).1 v hn
      obtain ⟨b2, h5, e2⟩ := (bindSame_class code (bind_types tparams B.targs B.tenv) _
        (sames_append ys hs)).1 b' h3
      obtain ⟨m, w1, hw1, hw⟩ := go h1 h4 h5 _ v1 hv1
      obtain ⟨b3, h6, e3⟩ := (bindSame_class code (bind_types tparams B.targs B.tenv) _
        (sames_append ys hs)).2 b2 h5
      rw [h3] at h6; cases h6
      obtain ⟨w, hw2, s2⟩ := (e3 _ _).1 w1 hw1
      exact ⟨m, w, hw2, .code s1 hw s2⟩
  exact ⟨key hrep.1 hl hm, key hrep.2 hm hl⟩

end

/-! ## The check -/

/-- A type that is that of the values of a sort that are compared is this sort. -/
theorem stT_adt {E : Bool → Id → Bool} {T : Ty} {s : Id} {θ : List Ty}
    (h : stT E T = .sh (.adt s θ)) : cmpT E false T = true := by
  cases T <;> simp only [stT, shapeT, ST.sh.injEq, reduceCtorEq] at h
  all_goals (split at h <;> simp_all [cmpT])

section
variable (P : Program) (dc : Decls)

/-- The type of the variable that stands for a read of an expression over the parameters, checked
with `K` in the types `Γ` of these. -/
def readType (K : Table) (Γ : List (Id × ST)) (r : Id × Expr × Id) : Option ST :=
  match infer K Γ false r.2.1, readSelB P r.2.2 with
  | some (.sh (.adt s θ)), some sel =>
    match Decls.rep P s with
    | some (sel', g) => if sel' = sel then some (.rep g θ) else none
    | none => none
  | _, _ => none

/-- The types of the variables of the reads. -/
def readTypes (K : Table) (Γ : List (Id × ST)) : List (Id × Expr × Id) → Option (List ST)
  | [] => some []
  | r :: rs => match readType P K Γ r, readTypes K Γ rs with
    | some R, some Rs => some (R :: Rs)
    | _, _ => none

/-- The body has a type whose values hold no representation, where the parameters of the function
have the types of the check and the variables of the reads are representations. -/
def Decls.builtOk (B : Built) : Bool :=
  match lookup_fun (funs P) B.fn with
  | .Ok (.FunDef _ xs params ptypes _ _) =>
    let ts := erase_all (subst_types (zip_params xs B.targs) ptypes)
    let Ts := stA dc.E ts
    let K := dc.table P (zip_params xs B.targs)
    B.tenv.isEmpty && xs.length == B.targs.length && ts.all (okB dc.E dc.data) &&
      match readTypes P K (params.zip Ts) B.reads with
      | some Rs => match infer K ((B.reads.map (·.1) ++ params).zip (Rs ++ Ts)) false B.body with
        | some U => U.plain
        | none => false
      | none => false
  | _ => false

variable {P} {dc}

theorem readTs_ok {K : Table} {D : Rules} {O : Oracle} {tys : List TypeBinding}
    (hK : K.Sound D O P tys) {Γ : List (Id × ST)} :
    ∀ {rs : List (Id × Expr × Id)} {Rs : List ST},
    readTypes P K Γ rs = some Rs → List.Forall₂ (fun r R => ∃ s θ sel g, R = ST.rep g θ ∧
      J D O P tys Γ r.2.1 (.sh (.adt s θ)) ∧ ReadSel P r.2.2 sel ∧ RepSel P s sel g) rs Rs
  | [], _, h => by cases h; exact .nil
  | r :: rs, _, h => by
    simp only [readTypes] at h
    split at h <;> cases h
    next R Rs h1 h2 =>
    refine .cons ?_ (readTs_ok hK h2)
    unfold readType at h1
    split at h1 <;> try cases h1
    next s θ sel e1 e2 =>
    split at h1 <;> try cases h1
    next sel' g e3 =>
    split at h1 <;> cases h1
    next e =>
    exact ⟨s, θ, sel, g, rfl, infer_sound hK _ _ _ e1, readSelB_iff.mp e2, e ▸ rep_ok e3⟩

end

variable {dc : Decls} {P : Program}

/-- `BuiltChosen` holds of the bodies `Bs` that pass the check, in a program that the check accepts
and for the least members of the classes, under what `assumption_of_check_fns` asks. -/
theorem built_of_check {O : Oracle} {P0 : Program} {F I : Value → Prop}
    {Rep : Id → List Ty → Value → Prop} {vars : List (Id × Ty)} {qs : List Expr}
    {Bs : List Built} (hc : dc.check P vars qs = true) (hb : Bs.all (dc.builtOk P) = true)
    (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hD : dc.Laws P O Rep) (hF : dc.Fns P O Rep F)
    (hA : dc.qfn = true → ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O))
    (hR : ClassDiscipline dc.E ((dc.rules P O).Coded O P Rep) (dc.rules P O) O P Rep (SameTys O) I)
    (hQ : HasQuotients P) :
    BuiltChosen O P Rep (least O P (fieldShapes P) Rep) dc.A Bs F I := by
  have hck := checked_prog_classes hc hO hT hL hS hD hF hA hQ
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, c3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  refine builtChosen_of hO hL hck (choice_least hO hL) (fun _ _ h => h) ?_ (fun _ h => h)
    fun B hm => ?_
  · intro c θ Ts hf T hm
    simp only [Decls.rules, Decls.ft] at hf
    split at hf
    · cases hf
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨ts, -, rfl⟩ := hf
    exact stA_plain ts T hm
  · have h := List.all_eq_true.1 hb B hm
    unfold Decls.builtOk at h
    split at h
    case h_2 => cases h
    next g xs params ptypes r body hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    rw [h0]
    split at h3
    case h_2 => cases h3
    next Rs hRs =>
    split at h3
    case h_2 => cases h3
    next U hU =>
    have e : erase_all (resolveA (bind_types xs B.targs []) ptypes) =
        erase_all (subst_types (zip_params xs B.targs) ptypes) := by
      rw [← QEquiv.erase_subst_resolveA _ hO.toSoundRest, env_subst_closed hO.toSoundRest]
    have hK := table_sound (P := P) (dc := dc) (xs := xs) (θ := B.targs)
      (tys := bind_types xs B.targs []) hO (.refl _)
    refine ⟨g, xs, params, ptypes, r, body, Rs,
      stA dc.E (erase_all (subst_types (zip_params xs B.targs) ptypes)), U, hf, h1,
      readTs_ok hK hRs, infer_sound hK _ _ _ hU, ST.plain_ok h3, fun vs ht hI => ?_⟩
    have ht' : ∃ bs, O.have_types P (.Env (bind_types xs B.targs []) bs) vs ptypes = true := by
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
      (env := .Env (bind_types xs B.targs []) bs) (fun t ht => okB_ok (h2 t ht)) ht' hI

end Inox.Quotient
