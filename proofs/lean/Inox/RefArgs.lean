/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefTypes
public import Inox.PairTyping
public import Inox.EncodesMove
public import Inox.RefMono
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The arguments of functions whose parameters have refinements

The parameters of a function may be of refined types, such as `{x : Int | 0 ≤ x}`, or of bags, sets, maps
and tuples of these. A typed argument of the encoding of the function relates to a typed argument of the
function (`TypedAlike`), and it is also of the type without its refinements, where the encoded program admits
the function (`refArg_alike`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

/-- The type `t` of a parameter, what the encoder makes of it, and the kind of its values: a type of
`ParamKind` without refinements, one that refines such types by predicates of the signature, a type of
tuples, bags, sets or maps of these, or a dependent type of tuples of these, whose components may be refined
by predicates that mention the components before them. These components, with their kinds, are `Γ`, the last
first. The sorts at type arguments with refinements are those of `D`, with the kinds of their values. -/
inductive RefArg (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (D : Id → List Ty → List Ty → Kind → Prop) : List (Id × Kind) → Ty → Ty → Kind → Prop
  | base {Γ : List (Id × Kind)} {t : Ty} {k : Kind} (he : erase t = t) (h : ParamKind S N Te t (encTy N t) k) :
      RefArg S N Te D Γ t (encTy N t) k
  | refine {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr} (h : RefArg S N Te D [] t t' k)
      (hp : S.refine Te Γ k x p p') : RefArg S N Te D Γ (.RefinementType x t p) (.RefinementType x t' p') k
  | tupleNil {Γ : List (Id × Kind)} : RefArg S N Te D Γ (.TupleType []) (.TupleType []) (.tuple [])
  | tupleCons {Γ : List (Id × Kind)} {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind}
      (h : RefArg S N Te D [] t t' k) (hr : RefArg S N Te D [] (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      RefArg S N Te D Γ (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))
  | bag {Γ : List (Id × Kind)} {i : Nat} {A A' : Ty} {k : Kind} (h : RefArg S N Te D [] A A' k) (hk : BagKind S i k)
      (hT : Te i (erase A)) : RefArg S N Te D Γ (.BagType A) (.ADTType N.wbag [A']) (.bag i)
  | set {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (h : RefArg S N Te D [] A A' k) (hk : Fo S k)
      (hn : noBag N (erase A) = true) : RefArg S N Te D Γ (.SetType A) (.SetType A') (.set k)
  | map {Γ : List (Id × Kind)} {A A' B B' : Ty} {kk kv : Kind} (h : RefArg S N Te D [] A A' kk)
      (h' : RefArg S N Te D [] B B' kv) (hk : Fo S kk) (hn : noBag N (erase A) = true)
      (hm : noBag N (erase B) = true) (hkk : S.keyTy Te kk (erase A)) : RefArg S N Te D Γ (.MapType A B) (.MapType A' B') (.map kk kv)
  | sigmaLast {Γ : List (Id × Kind)} {U U' : Ty} {k : Kind} (h : RefArg S N Te D Γ U U' k) :
      RefArg S N Te D Γ (.SigmaType [] U) (.SigmaType [] U') (.tuple [k])
  | sigmaCons {Γ : List (Id × Kind)} {x : Id} {A A' U U' : Ty} {ps ps' : List Param} {k : Kind}
      {ks : List Kind} (h : RefArg S N Te D Γ A A' k)
      (hr : RefArg S N Te D ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)) :
      RefArg S N Te D Γ (.SigmaType (.Param x A :: ps) U) (.SigmaType (.Param x A' :: ps') U') (.tuple (k :: ks))
  /-- A sort at type arguments of these types. -/
  | inst {Γ : List (Id × Kind)} {s : Id} {args args' : List Ty} {k : Kind} (h : D s args args' k)
      (he : erase_all args' = encTys N (erase_all args)) :
      RefArg S N Te D Γ (.ADTType s args) (.ADTType s args') k

/-- The type arguments one by one, without their refinements. -/
theorem erase_all_getElem? : ∀ (ts : List Ty) (j : Nat), (erase_all ts)[j]? = ts[j]?.map erase
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, j + 1 => by simpa [erase_all] using erase_all_getElem? ts j

/-- The encodings of the type arguments one by one. -/
theorem encTys_getElem? (N : Names) : ∀ (ts : List Ty) (j : Nat), (encTys N ts)[j]? = ts[j]?.map (encTy N)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, j + 1 => by simpa [encTys] using encTys_getElem? N ts j

theorem length_erase_all : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, length_erase_all ts]

/-- The parameters of a signature are those of one with more elements and functions. -/
theorem RefArg.move {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {D : Id → List Ty → List Ty → Kind → Prop} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}
    (h : RefArg S N Te D Γ t t' k) : RefArg (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te D Γ t t' k := by
  induction h with
  | base he h => exact .base he (h.move hX)
  | refine _ hp ih => exact .refine ih hp
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | bag _ hk hT ih => exact .bag ih (hX.bag _ _ hk) hT
  | set _ hk hn ih => exact .set ih (hk.move hX) hn
  | map _ _ hk hn hm hkk ih ih' => exact .map ih ih' (hk.move hX) hn hm (hX.keys _ _ _ hkk)
  | sigmaLast _ ih => exact .sigmaLast ih
  | sigmaCons _ _ ih ihr => exact .sigmaCons ih ihr
  | inst h he => exact .inst h he

/-- The encoder makes of a type without its refinements what it makes of the type, without these. -/
theorem RefArg.erased {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {D : Id → List Ty → List Ty → Kind → Prop} {Γ : List (Id × Kind)} {t t' : Ty}
    {k : Kind} (h : RefArg S N Te D Γ t t' k) : erase t' = encTy N (erase t) := by
  induction h with
  | base he _ => rw [erase_enc, he]
  | refine _ _ ih => simpa only [erase] using ih
  | tupleNil => simp only [erase, erase_all, encTy, encTys]
  | tupleCons _ _ ih ihr =>
    simp only [erase, encTy, Ty.TupleType.injEq] at ihr
    simp only [erase, erase_all, encTy, encTys, ih, ihr]
  | bag _ _ _ ih => simp only [erase, erase_all, encTy, ih]
  | set _ _ _ ih => simp only [erase, encTy, ih]
  | map _ _ _ _ _ _ ih ih' => simp only [erase, encTy, ih, ih']
  | sigmaLast _ ih => simp only [erase, erase_params, append_types, encTy, encTys, ih]
  | sigmaCons _ _ ih ihr =>
    simp only [erase, encTy, Ty.TupleType.injEq] at ihr
    simp only [erase, erase_params, append_types, encTy, encTys, ih, ihr]
  | inst _ he => simp only [erase, encTy, he]

/-- A type of `RefArg` without its refinements is one, where the sorts of `D` are of it without theirs. -/
theorem RefArg.plain {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {D : Id → List Ty → List Ty → Kind → Prop}
    (hD : ∀ s args args' k, D s args args' k → D s (erase_all args) (encTys N (erase_all args)) k)
    {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (h : RefArg S N Te D Γ t t' k) :
    ∀ Δ, RefArg S N Te D Δ (erase t) (encTy N (erase t)) k := by
  induction h with
  | base he h => intro Δ; rw [he]; exact .base he h
  | refine _ _ ih => intro Δ; simpa only [erase] using ih Δ
  | tupleNil => intro Δ; simp only [erase, erase_all, encTy, encTys]; exact .tupleNil
  | tupleCons _ _ ih ihr =>
    intro Δ
    have ihr := ihr []
    simp only [erase, encTy] at ihr
    simp only [erase, erase_all, encTy, encTys]
    exact .tupleCons (ih []) ihr
  | bag _ hk hT ih => intro Δ; simp only [erase, encTy]; exact .bag (ih []) hk (by rw [erase_erase]; exact hT)
  | set _ hk hn ih => intro Δ; simp only [erase, encTy]; exact .set (ih []) hk (by rw [erase_erase]; exact hn)
  | map _ _ hk hn hm hkk ih ih' =>
    intro Δ
    simp only [erase, encTy]
    exact .map (ih []) (ih' []) hk (by rw [erase_erase]; exact hn) (by rw [erase_erase]; exact hm)
      (by rw [erase_erase]; exact hkk)
  | sigmaLast _ ih =>
    intro Δ
    simp only [erase, erase_params, append_types, encTy, encTys]
    exact .tupleCons (ih []) .tupleNil
  | sigmaCons _ _ ih ihr =>
    intro Δ
    have ihr := ihr []
    simp only [erase, encTy] at ihr
    simp only [erase, erase_params, append_types, encTy, encTys]
    exact .tupleCons (ih []) ihr
  | inst h _ =>
    intro Δ
    simp only [erase, encTy]
    exact .inst (hD _ _ _ _ h) (by rw [erase_all_enc, erase_all_erase_all])

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values of `t` below the size `n` in the variables `vars` of the input and those of `t'` in the variables `vars'`
of the encoded program relate, and their typing is well-founded. -/
structure AlikeBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (n : Nat) (vars vars' : List Binding) (t t' : Ty)
    (k : Kind) : Prop where
  wfS : ∀ v, sizeOf v < n → O.WF (.has_type Ps (.Env [] vars) v t)
  wfP : ∀ v', sizeOf v' < n → O.WF (.has_type P (.Env [] vars') v' t')
  fwd : ∀ v, sizeOf v < n → O.has_type Ps (.Env [] vars) v t = true →
    ∃ v', O.Det (.has_type P (.Env [] vars') v' t') true ∧ Rel O P N R E T0 S k v v'
  back : ∀ v', sizeOf v' < n → O.has_type P (.Env [] vars') v' t' = true →
    ∃ v, O.Det (.has_type Ps (.Env [] vars) v t) true ∧ Rel O P N R E T0 S k v v'

theorem TypedBelow.at {n : Nat} {t t' : Ty} {k : Kind} (h : TypedBelow O Ps P N R E T0 S [] [] t t' k n)
    (vars vars' : List Binding) : AlikeBelow O Ps P N R E T0 S n vars vars' t t' k :=
  ⟨fun v => h.wfS vars v, fun v => h.wfP vars' v, h.fwd vars vars', h.back vars vars'⟩

theorem typedBelow_of_at {n : Nat} {t t' : Ty} {k : Kind}
    (h : ∀ vars vars', AlikeBelow O Ps P N R E T0 S n vars vars' t t' k) :
    TypedBelow O Ps P N R E T0 S [] [] t t' k n :=
  ⟨fun vars v => (h vars []).wfS v, fun vars v => (h [] vars).wfP v, fun vars vars' => (h vars vars').fwd,
    fun vars vars' => (h vars vars').back⟩

section
variable (hO : O.Sound)
include hO

/-- The typing of a refined type is well-founded where that of the type is, and the predicate is on the
values of the type. -/
theorem wf_refined {Q : Program} {tenv : List TypeBinding} {vars : List Binding} {v : Value} {x : Id}
    {t : Ty} {p : Expr} (h1 : O.WF (.has_type Q (.Env tenv vars) v t))
    (h2 : O.has_type Q (.Env tenv vars) v t = true → O.WF (.holds Q (.Env tenv (.Binding x v :: vars)) p)) :
    O.WF (.has_type Q (.Env tenv vars) v (.RefinementType x t p)) :=
  ⟨_, Oracle.Det.step (β := O.has_type Q (.Env tenv vars) v t &&
      O.holds Q (.Env tenv (.Binding x v :: vars)) p) fun qa hqa => by
    have e := hqa _ _ (hO.det_answer h1)
    cases hb : O.has_type Q (.Env tenv vars) v t with
    | false =>
      have e : qa (.has_type Q (.Env tenv vars) v t) = false := e.trans hb
      cases v <;> simp only [Oracle.rhsWith, e, Bool.false_and]
    | true =>
      have e : qa (.has_type Q (.Env tenv vars) v t) = true := e.trans hb
      have e2 := hqa _ _ (hO.det_answer (h2 hb))
      simp only [Oracle.answer] at e2
      cases v <;> simp only [Oracle.rhsWith, env_bind, e, e2]⟩

theorem refined_iff {Q : Program} {tenv : List TypeBinding} {vars : List Binding} {v : Value} {x : Id}
    {t : Ty} {p : Expr} (hw : O.WF (.has_type Q (.Env tenv vars) v (.RefinementType x t p))) :
    O.has_type Q (.Env tenv vars) v (.RefinementType x t p) = true ↔
      O.has_type Q (.Env tenv vars) v t = true ∧ O.holds Q (.Env tenv (.Binding x v :: vars)) p = true := by
  rw [hO.has_type _ _ _ _ hw]
  cases v <;> simp only [env_bind, Bool.and_eq_true]

omit hO in
/-- The typing of a dependent tuple is well-founded where that of its components is. -/
theorem wf_sigma {Q : Program} {env : Env} {v : Value} {ps : List Param} {U : Ty}
    (h : ∀ vs, v = .TupleV vs → O.WF (.sigma_has_type Q env vs ps U)) :
    O.WF (.has_type Q env v (.SigmaType ps U)) := by
  cases v
  case TupleV vs =>
    obtain ⟨β, hβ⟩ := h vs rfl
    exact ⟨β, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith]; exact hqa _ _ hβ⟩
  all_goals exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩

omit hO in
theorem wf_sigma_nil {Q : Program} {env : Env} {vs : List Value} {U : Ty}
    (h : ∀ v, vs = [v] → O.WF (.has_type Q env v U)) : O.WF (.sigma_has_type Q env vs [] U) := by
  match vs, h with
  | [v], h =>
    obtain ⟨β, hβ⟩ := h v rfl
    exact ⟨β, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith]; exact hqa _ _ hβ⟩
  | [], _ => exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩
  | _ :: _ :: _, _ => exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩

theorem wf_sigma_cons {Q : Program} {env : Env} {vs : List Value} {x : Id} {A U : Ty} {ps : List Param}
    (h1 : ∀ v rest, vs = v :: rest → O.WF (.has_type Q env v A))
    (h2 : ∀ v rest, vs = v :: rest → O.has_type Q env v A = true →
      O.WF (.sigma_has_type Q (env_bind env x v) rest ps U)) :
    O.WF (.sigma_has_type Q env vs (.Param x A :: ps) U) := by
  match vs, h1, h2 with
  | [], _, _ => exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩
  | v :: rest, h1, h2 =>
    have h1 := h1 v rest rfl
    exact ⟨_, Oracle.Det.step (β := O.has_type Q env v A &&
        O.sigma_has_type Q (env_bind env x v) rest ps U) fun qa hqa => by
      have e := hqa _ _ (hO.det_answer h1)
      cases hb : O.has_type Q env v A with
      | false =>
        have e : qa (.has_type Q env v A) = false := e.trans hb
        simp only [Oracle.rhsWith, e, Bool.false_and]
      | true =>
        have e : qa (.has_type Q env v A) = true := e.trans hb
        have e2 := hqa _ _ (hO.det_answer (h2 v rest rfl hb))
        simp only [Oracle.answer] at e2
        simp only [Oracle.rhsWith, e, e2]⟩

/-- The typing of a dependent tuple asks that of its components. -/
theorem wf_sigma_of {Q : Program} {env : Env} {vs : List Value} {ps : List Param} {U : Ty}
    (h : O.WF (.has_type Q env (.TupleV vs) (.SigmaType ps U))) : O.WF (.sigma_has_type Q env vs ps U) :=
  hO.wf_sub h _ (by simp [Oracle.rhsWith, flipAt, Oracle.answer])

end

/-- The values of a type of `RefArg` below the size `n` and those of its encoding relate, in variables that give the
components before it values that relate, where those of the sorts of `D` do. -/
theorem refArg_below (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hTW : O.Answered) {Te : Nat → Ty → Prop}
    (hT : TysAt O N S.quant Te T0 [] []) {D : Id → List Ty → List Ty → Kind → Prop} {n : Nat}
    (hD : ∀ s args args' k, D s args args' k →
      TypedBelow O Ps P N R E T0 S [] [] (.ADTType s args) (.ADTType s args') k n)
    {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (h : RefArg S N Te D Γ t t' k) :
    ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → AlikeBelow O Ps P N R E T0 S n vars vars' t t' k := by
  have hO := hB.sound
  have r0 := Inox.Bridge.resolve_empty hO
  have rs0 := Inox.Bridge.resolve_all_empty hO
  -- a type whose values relate in all variables
  have all : ∀ {Γ t t' k}, TypedBelow O Ps P N R E T0 S [] [] t t' k n →
      ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → AlikeBelow O Ps P N R E T0 S n vars vars' t t' k :=
    fun h vars vars' _ => h.at vars vars'
  have of := fun {t t' k} (h : ∀ vars vars', RelEnv O P N R E T0 S [] vars vars' →
      AlikeBelow O Ps P N R E T0 S n vars vars' t t' k) =>
    typedBelow_of_at (t := t) (t' := t') (k := k) fun vars vars' => h vars vars' (.nil vars vars')
  induction h with
  | base he h => exact all ((param_alike hB hSo hC hT h).below hO n)
  | @refine Γ t t' k x p p' h hp ih =>
    have h1 := of ih
    intro vars vars' hΓ
    have hp := hB.refined _ _ _ _ _ _ hp _ _ hT vars vars' hΓ
    have wS : ∀ v, sizeOf v < n → O.WF (.has_type Ps (.Env [] vars) v (.RefinementType x t p)) := fun v hs =>
      wf_refined hO (h1.wfS vars v hs) fun hv =>
        let ⟨v', _, hr⟩ := h1.fwd vars vars' v hs hv
        (hp v v' hr).1
    have wP : ∀ v', sizeOf v' < n → O.WF (.has_type P (.Env [] vars') v' (.RefinementType x t' p')) := fun v' hs =>
      wf_refined hO (h1.wfP vars' v' hs) fun hv =>
        let ⟨v, _, hr⟩ := h1.back vars vars' v' hs hv
        (hp v v' hr).2.1
    refine ⟨wS, wP, fun v hs hv => ?_, fun v' hs hv => ?_⟩
    · obtain ⟨hv, hq⟩ := (refined_iff hO (wS v hs)).1 hv
      obtain ⟨v', hv', hr⟩ := h1.fwd vars vars' v hs hv
      obtain ⟨-, w, e⟩ := hp v v' hr
      exact ⟨v', refine_det (γ := true) hv' fun _ => hO.det_true w (e.symm.trans hq), hr⟩
    · obtain ⟨hv, hq⟩ := (refined_iff hO (wP v' hs)).1 hv
      obtain ⟨v, hv1, hr⟩ := h1.back vars vars' v' hs hv
      obtain ⟨w, -, e⟩ := hp v v' hr
      exact ⟨v, refine_det (γ := true) hv1 fun _ => hO.det_true w (e.trans hq), hr⟩
  | tupleNil => exact all ((nil_alike hO).below hO n)
  | tupleCons _ _ ih ihr => exact all ((cons_below hO (of ih) (of ihr)).mono (Nat.le_succ n))
  | @bag Γ i A A' k h hk hi ih =>
    have eS : erase A = T0 i := by have := hT.1 i _ hi; rwa [r0, erase_erase] at this
    exact all ((bag_below hB.toBaseCore (of ih) hk (by rw [r0]; exact eS)
      (by rw [rs0]; simp only [erase_all, h.erased, eS])).mono (Nat.le_succ n))
  | @set Γ A A' k h hk hn ih =>
    exact all ((set_below hB.toBaseCore (of ih) hk (by rw [r0, r0]; exact ⟨h.erased, hn⟩)).mono (Nat.le_succ n))
  | @map Γ A A' B B' kk kv h h' hk hn hm hkk ih ih' =>
    exact all ((map_below hB.toBaseCore (of ih) (of ih') hk (by rw [r0, r0]; exact ⟨h.erased, hn⟩)
      (by rw [r0, r0]; exact ⟨h'.erased, hm⟩)
      (by have := hB.keyAt _ _ _ _ hkk _ _ hT; simp only [r0, erase_erase] at this ⊢; exact this)).mono (Nat.le_succ n))
  | @sigmaLast Γ U U' k h ih =>
    intro vars vars' hΓ
    have a := ih vars vars' hΓ
    have sz : ∀ {u : Value}, sizeOf (Value.TupleV [u]) < n → sizeOf u < n := fun h =>
      Nat.lt_trans (tuple_size (vs := [])).1 h
    refine ⟨fun v hs => wf_sigma fun vs e => wf_sigma_nil fun u e' => a.wfS u (sz (e' ▸ e ▸ hs)),
      fun v hs => wf_sigma fun vs e => wf_sigma_nil fun u e' => a.wfP u (sz (e' ▸ e ▸ hs)), fun v hs hv => ?_,
      fun v' hs hv => ?_⟩
    · obtain ⟨u, rfl, hu⟩ := (sigma_nil_typed_iff hO hTW).1 hv
      obtain ⟨u', hu', hr⟩ := a.fwd u (sz hs) hu
      refine ⟨.TupleV [u'], hO.det_true (wf_sigma fun vs e => wf_sigma_nil fun u e' => ?_)
        ((sigma_nil_typed_iff hO hTW).2 ⟨u', rfl, hO.det hu'⟩), .tupleCons hr .tupleNil⟩
      cases e
      cases e'
      exact hu'.wf
    · obtain ⟨u', rfl, hu'⟩ := (sigma_nil_typed_iff hO hTW).1 hv
      obtain ⟨u, hu, hr⟩ := a.back u' (sz hs) hu'
      refine ⟨.TupleV [u], hO.det_true (wf_sigma fun vs e => wf_sigma_nil fun u e' => ?_)
        ((sigma_nil_typed_iff hO hTW).2 ⟨u, rfl, hO.det hu⟩), .tupleCons hr .tupleNil⟩
      cases e
      cases e'
      exact hu.wf
  | @sigmaCons Γ x A A' U U' ps ps' k ks h hr ih ihr =>
    intro vars vars' hΓ
    have a := ih vars vars' hΓ
    -- the components after the first, in the variables that give the first one values that relate
    have tail := fun w w' (hr : Rel O P N R E T0 S k w w') => ihr _ _ (hΓ.cons (x := x) hr)
    -- the typing of a dependent tuple is well-founded where that of its components is
    have pair : ∀ {Q : Program} {env : Env} {A U : Ty} {ps : List Param} {w : Value} {ws : List Value},
        O.WF (.has_type Q env w A) → (O.has_type Q env w A = true →
          O.WF (.has_type Q (env_bind env x w) (.TupleV ws) (.SigmaType ps U))) →
            O.WF (.has_type Q env (.TupleV (w :: ws)) (.SigmaType (.Param x A :: ps) U)) := fun h1 h2 =>
      wf_sigma fun vs e => by
        cases e
        exact wf_sigma_cons hO (fun _ _ e => by cases e; exact h1) fun _ _ e hw => by
          cases e; exact wf_sigma_of hO (h2 hw)
    have none : ∀ {Q : Program} {env : Env} {v : Value} {A U : Ty} {ps : List Param}, (∀ w ws, v ≠ .TupleV (w :: ws)) →
        O.WF (.has_type Q env v (.SigmaType (.Param x A :: ps) U)) := fun h =>
      wf_sigma fun vs e => wf_sigma_cons hO (fun w ws e' => absurd (e.trans (by rw [e'])) (h w ws))
        fun w ws e' => absurd (e.trans (by rw [e'])) (h w ws)
    refine ⟨fun v hs => ?_, fun v hs => ?_, fun v hs hv => ?_, fun v' hs hv => ?_⟩
    · by_cases hv : ∃ w ws, v = .TupleV (w :: ws)
      · obtain ⟨w, ws, rfl⟩ := hv
        have sz := tuple_size (v := w) (vs := ws)
        exact pair (a.wfS w (by omega)) fun hw =>
          let ⟨w', _, hr⟩ := a.fwd w (by omega) hw
          (tail w w' hr).wfS (.TupleV ws) (by omega)
      · exact none fun w ws e => hv ⟨w, ws, e⟩
    · by_cases hv : ∃ w ws, v = .TupleV (w :: ws)
      · obtain ⟨w', ws, rfl⟩ := hv
        have sz := tuple_size (v := w') (vs := ws)
        exact pair (a.wfP w' (by omega)) fun hw =>
          let ⟨w, _, hr⟩ := a.back w' (by omega) hw
          (tail w w' hr).wfP (.TupleV ws) (by omega)
      · exact none fun w ws e => hv ⟨w, ws, e⟩
    · obtain ⟨w, ws, rfl, hw, hws⟩ := (sigma_cons_typed_iff hO hTW).1 hv
      have sz := tuple_size (v := w) (vs := ws)
      obtain ⟨w', hw', hr⟩ := a.fwd w (by omega) hw
      obtain ⟨u', hu', hR⟩ := (tail w w' hr).fwd _ (by omega) hws
      obtain ⟨_, ws', e, rfl⟩ := rel_tuple_inv hR rfl
      cases e
      exact ⟨.TupleV (w' :: ws'), hO.det_true (pair hw'.wf fun _ => hu'.wf)
        ((sigma_cons_typed_iff hO hTW).2 ⟨w', ws', rfl, hO.det hw', hO.det hu'⟩), .tupleCons hr hR⟩
    · obtain ⟨w', ws', rfl, hw', hws'⟩ := (sigma_cons_typed_iff hO hTW).1 hv
      have sz := tuple_size (v := w') (vs := ws')
      obtain ⟨w, hw, hr⟩ := a.back w' (by omega) hw'
      obtain ⟨u, hu, hR⟩ := (tail w w' hr).back _ (by omega) hws'
      obtain ⟨ws, _, rfl, e⟩ := rel_tuple_inv hR rfl
      cases e
      exact ⟨.TupleV (w :: ws), hO.det_true (pair hw.wf fun _ => hu.wf)
        ((sigma_cons_typed_iff hO hTW).2 ⟨w, ws, rfl, hO.det hw, hO.det hu⟩), .tupleCons hr hR⟩
  | inst h _ => exact all (hD _ _ _ _ h)

/-! ## Sorts at type arguments with refinements -/

open Inox.Local Inox.TypeFree

mutual
/-- Types that stand for each other do so both ways. -/
theorem ts_symm {ok : Id → Bool} : ∀ {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {T1 T2 : Ty},
    TS ok e1 w1 T1 e2 w2 T2 → TS ok e2 w2 T2 e1 w1 T1
  | _, _, _, _, _, _, .refl => .refl
  | _, _, _, _, _, _, .prim h => .prim h
  | _, _, _, _, _, _, .adt0 => .adt0
  | _, _, _, _, _, _, .left hl h => .right hl (ts_symm h)
  | _, _, _, _, _, _, .right hl h => .left hl (ts_symm h)
  | _, _, _, _, _, _, .both hl hl' h => .both hl' hl (ts_symm h)
  | _, _, _, _, _, _, .unbound hl hl' => .unbound hl' hl
  | _, _, _, _, _, _, .tuple h => .tuple (tss_symm h)
  | _, _, _, _, _, _, .set h => .set (ts_symm h)
  | _, _, _, _, _, _, .bag h => .bag (ts_symm h)
  | _, _, _, _, _, _, .map h h' => .map (ts_symm h) (ts_symm h')
  | _, _, _, _, _, _, .adt hs h => .adt hs (tss_symm h)
theorem tss_symm {ok : Id → Bool} : ∀ {e1 e2 : List TypeBinding} {w1 w2 : List Binding} {ts1 ts2 : List Ty},
    TSs ok e1 w1 ts1 e2 w2 ts2 → TSs ok e2 w2 ts2 e1 w1 ts1
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons h hs => .cons (ts_symm h) (tss_symm hs)
end

/-- The type `F` of a field in the input and that in its encoding, `F'`, of the sort at the type arguments `args` of the
input and `args'` of the encoded program: they refine a type `B` and its encoding by predicates of `pred`, and `B` at
these type arguments is a type of `RefArg`. -/
def InstField (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (D : Id → List Ty → List Ty → Kind → Prop)
    (pred : Kind → Id → Expr → Expr → Prop) (okS okP : Id → Bool) (tps : List Id) (args args' : List Ty)
    (F F' : Ty) (k : Kind) : Prop :=
  ∃ B, FieldEnc N (pred k) F F' B ∧ plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B = true ∧
    plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) = true ∧
      RefArg S N Te D [] (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k

/-- The sort `s` at the type arguments `args`, whose values are of the kind `k`, is defined by the program `P` as the
encoding of the one of `Ps`, at the type arguments `args'`, with fields of the types of `InstField`. -/
structure RefInst (Ps P : Program) (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (D : Id → List Ty → List Ty → Kind → Prop)
    (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop) (okS okP : Id → Bool) (s : Id)
    (args args' : List Ty) (k : Kind) (tps : List Id) : Prop where
  len : args.length = tps.length
  noBag : noBags N (erase_all args) = true
  erased : erase_all args' = encTys N (erase_all args)
  /-- The sort without the refinements is one of `D`. -/
  plain : D s (erase_all args) (encTys N (erase_all args)) k
  fineS : okS s = true
  fineP : okP s = true
  flatS : ∀ A ∈ args, NoFunTy okS A
  flatP : ∀ A ∈ args', NoFunTy okP A
  sortS : SortDef Ps s tps (S.invs s)
  sortP : SortDef P s tps (S.invs s)
  ctorS : ∀ c ps, CtorDef Ps c s ps → ∃ ps' ks, CtorDef P c s ps' ∧ CtorKind S c s args k ks ∧
    FieldsRel (InstField S N Te D (pred s (erase_all args) tps) okS okP tps args args') ps ps' ks
  ctorP : ∀ c ps, CtorDef P c s ps → ∃ ps', CtorDef Ps c s ps'

/-- The sorts of `D`, at their type arguments, are of `RefInst`, where the truth of the invariants and of the predicates
of the types of fields depends only on what the type arguments are without refinements, at which it is the same in both
programs. -/
structure RefSorts (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Te : Nat → Ty → Prop)
    (D : Id → List Ty → List Ty → Kind → Prop) (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop)
    (okS okP : Id → Bool) : Prop where
  sortsS : ErasedSorts O Ps okS
  sortsP : ErasedSorts O P okP
  /-- The sort of the encodings of bags. -/
  wbag : okP N.wbag = true
  inst : ∀ s args args' k, D s args args' k → ∃ tps, RefInst Ps P S N Te D pred okS okP s args args' k tps
  invs : ∀ s args args' k, D s args args' k → InvAlike O Ps P N R E T0 S s (erase_all args) k
  preds : ∀ s args args' k tps, D s args args' k → args.length = tps.length →
    PredsAlike O Ps P N R E T0 S (pred s (erase_all args) tps) (bind_types tps (erase_all args) [])
      (bind_types tps (encTys N (erase_all args)) [])
  /-- The predicates of the types of fields. -/
  moves : ∀ s args args' k tps, D s args args' k → SortDef Ps s tps (S.invs s) → ∀ k' x p p', pred s (erase_all args) tps k' x p p' →
    HoldsErased O Ps p ∧ HoldsErased O P p'

/-- The values of the types of a field below a size, in the environments that bind the type arguments. -/
theorem field_inst_below (hO : O.Sound) {tps : List Id} {args args' : List Ty} {n : Nat} {k : Kind} {okS okP : Id → Bool}
    (hS : ErasedSorts O Ps okS) (hP : ErasedSorts O P okP) {pred : Id → Expr → Expr → Prop}
    (hp : ∀ x p p', pred x p p' → ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
      O.WF (.holds Ps (.Env (bind_types tps args []) (.Binding x v :: vars)) p) ∧
        O.WF (.holds P (.Env (bind_types tps args' []) (.Binding x v' :: vars')) p') ∧
          O.holds Ps (.Env (bind_types tps args []) (.Binding x v :: vars)) p =
            O.holds P (.Env (bind_types tps args' []) (.Binding x v' :: vars')) p')
    {F F' B : Ty} (h : FieldEnc N pred F F' B)
    (h1 : plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B = true)
    (h2 : plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) = true)
    (hf : TypedBelow O Ps P N R E T0 S [] [] (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k n) :
    FieldBelow O Ps P N R E T0 S (bind_types tps args []) (bind_types tps args' []) F F' k n := by
  induction h with
  | @base B he =>
    have dS := fun vars v β => (⟨det_has_type_ts (v := v) (β := β) hO hS.plain (ts_args vars h1),
      det_has_type_ts hO hS.plain (ts_symm (ts_args (t2 := []) vars h1))⟩ : _ ↔ _)
    have dP := fun vars v β => (⟨det_has_type_ts (v := v) (β := β) hO hP.plain (ts_args vars h2),
      det_has_type_ts hO hP.plain (ts_symm (ts_args (t2 := []) vars h2))⟩ : _ ↔ _)
    exact ⟨fun v hv => ⟨_, fun vars => (dS vars v _).2 (hO.det_answer (hf.wfS [] v hv))⟩,
      fun v hv => ⟨_, fun vars => (dP vars v _).2 (hO.det_answer (hf.wfP [] v hv))⟩,
      fun v hv ht =>
        let ⟨v', h1, h2⟩ := hf.fwd [] [] v hv (hO.det ((dS [] v _).1 (ht [])))
        ⟨v', fun vars => (dP vars v' _).2 h1, h2⟩,
      fun v hv ht =>
        let ⟨v', h1, h2⟩ := hf.back [] [] v hv (hO.det ((dP [] v _).1 (ht [])))
        ⟨v', fun vars => (dS vars v' _).2 h1, h2⟩⟩
  | refine _ hx ih => exact field_refine hO (ih h1 h2 hf) (hp _ _ _ hx)

/-- A program defines a sort once. -/
theorem sortDef_eq {Q : Program} {s : Id} {tps tps' : List Id} {I I' : Option Id} (h : SortDef Q s tps I)
    (h' : SortDef Q s tps' I') : tps = tps' ∧ I = I' := by
  cases Q with
  | Program _ _ ss _ _ _ =>
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  rw [h] at h'
  cases h'
  exact ⟨rfl, rfl⟩

/-- **The values of the sorts of `D` at type arguments with refinements relate to those of their encodings.** -/
theorem refSorts_below (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hTW : O.Answered) {Te : Nat → Ty → Prop}
    (hT : TysAt O N S.quant Te T0 [] []) {D : Id → List Ty → List Ty → Kind → Prop}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {okS okP : Id → Bool}
    (hD : RefSorts O Ps P N R E T0 S Te D pred okS okP) : ∀ (n : Nat) s args args' k, D s args args' k →
      TypedBelow O Ps P N R E T0 S [] [] (.ADTType s args) (.ADTType s args') k n := by
  have hO := hB.sound
  have rs0 := Inox.Bridge.resolve_all_empty hO
  -- questions of the same definition
  have move : ∀ {q q' r r' : Question}, (∀ qa, O.rhsWith qa q' = O.rhsWith qa q) →
      (∀ qa, O.rhsWith qa r' = O.rhsWith qa r) → O.WF q ∧ O.WF r ∧ O.answer q = O.answer r →
        O.WF q' ∧ O.WF r' ∧ O.answer q' = O.answer r' := fun e e' ⟨h1, h2, h3⟩ => by
    have d1 := (hO.det_answer h1).of_rhs e
    have d2 := (hO.det_answer h2).of_rhs e'
    exact ⟨d1.wf, d2.wf, (hO.det d1).trans (h3.trans (hO.det d2).symm)⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
  intro s args args' k hs
  obtain ⟨tps, h⟩ := hD.inst s args args' k hs
  have eS : erase_all (O.resolve_all [] args) = erase_all (O.resolve_all [] (erase_all args)) := by
    rw [rs0, rs0, erase_all_erase_all]
  have eP : erase_all (O.resolve_all [] args') = erase_all (O.resolve_all [] (encTys N (erase_all args))) := by
    rw [rs0, rs0, h.erased, erase_all_enc, erase_all_erase_all]
  refine sort_below_at hO h.sortS h.sortP h.erased h.noBag (fun {c ps} hc => ?_) h.ctorP fun g hg v v' hv => ?_
  · obtain ⟨ps', ks, hc', hk, hfs⟩ := h.ctorS c ps hc
    refine ⟨ps', ks, hc', hk, fields_rel_below hfs fun {F F' k'} ⟨B, h1, h2, h3, h4⟩ =>
      field_inst_below hO hD.sortsS hD.sortsP (fun x p p' hx vars vars' v v' hv => ?_) h1 h2 h3
        (typedBelow_of_at fun vars vars' => refArg_below hB hSo hC hTW hT ih h4 vars vars' (.nil _ _))⟩
    obtain ⟨m1, m2⟩ := hD.moves s args args' k tps hs h.sortS k' x p p' hx
    exact move (m1 _ _ (erasedAlike_bind hO tps _ _ eS) _) (m2 _ _ (erasedAlike_bind hO tps _ _ eP) _)
      (hD.preds s args args' k tps hs h.len k' x p p' hx vars vars' v v' hv)
  · obtain ⟨_, _, h1, h2, -⟩ := hD.sortsS s h.fineS
    obtain ⟨_, _, h1', h2', -⟩ := hD.sortsP s h.fineP
    exact move (h2 g ((sortDef_eq h1 h.sortS).2.trans hg) _ _ _ _ eS _) (h2' g ((sortDef_eq h1' h.sortP).2.trans hg) _ _ _ _ eP _)
      (hD.invs s args args' k hs g hg v v' hv)

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hC : Inox.CallPred.Same S.calls Ps P)
  (hTW : O.Answered) {Te : Nat → Ty → Prop} (hT : TysAt O N S.quant Te T0 [] [])
  {D : Id → List Ty → List Ty → Kind → Prop} {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
  {okS okP : Id → Bool} (hD : RefSorts O Ps P N R E T0 S Te D pred okS okP)

include hD in
/-- The types of `RefArg` have no functions, and their sorts are of `RefSorts`. -/
theorem RefArg.flat {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (h : RefArg S N Te D Γ t t' k) :
    NoFunTy okS t ∧ NoFunTy okP t' := by
  induction h with
  | base he _ => exact ⟨.base he, .base (by rw [erase_enc, he])⟩
  | refine _ _ ih => exact ⟨.refine ih.1, .refine ih.2⟩
  | tupleNil => exact ⟨.tupleNil, .tupleNil⟩
  | tupleCons _ _ ih ihr => exact ⟨.tupleCons ih.1 ihr.1, .tupleCons ih.2 ihr.2⟩
  | bag _ _ _ ih => exact ⟨.bag ih.1, .sort hD.wbag (by simpa using ih.2)⟩
  | set _ _ _ ih => exact ⟨.set ih.1, .set ih.2⟩
  | map _ _ _ _ _ _ ih ih' => exact ⟨.map ih.1 ih'.1, .map ih.2 ih'.2⟩
  | sigmaLast _ ih => exact ⟨.sigmaLast ih.1, .sigmaLast ih.2⟩
  | sigmaCons _ _ ih ihr => exact ⟨.sigmaCons ih.1 ihr.1, .sigmaCons ih.2 ihr.2⟩
  | inst h _ =>
    obtain ⟨_, h⟩ := hD.inst _ _ _ _ h
    exact ⟨.sort h.fineS h.flatS, .sort h.fineP h.flatP⟩

include hB hTW hD in
/-- An argument of a parameter with refinements is of the type without these. -/
theorem RefArg.typed_erase {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (h : RefArg S N Te D Γ t t' k) :
    ∀ vars v, O.has_type Ps (.Env [] vars) v t = true → O.has_type Ps (.Env [] vars) v (erase t) = true :=
  (h.flat hD).1.typed_erase hB.sound hTW hD.sortsS

include hB hSo hC hTW hT hD

/-- The values of a type of `RefArg` and those of its encoding are typed alike, and so are those of the type
without its refinements, of which those of the encoding are. -/
theorem refArg_alike {t t' : Ty} {k : Kind} (h : RefArg S N Te D [] t t' k) :
    TypedAlike O Ps P N R E T0 S [] [] t t' k ∧
      TypedAlike O Ps P N R E T0 S [] [] (erase t) (encTy N (erase t)) k ∧
      ∀ vars v', O.has_type P (.Env [] vars) v' t' = true →
        O.has_type P (.Env [] vars) v' (encTy N (erase t)) = true := by
  have hO := hB.sound
  have alike : ∀ {t t' k}, RefArg S N Te D [] t t' k → TypedAlike O Ps P N R E T0 S [] [] t t' k := fun h =>
    .of_below hO fun n => typedBelow_of_at fun vars vars' =>
      refArg_below hB hSo hC hTW hT (refSorts_below hB hSo hC hTW hT hD n) h vars vars' (.nil _ _)
  exact ⟨alike h, alike (h.plain (fun s args args' k hs => (hD.inst s args args' k hs).elim fun _ h => h.plain) []),
    fun vars v' hv => h.erased ▸ (h.flat hD).2.typed_erase hO hTW hD.sortsP vars v' hv⟩

/-- The bags of refined elements, encoded as trees, and their elements. -/
theorem refArg_bag {A A' : Ty} {i : Nat} {k : Kind} (h : RefArg S N Te D [] A A' k)
    (hk : BagKind S i k) (hi : Te i (erase A)) : erase A' = encTy N (erase A) ∧
      (∀ x, O.WF (.has_type P (.Env [] []) x A')) ∧
        TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i) :=
  ⟨h.erased, (refArg_alike hB hSo hC hTW hT hD h).1.wfP [], (refArg_alike hB hSo hC hTW hT hD (.bag h hk hi)).1⟩

end

end Inox.Encoded
