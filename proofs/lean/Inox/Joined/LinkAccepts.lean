/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Lowered.AcceptsConjuncts
import all Inox.Semantics

@[expose] public section

/-!
# The link accepts the conjunct that the constraints are lowered to

The converse of part 5 of [What a certificate passes](../../doc/accepted-checks.md): where the query
of a certificate has the conjunct that the constraints of its input are lowered to, the link accepts
it, and `Link.choose` is the first link that it tries where that one links.

- `Link.choose_of_first`: where the first link of `Link.choose` (`Link.chooseAs … false`) passes
  `linkCheck`, it is the one that `Link.choose` gives.
- `lowerOk_of_lowered`, `qArms_of_lowerOk`: an expression of the query that is what the constraints are
  lowered to (`lowerC`), up to the names of lambdas (`lamSub`), passes `lowerOk` and so `qArms`.
- `qArms_of_typed`: where the first constraint is a typed Boolean, a quantifier of a well-formed
  proposition, or a conjunction of these (`HCP`), and the typings and the other constraints are typed
  Booleans (`WT`), all under the signature of the link, there is a fuel from which on `lowerC` gives a
  conjunct (`lowerC_accepts`). Where that fuel is at most the 1000 of the checks (`gapFuel`) and the
  query has that conjunct (`hq`, what is needed of Inox's encoder), `qArms` accepts it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- **`Link.choose` is its first link where that links**: the certificate's lowering witness, read as
`Link.chooseAs … false`, is the link of the checks where it passes `linkCheck`. -/
theorem Link.choose_of_first [ByResults] {certificate : Logos.Sexp} {checked : Checked}
    {R : InputRead} {r : TermSteps} {own : List (Id × Id)}
    (h : linkCheck R r (Link.chooseAs certificate checked R r false own) = true) :
    Link.choose certificate checked R r own = Link.chooseAs certificate checked R r false own := by
  unfold Link.choose
  simp only [h, Bool.or_true, ite_true]
  split <;> simp_all

/-- An expression of the query that is what the constraints of the input are lowered to (`lowerC`),
up to the names of the lambdas that the link names (`lamSub`), passes `lowerOk`. -/
theorem lowerOk_of_lowered {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)} {q' c' : Expr}
    (h : Inox.Lowered.lowerC (L.sig R) L.lamCode M (lowerRf R L M q') (lowerRc R L M q')
      (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
      (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) =
        some c')
    (hq : lamSub L q' = c') : lowerOk R L M q' = true := by
  unfold lowerOk
  rw [h, ← hq]
  exact Inox.exprBeq_refl _

/-- `qArms` accepts what `lowerOk` accepts with the pairs of sorts that the link lowers (`lowM`). -/
theorem qArms_of_lowerOk [ByResults] {R : InputRead} {r : TermSteps} {L : Link} {q' : Expr}
    (h : lowerOk R L (lowM R r L) q' = true) : qArms R r L q' = true := by
  unfold qArms
  simp [h]

/-- **The link accepts the conjunct of typed constraints.** Let the first constraint `c` of the input
be of `HCP`, with the names of the parameters of its quantifiers read off the query (`Link.binders`),
and the typings and the other constraints that the query assumes be typed Booleans, under the signature
of the link and the types `Δ` of the variables, which the link lowers at their kinds (`hΓ`). Then there
is a fuel `N` from which on `lowerC` gives a conjunct; where `N` is at most the fuel of the checks
(`gapFuel`) and the expression `q'` of the query is that conjunct up to the names of lambdas (`hq`,
what is needed of Inox), `qArms` accepts `q'`. -/
theorem qArms_of_typed [ByResults] {R : InputRead} {r : TermSteps} {L : Link} {q' c : Expr}
    {cs : List Expr} {Q : Id → Prop} {Δ : Id → Option Ty}
    (hin : lowerInputs R = c :: cs)
    (hc : HCP (L.sig R) L.lamCode (Link.binders (R.final.headD (.BooleanLiteral true)) q')
      (boolExpr R.funs) Q Δ [] c)
    (hg : ∀ p ∈ typings R ++ cs, WT (L.sig R) L.lamCode Δ p .BooleanType)
    (hΓ : CtxAt (L.sig R) Δ (L.ctx R)) (hf : FreshOut Q [] (L.ctx R)) :
    ∃ N, N ≤ 1000 →
      (∀ c', Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) (lowerRf R L (lowM R r L) q')
        (lowerRc R L (lowM R r L) q') (Link.binders (R.final.headD (.BooleanLiteral true)) q')
        (boolExpr R.funs) (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R)
        (typings R) (lowerInputs R) = some c' → lamSub L q' = c') →
      qArms R r L q' = true := by
  obtain ⟨N, hN⟩ := lowerC_accepts (M := lowM R r L) (rf := lowerRf R L (lowM R r L) q')
    (rc := lowerRc R L (lowM R r L) q') (wx := fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) hc hg
  refine ⟨N, fun gapFuel hq => ?_⟩
  obtain ⟨c', hc'⟩ := hN (L.ctx R) hΓ hf 1000 gapFuel
  rw [← hin] at hc'
  exact qArms_of_lowerOk (lowerOk_of_lowered hc' (hq c' hc'))

/-! ## The variables of the input are lowered at the kinds of their types -/

/-- The types of the input whose variables the link lowers at the kinds of the types whatever its
tables say: those of the integers, the Booleans, the reals, the strings, the characters, the unit
value, the floating-point numbers, the rounding modes and the bit-vectors, without refinements. A
variable of signed bit-vectors may be lowered to the signed view of the bits of a variable of the
query (`ctxOf`), of the kind `.bv true w`, which the lowering reads as the bits, of the kind `.sbv w`
of the type (`bitsOf`); a refined Boolean is lowered at `.prim`. -/
def plainVarTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .UnitType
  | .FPType _ _ | .RoundingModeType | .BVType _ _ => true
  | _ => false

/-- The types of the variables of the input that the link matches with variables of the query, of
`plainVarTy`. -/
def Link.plainVars (L : Link) (R : InputRead) (x : Id) : Option Ty :=
  match L.ρ.lookup x, R.vars.lookup x with
  | some _, some T => if plainVarTy T then some T else none
  | _, _ => none

/-- The kind that `kA` gives a type of `plainVarTy` is that of the type. -/
theorem kA_plain {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} {S : LSig} {T : Ty} {k : LK} (hT : plainVarTy T = true)
    (h : kA τ dom nm cg T = some k) : S.kindAt T = some k := by
  cases T
  case BVType s w =>
    simp only [kA] at h; split at h
    · cases h; simp [LSig.kindAt, instTy, Inox.Lowered.kindOfTy]
    · cases h
  case FPType e s =>
    simp only [kA] at h; split at h
    · cases h; simp [LSig.kindAt, instTy, Inox.Lowered.kindOfTy]
    · cases h
  all_goals first
    | (simp [plainVarTy] at hT; done)
    | (simp only [kA] at h; cases h; simp [LSig.kindAt, instTy, Inox.Lowered.kindOfTy])

/-- **The link lowers the variables of `plainVarTy` at the kinds of their types** (`CtxAt`, the
premise of `lower_accepts` on the variables). -/
theorem ctxAt_plainVars {L : Link} {R : InputRead} : CtxAt (L.sig R) (L.plainVars R) (L.ctx R) := by
  intro x T hx
  unfold Link.plainVars at hx
  split at hx
  · next y T0 hy hT0 =>
    split at hx
    · next hp =>
      cases hx
      unfold Link.ctx
      rw [hy, hT0]
      have hf : isFunArrow T = false := by cases T <;> simp_all [plainVarTy, isFunArrow]
      have hs : smKind L.τ (L.ds R) T = none := by cases T <;> simp_all [plainVarTy, smKind]
      have hw : wrapTy L.τ T = none := by cases T <;> simp_all [plainVarTy, wrapTy]
      simp only [hf, Bool.false_eq_true, ite_false, hs]
      cases hk : L.fk R T with
      | some k =>
        have hka : kA L.τ L.kfdom L.nmE (L.cgFn R) T = some k := by
          simp only [Link.fk, Link.fnK] at hk
          split at hk
          · split at hk
            · exact (Option.filter_eq_some_iff.mp hk).1
            · cases hk
          · cases hk
        have hK := kA_plain (S := L.sig R) hp hka
        have hc : L.ctxF y k = k := by
          cases k
          case tuple ks =>
            exfalso
            cases T <;> simp_all [plainVarTy, LSig.kindAt, instTy, Inox.Lowered.kindOfTy]
            next s w => cases s <;> simp_all
          all_goals (unfold Link.ctxF; split <;> simp_all)
        exact ⟨(.Variable y, k), .Variable y, k, by simp [hc], bitsOf_kindAt hK, hK⟩
      | none =>
        simp only [hw]
        have hd : L.ctxD R y T = ctxOf y T := by cases T <;> simp_all [plainVarTy, Link.ctxD]
        rw [hd]
        refine ⟨ctxOf y T, ?_⟩
        cases T <;> simp_all [plainVarTy, ctxOf, isSignedTy, varKindOfTy, bitsOf, LSig.kindAt, instTy,
          Inox.Lowered.kindOfTy, Inox.Joined.kindOfTy]
        next s w => cases s <;> simp
    · cases hx
  · cases hx

/-! ## The functions that the calls are lowered to -/

/-- **The signature of the link names a function of the input without type parameters** that the
link matches with a function of the query (`φ`) and whose kinds the input reads (`R.sigs`): the premise
`sig` of the rule `WT.call`, at any type arguments. -/
theorem funAt_plainFn {L : Link} {R : InputRead} {f g : Id} {ks : List LK} {k : LK} {tps : List Ty}
    (hp : L.plainFn f = true) (hφ : L.φ.lookup f = some g) (hs : R.sigs.lookup f = some (ks, k)) :
    (L.sig R).funAt f tps =
      some (g, L.fpKinds f (L.kindsAt R f ks k).1, L.fpResult f ks (L.kindsAt R f ks k).2) := by
  have : (L.sig R).funs f none =
      some (g, L.fpKinds f (L.kindsAt R f ks k).1, L.fpResult f ks (L.kindsAt R f ks k).2) := by
    simp [Link.sig, Link.nameAt, hp, hφ, hs]
  simp [LSig.funAt, this]

/-! ## The constructors that the constructions are lowered to -/

/-- **The signature of a link without quotients names a constructor of the input** of a sort that the
link matches at one instance only (`Link.oneInst`) with a constructor of the query (`κ`): the premise
`sig` of the rule `WT.adt`, at any type arguments. -/
theorem ctorAt_oneInst {L : Link} {R : InputRead} {c c' s : Id} {fs : List Param} {c0 : Id}
    {tps : List Ty} (hq : L.quots = none)
    (hc : lookup_ctor R.ctors c = .Ok (.Constructor c0 s fs)) (ho : L.oneInst s = true)
    (hκ : L.κ.lookup (c, s) = some c') : (L.sig R).ctorAt c tps = some c' := by
  have h1 : (L.sig R).ctors1 c = some c' := by simp [Link.sig, hc, ho, hκ]
  have h2 : (L.sig R).quots c = false := by simp [Link.sig, hq]
  have h3 : (L.sig R).builds c = true := by simp [Link.sig, hq]
  simp [LSig.ctorAt, h1, h2, h3]

/-- The signature of the link names the fields that the link matches (`σ`), in each instance of a sort:
the premise `sig` of the rule `WT.sel`. -/
theorem fields_link (L : Link) (R : InputRead) (i f : Id) : (L.sig R).fields i f = L.σ.lookup (i, f) := rfl

/-- The kind of a datatype of the input is that of the values of the instance that the link names
for it at its type arguments (`Link.nm`): the premises `sigT` and `sigS` of constructions and
selections are of that instance. -/
theorem kindAt_adt_link (L : Link) (R : InputRead) (s : Id) (tps : List Ty) :
    (L.sig R).kindAt (.ADTType s tps) =
      some (.data (L.nm s (erase_all (Inox.Lowered.instTys (L.sig R).tenv tps)))) := by
  simp [LSig.kindAt, instTy, Inox.Lowered.kindOfTy, Link.sig]

end Inox.Joined
