module

public import Inox.Encoded
import all Inox.Semantics

@[expose] public section


/-! # Encodings at a signature with more elements

`Encodes` at a signature `S` gives `Encodes` at `S.withElems ek fa ta qt fu fl tot`, which keeps every field
of `S` but the kinds of the elements, the functions and the functions at type arguments: where the kinds of
bags of `S` are kinds of bags there too, the elements that quantifiers range over keep their kinds, and the
functions, those at type arguments, their flatness and their totality are kept. -/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps

/-- `S` with the kinds of elements `ek`, those that quantifiers range over `qt`, the functions at type
arguments `fa`, total at `ta`, the functions `fu`, flat at `fl` and total at `tot`, the
uninterpreted functions `un`, what `lt` and `et` say of the kinds of lambdas and the types of elements, and the
functions `er` called at erasures of type arguments (`Sig.erased`). -/
abbrev Sig.withElems (S : Sig) (ek : Nat → Kind) (fa : Id → List Ty → Option (List Kind × Kind))
    (ta : Id → List Ty → Bool) (qt : Nat → Bool) (fu : Id → List Nat → Option (List Kind × Kind) := S.funs)
    (fl : Id → List Nat → Bool := S.flat) (tot : Id → List Nat → Bool := S.total)
    (fe : Nat → Bool := S.foElem) (un : Id → List Nat → Option (List Kind × Kind) := S.unint)
    (lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop := S.lamTys) (et : (Nat → Ty) → Prop := S.elemTys)
    (ky : (Nat → Ty → Prop) → Kind → Ty → Prop := S.keyTy) (er : Id → Bool := S.erased) : Sig :=
  { S with
    elemKind := ek, funsAt := fa, totalAt := ta, quant := qt, funs := fu, flat := fl, total := tot, foElem := fe
    unint := un, lamTys := lt, elemTys := et, keyTy := ky, erased := er }

section
variable {S : Sig} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
  {ta : Id → List Ty → Bool} {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)}
  {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
  {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop}
  {ky : (Nat → Ty → Prop) → Kind → Ty → Prop}
  {er : Id → Bool}
  {N : Names} {Te : Nat → Ty → Prop}

/-- What `S.withElems ek fa ta qt fu fl tot fe un lt et ky er` keeps of `S`. -/
structure Sig.Extends (S : Sig) (ek : Nat → Kind) (fa : Id → List Ty → Option (List Kind × Kind))
    (ta : Id → List Ty → Bool) (qt : Nat → Bool) (fu : Id → List Nat → Option (List Kind × Kind) := S.funs)
    (fl : Id → List Nat → Bool := S.flat) (tot : Id → List Nat → Bool := S.total)
    (fe : Nat → Bool := S.foElem) (un : Id → List Nat → Option (List Kind × Kind) := S.unint)
    (lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop := S.lamTys) (et : (Nat → Ty) → Prop := S.elemTys)
    (ky : (Nat → Ty → Prop) → Kind → Ty → Prop := S.keyTy) (er : Id → Bool := S.erased) : Prop where
  bag : ∀ i k, BagKind S i k → BagKind (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) i k
  quant : ∀ i, S.quant i = true → ek i = S.elemKind i
  quantQ : ∀ i, S.quant i = true → qt i = true
  funsAt : ∀ f tps x, S.funsAt f tps = some x → fa f tps = some x
  totalAt : ∀ f tps, S.totalAt f tps = true → ta f tps = true
  funs : ∀ f is x, S.funs f is = some x → fu f is = some x := by intros; assumption
  flat : ∀ f is, S.flat f is = true → fl f is = true := by intros; assumption
  total : ∀ f is, S.total f is = true → tot f is = true := by intros; assumption
  fo : ∀ i, S.foElem i = true → fe i = true := by intros; assumption
  unint : ∀ f is x, S.unint f is = some x → un f is = some x := by intros; assumption
  lam : ∀ Te ts ks, S.lamTys Te ts ks → lt Te ts ks := by intros; assumption
  tys : ∀ T0, et T0 → S.elemTys T0 := by intros; assumption
  keys : ∀ Te k t, S.keyTy Te k t → ky Te k t := by intros; assumption
  /-- Environments keep the types of keys of `S` where they keep those of the extension. -/
  keyBack : ∀ O N T0, O.Sound → KeyAt O N (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) T0 →
    KeyAt O N S T0 := by intros; assumption
  /-- The functions called at erasures of type arguments stay so. -/
  erased : ∀ f, S.erased f = true → er f = true := by intros; assumption

/-- A signature keeps itself. -/
theorem Sig.Extends.refl (S : Sig) : S.Extends S.elemKind S.funsAt S.totalAt S.quant :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ h => h,
    fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩

mutual
/-- `elemsFo` keeps where more elements are first-order. -/
theorem elemsFo_mono {F G : Nat → Bool} (h : ∀ i, F i = true → G i = true) :
    ∀ k, elemsFo F k = true → elemsFo G k = true
  | .elem i, e | .bag i, e => h i e
  | .app _ ks, e | .tuple ks, e => elemsFos_mono h ks e
  | .fn ks k, e => by
    simp only [elemsFo, Bool.and_eq_true] at e ⊢; exact ⟨elemsFos_mono h ks e.1, elemsFo_mono h k e.2⟩
  | .set k, e => elemsFo_mono h k e
  | .map k v, e => by
    simp only [elemsFo, Bool.and_eq_true] at e ⊢; exact ⟨elemsFo_mono h k e.1, elemsFo_mono h v e.2⟩
  | .int, _ | .bool, _ | .prim _, _ | .other _, _ | .prop, _ | .adt _, _ | .param _, _ => rfl
theorem elemsFos_mono {F G : Nat → Bool} (h : ∀ i, F i = true → G i = true) :
    ∀ ks, elemsFos F ks = true → elemsFos G ks = true
  | [], _ => rfl
  | k :: ks, e => by
    simp only [elemsFos, Bool.and_eq_true] at e ⊢; exact ⟨elemsFo_mono h k e.1, elemsFos_mono h ks e.2⟩
end

theorem Sig.fo_move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {A : Id → Bool} (h : S.fo A) :
    (S.withElems ek fa ta qt fu fl tot fe un lt et ky er).fo A :=
  ⟨fun c s fs hc hA => ⟨(h.1 c s fs hc hA).1, elemsFos_mono hX.fo _ (h.1 c s fs hc hA).2⟩,
    fun c s fs hc hA => ⟨(h.2 c s fs hc hA).1, elemsFos_mono hX.fo _ (h.2 c s fs hc hA).2⟩⟩

theorem Fo.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {k : Kind} (h : Fo S k) :
    Fo (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) k :=
  let ⟨A, hA, hk, he⟩ := h
  ⟨A, Sig.fo_move hX hA, hk, elemsFo_mono hX.fo _ he⟩

theorem ParamKind.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {T T' : Ty} {k : Kind} (h : ParamKind S N Te T T' k) :
    ParamKind (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te T T' k := by
  induction h with
  | elem h hq hk hT hn => exact .elem h (hX.quantQ _ hq) (hX.bag _ _ hk) hT hn
  | pure h => exact .pure h
  | inst h hPc hw => exact .inst h hPc hw
  | bag _ hk hT hA hA' hq ih => exact .bag ih (hX.bag _ _ hk) hT hA hA' (hX.quantQ _ hq)
  | set _ hk hA hA' hn ih => exact .set ih (hk.move hX) hA hA' hn
  | map _ _ hf hA hA' hn hB hB' hm hkk ih iv => exact .map ih iv (hf.move hX) hA hA' hn hB hB' hm (hX.keys _ _ _ hkk)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => exact .tupleCons ih ir
  | refine _ hp ih => exact .refine ih hp

theorem ArgTy.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    ArgTy (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te t k := by
  induction h with
  | elem h hq hk => exact .elem h (hX.quantQ _ hq) (hX.bag _ _ hk)
  | refine _ ih => exact .refine ih
  | pure h hc he => exact .pure h hc he
  | inst h hc he hPc hw => exact .inst h hc he hPc hw
  | bag _ hk hT ih => exact .bag ih (hX.bag _ _ hk) hT
  | set _ hk hn ih => exact .set ih (hk.move hX) hn
  | map _ _ hk hn hm hkk ih iv => exact .map ih iv (hk.move hX) hn hm (hX.keys _ _ _ hkk)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => exact .tupleCons ih ir

theorem ArgTyAt.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {t : Ty} {k : Kind} (h : ArgTyAt S N Te t k) :
    ArgTyAt (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te t k :=
  fun O hO T0 he hE hK tys tys' hT => (h O hO T0 he (hX.tys T0 hE) (hX.keyBack O N T0 hO hK) tys tys' hT).move hX

theorem ParamsOk.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {b : Bool} {Γ : Id → Option Kind}
    {ps ps' : List Param} {ks : List Kind} (h : ParamsOk S N Te b Γ ps ps' ks) :
    ParamsOk (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te b Γ ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih => exact .cons (hk.move hX) ih
  | oneWay hb hk hΓ _ ih => exact .oneWay hb hk hΓ ih

theorem Inhab.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {t : Ty} (h : Inhab S Te t) :
    Inhab (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) Te t := by
  cases h with
  | int => exact .int
  | bool => exact .bool
  | elem h hq hi => exact .elem h (hX.quantQ _ hq) (by simp only [hX.quant _ hq]; exact hi)

theorem Total.move {Γ : Id → Option Kind} {e : Expr} {k : Kind} (h : Total S Γ e k) :
    Total (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) Γ e k := by
  induction h <;> constructor <;> assumption

theorem CmpExt.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {k : Kind} (h : CmpExt S k) :
    CmpExt (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) k := by
  induction h with
  | mk hK ht ha _ h ih =>
    refine .mk (S := S.withElems ek fa ta qt fu fl tot fe un lt et ky er) (fun k hk => ?_) ht ha ih h
    have := hK k hk
    cases k <;> first | exact hX.fo _ this | exact this

theorem InvCall.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {cl u : Bool} {g : Id} {tps : List Ty} {k : Kind}
    (h : InvCall S Te cl u g tps k) : InvCall (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) Te cl u g tps k := by
  obtain ⟨kb, hkb, h | ⟨h1, h2, h3⟩⟩ := h
  · obtain ⟨is, h1, h2, h3, h4⟩ := h
    exact ⟨kb, hkb, .inl ⟨is, hX.funs _ _ _ h1, h2.imp id fun h => ⟨hX.erased _ h.1, h.2⟩, fun hu => hX.flat _ _ (h3 hu),
      fun hc => hX.total _ _ (h4 hc)⟩⟩
  · exact ⟨kb, hkb, .inr ⟨hX.funsAt _ _ _ h1, h2, fun hc => hX.totalAt _ _ (h3 hc)⟩⟩

/-- Closes a premise of a constructor of `Encodes` at `S.withElems ek fa ta qt fu fl tot`. -/
local macro "mv" : tactic => `(tactic| first
  | assumption
  | exact Sig.Extends.bag ‹_› _ _ ‹_›
  | exact Sig.Extends.funsAt ‹_› _ _ _ ‹_›
  | exact Sig.Extends.funs ‹_› _ _ _ ‹_›
  | exact Sig.Extends.unint ‹_› _ _ _ ‹_›
  | exact Sig.Extends.lam ‹_› _ _ _ ‹_›
  | exact ParamKind.move ‹_› ‹_›
  | exact ArgTy.move ‹_› ‹_›
  | exact ParamsOk.move ‹_› ‹_›
  | exact InvCall.move ‹_› ‹_›
  | exact Total.move ‹_›
  | exact CmpExt.move ‹_› ‹_›
  | exact Fo.move ‹_› ‹_›
  | exact Sig.Extends.fo ‹_› _ ‹_›
  | (intros; first
    | exact InvCall.move ‹_› (by apply_assumption <;> assumption)
    | exact Total.move (by apply_assumption <;> assumption)
    | exact Inhab.move ‹_› (by apply_assumption <;> assumption)
    | exact ArgTyAt.move ‹_› (by apply_assumption <;> assumption)
    | exact ArgTy.move ‹_› (by apply_assumption <;> assumption)
    | exact Fo.move ‹_› (by apply_assumption <;> assumption)
    | exact Sig.Extends.totalAt ‹_› _ _ (by apply_assumption <;> assumption)
    | exact Sig.Extends.keys ‹_› _ _ _ ‹_›
    | exact Sig.Extends.flat ‹_› _ _ (by apply_assumption <;> assumption)
    | exact Sig.Extends.total ‹_› _ _ (by apply_assumption <;> assumption)
    | (apply_assumption <;> first | assumption | exact TysAt.mono (Sig.Extends.quantQ ‹_›) ‹_›)))

set_option linter.unusedTactic false in
theorem Encodes.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr}
    {k : Kind} {u : Bool} (h : Encodes N S Te cl Γ e e' k u) :
    Encodes N (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) Te cl Γ e e' k u := by
  induction h
  case var => apply Encodes.var <;> mv
  case int => apply Encodes.int <;> mv
  case bool => apply Encodes.bool <;> mv
  case plus => apply Encodes.plus <;> mv
  case minus => apply Encodes.minus <;> mv
  case lt => apply Encodes.lt <;> mv
  case gt => apply Encodes.gt <;> mv
  case le => apply Encodes.le <;> mv
  case ge => apply Encodes.ge <;> mv
  case times => apply Encodes.times <;> mv
  case idiv => apply Encodes.idiv <;> mv
  case irem => apply Encodes.irem <;> mv
  case imod => apply Encodes.imod <;> mv
  case uminus => apply Encodes.uminus <;> mv
  case eq => apply Encodes.eq <;> mv
  case not => apply Encodes.not <;> mv
  case andNil => apply Encodes.andNil <;> mv
  case andCons => apply Encodes.andCons <;> mv
  case orNil => apply Encodes.orNil <;> mv
  case orCons => apply Encodes.orCons <;> mv
  case implies => apply Encodes.implies <;> mv
  case ite => apply Encodes.ite <;> mv
  case let_ => apply Encodes.let_ <;> mv
  case assume => apply Encodes.assume <;> mv
  case empty => apply Encodes.empty <;> mv
  case single => apply Encodes.single <;> mv
  case singleZero => apply Encodes.singleZero <;> mv
  case singleIf => apply Encodes.singleIf <;> mv
  case singleLet => apply Encodes.singleLet <;> mv
  case snoc => apply Encodes.snoc <;> mv
  case add => apply Encodes.add <;> mv
  case union => apply Encodes.union <;> mv
  case difference => apply Encodes.difference <;> mv
  case intersection => apply Encodes.intersection <;> mv
  case mult => apply Encodes.mult <;> mv
  case tupleNil => apply Encodes.tupleNil <;> mv
  case tupleCons => apply Encodes.tupleCons <;> mv
  case tupleSelect => apply Encodes.tupleSelect <;> mv
  case adt => apply Encodes.adt <;> mv
  case sel => apply Encodes.sel <;> mv
  case isCtor => apply Encodes.isCtor <;> mv
  case adtApp => apply Encodes.adtApp <;> mv
  case selApp => apply Encodes.selApp <;> mv
  case isCtorApp => apply Encodes.isCtorApp <;> mv
  case callPoly _ _ _ _ _ _ _ _ _ _ _ hts _ _ _ _ _ =>
    apply Encodes.callPoly <;> try mv
    exact hts.imp id fun h => ⟨hX.erased _ h.1, h.2.1, NoFn.congr (S := S) (S' := S.withElems ek fa ta qt fu fl tot fe un lt et ky er) rfl rfl
      (fun i hi => Sig.Extends.fo ‹_› i hi) h.2.2⟩
  case callAt => apply Encodes.callAt <;> mv
  case mapMerge => apply Encodes.mapMerge <;> mv
  case mapMergeOp => apply Encodes.mapMergeOp <;> mv
  case drop => apply Encodes.drop <;> mv
  case rebuild => apply Encodes.rebuild <;> mv
  case lambda => apply Encodes.lambda <;> mv
  case app => apply Encodes.app <;> mv
  case forall_ => apply Encodes.forall_ <;> mv
  case forallUnused => apply Encodes.forallUnused <;> mv
  case propNot => apply Encodes.propNot <;> mv
  case propImplies => apply Encodes.propImplies <;> mv
  case propEquals => apply Encodes.propEquals <;> mv
  case propIf => apply Encodes.propIf <;> mv
  case propAndNil => apply Encodes.propAndNil <;> mv
  case propAndCons => apply Encodes.propAndCons <;> mv
  case propOrNil => apply Encodes.propOrNil <;> mv
  case propOrCons => apply Encodes.propOrCons <;> mv
  case propAssume => apply Encodes.propAssume <;> mv
  case uninterp => apply Encodes.uninterp <;> mv
  case error => apply Encodes.error <;> mv
  case frac => apply Encodes.frac <;> mv
  case bvLit => apply Encodes.bvLit <;> mv
  case div => apply Encodes.div <;> mv
  case toSigned => apply Encodes.toSigned <;> mv
  case strLit => apply Encodes.strLit <;> mv
  case strConcat => apply Encodes.strConcat <;> mv
  case strLen => apply Encodes.strLen <;> mv
  case substr => apply Encodes.substr <;> mv
  case toUnsigned => apply Encodes.toUnsigned <;> mv
  case primOp => apply Encodes.primOp <;> mv
  case mapEmpty => apply Encodes.mapEmpty <;> mv
  case mapLit => apply Encodes.mapLit <;> mv
  case mapApply => apply Encodes.mapApply <;> mv
  case mapUpdated => apply Encodes.mapUpdated <;> mv
  case setEmpty => apply Encodes.setEmpty <;> mv
  case setLit => apply Encodes.setLit <;> mv
  case setAdd => apply Encodes.setAdd <;> mv
  case member => apply Encodes.member <;> mv
  case subset => apply Encodes.subset <;> mv
  case setUnion => apply Encodes.setUnion <;> mv
  case setInter => apply Encodes.setInter <;> mv
  case setDiff => apply Encodes.setDiff <;> mv
  case extEquals => apply Encodes.extEquals <;> mv
  case extMember => apply Encodes.extMember <;> mv
  case extSubset => apply Encodes.extSubset <;> mv

/-- `Funs` at `S.withElems ek fa ta qt fu fl tot`, with the same elements that quantifiers range over,
where each function of `fu` is one of `S`, as flat and as total, each uninterpreted function of `un` is one of `S`, as flat and as total, and each function at type arguments of `fa`
is one of `S` at other type arguments that bind the same types. -/
theorem Funs.move (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {O : Oracle} {Ps P : Program} {T0 : Nat → Ty}
    (hF : Funs O Ps P N T0 S)
    (hfu : ∀ f is x, fu f is = some x → S.funs f is = some x ∧ fl f is = S.flat f is ∧ tot f is = S.total f is)
    (hun : ∀ f is x, un f is = some x → S.unint f is = some x ∧ fl f is = S.flat f is ∧ tot f is = S.total f is)
    (hfa : ∀ f tps x, fa f tps = some x → ∃ tps0, S.funsAt f tps0 = some x ∧ ta f tps = S.totalAt f tps0 ∧
      ∀ tparams params body, FunIn f tparams params body Ps → ∀ tys,
        bind_types tparams tps tys = bind_types tparams tps0 tys) (hq : ∀ i, qt i = S.quant i) :
    Funs O Ps P N T0 (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) := by
  obtain rfl : qt = S.quant := funext hq
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨fun f is ks k h => ?_, fun f is ks k h => ?_, fun f tps ks k h => ?_, h4⟩
  · obtain ⟨h0, hfl, hto⟩ := hfu f is _ h
    obtain ⟨Tf, tparams, params, body, body', i1, i2, he, hr⟩ := h1 f is ks k h0
    refine ⟨Tf, tparams, params, body, body', i1, i2, ?_, hr⟩
    simp only [Sig.withElems, hfl, hto]; exact he.move hX
  · obtain ⟨h0, hfl, hto⟩ := hun f is _ (by exact h)
    rcases h2 f is ks k h0 with ⟨Tu, params, body, body', i1, i2, he, hr⟩ | hn
    · refine .inl ⟨Tu, params, body, body', i1, i2, ?_, hr⟩
      simp only [Sig.withElems, hfl, hto]; exact he.move hX
    · exact .inr hn
  · obtain ⟨tps0, h0, ht, hb⟩ := hfa f tps _ h
    obtain ⟨Tf, tparams, params, body, body', i1, i2, he, hr⟩ := h3 f tps0 ks k h0
    refine ⟨Tf, tparams, params, body, body', i1, i2, ?_, fun tys => ?_⟩
    · simp only [Sig.withElems, ht]; exact he.move hX
    · rw [hb tparams params body i1 tys]; exact hr tys

end

section
variable {S S' : Sig} {N : Names} {Te : Nat → Ty → Prop}

/-- `S'` is `S` with more elements, functions and functions at more type arguments, which keeps `S`
(`Sig.Extends`): what the checks give at the signature of a coverage holds at `S'`. -/
def Sig.Grows (S S' : Sig) : Prop :=
  ∃ ek fa ta qt fu fl tot fe un lt et ky er, S' = S.withElems ek fa ta qt fu fl tot fe un lt et ky er ∧
    S.Extends ek fa ta qt fu fl tot fe un lt et ky er

theorem Sig.Grows.refl (S : Sig) : S.Grows S := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, .refl S⟩

theorem Sig.Grows.cmpArgs (h : S.Grows S') : S'.cmpArgs = S.cmpArgs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := h; rfl

theorem Encodes.grow (hS : S.Grows S') {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
    {u : Bool} (h : Encodes N S Te cl Γ e e' k u) : Encodes N S' Te cl Γ e e' k u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hX⟩ := hS; exact h.move hX

theorem ArgTy.grow (hS : S.Grows S') {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    ArgTy S' N Te t k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hX⟩ := hS; exact h.move hX

end

end Inox.Encoded
