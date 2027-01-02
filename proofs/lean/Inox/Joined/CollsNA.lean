/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollsAsk
public import Inox.Joined.InterpAgree
import all Inox.Semantics

@[expose] public section


/-!
# What `Ask.colls` asks, of closures without assumptions

The agreement of evaluation across interpretations with different answers (`AsmsIn` with `False`)
asks that the closures it takes come to no assumption. `Ask.collsNA` asks what `Ask.colls` asks,
and that closures have bodies without assumptions (`CloNA`). Evaluation in a program whose function
bodies and interpretations come to no assumption makes only such closures (`evalAdmits_collsNA`),
and values without closures are as `Ask.collsNA` asks where they are as `Ask.colls` asks
(`collsNA_of_noClo`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- A closure has a body that comes to no assumption. -/
def CloNA : Value → Prop
  | .ClosureV _ b _ => AsmsOk (fun _ => False) b
  | _ => True

/-- What `Ask.colls` asks, and that closures at types of functions, and at the types of opaque closures
(`opaqueTy`, as `CloAsk` asks), have bodies without assumptions. -/
def Ask.collsNA (O : Oracle) (P : Program) : Ask
  | .FunctionType _ _, v => CloNA v
  | .PiType ps _, v => ∀ Ts, ps = [.Param "$opaque" (.TupleType Ts)] → CloNA v
  | T, v => Ask.colls O P T v

mutual
/-- A value without closures or propositions. -/
def noCloV : Value → Bool
  | .TupleV vs => noCloVs vs
  | .ADTV _ _ vs => noCloVs vs
  | .SetV _ vs => noCloVs vs
  | .BagV _ xs => noCloBs xs
  | .MapV _ _ xs d => noCloMs xs && noCloV d
  | .ClosureV _ _ _ | .PropV _ _ => false
  | _ => true
/-- `noCloV` of each value. -/
def noCloVs : List Value → Bool
  | [] => true
  | v :: vs => noCloV v && noCloVs vs
/-- `noCloV` of each element of a bag. -/
def noCloBs : List BagEntry → Bool
  | [] => true
  | .BagEntry v _ :: xs => noCloV v && noCloBs xs
/-- `noCloV` of each key and value of a map. -/
def noCloMs : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: xs => noCloV k && noCloV v && noCloMs xs
end

theorem cloNA_of_noClo {v : Value} (h : noCloV v = true) : CloNA v := by
  cases v <;> trivial

section
variable {O O' : Oracle} {P Pe : Program}

/-- `Ask.collsNA` asks more than `Ask.colls`. -/
theorem Ask.colls_of_collsNA {T : Ty} {v : Value} (h : Ask.collsNA O P T v) : Ask.colls O P T v := by
  cases T <;> first | exact h | trivial

/-- `Ask.colls` gives `Ask.collsNA` at values without closures. -/
theorem collsNA_of_noClo {T : Ty} {v : Value} (h : Ask.colls O P T v) (hn : noCloV v = true) :
    Ask.collsNA O P T v := by
  cases T <;> first | exact h | exact cloNA_of_noClo hn | exact fun _ _ => cloNA_of_noClo hn

instance {s : Id} {tps : List Ty} {v : Value} : Asked (Ask.collsNA O P (.ADTType s tps) v) := ⟨trivial⟩

instance : DataFree (Ask.collsNA O P) := ⟨fun _ _ _ => trivial⟩

/-- The lambdas of an expression without assumptions have bodies without assumptions. -/
theorem lamIn_asmsOk {Q : Expr → Prop} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e b : Expr} {ps : List Param} (h : LamIn P GT σ Γ e Δ ps b) :
    AsmsOk Q e → AsmsOk Q b := by
  induction h with
  | lam => intro he; unfold AsmsOk at he; exact he
  | kid ha _ ih => exact fun he => ih (asmsOk_kid he ha)
  | letV _ _ ih => intro he; unfold AsmsOk at he; exact ih he.2
  | letA _ ih => intro he; unfold AsmsOk at he; exact ih he.1

/-- The closures that the evaluation of an expression without assumptions makes are as
`Ask.collsNA` asks. -/
theorem lamsOk_collsNA {Pa : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr}
    (he : AsmsOk (fun _ => False) e) : LamsOk (Ask.collsNA O Pa) P GT σ Γ e :=
  ⟨fun _ _ _ hm _ _ _ _ _ _ _ _ => .inl (lamIn_asmsOk hm he), fun _ _ hp => (AsmsOk.assumed hp.assumed he).elim⟩

/-- `lamsOk_collsNA`, in the body of a closure. -/
theorem lamsAt_collsNA {Pa : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs0 : List Binding} {e : Expr} (he : AsmsOk (fun _ => False) e) :
    LamsAt (Ask.collsNA O Pa) P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun _ _ _ hm _ _ _ _ _ _ _ => .inl (lamIn_asmsOk hm he), fun _ _ hp => (AsmsOk.assumed hp.assumed he).elim⟩

/-- The bodies of a closure that `Ask.collsNA` asks for at a type of functions come to no
assumption. -/
theorem cloAsk_collsNA {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {env : Env}
    (h : CloAsk (Ask.collsNA O P) Ts U (.ClosureV ps b env)) : AsmsOk (fun _ => False) b :=
  h.elim id fun h => h Ts rfl

/-- The function bodies of the program come to no assumption. -/
def FunsNA (P : Program) : Prop :=
  ∀ g nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) → AsmsOk (fun _ => False) body

/-- The bodies of the interpretations of the program come to no assumption. -/
def InterpsNA (P : Program) : Prop :=
  ∀ f ts f' us ps pts r body, lookup_interpretation (pIs P) f ts = .Ok (.Interpretation f' us ps pts r body) →
    AsmsOk (fun _ => False) body

/-- Evaluation in a program whose function bodies and interpretations come to no assumption makes
closures as `Ask.collsNA` of any program asks: what it asks of closures doesn't depend on the program. -/
theorem evalAdmits_collsNA_at {Pa : Program} (hF : FunsNA P) (hI : InterpsNA P) :
    EvalAdmits (Ask.collsNA O Pa) P where
  apply _ _ _ _ _ hA := lamsAt_collsNA (cloAsk_collsNA hA)
  call _ _ _ _ _ _ _ _ _ _ _ hf := lamsOk_collsNA (hF _ _ _ _ _ _ _ hf)
  interp _ _ _ _ _ _ _ _ _ _ _ hl := lamsOk_collsNA (hI _ _ _ _ _ _ _ _ hl)

/-- Evaluation in a program whose function bodies and interpretations come to no assumption makes
closures as `Ask.collsNA` asks. -/
theorem evalAdmits_collsNA (hF : FunsNA P) (hI : InterpsNA P) : EvalAdmits (Ask.collsNA O P) P :=
  evalAdmits_collsNA_at hF hI

/-- In such a program, evaluation and the closures that `Ask.collsNA` asks for come to no
assumption. -/
theorem asmsIn_collsNA (hF : FunsNA P) : AsmsIn (Ask.collsNA O P) P (fun _ => False) :=
  ⟨hF, fun _ _ _ _ _ h => cloAsk_collsNA h⟩

/-- `CollsIn` of `Ask.colls` gives `CollsIn` of `Ask.collsNA`, which asks the same of collections
and data. -/
theorem CollsIn.collsNA {P' : Program} (h : CollsIn (Ask.colls O P) O' P' Pe) :
    CollsIn (Ask.collsNA O P) O' P' Pe where
  adt hc hF hx heq := h.adt hc hF (tcvla_mono (fun _ _ => Ask.colls_of_collsNA) hx) heq
  setNil := h.setNil
  setInsert hx ha hv hi := h.setInsert (fun x hx' => tcva_mono (fun _ _ => Ask.colls_of_collsNA) (hx x hx'))
    (Ask.colls_of_collsNA ha) (tcva_mono (fun _ _ => Ask.colls_of_collsNA) hv) hi
  setFilter hx ha hf := h.setFilter (fun x hx' => tcva_mono (fun _ _ => Ask.colls_of_collsNA) (hx x hx'))
    (Ask.colls_of_collsNA ha) hf
  bagNil {_ t} he := h.bagNil (t := t) he
  bagSet hx ha hv hs := h.bagSet (fun x k hx' => tcva_mono (fun _ _ => Ask.colls_of_collsNA) (hx x k hx'))
    (Ask.colls_of_collsNA ha) (tcva_mono (fun _ _ => Ask.colls_of_collsNA) hv) hs
  mapNil := h.mapNil
  mapPut hx ha hk hw hp := h.mapPut (fun x w hx' => ⟨tcva_mono (fun _ _ => Ask.colls_of_collsNA) (hx x w hx').1,
      tcva_mono (fun _ _ => Ask.colls_of_collsNA) (hx x w hx').2⟩) (Ask.colls_of_collsNA ha)
    (tcva_mono (fun _ _ => Ask.colls_of_collsNA) hk) (tcva_mono (fun _ _ => Ask.colls_of_collsNA) hw) hp
  mapWithout hx ha hw := h.mapWithout (fun x w hx' => ⟨tcva_mono (fun _ _ => Ask.colls_of_collsNA) (hx x w hx').1,
      tcva_mono (fun _ _ => Ask.colls_of_collsNA) (hx x w hx').2⟩) (Ask.colls_of_collsNA ha) hw

/-- `collsIn_colls_at` for `Ask.collsNA`: with the values typed in any program of the constructors and
sorts of `P`. -/
theorem collsIn_collsNA_at {P' : Program} (hc : pCs P' = pCs P) (hs : pSs P' = pSs P) (hO : O.Sound)
    (hO' : O'.SoundRest) (hEq : EqAlike O P Pe) : CollsIn (Ask.collsNA O P) O' P' Pe :=
  (collsIn_colls_at hc hs hO hO' hEq).collsNA

/-- `collsIn_colls` for `Ask.collsNA`. -/
theorem collsIn_collsNA (hO : O.Sound) (hO' : O'.SoundRest) (hEq : EqAlike O P Pe) :
    CollsIn (Ask.collsNA O P) O' P Pe :=
  (collsIn_colls hO hO' hEq).collsNA

/-- `collsIn_collsNA`, with any answers. -/
theorem collsIn_collsNA_with (hO : O.Sound) (hEq : EqAlike O P Pe) (qa : Question → Bool) :
    CollsIn (Ask.collsNA O P) (O.withAnswers qa) P Pe :=
  (collsIn_colls_with hO hEq qa).collsNA

end

end Inox.Joined
