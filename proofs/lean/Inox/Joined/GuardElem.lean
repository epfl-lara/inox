/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemCodes
public import Inox.Joined.ForallTyped
public import Inox.Joined.ElemOfTy
public import Inox.Joined.LinkRich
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
# Typing symbols guard the parameters of every type of elements

A quantifier over a refined type is lowered to one over the sort of this type, guarded by the typing
symbol of the type. Where the type has a kind (`ekOf`), as sets, maps and tuples of any elements do,
nested, a value of the sort that the symbol holds of is what a value of the type is lowered to
(`guardUp_ek`), so the quantifier of the query says no more than that of the input.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys)

/-- A type that has a kind of elements is not one of function values. -/
theorem ekOf_isFnTy {τ : List (Id × Id)} {ds : Insts} :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → isFnTy A = false
  | .RefinementType _ T _, _, h => ekOf_isFnTy (A := T) h
  | .FunctionType _ _, _, h | .PiType _ _, _, h => by simp [ekOf] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ | .TupleType _, _, _ | .SetType _, _, _ | .BagType _, _, _
  | .MapType _ _, _, _ | .ADTType _ _, _, _ | .PropType, _, _ | .SigmaType _ _, _, _ => rfl

variable [FunTyping] [FunCodes]

/-- `GuardUp` of a parameter of a type `T` of elements, where the graph answers its typing symbol by
`typingGB` at the kind of the type, with the meaning that the value it finds is of the type of the
parameter. A value `w` of this type at which the symbol is `true` has the SMT value of what a value `v`
of `T` is lowered to, which is of the same type, so the two have one normal form (`trV_canonD_eq`).
So `w` is what `v` is lowered to (`kA_right`). The key types of the type of the parameter are of the kinds of
keys of the kind (`tagsB`), as the meaning of the symbol asks. -/
theorem guardUp_ek {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program} (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P) {D : List Data} (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {S : LSig} {C C' : Codes} (hrep : C'.rep = C.rep) (hrp : C.Plain) {Cd : Vals} {CT : DCodes} {cd : Ty → Value → Int}
    {τ τs : List (Id × Id)} {ds : Insts} {dk : Id → List Ty → Bool} {ky : Ty → Bool} {E : Id → Bool}
    {M : List (Ty × Id)} {ns : List Id}
    (hd : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ∀ vars v,
      O.has_type Ps (.Env [] vars) v (.ADTType s Us) = true → OfTy (pCs Ps) (pSs Ps) (.ADTType s Us) v)
    [LowKeys S.cmap τs M]
    (hU : ∀ n, DataOnto O P S.cmap C Cd CT τ τs ds.dom ds.nm E dk M n) {dr : Id → List Ty → Bool}
    (hUr : ∀ n, DataRight O P D S.cmap C CT ds.dom ds.nm dr M n)
    (hnm : ∀ s, ds s = true → ds.name s [] = s)
    (hky : ∀ A k, kA τ ds.dom ds.nm (fun _ => none) A = some k → ky A = true → foK E k = true)
    (hE : ElCtors E S.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
    (hK : ∀ c tps d tps' c', S.cmap c tps = some c' → S.cmap d tps' = some c' → c = d)
    (hDt : DataHas cd Cd S.cmap C CT (pCs Ps) (pSs Ps) τ τs M ds)
    (hns : fieldDataN ns D = true) {g : Id} {T : Ty} {k : LK} (hk : ekOf τ ds T = some k)
    (hDc : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true → HasColls Cd.coll v)
    (hok : ekTyOk D τ τs M T = true)
    (hm : rightTy (ontoTy τs dk (fun _ => false) ky) ky dr T = true)
    (hn : fieldTyN ns (lowTy τs M T) = true)
    (hwf : ∀ E w, O.WF (.has_type P E w (lowTy τs M T))) (hcl : closedIn 100 [] T = true)
    {m : Mng} (hty : m.ty = some (lowTy τs M T)) {Sk : List Id} (hSk : Sk.all (keysCData D Sk) = true)
    (htg : tagsB S Sk k (lowTy τs M T) = true) (hfT : finFreeD D (lowTy τs M T) = true)
    (hG : G g = some (typingGB m D O Ps S.cmap C' (.Env [] []) k T)) :
    GuardUp G O Ps P S C Cd CT (some g) T (lowTy τs M T) k := by
  have hel : elK E k = true := ekOf_elK hdE hk
  have hdF := fun s Us e h => elK_foK (hdE s Us e h)
  intro E' w
  refine ⟨hwf E' w, fun hwt => ⟨_, Inox.Lowered.guardVal_graph hG rfl, fun hb E0 hE0 => ?_⟩⟩
  have hw : HasV D w (lowTy τs M T) := hasV_of_has_type_k hO hD hns hPD (sizeOf w + 1) w _ E'
    (Nat.lt_succ_self _) hn (ek_frag hF hok) (hwf E' w) hwt
  obtain ⟨v', htr, hv', k2, hlk, v, ht, hvk⟩ :=
    typingGB_typed (ekOf_isFnTy hk) hty hD.nodup hSk (tagsAt_of_tagsB _ _ htg) hw
      (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
  cases like_eq (noFn_foK (elK_foK hel)) hlk
  have hof := ek_ofTy hO hTW hnm hd hk ht
  have hvk := vk_elK_codes (C' := C) (CT' := CT) hE hrep hel hvk
  have hc := (trV_canonD_eq hD (ek_eq hF hok) hv' hw (noFin_hasV hfT hv') (noFin_hasV hfT hw)).mp htr
  have hvw : VK S.cmap C k v w CT := kA_right (E := E) (Q := E) (cg := fun _ => none) hO hTP hrp (hU _) hD hPD (hUr _)
    (fun _ _ _ h => by cases h) hK hE.fo hky
    (fun s Us hd _ => by simpa only [elK] using hdE s Us _ (ekOf_dom hnm hd)) hE.1
    (fun c s tps ks hks hs => keysFos_of_el (hE.2 _ _ _ _ hks hs)) (ekOf_kA hnm hk) hm
    (Nat.lt_succ_self _) hwt hw hvk hc
  suffices h : O.has_type Ps E0 v T = true from
    ⟨v, hTW.not_false (q := .has_type Ps E0 v T) h, ek_has hDt hk hof (hDc _ _ ht), hvw, fun _ => h⟩
  obtain ⟨tys0, vars⟩ := E0
  simp only [env_types] at hE0
  subst hE0
  have := hTW.respecting _ _ (sq_has_type_closed (P := Ps) (v := v) (tys := [])
    (E := []) (E' := vars) hcl)
  simp only [Oracle.answer] at this
  exact this.symm.trans ht

end Inox.Joined
