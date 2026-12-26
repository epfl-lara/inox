/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvOfTyped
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
# Values that Inox gives types of bags are of type-checked closures

`tcv_of_typed` gives the values of type-checked closures (`TCVA`) at the types of `tcvTy`, which
keep no collections. `tcbTy` adds the bags of elements of such types that are first-order and have
an equality, such as `Bag Int`: a value that Inox gives such a type is a bag of positive counts of
distinct elements of `tcvTy` types, of type-checked closures where `A` asks that of such bags
(`AdmitsBags`, of `Ask.admitted`) (`tcb_of_typed`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The types of `tcvTy`, and bags of elements of first-order `tcvTy` types with an equality. -/
def tcbTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .BagType T => tcvTy ss (tcvSorts cs ss) T && foTy ss (foSorts cs ss) T &&
      eqTy ss (eqSorts cs ss true) true T
  | T => tcvTy ss (tcvSorts cs ss) T

/-- `tcbTy` of each type. -/
def tcbTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => tcbTy cs ss T && tcbTys cs ss Ts

/-- `A` asks of bags what Inox gives them at types with an equality: positive counts of distinct
elements. -/
class AdmitsBags (A : Ask) (O : Oracle) (P : Program) : Prop where
  bag : ∀ {T t : Ty} {xs : List BagEntry},
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) →
    (∃ n, distinct_values O P n (bag_elems xs) = .Ok true) → A (.BagType T) (.BagV t xs)

instance {O : Oracle} {P : Program} : AdmitsBags (.admitted O P) O P :=
  ⟨fun h1 h2 h3 => ⟨h1, h2, h3⟩⟩

instance {O O' : Oracle} {P : Program} : AdmitsBags (.none O') O P :=
  ⟨fun _ _ _ => trivial⟩

theorem open_bag {O : Oracle} {P : Program} (hTW : O.Answered) {env : Env} {xs : List BagEntry} {T : Ty}
    (h : openAns O (.bag_has_type P env xs T) = true) :
    O.rhsWith (openAns O) (.bag_has_type P env xs T) = true :=
  openAns_rhs hTW (fun qa qa' hm h => by
    simp only [Oracle.rhsWith] at h ⊢
    (repeat' split) <;> simp_all) h

section
variable {A : Ask} {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  [hC : AdmitsCaptured A O (.Program fs cs ss is eqs ft)] (hTW : O.Answered)
include hO hTW

/-- The entries of a bag that Inox gives a type of bags of elements of `tcvTy` types are of
type-checked closures, of positive counts. -/
theorem tcvb_of_bagTy {tenv : List TypeBinding} {vars : List Binding} {u : Ty}
    (hu : tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv u)) = true) :
    ∀ {xs : List BagEntry}, openAns O (.bag_has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) xs u) = true →
      TCVBA A (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv u)) xs ∧
        ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k
  | [], _ => ⟨.nil, by simp⟩
  | .BagEntry x k :: xs, h => by
    replace h := open_bag hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, hx⟩, hr⟩ := h
    obtain ⟨ih1, ih2⟩ := tcvb_of_bagTy hu hr
    refine ⟨.cons (tcv_of_typed (b := true) hO hTW x tenv u vars hu (open_type hTW hx)) ih1, ?_⟩
    intro y j hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact hk
    · exact ih2 y j hm

/-- **Values that Inox gives types of `tcbTy` are of type-checked closures.** -/
theorem tcb_of_typed [hB : AdmitsBags A O (.Program fs cs ss is eqs ft)] (v : Value)
    (tenv : List TypeBinding) (T : Ty) (vars : List Binding)
    (hT : tcbTy cs ss (erase (Intended.resolveT tenv T)) = true)
    (h : O.rhsWith (openAns O) (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) = true) :
    TCVA A (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v := by
  cases T with
  | BagType u =>
    simp only [Intended.resolveT, erase] at hT ⊢
    simp only [tcbTy, Bool.and_eq_true] at hT
    obtain ⟨⟨htcv, -⟩, heq⟩ := hT
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    rename_i base xs
    simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
    obtain ⟨hb, hbag, hd⟩ := h
    obtain ⟨hx, hpos⟩ := tcvb_of_bagTy (A := A) hO hTW htcv hbag
    rw [Intended.soundRest_resolve_eq hO.toSoundRest] at hb
    have hb : erase base = erase (Intended.resolveT tenv u) := @of_decide_eq_true _ (Classical.propDecidable _) hb
    have : Asked (A (.BagType (erase (Intended.resolveT tenv u))) (.BagV base xs)) :=
      ⟨hB.bag (by rw [erase_erase]; exact heq) hpos hd⟩
    exact .bag hx (by rw [hb, erase_erase])
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      refine tcv_of_typed (b := true) hO hTW v tenv _ vars ?_ h
      rw [resolveT_tp_none hl] at hT ⊢
      simpa only [erase, tcbTy] using hT
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have hsz := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl] at hT ⊢
      refine tcb_of_typed v uenv u [] hT ?_
      rwa [Oracle.rhsWith_tparam _ (by simpa only [env_types] using hl)] at h
  | RefinementType y U p =>
    simp only [Intended.resolveT, erase] at hT ⊢
    refine tcb_of_typed v tenv U vars hT ?_
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h; exact open_type hTW h.1
  | _ =>
    refine tcv_of_typed (b := true) hO hTW v tenv _ vars ?_ h
    simpa only [Intended.resolveT, erase, tcbTy] using hT
termination_by (sizeOf v, sizeOf tenv, sizeOf T)

end

end Inox.Joined
