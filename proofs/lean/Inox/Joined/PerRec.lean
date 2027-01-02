/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Per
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
# Functions that call themselves in lambdas

`per_eval` relates the closures of a lambda by the evaluation of its body, which it has related before.
The body of a lambda that a function returns may call that function, as in
`col(t) = z => col(left(t))(z) + ...`, so that there is no such order. The closures are the same as
functions all the same: their relation is the greatest one that a step keeps (`perT_coind`), so it suffices that
applications of closures of one lambda in related environments give related results, given that the
closures of a lambda in related environments are related (`recRel`).

This holds of the closures that evaluation makes (`rec_eval`). Of a function value that is only known to be the
same as itself as a function (`PerT`), it holds where it is applied to values that `PerT` relates, and
closures related by their environments aren't yet. So such function values take first-order arguments only
(`ArgTys`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program} {S : FnSpec O P}

set_option linter.unusedSectionVars false

/-! ## The typed relation with a leaf relation alone -/

/-- `X` as the leaf relation, which alone relates closures (`perLeaf`). -/
def semLeaf (O : Oracle) (P : Program) (X : List Ty → Ty → Value → Value → Prop) : LeafRel :=
  { askLeaf (.admitted O P) P X with syn := False }

variable {X Y : List Ty → Ty → Value → Value → Prop}

theorem leafParts_sem {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {r : Root} : leafParts (some (semLeaf O P X)) GT σ r =
      leafParts (some (askLeaf (.admitted O P) P X)) GT σ r := by
  simp only [leafParts]
  congr 1
  · funext Γ ps b
    exact decide_eq_decide.2 ⟨fun h _ hL => by cases hL; exact h (semLeaf O P X) rfl,
      fun h _ hL => by cases hL; exact h (askLeaf _ _ _) rfl⟩
  · funext Γ p
    exact decide_eq_decide.2 ⟨fun h _ hL => by cases hL; exact h (semLeaf O P X) rfl,
      fun h _ hL => by cases hL; exact h (askLeaf _ _ _) rfl⟩

theorem leafParts_ask {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {r : Root} : leafParts (some (askLeaf (.admitted O P) P X)) GT σ r =
      leafParts (some (askLeaf (.admitted O P) P Y)) GT σ r := by
  simp only [leafParts]
  congr 1
  · funext Γ ps b
    exact decide_eq_decide.2 ⟨fun h _ hL => by cases hL; exact h (askLeaf _ _ X) rfl,
      fun h _ hL => by cases hL; exact h (askLeaf _ _ Y) rfl⟩
  · funext Γ p
    exact decide_eq_decide.2 ⟨fun h _ hL => by cases hL; exact h (askLeaf _ _ X) rfl,
      fun h _ hL => by cases hL; exact h (askLeaf _ _ Y) rfl⟩

theorem semLeaf_asks {T : Ty} {v : Value} : leafAsks (some (semLeaf O P X)) T v ↔ TCV O P T v :=
  ⟨fun h => h _ rfl, fun h _ hL => by cases hL; exact h⟩

theorem semLeaf_env {Γ : List (Id × Ty)} {vs : List Binding} :
    leafEnv (some (semLeaf O P X)) Γ vs ↔ CtxV O P Γ vs :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => semLeaf_asks

theorem semLeaf_asksL {Ts : List Ty} {vs : List Value} :
    List.Forall₂ (leafAsks (some (semLeaf O P X))) Ts vs ↔ TCVL O P Ts vs :=
  Iff.trans ⟨fun h => h.imp fun _ _ => semLeaf_asks.1, fun h => h.imp fun _ _ => semLeaf_asks.2⟩
    tcvla_iff.symm

theorem semLeaf_keeps [KeepsAdmitted O P] (hO : O.SoundRest) (hM : CallMono O P) :
    LeafKeeps (· = O) P (semLeaf O P X) := by
  have h : LeafKeeps (· = O) P (askLeaf (.admitted O P) P X) :=
    askLeaf_keeps fun _ h => by subst h; exact ⟨hO, hM, inferInstance⟩
  have hE : ∀ {Γ : List (Id × Ty)} {vs : List Binding}, leafEnv (some (semLeaf O P X)) Γ vs ↔
      leafEnv (some (askLeaf (.admitted O P) P X)) Γ vs := semLeaf_env.trans leafEnv_ask.symm
  have h1 := @h.eval
  have h2 := @h.body
  have h3 := @h.clo
  have h4 := @h.call
  have h5 := @h.interp
  simp only [← leafParts_sem, ← hE] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5, h.tys_call, h.tys_interp, h.adt⟩

/-- The typed relation with the leaf relation `X` alone. -/
abbrev TRx (O : Oracle) (P : Program) (X : List Ty → Ty → Value → Value → Prop) :=
  TRq (· = O) P (some (semLeaf O P X))
/-- `TRx` position by position. -/
abbrev TRLx (O : Oracle) (P : Program) (X : List Ty → Ty → Value → Value → Prop) :=
  TRLq (· = O) P (some (semLeaf O P X))
/-- Environments related by `TRx`. -/
abbrev TEnvx (O : Oracle) (P : Program) (X : List Ty → Ty → Value → Value → Prop) :=
  TEnvq (· = O) P (some (semLeaf O P X))

/-- Types closed under the types of the parts that the typed relation relates at the types that aren't first-order,
but for the parameters and results of functions. -/
structure PartTys (P : Program) (G : Ty → Prop) : Prop where
  tuple : ∀ {Ts}, G (.TupleType Ts) → ∀ T ∈ Ts, G T
  set : ∀ {T}, G (.SetType T) → ¬ foI P (.SetType T) → G T
  map : ∀ {K V}, G (.MapType K V) → ¬ foI P (.MapType K V) → (foI P K ∨ G K) ∧ G V
  adt : ∀ {s tps c Fs}, G (.ADTType s tps) → ¬ foI P (.ADTType s tps) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ T ∈ erase_all Fs, G T
  bag : ∀ {T}, G (.BagType T) → ¬ foI P (.BagType T) → G T
  refine : ∀ {x T p}, G (.RefinementType x T p) → ¬ foI P (.RefinementType x T p) → G T

/-- Values related at a type at which the typed relation compares normal forms are so whatever the leaf relation. -/
theorem trq_foI {Ws Ws' : Oracle → Prop} {l l' : Leaf} {T : Ty} {a b : Value} (hT : foI P T) (h : TRq Ws P l T a b) :
    TRq Ws' P l' T a b :=
  .perm hT.1 hT.2 (tr_valTy h) (tr_valTy_r h) (tr_fo h hT.1 hT.2)

section
variable {l : Leaf} {L L' : LeafRel} {G : Ty → Prop} (hG : PartTys P G) (hs : ¬ L.syn) (hs' : ¬ L'.syn)
  (hp : L.props → L'.props) (hL : ∀ Ts U a b, G (.FunctionType Ts U) → L Ts U a b → L' Ts U a b)
include hG hs hs' hp hL

mutual
/-- The typed relation is monotone in the leaf relation, at the types of functions that it comes to. -/
theorem trq_leaf : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    l = some L → foI P T ∨ G T → TRq Ws P (some L') T a b
  | _, _, _, _, _, .base h, _, _ => .base h
  | _, _, _, _, _, .tuple h, e, hT => .tuple (trlq_leaf h e fun T hm => hT.imp
      (fun h => ⟨by have h1 := h.1; simp only [foTy, foTys_all] at h1; exact h1 T hm, h.2.tuple T hm⟩) fun h => hG.tuple h T hm)
  | _, _, _, _, _, .adt hF h heq hta, e, hT => (Classical.em (foI P _)).elim (trq_foI · (.adt hF h heq hta)) fun hf =>
    .adt hF (trlq_leaf h e fun T hm => .inr (hG.adt (hT.resolve_left hf) hf hF T hm)) heq hta
  | _, _, _, _, _, .fo .., e, _ => by cases e
  | _, _, _, _, _, .comp (hs := hc) .., e, _ => by cases e; exact (hs hc).elim
  | _, _, _, _, _, .sem h ha hb, e, hT => by
    cases e
    exact .sem (hs := hs') (hL _ _ _ _ (hT.resolve_left fun h => by have h := h.1; simp [foTy] at h) h) ha hb
  | _, _, _, _, _, .prop (hsd := hc) .., e, _ => (hs (hc.out _ e).1).elim
  | _, _, _, _, _, .any (hs := hy), e, _ => by cases e; exact .any (hs := ⟨hs', hp hy.2⟩)
  | _, _, _, _, _, .clo (hsd := hc) .., e, _ => (hs (hc.out _ e).1).elim
  | _, _, _, _, _, .set h hok, e, hT => (Classical.em (foI P _)).elim (trq_foI · (.set h hok)) fun hf =>
    .set (treq_leaf h e (.inr (hG.set (hT.resolve_left hf) hf))) hok
  | _, _, _, _, _, .bag (hsd := hc) h, e, hT => (Classical.em (foI P _)).elim (trq_foI · (.bag (hsd := hc) h)) fun hf =>
    .bag (hsd := ⟨fun _ _ => hc.out _ e⟩) (trbq_leaf h e (.inr (hG.bag (hT.resolve_left hf) hf)))
  | _, _, _, _, _, .map h hd hok, e, hT => (Classical.em (foI P _)).elim (trq_foI · (.map h hd hok)) fun hf =>
    have hm := hG.map (hT.resolve_left hf) hf
    .map (trmq_leaf h e hm.1 (.inr hm.2)) (trq_leaf hd e (.inr hm.2)) hok
  | _, _, _, _, _, .mapS hK hKc hcov h hd hok, e, hT =>
    (Classical.em (foI P _)).elim (trq_foI · (.mapS hK hKc hcov h hd hok)) fun hf =>
    have hm := hG.map (hT.resolve_left hf) hf
    .mapS hK hKc hcov (fun κ => trcq_leaf (h κ) e hm.1 (.inr hm.2)) (trq_leaf hd e (.inr hm.2)) hok
  | _, _, _, _, _, .setS hT' hx hy h hm hok, e, hT =>
    (Classical.em (foI P _)).elim (trq_foI · (.setS hT' hx hy h hm hok)) fun hf =>
    .setS hT' hx hy (treq_leaf h e (.inr (hG.set (hT.resolve_left hf) hf))) hm hok
  | _, _, _, _, _, .refine h, e, hT => (Classical.em (foI P _)).elim (trq_foI · (.refine h)) fun hf =>
    .refine (trq_leaf h e (.inr (hG.refine (hT.resolve_left hf) hf)))
  | _, _, _, _, _, .perm hT hk ha hb h, _, _ => .perm hT hk ha hb h
  | _, _, _, _, _, .permK hT hk ha hb h, _, _ => .permK hT hk ha hb h

theorem trlq_leaf : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    l = some L → (∀ T ∈ Ts, foI P T ∨ G T) → TRLq Ws P (some L') Ts xs ys
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons h t, e, hT => .cons (trq_leaf h e (hT _ (.head _))) (trlq_leaf t e fun T h => hT T (.tail _ h))

theorem treq_leaf : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    l = some L → foI P T ∨ G T → TREq Ws P (some L') T xs ys
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons h t, e, hT => .cons (trq_leaf h e hT) (treq_leaf t e hT)

theorem trbq_leaf : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    l = some L → foI P T ∨ G T → TRBq Ws P (some L') T xs ys
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons h t, e, hT => .cons (trq_leaf h e hT) (trbq_leaf t e hT)

theorem trmq_leaf : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    l = some L → foI P K ∨ G K → foI P V ∨ G V → TRMq Ws P (some L') K V xs ys
  | _, _, _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, e, hK, hV => .cons (trq_leaf h e hK) (trq_leaf hv e hV) (trmq_leaf t e hK hV)

theorem trcq_leaf : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → l = some L → foI P K ∨ G K → foI P V ∨ G V → TRCq Ws P (some L') K V d d' xs ys
  | _, _, _, _, _, _, _, _, .same h, e, hK, hV => .same (trmq_leaf h e hK hV)
  | _, _, _, _, _, _, _, _, .left h1 hk h, e, _, hV => .left h1 hk (trq_leaf h e hV)
  | _, _, _, _, _, _, _, _, .right h1 hk h, e, _, hV => .right h1 hk (trq_leaf h e hV)
end
end

theorem partTys_all : PartTys P fun _ => True :=
  ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ => ⟨.inr trivial, trivial⟩, fun _ _ _ _ _ => trivial,
    fun _ _ => trivial, fun _ _ => trivial⟩

theorem trx_mono (h : ∀ Ts U a b, X Ts U a b → Y Ts U a b) {T : Ty} {a b : Value} (ht : TRx O P X T a b) :
    TRx O P Y T a b :=
  trq_leaf (L := semLeaf O P X) (L' := semLeaf O P Y) partTys_all id id id (fun Ts U a b _ => h Ts U a b) ht rfl (.inr trivial)

section
variable {L L' : LeafRel} (hs : ¬ L.syn) (hs' : ¬ L'.syn) (hp : L.props → L'.props)
  (hL : ∀ Ts U a b, L Ts U a b → L' Ts U b a)
include hs hs' hp hL

mutual
/-- The typed relation the other way around, where the leaf relations are. -/
theorem trq_flip : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    l = some L → TRq Ws P (some L') T b a
  | _, _, _, _, _, .base h, _ => .base h
  | _, _, _, _, _, .tuple h, e => .tuple (trlq_flip h e)
  | _, _, _, _, _, .adt hF h heq hta, e => .adt hF (trlq_flip h e) heq hta
  | _, _, _, _, _, .fo .., e => by cases e
  | _, _, _, _, _, .comp (hs := hc) .., e => by cases e; exact (hs hc).elim
  | _, _, _, _, _, .sem h ha hb, e => by cases e; exact .sem (hs := hs') (hL _ _ _ _ h) hb ha
  | _, _, _, _, _, .prop (hsd := hc) .., e => (hs (hc.out _ e).1).elim
  | _, _, _, _, _, .any (hs := hy), e => by cases e; exact .any (hs := ⟨hs', hp hy.2⟩)
  | _, _, _, _, _, .clo (hsd := hc) .., e => (hs (hc.out _ e).1).elim
  | _, _, _, _, _, .set h hok, e => .set (treq_flip h e) hok.symm
  | _, _, _, _, _, .bag (hsd := hc) h, e => .bag (hsd := ⟨fun _ _ => hc.out _ e⟩) (trbq_flip h e)
  | _, _, _, _, _, .map h hd hok, e => .map (trmq_flip h e) (trq_flip hd e) ⟨hok.2.1, hok.1, hok.2.2⟩
  | _, _, _, _, _, .mapS hK hKc hcov h hd hok, e =>
    .mapS hK hKc (hcov.imp id fun h κ => (h κ).symm) (fun κ => trcq_flip (h κ) e) (trq_flip hd e) ⟨hok.1.symm, hok.2.symm⟩
  | _, _, _, _, _, .setS hT hx hy h hm hok, e => .setS hT hy hx (treq_flip h e) (mem2_symm hm) hok.symm
  | _, _, _, _, _, .refine h, e => .refine (trq_flip h e)
  | _, _, _, _, _, .perm hT hk ha hb h, _ => .perm hT hk hb ha h.symm
  | _, _, _, _, _, .permK hT hk ha hb h, _ => .permK hT hk hb ha h.symm

theorem trlq_flip : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    l = some L → TRLq Ws P (some L') Ts ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trq_flip h e) (trlq_flip t e)

theorem treq_flip : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    l = some L → TREq Ws P (some L') T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trq_flip h e) (treq_flip t e)

theorem trbq_flip : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    l = some L → TRBq Ws P (some L') T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trq_flip h e) (trbq_flip t e)

theorem trmq_flip : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    l = some L → TRMq Ws P (some L') K V ys xs
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, e => .cons (trq_flip h e) (trq_flip hv e) (trmq_flip t e)

theorem trcq_flip : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → l = some L → TRCq Ws P (some L') K V d' d ys xs
  | _, _, _, _, _, _, _, _, .same h, e => .same (trmq_flip h e)
  | _, _, _, _, _, _, _, _, .left hV hk h, e => .right hV hk (trq_flip h e)
  | _, _, _, _, _, _, _, _, .right hV hk h, e => .left hV hk (trq_flip h e)
end
end

theorem tenvx_flip (hL : ∀ Ts U a b, X Ts U a b → Y Ts U b a) {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : TEnvx O P X Γ vs1 vs2) : TEnvx O P Y Γ vs2 vs1 := by
  refine ⟨fun x T a hx ha hs => ?_, fun x T a a' hx ha ha' => trq_flip (L := semLeaf O P X) (L' := semLeaf O P Y) id id id hL
      (h.2.1 x T a' a hx ha' ha) rfl,
    fun x T hx hs => ?_⟩
  · rw [h.2.2 x T hx hs] at ha; cases ha
  · rcases Inox.Canon.lookup_cases vs1 x with ⟨a, h1⟩ | h1
    · exact absurd hs (h.1 x T a hx h1)
    · exact h1

theorem tenvx_mono (h : ∀ Ts U a b, X Ts U a b → Y Ts U a b) {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (hE : TEnvx O P X Γ vs1 vs2) : TEnvx O P Y Γ vs1 vs2 :=
  ⟨hE.1, fun x T a a' hx ha ha' => trx_mono h (hE.2.1 x T a a' hx ha ha'), hE.2.2⟩

/-! ## One step of the relation of functions -/

/-- `RelL` of a relation that holds of what the typed relation relates. -/
theorem trlx_relL {R : Ty → Value → Value → Prop} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a b, TRx O P X T a b → TcvB O P T a b → R T a b) → TRLx O P X Ts xs ys → TCVL O P Ts xs →
      TCVL O P Ts ys → RelL R Ts xs ys
  | _, _, _, _, .nil, _, _ => trivial
  | _, _, _, h, .cons h1 t, hx, hy => by
    cases hx with | cons hx tx =>
    cases hy with | cons hy ty =>
    exact ⟨h _ (.head _) _ _ h1 ⟨hx, hy⟩, trlx_relL (fun T hT => h T (.tail _ hT)) t tx ty⟩

theorem trmx_relM {R : Ty → Value → Value → Prop} {K V : Ty} (hK : perFo P K = true)
    (h : ∀ a b, TRx O P X V a b → TcvB O P V a b → R V a b) : ∀ {xs ys : List MapEntry},
    TRMq (· = O) P (some (semLeaf O P X)) K V xs ys → ValsV O P V xs → ValsV O P V ys → RelM P R K V xs ys
  | _, _, .nil, _, _ => trivial
  | _, _, .cons h1 hv t, vx, vy => ⟨⟨hK, tr_valTy h1, tr_valTy_r h1, tr_fo h1 (perFo_fo hK) (perFo_keys hK)⟩,
      h _ _ hv ⟨vx _ (.head _), vy _ (.head _)⟩,
      trmx_relM hK h t (fun e he => vx e (.tail _ he)) fun e he => vy e (.tail _ he)⟩

theorem trcx_relC {R : Ty → Value → Value → Prop} {K V : Ty} (hK : perFo P K = true)
    (h : ∀ a b, TRx O P X V a b → TcvB O P V a b → R V a b) {d d' : Value} (hd : TcvB O P V d d') {xs ys : List MapEntry}
    (hc : TRCq (· = O) P (some (semLeaf O P X)) K V d d' xs ys) (vx : ValsV O P V xs) (vy : ValsV O P V ys) :
    RelC P R K V d d' xs ys := by
  cases hc with
  | same hc => exact .inl (trmx_relM hK h hc vx vy)
  | left hV hk hc => exact .inr (.inl ⟨hV, _, _, rfl, rfl, hk, h _ _ hc ⟨vx _ (.head _), hd.2⟩⟩)
  | right hV hk hc => exact .inr (.inr ⟨hV, _, _, rfl, rfl, hk, h _ _ hc ⟨hd.1, vy _ (.head _)⟩⟩)

/-- The values that the typed relation relates are related by a step of the relation of functions, at a type that isn't one of
functions, where the values that it relates at the types of the parts are of `R`. -/
theorem trx_perF {A R : Ty → Value → Value → Prop} {G : Ty → Prop} (hG : PartTys P G)
    (hR : ∀ T a b, G T → perTy P T = true → TRx O P X T a b → TcvB O P T a b → R T a b)
    (hce : ∀ T a b, G T → perTy P T = true → CE a b → TcvB O P T a b → R T a b) {T : Ty} {a b : Value}
    (hn : ∀ Ts U, T ≠ .FunctionType Ts U) (hT : perTy P T = true) (hGT : G T) (h : TRx O P X T a b) (hC : TcvB O P T a b) :
    PerF S A R T a b := by
  have fo : foI P T → FoRelI P T a b := fun hf => ⟨hf, tcv_valTy hC.1, tcv_valTy hC.2, tr_fo h hf.1 hf.2⟩
  cases T
  case FunctionType Ts U => exact absurd rfl (hn Ts U)
  case TupleType Ts =>
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
    obtain ⟨_, e1, tx⟩ := tcv_tuple hC.1
    obtain ⟨_, e2, ty⟩ := tcv_tuple hC.2
    cases e1; cases e2
    simp only [PerF]
    simp only [perTy, perTys_iff] at hT
    exact ⟨xs, ys, rfl, rfl, trlx_relL (fun T hm a b h hC => hR T a b (hG.tuple hGT T hm) (hT T hm) h hC) hl tx ty⟩
  case ADTType s tps =>
    simp only [PerF]
    by_cases hf : foI P (.ADTType s tps)
    · exact .inl (fo hf)
    refine .inr ⟨hf, ?_⟩
    obtain ⟨c1, as, F1, rfl, hF1, tx⟩ := tcv_adt hC.1
    obtain ⟨c2, bs, F2, rfl, hF2, ty⟩ := tcv_adt hC.2
    obtain ⟨_, _, _, _, Fs, e1, e2, hF, hl, -⟩ := tr_adt_cases h
    cases e1; cases e2
    cases hF1.symm.trans hF
    cases hF2.symm.trans hF
    exact ⟨_, _, _, _, rfl, rfl, hF, trlx_relL (fun T hm a b h hC => hR T a b (hG.adt hGT hf hF T hm)
      (perTy_rk_adt hT (perFo_false hf) hF T hm).1 h hC) hl tx ty⟩
  case MapType K V =>
    simp only [PerF]
    by_cases hf : foI P (.MapType K V)
    · exact .inl (fo hf)
    have hV := perTy_rk_map hT (perFo_false hf)
    have hg := (hG.map hGT hf).2
    have hK := perFo_key hV.1 hV.2.2.2
    obtain ⟨ka, ta, as, da, rfl, tx, tda, -⟩ := tcv_map hC.1
    obtain ⟨kb, tb, bs, db, rfl, ty, tdb, -⟩ := tcv_map hC.2
    have vx : ValsV O P V as := fun ⟨k, w⟩ he => (tx k w he).2
    have vy : ValsV O P V bs := fun ⟨k, w⟩ he => (ty k w he).2
    have vc : ∀ {xs : List MapEntry} (κ : Int), ValsV O P V xs → ValsV O P V (clsE κ xs) :=
      fun κ h e he => h e (List.mem_filter.1 he).1
    have key := fun a b h hC => hR V a b hg hV.2.1 h hC
    refine .inr ⟨hf, hV.1, hV.2.2.2, _, _, _, _, _, _, _, _, rfl, rfl, ?_⟩
    cases h with
    | base h => simp [baseV] at h
    | perm hF hk => exact absurd ⟨hF, hk⟩ hf
    | permK hF hk => exact absurd ⟨hF, perTy_keyTy hT hF hk⟩ hf
    | map h hd hok =>
      exact ⟨key _ _ hd ⟨tda, tdb⟩, ⟨⟨hok.1, hok.2.1⟩, hok.2.2, hok.2.2⟩, fun κ => .inl (relM_cls κ (trmx_relM hK key h vx vy))⟩
    | mapS _ _ _ h hd hok =>
      exact ⟨key _ _ hd ⟨tda, tdb⟩, hok, fun κ => trcx_relC hK key ⟨tda, tdb⟩ (h κ) (vc κ vx) (vc κ vy)⟩
  case SetType T =>
    simp only [PerF]
    by_cases hf : foI P (.SetType T)
    · exact .inl (fo hf)
    have hE := (perTy_rk_set hT (perFo_false hf)).1
    have hg := hG.set hGT hf
    obtain ⟨ta, as, rfl, tx, -⟩ := tcv_set hC.1
    obtain ⟨tb, bs, rfl, ty, -⟩ := tcv_set hC.2
    obtain ⟨_, _, _, _, e1, e2, hr, -⟩ := tr_setRel h
    cases e1; cases e2
    have key : ∀ x ∈ as, ∀ y ∈ bs, ERel (· = O) P (some (semLeaf O P X)) T x y → R T x y :=
      fun x hx y hy h => h.2.2.elim (hR T x y hg hE · ⟨tx x hx, ty y hy⟩) (hce T x y hg hE · ⟨tx x hx, ty y hy⟩)
    exact .inr ⟨hf, _, _, _, _, rfl, rfl, fun x hx => let ⟨y, hy, h⟩ := hr.1 x hx; ⟨y, hy, key x hx y hy h⟩,
      fun y hy => let ⟨x, hx, h⟩ := hr.2 y hy; ⟨x, hx, key x hx y hy h⟩⟩
  all_goals
    simp only [perTy] at hT
    simp only [PerF]
    exact ⟨hT, tcv_valTy hC.1, tcv_valTy hC.2, tr_fo h (perFo_fo hT) (perFo_keys hT)⟩

/-! ## Closures of one lambda in related environments -/

/-- The types of the values that are related: function values that `PerT` relates, at the types of `G true`,
take first-order arguments, and those of the others arguments of types of `G true`. -/
structure ArgTys (P : Program) (G : Bool → Ty → Prop) : Prop where
  parts : ∀ p, PartTys P (G p)
  opaq : ∀ {Ts U}, G true (.FunctionType Ts U) → (∀ T ∈ Ts, perFo P T = true) ∧ G true U
  fn : ∀ {Ts U}, G false (.FunctionType Ts U) → (∀ T ∈ Ts, G true T) ∧ G false U

/-- One step of `recRel`: function values that `PerT` relates, at a type of `G`, and the closures of a lambda of `Lam`, whose environments
the typed relation with the leaf relation `X` relates. -/
def RecOp {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty)) (G : Ty → Prop)
    (Lam : List (Id × Ty) → List (Id × Ty) → List Param → Expr → Prop) (X : List Ty → Ty → Value → Value → Prop)
    (Ts : List Ty) (U : Ty) (a b : Value) : Prop :=
  (G (.FunctionType Ts U) ∧ PerT S (.FunctionType Ts U) a b) ∨
  ∃ σ Γ ps e tys vs1 vs2 U', Ts = lamTys σ ps ∧ U = erase U' ∧ a = .ClosureV ps e (.Env tys vs1) ∧
    b = .ClosureV ps e (.Env tys vs2) ∧ Lam σ Γ ps e ∧
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) e = some U' ∧ TEnvx O P X Γ vs1 vs2 ∧
    (CtxV O P Γ vs1 ∧ CtxV O P Γ vs2) ∧ (σ = [] → tys = []) ∧ TyAgree σ tys ∧
    (CtxBound Γ vs1 (.Lambda ps e) ∧ CtxBound Γ vs2 (.Lambda ps e)) ∧ TcvB O P (.FunctionType Ts U) a b

/-- The least relation that `RecOp` keeps: function values that `PerT` relates, and the closures of the lambdas of `Lam` in environments
of values that it relates. -/
def recRel {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty)) (G : Ty → Prop)
    (Lam : List (Id × Ty) → List (Id × Ty) → List Param → Expr → Prop) (Ts : List Ty) (U : Ty) (a b : Value) : Prop :=
  ∀ X : List Ty → Ty → Value → Value → Prop, (∀ Ts U a b, RecOp S GT G Lam X Ts U a b → X Ts U a b) → X Ts U a b

section
variable {GT : List (Callee × List Ty × List Ty × Ty)} {G : Ty → Prop}
  {Lam : List (Id × Ty) → List (Id × Ty) → List Param → Expr → Prop}

theorem RecOp.mono (h : ∀ Ts U a b, X Ts U a b → Y Ts U a b) {Ts : List Ty} {U : Ty} {a b : Value}
    (ho : RecOp S GT G Lam X Ts U a b) : RecOp S GT G Lam Y Ts U a b := by
  rcases ho with ho | ⟨σ, Γ, ps, e, tys, vs1, vs2, U', h1, h2, h3, h4, h5, h6, hE, h7⟩
  · exact .inl ho
  · exact .inr ⟨σ, Γ, ps, e, tys, vs1, vs2, U', h1, h2, h3, h4, h5, h6, tenvx_mono h hE, h7⟩

theorem recRel_intro {Ts : List Ty} {U : Ty} {a b : Value} (h : RecOp S GT G Lam (recRel S GT G Lam) Ts U a b) :
    recRel S GT G Lam Ts U a b :=
  fun X hX => hX _ _ _ _ (h.mono fun _ _ _ _ h => h X hX)

theorem recRel_elim {Ts : List Ty} {U : Ty} {a b : Value} (h : recRel S GT G Lam Ts U a b) :
    RecOp S GT G Lam (recRel S GT G Lam) Ts U a b :=
  h _ fun _ _ _ _ h => h.mono fun _ _ _ _ h => recRel_intro h

theorem recRel_symm {Ts : List Ty} {U : Ty} {a b : Value} (h : recRel S GT G Lam Ts U a b) :
    recRel S GT G Lam Ts U b a := by
  refine h (fun Ts U a b => recRel S GT G Lam Ts U b a) fun Ts U a b h => recRel_intro ?_
  rcases h with h | ⟨σ, Γ, ps, e, tys, vs1, vs2, U', h1, h2, h3, h4, h5, h6, hE, hV, h0, hag, hB, hC⟩
  · exact .inl ⟨h.1, perT_symm _ _ _ h.2⟩
  · exact .inr ⟨σ, Γ, ps, e, tys, vs2, vs1, U', h1, h2, h4, h3, h5, h6, tenvx_flip (fun _ _ _ _ h => h) hE, hV.symm, h0, hag,
      hB.symm, hC.symm⟩

/-- The typed relation with the function values that `PerT` relates and the closures of lambdas of `Lam`. -/
abbrev TRr {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty)) (G : Ty → Prop)
    (Lam : List (Id × Ty) → List (Id × Ty) → List Param → Expr → Prop) := TRx O P (recRel S GT G Lam)

/-- Values that `PerT` relates are related, at the types of `G`. -/
theorem trr_of_per (hG : PartTys P G) {T : Ty} (hT : foI P T ∨ G T) {a b : Value} (h : PerT S T a b) : TRr S GT G Lam T a b :=
  trq_leaf (L := perLeaf S) (L' := semLeaf O P (recRel S GT G Lam)) hG id id id
    (fun _ _ _ _ hg h => recRel_intro (.inl ⟨hg, h.2⟩)) (trp_of_per h) rfl hT

end

/-! ## Evaluation keeps the relation -/

/-- The parts of the evaluations at each depth of lambdas, at each instance `σ` of the type parameters. The functions
that are called have bodies of the parts, at any depth, and those of the lambdas of a depth are of one too. Closures of the lambdas are of
types at which function values needn't terminate. -/
structure RecParts {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty))
    (G : Ty → Prop) (Q : Nat → List (Id × Ty) → Parts) : Prop where
  prop : ∀ k σ, (Q k σ).prop = false
  asm : ∀ k σ Γ p, (Q k σ).asm Γ p = false
  ctor : ∀ k σ c g, (Q k σ).ctor c = true → ctorInv P c = some g → (Q k σ).call g = true
  call : ∀ k σ g, (Q k σ).call g = true → ∀ q ∈ GT, q.1 = .DefinedFun g → ∀ {nm : Id} {tparams ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr},
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
    ∃ k', partsOk (Q k' (tparams.zip q.2.1)) (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1))
      (ids.zip q.2.2.1) body = true
  /-- the interpretations of the uninterpreted functions that are called keep the relation of functions, and take first-order
  arguments -/
  interp : ∀ k σ f, (Q k σ).call f = true → ∀ {tps Ts : List Ty} {U : Ty},
    findInterp GT f tps = some (Ts, U) → (∀ T ∈ erase_all Ts, perFo P T = true) ∧ G (erase U) ∧
      ∀ (n : Int) (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}, PerL S (erase_all Ts) xs ys →
        erase_all (O.resolve_all tenv tps0) = tps →
        ER (PerT S (erase U)) (callInterp O P true n f tps0 tenv xs) (fun m => callInterp O P true m f tps0 tenv ys)
  lam : ∀ k σ Γ ps b U, (Q k σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ¬ S.tot (.FunctionType (lamTys σ ps) (erase U)) ∧
      ∃ k', partsOk (Q k' σ) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true
  /-- the closures that the semantics admits, at a type of the relation, are ones that it relates -/
  adm : ∀ {Ts : List Ty} {U : Ty} {v : Value}, perTy P (.FunctionType Ts U) = true →
    erase (.FunctionType Ts U) = .FunctionType Ts U → TCV O P (.FunctionType Ts U) v →
      S.adm (.FunctionType Ts U) v

/-- The lambdas of the parts `Q`. -/
def RecLam (Q : Nat → List (Id × Ty) → Parts) (σ Γ : List (Id × Ty)) (ps : List Param) (b : Expr) : Prop :=
  ∃ k, (Q k σ).lam Γ ps b = true

/-- First-order values that the typed relation relates are related by `PerT`. -/
theorem trx_perL_fo (hO : O.SoundRest) {Ts : List Ty} {xs ys : List Value} (hT : ∀ T ∈ Ts, perFo P T = true) (h : TRLx O P X Ts xs ys)
    (hx : TCVL O P Ts xs) (hy : TCVL O P Ts ys) : PerL S Ts xs ys :=
  perL_iff_relL.2 (trlx_relL (fun T hm _ _ h hC => (trq_iff_per hO T (perTy_of_perFo T (hT T hm)) hC).1 (trq_foI (perFo_foI (hT T hm)) h)) h hx hy)

section
variable {GT GT' : List (Callee × List Ty × List Ty × Ty)} {G : Bool → Ty → Prop}
  {Q : Nat → List (Id × Ty) → Parts}

/-- Evaluation with the fuel `n` keeps the relation for expressions of the parts `Q`. -/
def RecEval {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty))
    (G : Bool → Ty → Prop) (Q : Nat → List (Id × Ty) → Parts) (n : Int) : Prop :=
  ∀ k σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    TEnvx O P (recRel S GT (G true) (RecLam Q)) Γ vs1 vs2 →
    CtxV O P Γ vs1 ∧ CtxV O P Γ vs2 → AdmitsAt S GT σ Γ tys vs1 vs2 e →
    (σ = [] → tys = []) → TyAgree σ tys → (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) →
    partsOk (Q k σ) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
    ER (TRr S GT (G true) (RecLam Q) (erase T)) (eval O P true n (.Env tys vs1) e)
      (fun m => eval O P true m (.Env tys vs2) e)

variable [KeepsAdmitted O P] (hO : O.SoundRest) (hM : CallMono O P) (hA : ApplyMono O P) (hGT : InstsIn P GT GT')
  (hG : ArgTys P G) (hQ : RecParts S GT (G true) Q)
include hO hM hA hGT hG hQ

/-- Applications keep the relation where evaluation with less fuel does. -/
theorem rec_app {n : Int} (ih : 0 < n → RecEval S GT G Q (n - 1)) {Ts : List Ty} {U : Ty} {f g : Value} {xs ys : List Value}
    (hf : TRr S GT (G true) (RecLam Q) (.FunctionType Ts U) f g) (hx : TRLx O P (recRel S GT (G true) (RecLam Q)) Ts xs ys)
    (tx : TCVL O P Ts xs) (ty : TCVL O P Ts ys) :
    ER (TRr S GT (G true) (RecLam Q) U) (apply O P true n f xs) (fun m => apply O P true m g ys) := by
  intro r hr
  cases hf with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(semLeaf O P _).syn›).elim
  | perm hF => simp [foTy] at hF
  | permK hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (semLeaf O P _)) _›.out _ rfl).1).elim
  | sem h _ _ =>
  rcases recRel_elim h with ⟨hg, h⟩ | ⟨σ, Γ, ps, b, tys, vs1, vs2, U', rfl, rfl, rfl, rfl, ⟨k, hl⟩, hU, hE, hV, h0, hag, ⟨b1, b2⟩, a1, a2⟩
  · have h := perT_fn h
    obtain ⟨hTs, hgU⟩ := hG.opaq hg
    obtain ⟨m, s, hs, hrs⟩ := (h.2.2 xs ys (trx_perL_fo hO hTs hx tx ty)).2.1 n r hr
    exact ⟨m, s, trr_of_per (hG.parts true) (.inr hgU) hrs, fun m' hm => hA m m' hm _ _ _ hs⟩
  · obtain ⟨-, k', hb⟩ := hQ.lam k σ Γ ps b U' hl hU
    rw [apply] at hr
    split at hr
    · cases hr
    rename_i hn
    split at hr
    · rename_i bs hbs
      have eT : erase_all (lamTys σ ps) = lamTys σ ps := by rw [lamTys, erase_all_erase_all]
      obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE (by rw [eT]; exact hx) hbs
      have hlen : (param_ids ps).length = (lamTys σ ps).length := by
        simp [lamTys, erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
      have hAt : AdmitsAt S GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) tys (append_env bs vs1)
          (append_env bs' vs2) b :=
        ⟨⟨Γ, tys, vs1, vs2⟩, ⟨rfl, .bind ⟨[], rfl, fun _ _ => rfl⟩ hlen hbs, .bind ⟨[], rfl, fun _ _ => rfl⟩ hlen hbs'⟩, by
          rw [leafParts_per]
          exact lamsAt_parts.1 ⟨(EvalLams.apply hGT.ok (tcE_mono hGT.agree _ _ _ hU) b1 hV.1 hag (tcva_fn_cloAsk a1)).down hGT.agree,
            (EvalLams.apply hGT.ok (tcE_mono hGT.agree _ _ _ hU) b2 hV.2 hag (tcva_fn_cloAsk a2)).down hGT.agree⟩⟩
      obtain ⟨N, r', hrr, hN⟩ := ih (by omega) _ σ _ _ _ _ _ _ hU hE'
        ⟨ctxV_bind hV.1 (by rw [eT]; exact tx) hbs, ctxV_bind hV.2 (by rw [eT]; exact ty) hbs'⟩ hAt h0 hag
        ⟨.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]),
          .bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb])⟩ hb r hr
      refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
      show apply O P true m (.ClosureV ps b (.Env tys vs2)) ys = .Ok r'
      rw [apply, dite_eq_right (by omega), hbs']
      exact hN _ (by omega)
    · cases hr
    · cases hr

/-- Evaluation of an expression of the parts, with any fuel, keeps the relation. -/
theorem rec_eval : ∀ n : Int, RecEval S GT G Q n := by
  have step : ∀ n : Int, (0 < n → RecEval S GT G Q (n - 1)) → RecEval S GT G Q n := by
    intro n ih k σ Γ e T tys vs1 vs2 hok hE hV hL h0 hag hB hq
    obtain ⟨rt, hrt, hL⟩ := hL
    have keeps := semLeaf_keeps (X := recRel S GT (G true) (RecLam Q)) hO hM
    -- the closures that are admitted are the same with the instances `GT'`
    have down : ∀ {σ Γ : List (Id × Ty)} {e : Expr} {rt : Root},
        partsOk (leafParts (some (semLeaf O P (recRel S GT (G true) (RecLam Q)))) GT' σ rt) (tcE (pCs P) (pSs P) GT' σ) Γ e = true →
          partsOk (leafParts (some (perLeaf S)) GT σ rt) (tcE (pCs P) (pSs P) GT σ) Γ e = true := fun h => by
      rw [leafParts_sem] at h
      rw [leafParts_per]
      have h := lamsAt_parts.2 h
      exact lamsAt_parts.1 ⟨h.1.down hGT.agree, h.2.down hGT.agree⟩
    have up : ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {rt : Root}, tcE (pCs P) (pSs P) GT σ Γ e = some T →
        partsOk (leafParts (some (perLeaf S)) GT σ rt) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
          partsOk (leafParts (some (semLeaf O P (recRel S GT (G true) (RecLam Q)))) GT' σ rt) (tcE (pCs P) (pSs P) GT' σ) Γ e = true := fun hT h => by
      rw [leafParts_per] at h
      rw [leafParts_sem]
      have h := lamsAt_parts.2 h
      exact lamsAt_parts.1 ⟨h.1.up hGT.agree hT, h.2.up hGT.agree hT⟩
    exact tr_step_s (Q := (Q k σ).and (leafParts (some (perLeaf S)) GT σ rt))
      (I := fun tys' Γ' ws1 ws2 => rt.tys = tys' ∧ Rooted rt.ctx rt.vs1 Γ' ws1 ∧ Rooted rt.ctx rt.vs2 Γ' ws2)
      hO hM
      { app := fun hf hx tx ty => rec_app hO hM hA hGT hG hQ ih hf hx (semLeaf_asksL.1 tx) (semLeaf_asksL.1 ty)
        call := fun hg hf tps0 tenv _ _ hxy hx hy hag' hs => tr_call_body hGT.fns tps0 tenv
          (fun hn q hm he h2 _ _ _ _ _ _ hl _ _ hok hE hag hB hG' => by
            obtain ⟨k', hb⟩ := hQ.call k σ _ (Bool.and_eq_true_iff.1 hg).1 q hm he hl
            exact ih hn k' _ _ _ _ _ _ _ hok hE ⟨semLeaf_env.1 hG'.1, semLeaf_env.1 hG'.2⟩
              ⟨⟨[], _, _, _⟩, ⟨rfl, rooted_self, rooted_self⟩,
                down (keeps.call hGT.ok q (hGT.sub q hm) he hl tps0 tenv ((hs.out _ rfl).trans h2.symm) _ rfl)⟩
              (fun h => bind_types_none h (h2.trans (hs.out _ rfl).symm)) hag (hB.out _ rfl) hb) hf hxy hx hy hag'
        interp := fun hg hf tps0 tenv _ _ hxy hx hy htps => by
          obtain ⟨h1, h2, h⟩ := hQ.interp k σ _ (Bool.and_eq_true_iff.1 hg).1 hf
          have hxy := trx_perL_fo (S := S) hO h1 hxy (semLeaf_asksL.1 hx) (semLeaf_asksL.1 hy)
          exact fun r hr =>
            let ⟨N, s, hrs, hs⟩ := h n tps0 tenv hxy htps r hr
            ⟨N, s, trr_of_per (hG.parts true) (.inr h2) hrs, hs⟩
        ctor := fun h h' => Bool.and_eq_true_iff.2 ⟨hQ.ctor k σ _ _ (Bool.and_eq_true_iff.1 h).1 h', rfl⟩
        lam := fun h ⟨_, _, ⟨ht, r1, r2⟩, hw⟩ hU hE h1 h2 hag _ hB => by
          have h0 := hrt.1.symm.trans ht ▸ h0
          obtain ⟨hq, hl⟩ := Bool.and_eq_true_iff.1 h
          rw [leafParts_per] at hl
          obtain ⟨l1, l2⟩ := leafParts_lam.1 hl _ rfl
          obtain ⟨b1, b2⟩ := hB.out _ rfl
          have h1 := semLeaf_env.1 h1
          have h2 := semLeaf_env.1 h2
          subst ht
          have a1 := l1.at .lam hU hag b1 h1 (r1.at fun x hx => (hw x hx).1)
          have a2 := l2.at .lam hU hag b2 h2 (r2.at fun x hx => (hw x hx).2)
          have : Asked _ := ⟨a1⟩
          have : Asked _ := ⟨a2⟩
          exact .sem (hs := id) (recRel_intro (.inr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, ⟨k, hq⟩, hU, hE, ⟨h1, h2⟩, h0, hag, ⟨b1, b2⟩,
            .clo GT' hGT.ok σ _ (tcE_mono hGT.agree _ _ _ hU) b1 h1 hag,
            .clo GT' hGT.ok σ _ (tcE_mono hGT.agree _ _ _ hU) b2 h2 hag⟩)) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
        prop := fun h => by simp only [Parts.and, hQ.prop, Bool.false_and, Bool.false_eq_true] at h
        keeps := fun _ h => by cases h; exact keeps
        near := ⟨⟨O.answer, rfl⟩, ⟨O.answer, rfl⟩⟩
        asm := fun h => by simp only [Parts.and, hQ.asm, Bool.false_and, Bool.false_eq_true] at h
        asks := fun hok hq' hI hor hG hB' hag htys hv => semLeaf_asks.2 <| keeps.eval (hor.elim (·.2) (·.2)) hGT.ok
          (tcE_mono hGT.agree _ _ _ hok) (up hok
          (partsOk_of_lams_asms (fun _ => rfl) (fun _ => rfl) rfl rfl _ _ (Nat.lt_succ_self _) _
            (fun _ _ _ hm => (Bool.and_eq_true_iff.1 (partsOk_lam hm hq')).2) fun _ p hp => by
              rcases partsOk_asm hp hq' with h | ⟨_, _, _, h, hb⟩
              · exact (Bool.and_eq_true_iff.1 h).2
              · refine leafParts_asm.2 fun L hL => ?_
                cases hL
                exact (leafParts_lam.1 (Bool.and_eq_true_iff.1 h).2 _ rfl).1.asms _ p (.lam hb))) hI.1
          (hor.imp (fun h => h.1 ▸ hI.2.1) fun h => h.1 ▸ hI.2.2) hG (hB'.out _ rfl) hag (htys _ rfl) hv
        icons := fun y U a a' h => ⟨h.1, h.2.1.cons y U a, h.2.2.cons y U a'⟩ }
      (eqResp_all hO hM n) ⟨GT', hGT.ok, hGT.agree⟩ _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE (semLeaf_env.2 hV.1)
      (semLeaf_env.2 hV.2) hag (fun _ h => by cases h; trivial) ⟨fun _ _ => hB⟩
      (partsOk_and _ e (Nat.lt_succ_self _) Γ hq hL) hrt
  have key : ∀ (N : Nat) (n : Int), n.toNat ≤ N → RecEval S GT G Q n := by
    intro N
    induction N with
    | zero => exact fun n hn => step n fun h => absurd h (by omega)
    | succ N ih => exact fun n hn => step n fun _ => ih (n - 1) (by omega)
  exact fun n => key _ n (Nat.le_refl _)

/-- **Values that the relation relates are the same as functions.** -/
theorem per_of_rec {T : Ty} {a b : Value} (hT : perTy P T = true) (hg : G false T) (hC : TcvB O P T a b)
    (h : TRr S GT (G true) (RecLam Q) T a b) : PerT S T a b := by
  refine perT_coind (fun T a b => perTy P T = true ∧ TcvB O P T a b ∧ (PerT S T a b ∨ (G false T ∧ TRr S GT (G true) (RecLam Q) T a b)))
    (fun _ _ _ h => h.2.1) (fun T a b h => ⟨h.1, ?_⟩) ⟨hT, hC, .inr ⟨hg, h⟩⟩
  obtain ⟨hT, hC, h | ⟨hg, h⟩⟩ := h
  · exact perF_mono (fun T a b h => ⟨h.1, perT_tcvB h, .inl h⟩) (perT_unfold h)
  by_cases hn : ∃ Ts U, T = .FunctionType Ts U
  swap
  · exact trx_perF (hG.parts false) (fun T a b hg hT h hC => ⟨hT, hC, .inr ⟨hg, h⟩⟩)
      (fun T a b _ hT h hC => ⟨hT, hC, .inl (perT_of_ce hO hT hC h)⟩) (fun Ts U e => hn ⟨Ts, U, e⟩) hT hg h hC
  obtain ⟨Ts, U, rfl⟩ := hn
  have up : PerT S (.FunctionType Ts U) a b → PerF S (PerT S) (fun T a b => perTy P T = true ∧ TcvB O P T a b ∧
      (PerT S T a b ∨ (G false T ∧ TRr S GT (G true) (RecLam Q) T a b))) (.FunctionType Ts U) a b := fun h =>
    perF_mono (fun T a b h => ⟨h.1, perT_tcvB h, .inl h⟩) (perT_unfold h)
  have hU := (perTy_rk_fn hT).2.1
  have hgs := hG.fn hg
  -- applications of closures of one lambda
  have go : ∀ {a b : Value}, TRr S GT (G true) (RecLam Q) (.FunctionType Ts U) a b → TcvB O P (.FunctionType Ts U) a b →
      ∀ {xs ys : List Value}, PerL S Ts xs ys → ∀ n r, apply O P true n a xs = .Ok r →
        ∃ m s, apply O P true m b ys = .Ok s ∧ TRr S GT (G true) (RecLam Q) U r s ∧ TcvB O P U r s := by
    intro a b h hC xs ys hxy n r hr
    have tx := perL_tcvl hxy
    have ty := perL_tcvl_right hxy
    have hl : TRLx O P (recRel S GT (G true) (RecLam Q)) Ts xs ys :=
      trlq_leaf (L := perLeaf S) (L' := semLeaf O P (recRel S GT (G true) (RecLam Q))) (hG.parts true) id id id
        (fun _ _ _ _ hg h => recRel_intro (.inl ⟨hg, h.2⟩)) (trlp_of_per hxy) rfl
        fun T hm => .inr (hgs.1 T hm)
    obtain ⟨N, s, hrs, hs⟩ := rec_app hO hM hA hGT hG hQ (n := n) (fun _ => rec_eval hO hM hA hGT hG hQ _) h hl tx ty r hr
    have hs := hs N (Int.le_refl _)
    exact ⟨N, s, hs, hrs, tcva_apply (fun _ => tcva_eval_at hO hM _) hC.1 tx hr, tcva_apply (fun _ => tcva_eval_at hO hM _) hC.2 ty hs⟩
  cases h with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(semLeaf O P _).syn›).elim
  | perm hF => simp [foTy] at hF
  | permK hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (semLeaf O P _)) _›.out _ rfl).1).elim
  | sem h ha hb =>
  rcases recRel_elim h with ⟨-, h1⟩ | ⟨σ, Γ, ps, b, tys, vs1, vs2, U', rfl, rfl, rfl, rfl, ⟨k, hl⟩, hU', -⟩
  · exact up h1
  · have he : erase (.FunctionType (lamTys σ ps) (erase U')) = .FunctionType (lamTys σ ps) (erase U') := by
      simp only [lamTys, erase, erase_all_erase_all, erase_erase]
    have ht : TRr S GT (G true) (RecLam Q) (.FunctionType (lamTys σ ps) (erase U')) _ _ := .sem (hs := id) h ha hb
    simp only [PerF]
    refine ⟨hQ.adm hT he hC.1, hQ.adm hT he hC.2, fun xs ys hxy => ⟨fun t => absurd t (hQ.lam k σ Γ ps b U' hl hU').1,
      fun n r hr => ?_, fun m s hs => ?_⟩⟩
    · obtain ⟨m, s, hs, hrs, hC'⟩ := go ht hC (perL_iff_relL.2 hxy) n r hr
      exact ⟨m, s, hs, hU, hC', .inr ⟨hgs.2, hrs⟩⟩
    · obtain ⟨n, r, hr, hrs, hC'⟩ := go (.sem (hs := id) (recRel_symm h) hb ha) hC.symm (perL_symm (perL_iff_relL.2 hxy)) m s hs
      exact ⟨n, r, hr, hU, hC'.symm, .inr ⟨hgs.2, trq_flip (L := semLeaf O P (recRel S GT (G true) (RecLam Q)))
        (L' := semLeaf O P (recRel S GT (G true) (RecLam Q))) id id id (fun _ _ _ _ h => recRel_symm h) hrs rfl⟩⟩

/-- The values of an expression of the parts, in environments of values that are the same as functions, are the same as functions. -/
theorem per_rec {k : Nat} {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs1 vs2 : List Binding}
    (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hp : perTy P (erase T) = true) (hg : G false (erase T))
    (hΓ : ∀ x U, ibVarTy Γ x = some U → foI P (erase U) ∨ G true (erase U))
    (hE : ∀ x U a a', ibVarTy Γ x = some U → lookup_var vs1 x = .Ok a → lookup_var vs2 x = .Ok a' → PerT S (erase U) a a')
    (hd : TEnvp S Γ vs1 vs2) (hV : CtxV O P Γ vs1 ∧ CtxV O P Γ vs2) (hL : AdmitsAt S GT σ Γ tys vs1 vs2 e)
    (h0 : σ = [] → tys = []) (hag : TyAgree σ tys) (hB : CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e)
    (hq : partsOk (Q k σ) (tcE (pCs P) (pSs P) GT σ) Γ e = true)
    (tc : ∀ {n v}, (eval O P true n (.Env tys vs1) e = .Ok v ∨ eval O P true n (.Env tys vs2) e = .Ok v) → TCV O P (erase T) v)
    {n : Int} {v : Value} (hv : eval O P true n (.Env tys vs1) e = .Ok v) :
    ∃ m v', eval O P true m (.Env tys vs2) e = .Ok v' ∧ PerT S (erase T) v v' := by
  obtain ⟨N, v', hr, hN⟩ := rec_eval hO hM hA hGT hG hQ n k σ Γ e T tys vs1 vs2 hT
    ⟨hd.1, fun x U a a' hx h1 h2 => trr_of_per (hG.parts true) (hΓ x U hx) (hE x U a a' hx h1 h2), hd.2.2⟩ hV hL h0 hag hB hq v hv
  have hN := hN N (Int.le_refl _)
  exact ⟨N, v', hN, per_of_rec hO hM hA hGT hG hQ hp hg ⟨tc (.inl hv), tc (.inr hN)⟩ hr⟩

end

end Inox.Joined
