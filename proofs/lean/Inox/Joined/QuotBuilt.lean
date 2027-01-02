/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Built
public import Inox.Joined.QuotLink
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The bodies of functions on values of quotients that are built in place

The solver unfolds a call on a value of a quotient that is built from a representation with this
representation for the reads of the parameter. `BuiltWith` (`Inox/Quotient/Built.lean`) says that the
body of the function has the same results then, where the body has variables of their own for these
reads. `readNamed` checks that such a body is that of the function, and `body_readNamed` says that it has the
value of the body where the variables are what the reads give.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)
open Inox.Quotient (Built BuiltWith ReadAs classGraph readGraph readChosen selChosen readFn readRep funs TypedArgs Within)

/-- The reads `(z, a, g)` of the expressions `a` over the parameters, such as parameters or their fields, each
with the type arguments of its call. -/
abbrev NamedReads := List ((Id × Expr × Id) × List Ty)

/-- The selections of the fields `x.2`, one after the other, of the variable `x.1`. -/
def pathExpr (x : Id × List Id) : Expr := x.2.foldl .ADTSelector (.Variable x.1)

/-- The read `g` of the expression `a`, at `tps`: the call of `g` where it is a read function of `P`, and the
selection of the field `g` otherwise. -/
def readTerm (P : Program) (g : Id) (tps : List Ty) (a : Expr) : Expr :=
  if (Inox.Quotient.readB P g).isSome then .FunctionInvocation g tps [a]
  else .ADTSelector a g

/-- `e` where each variable `z` of `rs` is the read `(g x)` that it stands for (`readTerm`). -/
def readNamed (P : Program) : NamedReads → Expr → Option Expr
  | [], e => some e
  | ((z, x, g), tps) :: rs, e =>
    (Inox.Simplified.subst z (readTerm P g tps x) 1000 e).bind (readNamed P rs)

/-- `readNamed` only depends on the read functions of the program. -/
theorem readNamed_congr {P P' : Program} (h : ∀ g, Inox.Quotient.readB P g = Inox.Quotient.readB P' g) :
    readNamed P = readNamed P' := by
  funext rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    funext e
    obtain ⟨⟨z, x, g⟩, tps⟩ := r
    simp only [readNamed, readTerm, h, ih]

/-- The graph `Gs` answers the read `g` of the value `v` with `l`: as a call where `g` is a read function
of `P`, and as a selection otherwise. -/
def ReadsTo (Gs : Graph) (P : Program) (g : Id) (v l : Value) : Prop :=
  if (Inox.Quotient.readB P g).isSome then ∃ h, Gs g = some h ∧ h [v] = .Ok l
  else ∃ h, Gs.sel g = some h ∧ h v = .Ok l

/-- The variables of the reads are free in none of the expressions that they read. -/
def readsApart (rs : NamedReads) : Bool := rs.all fun r => rs.all fun r' => !occurs_free r.1.1 r'.1.2.1

section
variable {Gs : Graph} {O : Oracle} {P : Program}

/-- The value of the fields of a variable. -/
theorem eval_pathExpr {n : Int} {env : Env} : ∀ {ss : List Id} {e : Expr} {v w : Value},
    (∀ s ∈ ss, Gs.sel s = none) → feval Gs O P n env e = .Ok v → Inox.Quotient.fieldAt P ss v = some w →
      feval Gs O P n env (ss.foldl .ADTSelector e) = .Ok w
  | [], _, _, _, _, h, hw => by cases hw; exact h
  | s :: ss, e, v, w, hs, h, hw => by
    unfold Inox.Quotient.fieldAt at hw
    split at hw
    swap
    · cases hw
    next u hu =>
    show feval Gs O P n env (ss.foldl .ADTSelector (.ADTSelector e s)) = _
    refine eval_pathExpr (ss := ss) (fun s' h' => hs s' (.tail _ h')) ?_ hw
    rw [fevalA_select, h]
    simpa only [Graph.select, hs s (.head _)] using hu

/-- A binding of variables that are not free in `e` keeps the value of `e`. -/
theorem feval_bind_apart {n : Int} {tys : List TypeBinding} {e : Expr} : ∀ {zs : List Id} {ls : List Value}
    {bl bs : List Binding}, (∀ z ∈ zs, occurs_free z e = false) → bind_all zs ls = .Ok bl →
      feval Gs O P n (.Env tys (bl ++ bs)) e = feval Gs O P n (.Env tys bs) e := by
  intro zs ls bl bs hz hb
  refine Inox.FLocal.feval_local (fun y hy => ?_) n
  induction zs generalizing ls bl with
  | nil => cases ls <;> simp [bind_all] at hb; subst hb; rfl
  | cons z zs ih =>
    cases ls with
    | nil => simp [bind_all] at hb
    | cons u us =>
      rw [bind_all] at hb
      split at hb <;> cases hb
      next bl2 hb2 =>
      have hne : y ≠ z := fun e => by rw [e, hz z (.head _)] at hy; cases hy
      rw [List.cons_append, lookup_var, dite_eq_right (fun e => hne e)]
      exact ih (fun w hw => hz w (.tail _ hw)) hb2

/-- The body with variables for its reads has the value of the body with the reads, where the variables
have the values that the graph answers these with. -/
theorem body_readNamed {n : Int} (hn : 0 < n) {tys : List TypeBinding} : ∀ {rs : NamedReads} {ls : List Value}
    {bs : List Binding} {e e' : Expr}, readNamed P rs e = some e' →
    (∀ r ∈ rs, ∀ r' ∈ rs, occurs_free r.1.1 r'.1.2.1 = false) →
    List.Forall₂ (fun r l => ∃ v, feval Gs O P n (.Env tys bs) r.1.2.1 = .Ok v ∧ ReadsTo Gs P r.1.2.2 v l) rs ls →
    ∀ {bl : List Binding}, bind_all (rs.map (·.1.1)) ls = .Ok bl →
      feval Gs O P n (.Env tys (bl ++ bs)) e = feval Gs O P n (.Env tys bs) e'
  | [], _, _, _, _, h, _, hr, _, hb => by
    cases hr
    cases h
    rw [List.map_nil, bind_all] at hb
    cases hb
    rfl
  | ((z, a, g), tps) :: rs, _, bs, e, e', h, ha, hr, bl, hb => by
    cases hr with
    | @cons _ l _ ls h1 h2 =>
    obtain ⟨v, hpe, hg⟩ := h1
    simp only [readNamed, Option.bind_eq_some_iff] at h
    obtain ⟨e1, he, h⟩ := h
    rw [List.map_cons, bind_all] at hb
    split at hb <;> cases hb
    next bl' hb' =>
    rw [← body_readNamed hn h (fun r hr r' hr' => ha r (.tail _ hr) r' (.tail _ hr')) h2 hb']
    have hpe : feval Gs O P n (.Env tys (bl' ++ bs)) a = .Ok v := by
      rw [feval_bind_apart (fun y hy => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact ha r (.tail _ hr) _ (.head _)) hb']
      exact hpe
    refine Inox.Simplified.subst_eval (env := .Env tys (bl' ++ bs)) ?_ 1000 e e1 he
    unfold ReadsTo at hg
    unfold readTerm
    split
    · next hr =>
      simp only [hr, ↓reduceIte] at hg
      obtain ⟨a, hg, hl⟩ := hg
      rw [fevalA]
      simp [feval_listA, hpe, fcall_graph hg (by omega : ¬n ≤ 0), hl]
    · next hr =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hg
      obtain ⟨a, hg, hl⟩ := hg
      rw [fevalA_select]
      simp [hpe, Graph.select, hg, hl]


/-- `a` is evaluated wherever `e` is: `e` is `a`, or `a` is so in an argument of a call, of a construction, of
a tuple or of an application, in the function of an application, in what a selection or a test reads, or
in the value of a binding, or in its body where it doesn't bind a variable of `a`. -/
def strictAt (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprBeq e a || match e with
    | .FunctionInvocation _ _ es | .ADT _ _ es | .Tuple es | .UninterpretedCall _ _ es => es.any (strictAt a n)
    | .Application f es => strictAt a n f || es.any (strictAt a n)
    | .Let x v b => strictAt a n v || (!occurs_free x a && strictAt a n b)
    | .ADTSelector b _ | .IsConstructor b _ | .TupleSelect b _ => strictAt a n b
    | _ => false

theorem strictAt_list {a : Expr} {k : Nat} {n : Int} {env : Env}
    (ih : ∀ e ∈ (es : List Expr), strictAt a k e = true → ∀ v, feval Gs O P n env e = .Ok v →
      ∃ w, feval Gs O P n env a = .Ok w) :
    es.any (strictAt a k) = true → ∀ vs, feval_list Gs O P n env es = .Ok vs →
      ∃ w, feval Gs O P n env a = .Ok w := by
  induction es with
  | nil => intro h; cases h
  | cons e es ihs =>
    intro h vs hvs
    rw [feval_listA] at hvs
    split at hvs <;> try cases hvs
    next v hv =>
    split at hvs
    rotate_left
    · cases hvs
    · cases hvs
    next us hus =>
    rcases Bool.or_eq_true_iff.mp (List.any_cons ▸ h) with h | h
    · exact ih e (.head _) h v hv
    · exact ihs (fun e' he' => ih e' (.tail _ he')) h us hus

/-- An expression that `e` evaluates wherever it is evaluated has a value where `e` has one. -/
theorem strictAt_ok {a : Expr} : ∀ (k : Nat) {n : Int} {tys : List TypeBinding} {bs : List Binding} {e : Expr}
    {v : Value}, strictAt a k e = true → feval Gs O P n (.Env tys bs) e = .Ok v →
      ∃ w, feval Gs O P n (.Env tys bs) a = .Ok w
  | 0, _, _, _, _, _, h, _ => by cases h
  | k + 1, n, tys, bs, e, v, h, hv => by
    unfold strictAt at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · cases exprBeq_eq _ _ h; exact ⟨v, hv⟩
    have hl := fun (es : List Expr) => strictAt_list (Gs := Gs) (O := O) (P := P) (a := a) (k := k) (n := n)
      (env := .Env tys bs) (es := es) fun e' _ h' v' hv' => strictAt_ok k h' hv'
    have hlist : ∀ es, es.any (strictAt a k) = true → ∀ {r : Result (List Value)} {f : List Value → Result Value},
        (match r with | .Ok vs => f vs | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) = Result.Ok v →
        r = feval_list Gs O P n (.Env tys bs) es → ∃ w, feval Gs O P n (.Env tys bs) a = .Ok w := by
      intro es h r f hv hr
      cases r with
      | Ok vs => exact hl es h vs hr.symm
      | Stuck => cases hv
      | OutOfFuel => cases hv
    have hone : ∀ b, strictAt a k b = true → ∀ {r : Result Value} {f : Value → Result Value},
        (match r with | .Ok u => f u | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) = Result.Ok v →
        r = feval Gs O P n (.Env tys bs) b → ∃ w, feval Gs O P n (.Env tys bs) a = .Ok w := by
      intro b h r f hv hr
      cases r with
      | Ok u => exact strictAt_ok k h hr.symm
      | Stuck => cases hv
      | OutOfFuel => cases hv
    split at h
    · rw [fevalA] at hv; exact hlist _ h hv rfl
    · rw [fevalA] at hv; exact hlist _ h hv rfl
    · rw [fevalA] at hv; exact hlist _ h hv rfl
    · rw [fevalA] at hv; exact hlist _ h hv rfl
    · next f es =>
      rw [fevalA] at hv
      split at hv
      · next u hu =>
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact strictAt_ok k h hu
        · exact hlist _ h hv rfl
      · cases hv
      · cases hv
    · next x u b =>
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact strictAt_ok k h hw
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          obtain ⟨w', hw'⟩ := strictAt_ok k h.2 hv
          refine ⟨w', ?_⟩
          rw [← hw']
          refine Inox.FLocal.feval_local (fun y hy => ?_) n
          simp only [lookup_var]
          rw [dite_eq_right (fun e => by subst e; rw [h.1] at hy; cases hy)]
      · cases hv
      · cases hv
    · rw [fevalA] at hv; exact hone _ h hv rfl
    · rw [fevalA] at hv; exact hone _ h hv rfl
    · rw [fevalA] at hv; exact hone _ h hv rfl
    · cases h

end

section
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs]
  {C : Codes} {Cd : Vals} {CT : DCodes}

/-- An expression that a link without lambdas lowers has in the query the lowering of its value. -/
theorem LinkLowers.expr [ByResults] [G.Reads] [S.Selects Gs] (H : LinkLowers Gs G O Ps P S C Cd CT) (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : Lowers (S.at Θ) Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hT : TyOk O Θ env) {n : Int} {v : Value}
    (hv : feval Gs O Ps n env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' B', VK S.cmap C k v v' CT ∧
      ∀ m, B' ≤ m → feval G O P m env' e' = .Ok v' := by
  have hS := H.first
  obtain ⟨h0, v', h1, B', -, h2⟩ := lowers_eval hO hTW H.funs H.ctors H.none hsrc
    hAp.ok
    (H.unint.uns hS)
    H.unint.unsT
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨H.lam,
      fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun g t h => (by rw [hS.apptyp] at h; cases h), fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    H.inl
    ((H.refs hO hTW hsrc hAp).refsOk hS)
    ⟨H.merges, H.constOk,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (H.refs hO hTW hsrc hAp).2
    (H.unint.partialOk hS hAp)
    n.toNat h B env env' hE hT n (Int.self_le_toNat n) v hv
  exact ⟨h0, v', max n B', h1, fun m hm => h2 m hm⟩

end

section
variable {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {Rep : Id → List Ty → Value → Prop} {ch : Value → Value} {A : Id → Option (List Ty)} {G : Graph}
  {F I : Value → Prop} {E : Value → Value → Prop} [S.Applies (classGraph O Ps ch A F)] [G.Unfolds] {Bs : List Inox.Quotient.Built}

/-- **The solver may read any member of the classes in an expression of a function that `BuiltWith`
has**: where the expression has a value, its lowering has the lowering of this value, with the lowerings of any members for
the variables of the reads. -/
theorem built_piece [ByResults] [G.Reads] [S.Selects (classGraph O Ps ch A F)] (hO : O.Sound) (hTW : O.TypingWF Ps) (H : LinkLowers (classGraph O Ps ch A F) G O Ps P S C Cd CT)
    (hsrc : Source (classGraph O Ps ch A F) G O Ps P S C Cd CT)
    (hAp : AppsOk (classGraph O Ps ch A F) G O Ps S C Cd CT)
    (hB : BuiltWith E O Ps Rep ch A Bs F I) {B : Inox.Quotient.Built} (hm : B ∈ Bs) {rs : NamedReads}
    (hrs : rs.map (·.1) = B.reads) {tparams params : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hlk : lookup_fun (funs Ps) B.fn = .Ok (.FunDef B.fn tparams params pts r body))
    {body1 : Expr} (hb : readNamed Ps rs B.body = some body1)
    (hap : ∀ r ∈ rs, ∀ r' ∈ rs, occurs_free r.1.1 r'.1.2.1 = false)
    {vs : List Value} {bs : List Binding}
    (hvs : TypedArgs O Ps B.fn B.targs B.tenv vs) (hI : ∀ v ∈ vs, Within I v) (hbs : bind_all params vs = .Ok bs)
    (hrd : ∀ r ∈ B.reads, ∀ m v sel, feval (classGraph O Ps ch A F) O Ps m
      (.Env (bind_types tparams B.targs B.tenv) bs) r.2.1 = .Ok v → Inox.Quotient.ReadSel Ps r.2.2 sel →
      ∃ l, readRep Ps sel v = .Ok l)
    {ms : List (Value × Value)}
    (hms : List.Forall₂ (fun r p => ReadAs O Ps Rep ch (classGraph O Ps ch A F)
      (bind_types tparams B.targs B.tenv) bs r p.1 p.2) B.reads ms) {bl bm : List Binding}
    (hbl : bind_all (B.reads.map (·.1) ++ params) (ms.map (·.1) ++ vs) = .Ok bl)
    (hbm : bind_all (B.reads.map (·.1) ++ params) (ms.map (·.2) ++ vs) = .Ok bm)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e' : Expr} {k : LK}
    (hl : Lowers (S.at Θ) Γ B.body e' k) {N : Int} {env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd N Γ (.Env (bind_types tparams B.targs B.tenv) bm) env' CT)
    (hT : TyOk O Θ (.Env (bind_types tparams B.targs B.tenv) bm)) {n : Int} {v : Value}
    (h1 : feval (classGraph O Ps ch A F) O Ps n (.Env (bind_types tparams B.targs B.tenv) bs) body1 = .Ok v) :
    ∃ w w' m, E v w ∧ Has S.kinds Cd k w ∧ VK S.cmap C k w w' CT ∧
      ∀ m', m ≤ m' → feval G O P m' env' e' = .Ok w' := by
  -- the body with the representations of the chosen members for the variables of its reads
  have hlen : (B.reads.map (·.1)).length = (ms.map (·.1)).length := by
    simp [hms.length_eq]
  obtain ⟨bz, hbz⟩ := Inox.Bridge.bind_all_ok hlen
  cases (Inox.Steps.Quant.bind_all_append hbz hbs).symm.trans hbl
  -- the expressions that the body reads have values from some fuel on
  have hread : ∃ K0, ∀ K, K0 ≤ K → List.Forall₂ (fun (r : (Id × Expr × Id) × List Ty) (p : Value × Value) =>
      ∃ v, feval (classGraph O Ps ch A F) O Ps K (.Env (bind_types tparams B.targs B.tenv) bs) r.1.2.1 = .Ok v ∧
        ReadsTo (classGraph O Ps ch A F) Ps r.1.2.2 v p.1) rs ms := by
    have hmem : ∀ r ∈ rs, r.1 ∈ B.reads := fun r hr => hrs ▸ List.mem_map_of_mem hr
    rw [← hrs, List.forall₂_map_left_iff] at hms
    revert hmem
    clear hlen hbz hbl hbm hrs hb hap
    induction hms with
    | nil => exact fun _ => ⟨0, fun _ _ => .nil⟩
    | @cons r p rs' ps' h _ ih =>
    intro hmem
    obtain ⟨K1, hK1⟩ := ih fun r hr => hmem r (.tail _ hr)
    obtain ⟨n0, c, θ, x, g, sel, h2, -, h3, h4, -⟩ := h
    obtain ⟨l0, hl0⟩ := hrd r.1 (hmem r (.head _)) _ _ sel h2 h3
    refine ⟨max n0 K1, fun K hK => .cons ⟨_, (Inox.FMono.feval_mono_all hO (by omega : n0 ≤ K) _ _).ok h2, ?_⟩
      (hK1 K (by omega))⟩
    unfold ReadsTo
    rcases h3 with h3 | ⟨h3, rfl, h5⟩
    · have hc : (Inox.Quotient.readB Ps r.1.2.2).isSome = true := by rw [Inox.Quotient.readB_eq, h3]; rfl
      simp only [hc, ↓reduceIte]
      refine ⟨readChosen Ps ch sel, by simp [classGraph, readGraph, h3], ?_⟩
      simp only [readChosen, hl0, h4]
    · have hc : (Inox.Quotient.readB Ps r.1.2.2).isSome = false := by rw [Inox.Quotient.readB_eq, h3]; rfl
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨selChosen Ps ch r.1.2.2, by simp [classGraph, readGraph, h5], ?_⟩
      simp only [selChosen, hl0, h4]
  obtain ⟨K0, hK0⟩ := hread
  have h1 := (Inox.FMono.feval_mono_all hO (le_max_left (max n 1) K0) _ _).ok
    ((Inox.FMono.feval_mono_all hO (Int.le_max_left n 1) _ _).ok h1)
  have h5 := body_readNamed (O := O) (P := Ps) (n := max (max n 1) K0) (by omega)
    (tys := bind_types tparams B.targs B.tenv) hb hap
    (List.forall₂_map_right_iff.mpr (hK0 _ (le_max_right _ _))) (bl := bz)
    (by rw [← hbz, ← hrs, List.map_map]; rfl)
  rw [← h5] at h1
  -- and with those of any others
  obtain ⟨g1, tp1, pr1, pt1, r1, b1, hk1, -, hB1⟩ := hB B hm
  cases hk1.symm.trans hlk
  obtain ⟨m, w, h6, h7⟩ := (hB1 vs bs hvs hI hbs ms hms _ bm hbl hbm).1 _ v h1
  obtain ⟨h8, w', N', h9, h10⟩ := H.expr hO hTW hsrc hAp hl hE hT h6
  exact ⟨w, w', N', h7, h8, h9, h10⟩

/-- **The solver may read any member of the classes of the arguments of a function that `BuiltWith`
has**: where a call has a value, the lowering of its body has the lowering of this value, with the
lowerings of any members for the variables of the reads. -/
theorem built_lowered [ByResults] [G.Reads] [S.Selects (classGraph O Ps ch A F)] (hO : O.Sound) (hTW : O.TypingWF Ps) (H : LinkLowers (classGraph O Ps ch A F) G O Ps P S C Cd CT)
    (hsrc : Source (classGraph O Ps ch A F) G O Ps P S C Cd CT)
    (hAp : AppsOk (classGraph O Ps ch A F) G O Ps S C Cd CT)
    (hB : BuiltWith E O Ps Rep ch A Bs F I) {B : Inox.Quotient.Built} (hm : B ∈ Bs) {rs : NamedReads}
    (hrs : rs.map (·.1) = B.reads) {tparams params : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hlk : lookup_fun (funs Ps) B.fn = .Ok (.FunDef B.fn tparams params pts r body))
    {body1 : Expr} (hb : readNamed Ps rs B.body = some body1)
    (hsb : Inox.SameBody.sameBody params body body1 = true)
    (hap : ∀ r ∈ rs, ∀ r' ∈ rs, occurs_free r.1.1 r'.1.2.1 = false)
    (hG : (classGraph O Ps ch A F) B.fn = none) {vs : List Value} {bs : List Binding}
    (hvs : TypedArgs O Ps B.fn B.targs B.tenv vs) (hI : ∀ v ∈ vs, Within I v) (hbs : bind_all params vs = .Ok bs)
    (hrd : ∀ r ∈ B.reads, ∀ m v sel, feval (classGraph O Ps ch A F) O Ps m
      (.Env (bind_types tparams B.targs B.tenv) bs) r.2.1 = .Ok v → Inox.Quotient.ReadSel Ps r.2.2 sel →
      ∃ l, readRep Ps sel v = .Ok l)
    {ms : List (Value × Value)}
    (hms : List.Forall₂ (fun r p => ReadAs O Ps Rep ch (classGraph O Ps ch A F)
      (bind_types tparams B.targs B.tenv) bs r p.1 p.2) B.reads ms) {bl bm : List Binding}
    (hbl : bind_all (B.reads.map (·.1) ++ params) (ms.map (·.1) ++ vs) = .Ok bl)
    (hbm : bind_all (B.reads.map (·.1) ++ params) (ms.map (·.2) ++ vs) = .Ok bm)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e' : Expr} {k : LK}
    (hl : Lowers (S.at Θ) Γ B.body e' k) {N : Int} {env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd N Γ (.Env (bind_types tparams B.targs B.tenv) bm) env' CT)
    (hT : TyOk O Θ (.Env (bind_types tparams B.targs B.tenv) bm)) {n : Int} {v : Value}
    (hv : fcall (classGraph O Ps ch A F) O Ps n B.fn B.targs B.tenv vs = .Ok v) :
    ∃ w w' m, E v w ∧ Has S.kinds Cd k w ∧ VK S.cmap C k w w' CT ∧
      ∀ m', m ≤ m' → feval G O P m' env' e' = .Ok w' := by
  have hf : FunIn B.fn tparams params body Ps := by
    cases Ps
    exact ⟨_, _, hlk⟩
  obtain ⟨-, bs1, hbs1, h1⟩ := fcall_inv hG hf hv
  cases hbs1.symm.trans hbs
  rw [← Inox.SameBody.sameBody_eval hsb (bind_bound hbs)] at h1
  exact built_piece hO hTW H hsrc hAp hB hm hrs hlk hb hap hvs hI hbs hrd hms hbl hbm hl hE hT h1

end

end Inox.Joined
