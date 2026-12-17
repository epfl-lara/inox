/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTR

/-!
# Values alike up to the codes of functions

Codes of function values have to keep the query's application graph a function: function values
of one code applied to alike arguments have alike results. With functions of any types, results
are function values themselves, so "alike" is the relation `PEk d T`, at the type `T` and the
level `d`: scalars are equal, data values alike part by part, and functions alike when, at typed
arguments alike at a lower level, they have results (some `Ok`, as `Has` says) alike at that
level, both ways. Levels, not recursion on types, because the fields of a sort may be of
function types over the sort itself.

Each level is a partial equivalence (`pek_symm`, `pek_trans`), so the function values alike to
themselves at every level fall into classes, which codes can name.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- Lists related position by position at the types `Ts`. -/
def RelTs (R : Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => R T x y ∧ RelTs R Ts xs ys
  | _, _, _ => False

/-- Function values alike given the relation `R` of the level below: at arguments of the types
`Ts`, as Inox types them, related by `R`, each result of one has a result of the other related
by `R`. -/
def FunAlike (O : Oracle) (P : Program) (R : Ty → Value → Value → Prop) (Ts : List Ty) (U : Ty)
    (f g : Value) : Prop :=
  ∀ xs ys, O.have_types P noEnv xs (erase_all Ts) = true →
    O.have_types P noEnv ys (erase_all Ts) = true → RelTs R Ts xs ys →
      (∀ a, Has O P f xs a → ∃ b, Has O P g ys b ∧ R U a b) ∧
      (∀ b, Has O P g ys b → ∃ a, Has O P f xs a ∧ R U a b)

mutual
/-- Values alike at a type, given the relation `R` of the level below for functions. -/
inductive PEg (O : Oracle) (P : Program) (R : Ty → Value → Value → Prop) :
    Ty → Value → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : PEg O P R T v v
  | tuple {Ts : List Ty} {xs ys : List Value} (h : PELg O P R Ts xs ys) :
      PEg O P R (.TupleType Ts) (.TupleV xs) (.TupleV ys)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs ys : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : PELg O P R Fs xs ys) :
      PEg O P R (.ADTType s tps) (.ADTV c t xs) (.ADTV c t ys)
  | fn {Ts : List Ty} {U : Ty} {ps qs : List Param} {b b' : Expr} {e e' : Env}
      (h : FunAlike O P R Ts U (.ClosureV ps b e) (.ClosureV qs b' e')) :
      PEg O P R (.FunctionType Ts U) (.ClosureV ps b e) (.ClosureV qs b' e')
  | prop {e : Expr} {c : Env} : PEg O P R .PropType (.PropV e c) (.PropV e c)
  | set {T t : Ty} {xs ys : List Value} (h : PEEg O P R T xs ys) :
      PEg O P R (.SetType T) (.SetV t xs) (.SetV t ys)
  | bag {T t : Ty} {xs ys : List BagEntry} (h : PEBg O P R T xs ys) :
      PEg O P R (.BagType T) (.BagV t xs) (.BagV t ys)
  | map {K V k t : Ty} {xs ys : List MapEntry} {a b : Value} (h : PEMg O P R K V xs ys)
      (hd : PEg O P R V a b) : PEg O P R (.MapType K V) (.MapV k t xs a) (.MapV k t ys b)

/-- `PEg` position by position. -/
inductive PELg (O : Oracle) (P : Program) (R : Ty → Value → Value → Prop) :
    List Ty → List Value → List Value → Prop where
  | nil : PELg O P R [] [] []
  | cons {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : PEg O P R T a b)
      (t : PELg O P R Ts as bs) : PELg O P R (T :: Ts) (a :: as) (b :: bs)

/-- `PEg` of the elements of sets. -/
inductive PEEg (O : Oracle) (P : Program) (R : Ty → Value → Value → Prop) :
    Ty → List Value → List Value → Prop where
  | nil {T : Ty} : PEEg O P R T [] []
  | cons {T : Ty} {a b : Value} {as bs : List Value} (h : PEg O P R T a b)
      (t : PEEg O P R T as bs) : PEEg O P R T (a :: as) (b :: bs)

/-- `PEg` of the entries of bags, with the same multiplicities. -/
inductive PEBg (O : Oracle) (P : Program) (R : Ty → Value → Value → Prop) :
    Ty → List BagEntry → List BagEntry → Prop where
  | nil {T : Ty} : PEBg O P R T [] []
  | cons {T : Ty} {a b : Value} {k : Int} {as bs : List BagEntry} (h : PEg O P R T a b)
      (t : PEBg O P R T as bs) : PEBg O P R T (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- `PEg` of the keys and values of maps. -/
inductive PEMg (O : Oracle) (P : Program) (R : Ty → Value → Value → Prop) :
    Ty → Ty → List MapEntry → List MapEntry → Prop where
  | nil {K V : Ty} : PEMg O P R K V [] []
  | cons {K V : Ty} {a b c e : Value} {as bs : List MapEntry} (h : PEg O P R K a b)
      (hv : PEg O P R V c e) (t : PEMg O P R K V as bs) :
      PEMg O P R K V (.MapEntry a c :: as) (.MapEntry b e :: bs)
end

/-- Values alike at the level `d`: at level `0` all function values of a type are alike. -/
def PEk (O : Oracle) (P : Program) : Nat → Ty → Value → Value → Prop
  | 0 => PEg O P (fun _ _ _ => False)
  | d + 1 => PEg O P (PEk O P d)

theorem pek_succ (d : Nat) : PEk O P (d + 1) = PEg O P (PEk O P d) := rfl

theorem pek_zero : PEk O P 0 = PEg O P (fun _ _ _ => False) := rfl

/-! ## Symmetry -/

section Symm
set_option linter.unusedSectionVars false
variable {R : Ty → Value → Value → Prop} (hR : ∀ T a b, R T a b → R T b a)
include hR

theorem relTs_symm : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs R Ts xs ys → RelTs R Ts ys xs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => ⟨hR _ _ _ h, relTs_symm t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem funAlike_symm {Ts : List Ty} {U : Ty} {f g : Value} (h : FunAlike O P R Ts U f g) :
    FunAlike O P R Ts U g f := by
  intro xs ys hx hy hr
  obtain ⟨h1, h2⟩ := h ys xs hy hx (relTs_symm hR hr)
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨b, hb, hab⟩ := h2 a ha; exact ⟨b, hb, hR _ _ _ hab⟩
  · obtain ⟨a, ha, hab⟩ := h1 b hb; exact ⟨a, ha, hR _ _ _ hab⟩

mutual
theorem peg_symm : ∀ {T : Ty} {a b : Value}, PEg O P R T a b → PEg O P R T b a
  | _, _, _, .base h => .base h
  | _, _, _, .tuple h => .tuple (pelg_symm h)
  | _, _, _, .adt hF h => .adt hF (pelg_symm h)
  | _, _, _, .fn h => .fn (funAlike_symm hR h)
  | _, _, _, .prop => .prop
  | _, _, _, .set h => .set (peeg_symm h)
  | _, _, _, .bag h => .bag (pebg_symm h)
  | _, _, _, .map h hd => .map (pemg_symm h) (peg_symm hd)

theorem pelg_symm : ∀ {Ts : List Ty} {xs ys : List Value}, PELg O P R Ts xs ys → PELg O P R Ts ys xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons (peg_symm h) (pelg_symm t)

theorem peeg_symm : ∀ {T : Ty} {xs ys : List Value}, PEEg O P R T xs ys → PEEg O P R T ys xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons (peg_symm h) (peeg_symm t)

theorem pebg_symm : ∀ {T : Ty} {xs ys : List BagEntry}, PEBg O P R T xs ys → PEBg O P R T ys xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h t => .cons (peg_symm h) (pebg_symm t)

theorem pemg_symm : ∀ {K V : Ty} {xs ys : List MapEntry}, PEMg O P R K V xs ys →
    PEMg O P R K V ys xs
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h hv t => .cons (peg_symm h) (peg_symm hv) (pemg_symm t)
end
end Symm

theorem pek_symm : ∀ (d : Nat) {T : Ty} {a b : Value}, PEk O P d T a b → PEk O P d T b a
  | 0, _, _, _, h => by rw [pek_zero] at h ⊢; exact peg_symm (R := fun _ _ _ => False) (fun _ _ _ h => h) h
  | d + 1, _, _, _, h => by
    rw [pek_succ] at h ⊢; exact peg_symm (R := PEk O P d) (fun _ _ _ h => pek_symm d h) h

/-! ## Transitivity -/

section Trans
set_option linter.unusedSectionVars false
variable {R : Ty → Value → Value → Prop} (hR : ∀ T a b, R T a b → R T b a)
  (hT : ∀ T a b c, R T a b → R T b c → R T a c)
include hR hT

theorem relTs_trans : ∀ {Ts : List Ty} {xs ys zs : List Value}, RelTs R Ts xs ys →
    RelTs R Ts ys zs → RelTs R Ts xs zs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, t⟩, ⟨h', t'⟩ => ⟨hT _ _ _ _ h h', relTs_trans t t'⟩
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | [], [], [], _ :: _, _, h | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem funAlike_trans {Ts : List Ty} {U : Ty} {f g h : Value} (h1 : FunAlike O P R Ts U f g)
    (h2 : FunAlike O P R Ts U g h) : FunAlike O P R Ts U f h := by
  intro xs zs hx hz hr
  have hzz : RelTs R Ts zs zs := relTs_trans hR hT (relTs_symm hR hr) hr
  obtain ⟨a1, a2⟩ := h1 xs zs hx hz hr
  obtain ⟨b1, b2⟩ := h2 zs zs hz hz hzz
  refine ⟨fun a ha => ?_, fun c hc => ?_⟩
  · obtain ⟨b, hb, hab⟩ := a1 a ha
    obtain ⟨c, hc, hbc⟩ := b1 b hb
    exact ⟨c, hc, hT _ _ _ _ hab hbc⟩
  · obtain ⟨b, hb, hbc⟩ := b2 c hc
    obtain ⟨a, ha, hab⟩ := a2 b hb
    exact ⟨a, ha, hT _ _ _ _ hab hbc⟩

mutual
theorem peg_trans : ∀ {T : Ty} {a b c : Value}, PEg O P R T a b → PEg O P R T b c → PEg O P R T a c
  | _, _, _, _, .base h, .base _ => .base h
  | _, _, _, _, .tuple h, .tuple h' => .tuple (pelg_trans h h')
  | _, _, _, _, .adt (Fs := Fs) hF h, .adt (Fs := Fs') hF' h' => by
    have e : Fs' = Fs := Option.some.inj (hF'.symm.trans hF)
    rw [e] at h'
    exact .adt hF (pelg_trans h h')
  | _, _, _, _, .fn h, .fn h' => .fn (funAlike_trans hR hT h h')
  | _, _, _, _, .prop, .prop => .prop
  | _, _, _, _, .set h, .set h' => .set (peeg_trans h h')
  | _, _, _, _, .bag h, .bag h' => .bag (pebg_trans h h')
  | _, _, _, _, .map h hd, .map h' hd' => .map (pemg_trans h h') (peg_trans hd hd')
  | _, _, _, _, .base h, .tuple _ | _, _, _, _, .base h, .adt .. | _, _, _, _, .base h, .fn _
  | _, _, _, _, .base h, .prop | _, _, _, _, .base h, .set _ | _, _, _, _, .base h, .bag _
  | _, _, _, _, .base h, .map _ _ => by simp [baseV] at h
  | _, _, _, _, .tuple _, .base h | _, _, _, _, .adt .., .base h | _, _, _, _, .fn _, .base h
  | _, _, _, _, .prop, .base h | _, _, _, _, .set _, .base h | _, _, _, _, .bag _, .base h
  | _, _, _, _, .map _ _, .base h => by simp [baseV] at h

termination_by structural _ _ _ _ h _ => h

theorem pelg_trans : ∀ {Ts : List Ty} {xs ys zs : List Value}, PELg O P R Ts xs ys →
    PELg O P R Ts ys zs → PELg O P R Ts xs zs
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons h t, .cons h' t' => .cons (peg_trans h h') (pelg_trans t t')

termination_by structural _ _ _ _ h _ => h

theorem peeg_trans : ∀ {T : Ty} {xs ys zs : List Value}, PEEg O P R T xs ys →
    PEEg O P R T ys zs → PEEg O P R T xs zs
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons h t, .cons h' t' => .cons (peg_trans h h') (peeg_trans t t')

termination_by structural _ _ _ _ h _ => h

theorem pebg_trans : ∀ {T : Ty} {xs ys zs : List BagEntry}, PEBg O P R T xs ys →
    PEBg O P R T ys zs → PEBg O P R T xs zs
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons h t, .cons h' t' => .cons (peg_trans h h') (pebg_trans t t')

termination_by structural _ _ _ _ h _ => h

theorem pemg_trans : ∀ {K V : Ty} {xs ys zs : List MapEntry}, PEMg O P R K V xs ys →
    PEMg O P R K V ys zs → PEMg O P R K V xs zs
  | _, _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, _, .cons h hv t, .cons h' hv' t' =>
    .cons (peg_trans h h') (peg_trans hv hv') (pemg_trans t t')
termination_by structural _ _ _ _ _ h _ => h

end
end Trans

theorem pek_trans : ∀ (d : Nat) {T : Ty} {a b c : Value}, PEk O P d T a b → PEk O P d T b c →
    PEk O P d T a c
  | 0, _, _, _, _, h, h' => by
    rw [pek_zero] at h h' ⊢; exact peg_trans (R := fun _ _ _ => False) (fun _ _ _ h => h) (fun _ _ _ _ h _ => h) h h'
  | d + 1, _, _, _, _, h, h' => by
    rw [pek_succ] at h h' ⊢
    exact peg_trans (R := PEk O P d) (fun _ _ _ h => pek_symm d h) (fun _ _ _ _ h h' => pek_trans d h h') h h'

/-- Values alike at every level. -/
def PE (O : Oracle) (P : Program) (T : Ty) (a b : Value) : Prop := ∀ d, PEk O P d T a b

theorem pe_symm {T : Ty} {a b : Value} (h : PE O P T a b) : PE O P T b a :=
  fun d => pek_symm d (h d)

theorem pe_trans {T : Ty} {a b c : Value} (h : PE O P T a b) (h' : PE O P T b c) : PE O P T a c :=
  fun d => pek_trans d (h d) (h' d)

end Inox.Joined
