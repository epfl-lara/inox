/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Decide
import all Inox.Semantics

@[expose] public section


/-!
# The laws of a program, one by one

What the check leaves to prove of a program are laws: of its equivalences (`Laws`), and of the
functions and the constructors that it declares (`Decls.Laws`). A program puts together sorts that
come from different places, such as those of a front-end and those of the encoders, so that this
module splits both into the laws of each equivalence (`LawsAt`, `laws_iff`), of each function
(`LawAt`) and of each constructor (`CLawAt`), which `laws_of_entries` puts together. The laws of
each equivalence may use those of the others on smaller representations (`laws_of_steps`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

section
variable {O : Oracle} {P : Program}

/-- The laws of the equivalence `f`, on the representations `R`. -/
structure LawsAt (O : Oracle) (P : Program) (f : Id) (R : List Ty → Value → Prop) : Prop where
  total : ∀ tps x y, R tps x → R tps y → ∃ n b, call O P false n f tps [] [x, y] = .Ok (.BoolV b)
  refl : ∀ tps x, R tps x → ∃ n, call O P false n f tps [] [x, x] = .Ok (.BoolV true)
  symm : ∀ tps x y n, R tps x → R tps y → call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
    ∃ m, call O P false m f tps [] [y, x] = .Ok (.BoolV true)
  trans : ∀ tps x y z n n', R tps x → R tps y → R tps z →
    call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
      call O P false n' f tps [] [y, z] = .Ok (.BoolV true) →
        ∃ m, call O P false m f tps [] [x, z] = .Ok (.BoolV true)

/-- The laws of a program are those of each of its equivalences. -/
theorem laws_iff {Rep : Id → List Ty → Value → Prop} :
    Laws O P Rep ↔ ∀ c f, sort_equality P c = some f → LawsAt O P f (Rep f) :=
  ⟨fun h c f hc => ⟨fun tps x y => h.total c f tps x y hc, fun tps x => h.refl c f tps x hc,
    fun tps x y n => h.symm c f tps x y n hc, fun tps x y z n n' => h.trans c f tps x y z n n' hc⟩,
   fun h => ⟨fun c f tps x y hc => (h c f hc).total tps x y, fun c f tps x hc => (h c f hc).refl tps x,
    fun c f tps x y n hc => (h c f hc).symm tps x y n,
    fun c f tps x y z n n' hc => (h c f hc).trans tps x y z n n'⟩⟩

/-- The laws of a program, from those of each equivalence on the representations of a size, which
may use the laws of all on the smaller ones. -/
theorem laws_of_steps {Rep : Id → List Ty → Value → Prop}
    (h : ∀ k c f, sort_equality P c = some f → Laws O P (SmallRep Rep k) →
      LawsAt O P f (SmallRep Rep (k + 1) f)) : Laws O P Rep :=
  laws_of_small fun k hL => laws_iff.2 fun c f hc => h k c f hc hL

/-- The laws of an equivalence on a set of representations hold on its subsets. -/
theorem LawsAt.mono {f : Id} {R R' : List Ty → Value → Prop} (h : LawsAt O P f R)
    (hR : ∀ tps x, R' tps x → R tps x) : LawsAt O P f R' where
  total tps x y hx hy := h.total tps x y (hR _ _ hx) (hR _ _ hy)
  refl tps x hx := h.refl tps x (hR _ _ hx)
  symm tps x y n hx hy := h.symm tps x y n (hR _ _ hx) (hR _ _ hy)
  trans tps x y z n n' hx hy hz := h.trans tps x y z n n' (hR _ _ hx) (hR _ _ hy) (hR _ _ hz)

end

section
variable (dc : Decls) (P : Program) (O : Oracle) (Rep : Id → List Ty → Value → Prop)

/-- The law that is declared of a function: at its type arguments, it has related results on related
arguments, and a result on both or on none. -/
def LawAt (s : Sig) : Prop :=
  ∀ {vs vs' n tps tys tps' tys' v}, RL (dc.rules P O) O P Rep (SameTys O) s.Ts vs vs' →
    SameTys O (bind_types (tparamsOf P s.f) tps tys) (bind_types (tparamsOf P s.f) s.θ []) →
    SameTys O (bind_types (tparamsOf P s.f) tps' tys') (bind_types (tparamsOf P s.f) s.θ []) →
    fcall noGraph O P n s.f tps tys vs = .Ok v →
      ∃ w, Ev (fun m => fcall noGraph O P m s.f tps' tys' vs') w ∧
        R (dc.rules P O) O P Rep (SameTys O) s.U v w

/-- The law that is declared of a constructor: on related fields that satisfy the invariant, the
others satisfy it too, and the values that it builds are representations of one class. -/
def CLawAt (p : Id × List Ty × Id × List ST) : Prop :=
  ∀ {xs ys}, RL (dc.rules P O) O P Rep (SameTys O) p.2.2.2 xs ys → InvHolds O P p.1 p.2.1 xs →
    InvHolds O P p.1 p.2.1 ys ∧
      RepR O P Rep p.2.2.1 p.2.1 (.ADTV p.1 p.2.1 xs) (.ADTV p.1 p.2.1 ys)

variable {dc P O Rep}

/-- The laws that are declared, from the law of each function, of each constructor and of each
template. -/
theorem laws_of_entries (hO : O.Sound) (hs : ∀ s ∈ dc.sigs, s.law = true → LawAt dc P O Rep s)
    (hc : ∀ p ∈ dc.claws, CLawAt dc P O Rep p)
    (hr : ∀ {g θ T x y}, (g, θ, T) ∈ dc.reps →
      R (dc.rules P O) O P Rep (SameTys O) T x y → RepR O P Rep g θ x y)
    (ho : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality P c = some f)
    (hm : ∀ f θ v, Rep f θ v → mayRep P v = true)
    (he : ∀ p ∈ dc.exps, ExpLaw (dc.rules P O) O P Rep (SameTys O) p.1 p.2.1 p.2.2 := by exact nofun)
    (hq : dc.detq = true → DetFields O P (fun s ts => dc.E true s && cmpA dc.E true ts) ∧
      InvDet O P (fun s ts => dc.E true s && cmpA dc.E true ts) := by exact nofun) :
    dc.Laws P O Rep := by
  have key : ∀ {f n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body},
      lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) →
      (dc.rules P O).Law f (bind_types tparams tps tys) Ts U →
      SameTys O (bind_types tparams tps tys) (bind_types tparams tps' tys') →
      RL (dc.rules P O) O P Rep (SameTys O) Ts vs vs' → fcall noGraph O P n f tps tys vs = .Ok v →
      ∃ w, Ev (fun m => fcall noGraph O P m f tps' tys' vs') w ∧
        R (dc.rules P O) O P Rep (SameTys O) U v w := by
    rintro f n tps tys tps' tys' Ts U vs vs' v g tparams params ptypes r body hf
      ⟨s, hm, rfl, rfl, rfl, hl, ht⟩ ht' hr hv
    have e : tparamsOf P s.f = tparams := by simp [tparamsOf, hf]
    exact hs s hm hl hr (by rw [e] at ht ⊢; exact ht)
      (by rw [e] at ht ⊢; exact .eucl ht' ht) hv
  exact {
    funs := fun hf hL ht hr hv hw => by
      obtain ⟨w', h, r⟩ := key hf hL ht hr hv
      cases h.det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hw; exact r
    funsDef := fun hf hL ht hr hv => by
      obtain ⟨w, h, -⟩ := key hf hL ht hr hv
      obtain ⟨m, hm⟩ := h.at
      exact ⟨m, w, hm⟩
    ctors := fun hm h hx _ => (hc _ hm h hx).2
    ctorsDef := fun hm h hx => (hc _ hm h hx).1
    exps := he _
    reps := hr
    sort := ho
    mayRep := hm
    detq := hq }

end

end Inox.Quotient
