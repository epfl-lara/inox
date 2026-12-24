/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The converse of `encodes_both`

`encodes_both` shows that where a term of the input evaluates, so does its encoded term, to a
value that relates. This module shows the converse for the encodings without operations of
bags (`u = true`): where the encoded term evaluates at some fuel, the term of the input
evaluates at the same fuel, so that by `encodes_both` both values relate (`back_rel`). The
encodings of bags don't have it: a bag of one element whose multiplicity isn't positive drops
the element, which the input still evaluates.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing

section Back
variable {A A' : Asm} {O : Oracle} {Ps P : Program} {N : Names} {K : Value → Prop}
  {E : Value → Value → Bool} {T0 : Ty} {Ko : Value → Prop} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The hypothesis of `encodes_both` on quantifiers: where `A` gives one of the input a truth,
the encoded quantifier has it. -/
abbrev AsmFwd (A : Asm) (O : Oracle) (P : Program) (N : Names) (K : Value → Prop)
    (E : Value → Value → Bool) (T0 : Ty) (Ko : Value → Prop) (S : Sig) : Prop :=
  (∀ {Te : Ty} {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr} {u : Bool},
    Encodes N S Te Γ (.Forall ps body) (.Forall ps' body') .prop u →
    ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
      ∀ r, A env ps body = some r → asmC noGraph O P env' ps' body' = some r) ∧
  (∀ {Te : Ty} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
    Encodes N S Te Γ p p' kp u → (kp = .bool ∨ Inox.FMono.propForm p = true) →
    ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
      ∀ r, A.as env p = some r → (asmC noGraph O P).as env' p' = some r)

/-- Its converse: where an encoded quantifier has a truth, `A` gives the quantifier of the input
one. -/
abbrev AsmBack (A A' : Asm) (O : Oracle) (P : Program) (N : Names) (K : Value → Prop)
    (E : Value → Value → Bool) (T0 : Ty) (Ko : Value → Prop) (S : Sig) : Prop :=
  (∀ {Te : Ty} {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr} {u : Bool},
    Encodes N S Te Γ (.Forall ps body) (.Forall ps' body') .prop u →
    ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
      ∀ r, A' env' ps' body' = some r → ∃ r', A env ps body = some r') ∧
  (∀ {Te : Ty} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
    Encodes N S Te Γ p p' kp u → u = true → (kp = .bool ∨ Inox.FMono.propForm p = true) →
    ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
      ∀ r, A'.as env' p' = some r → ∃ r', A.as env p = some r')

/-- Where both a term without operations of bags and its encoded term evaluate at the same
fuel, their values relate. -/
theorem fwd_rel (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd A O P N K E T0 Ko S)
    (hle : A'.Le (asmC noGraph O P)) {Te : Ty}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te Γ e e' k u) (hu : u = true) {env env' : Env}
    (hT : O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v')
    {fuel : Int} {v v' : Value} (hv : fevalA A noGraph O Ps fuel env e = .Ok v)
    (hv' : fevalA A' noGraph O P fuel env' e' = .Ok v') :
    Rel O P N K E T0 Ko S k v v' := by
  obtain ⟨w', m, bd, hR, ew⟩ := (encodes_both hB hSo hF hA.1 hA.2 fuel.toNat h).1 env env' hT hΓ fuel
    (Int.self_le_toNat fuel) v hv
  have h1 := ew (max fuel 0) (bd hu)
  have h2 := (Inox.FMono.feval_mono_allA hB.sound hle (Int.le_max_left fuel 0) e'
    env').ok hv'
  rw [h1] at h2
  cases h2
  exact hR

/-- Where both a proposition without operations of bags and its encoded one have a truth at the
same fuel, it is the same. -/
theorem fwd_truth (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd A O P N K E T0 Ko S)
    (hle : A'.Le (asmC noGraph O P)) {Te : Ty}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te Γ e e' k u) (hu : u = true)
    (hk : k = .bool ∨ Inox.FMono.propForm e = true) {env env' : Env}
    (hT : O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v')
    {fuel : Int} {r r' : Bool} (hr : ftruthA A noGraph O Ps fuel env e = .Ok r)
    (hr' : ftruthA A' noGraph O P fuel env' e' = .Ok r') : r = r' := by
  have both := encodes_both hB hSo hF hA.1 hA.2 fuel.toNat h
  obtain ⟨m, bd, em⟩ := operand_truth hk (both.1 env env' hT hΓ)
    (fun hp => both.2 hp env env' hT hΓ) fuel (Int.self_le_toNat fuel) r hr
  have h1 := em (max fuel 0) (bd hu)
  have h2 := (Inox.FMono.ftruth_mono_allA hB.sound hle (Int.le_max_left fuel 0) e'
    env').ok hr'
  rw [h1] at h2
  cases h2
  rfl

theorem bind_all_len : ∀ {ps : List Id} {vs : List Value} {bs : List Binding},
    bind_all ps vs = .Ok bs → ps.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | _ :: ps, _ :: vs, _, h => by
    rw [bind_all] at h
    split at h
    · next bs hbs => simp [bind_all_len hbs]
    · cases h
    · cases h

theorem bind_all_of_len : ∀ {ps : List Id} {vs : List Value},
    ps.length = vs.length → ∃ bs, bind_all ps vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := ps) (vs := vs) (by simpa using h)
    exact ⟨.Binding p v :: bs, by simp [bind_all, hbs]⟩

/-- Where the encoded arguments bind, so do those of the input, and they relate. -/
theorem rel_bind_back {params : List Id} {ks : List Kind} {vs vs' : List Value}
    (hR : Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs')) {bs' : List Binding}
    (hb : bind_all params vs' = .Ok bs') :
    ∃ bs, bind_all params vs = .Ok bs ∧
      ∀ x k, (params.zip ks).lookup x = some k → ∃ v v', lookup_var bs x = .Ok v ∧
        lookup_var bs' x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v' := by
  obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := params) (vs := vs)
    (by rw [bind_all_len hb, rel_tuple_len hR])
  obtain ⟨bs'', hb'', hl⟩ := rel_bind hR hbs
  rw [hb] at hb''
  cases hb''
  exact ⟨bs, hbs, hl⟩

theorem bool_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : fevalA A noGraph O Q fuel env e = .Ok (.BoolV b)) :
    feval_boolA A noGraph O Q fuel env e = .Ok b := by
  simp only [feval_boolA, h]

theorem tuple_of_list {A : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : feval_listA A noGraph O Q fuel env es = .Ok vs) :
    fevalA A noGraph O Q fuel env (.Tuple es) = .Ok (.TupleV vs) := by
  simp only [fevalA, h]

theorem nth_back : ∀ {vs vs' : List Value}, vs.length = vs'.length → ∀ {i : Int} {v' : Value},
    nth vs' i = .Ok v' → ∃ v, nth vs i = .Ok v
  | [], [], _, _, _, h => by simp [nth] at h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | w :: ws, w' :: ws', hl, i, v', h => by
    rw [nth] at h
    by_cases hi : i = 1
    · exact ⟨w, by simp [nth, hi]⟩
    · simp only [hi, dite_false] at h
      obtain ⟨v, hv⟩ := nth_back (vs := ws) (by simpa using hl) h
      exact ⟨v, by simp [nth, hi, hv]⟩

theorem list_of_tuple {A : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {t : Value} (h : fevalA A noGraph O Q fuel env (.Tuple es) = .Ok t) :
    ∃ ts, feval_listA A noGraph O Q fuel env es = .Ok ts ∧ t = .TupleV ts := by
  simp only [fevalA] at h
  split at h
  · next ws hws => cases h; exact ⟨ws, hws, rfl⟩
  · cases h
  · cases h

theorem select_back : ∀ {ps ps' : List Param} {vs vs' : List Value},
    paramNames ps = paramNames ps' → vs.length = vs'.length → ∀ {sel : Id} {v' : Value},
    select_field ps' vs' sel = .Ok v' → ∃ v, select_field ps vs sel = .Ok v
  | [], [], _, _, _, _, _, _, h => by simp [select_field] at h
  | [], .Param _ _ :: _, _, _, hp, _, _, _, _ => by simp [paramNames] at hp
  | .Param _ _ :: _, [], _, _, hp, _, _, _, _ => by simp [paramNames] at hp
  | .Param _ _ :: _, .Param _ _ :: _, [], [], _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, .Param _ _ :: _, [], _ :: _, _, hl, _, _, _ => by simp at hl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, hl, _, _, _ => by simp at hl
  | .Param x _ :: ps, .Param x' _ :: ps', w :: ws, w' :: ws', hp, hl, sel, v', h => by
    simp only [paramNames, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    rw [select_field] at h
    by_cases hx : x = sel
    · exact ⟨w, by simp [select_field, hx]⟩
    · simp only [hx, dite_false] at h
      obtain ⟨v, hv⟩ := select_back (ps := ps) (vs := ws) hp (by simpa using hl) h
      exact ⟨v, by simp [select_field, hx, hv]⟩

/-- Where the encoded values relate to those of the input, their equality in the encoded program
is theirs in the input, for kinds without bags. -/
theorem rel_value_eq_back (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) {B : Id → Bool}
    (hN : S.nb B) {fuel : Int} :
    ∀ {k : Kind} {a a' : Value}, Rel O P N K E T0 Ko S k a a' → nbKind B k = true →
      ∀ {b b' : Value}, Rel O P N K E T0 Ko S k b b' →
        ∀ {r : Bool}, O.value_eq P fuel a' b' = .Ok r → O.value_eq Ps fuel a b = .Ok r := by
  intro k a a' h
  induction h with
  | closure _ _ _ _ _ _ _ =>
    intro _ b b' _ r he
    rw [hB.sound.value_eq] at he
    cases he
  | prop =>
    intro _ b b' _ r he
    rw [hB.sound.value_eq] at he
    cases he
  | prim v hv =>
    intro _ b b' hb r he
    cases hb with
    | prim _ hw =>
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := P)]
      cases v <;> simp_all [IsPrim]
  | set t xs hk hxs _ =>
    intro _ b b' hb r he
    cases hb with
    | set u ys _ hys =>
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := P)]
      simp only [subset_same hB hk hys hxs, subset_same hB hk hxs hys]
  | map kt vt xs d hk hv hks hws hd _ _ _ =>
    intro _ b b' hb r he
    cases hb with
    | map kt2 vt2 ys e _ _ hks2 hws2 he2 =>
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := P)]
      simp only [elem_value_eq hB hv hd he2,
        same_entries_same hB hk hv hks hws hks2 hws2 hd he2 hks,
        same_entries_same hB hk hv hks hws hks2 hws2 hd he2 hks2]
  | elem v hv =>
    intro _ b b' hb r he
    cases hb with
    | elem _ hw => rw [← he, hB.keyS.eq _ _ _ hv hw, hB.key.eq _ _ _ hv hw]
  | other a v hv =>
    intro _ b b' hb r he
    cases hb with
    | other _ _ hw => rw [← he, hB.keyOS.eq _ _ _ hv hw, hB.keyO.eq _ _ _ hv hw]
  | int n =>
    intro _ b b' hb r he
    cases hb
    rw [← he]
    simp only [hB.sound.value_eq]
  | bool n =>
    intro _ b b' hb r he
    cases hb
    rw [← he]
    simp only [hB.sound.value_eq]
  | bag => intro hk; simp [nbKind] at hk
  | app => intro hk; simp [nbKind] at hk
  | tupleNil =>
    intro _ b b' hb r he
    cases hb
    rw [← he]
    simp only [hB.sound.value_eq, hB.sound.values_eq]
  | tupleCons h hr ih ihr =>
    intro hk b b' hb r he
    simp only [nbKind, nbKinds, Bool.and_eq_true] at hk
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      rw [hB.sound.value_eq] at he
      simp only [] at he
      rw [hB.sound.values_eq] at he
      simp only [] at he
      split at he
      · next sm h1 =>
        have e1 := ih hk.1 h2 h1
        rw [hB.sound.value_eq]
        simp only []
        rw [hB.sound.values_eq]
        simp only [e1]
        split at he
        · next hs =>
          have e2 := @ihr (by simpa [nbKind] using hk.2) _ _ hr2 r
            (by rw [hB.sound.value_eq]; exact he)
          rw [hB.sound.value_eq] at e2
          rw [dite_eq_left_of_eq_true (eq_true hs)]
          exact e2
        · next hs =>
          rw [dite_eq_right_of_eq_false (eq_false hs)]
          exact he
      · cases he
      · cases he
  | @adt c s fs tps vs vs' h hr ih =>
    intro hk b b' hb r he
    cases hb with
    | @adt d _ fs2 _ ws ws' h2 hr2 =>
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.ctor _ _ _ h)] at he
      rw [hB.sound.value_eq]
      simp only [sort_equality_ctor (hB.ctorS _ _ _ h)]
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he ⊢
        have e := @ih (by simpa [nbKind] using hN _ _ _ h (by simpa [nbKind] using hk)) _ _ hr2 r
          (by rw [hB.sound.value_eq]; exact he)
        rw [hB.sound.value_eq] at e
        exact e
      · simp only [hcd, dite_false] at he ⊢
        exact he

/-- What the encoder makes of a term is a proposition where the term is. -/
theorem encodes_propForm {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te Γ e e' k u) : Inox.FMono.propForm e' = Inox.FMono.propForm e := by
  cases h <;> try rfl
  case primOp hp _ _ => cases hp <;> rfl

/-- The converse of `operand_truth`. -/
theorem operand_back (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd A O P N K E T0 Ko S)
    (hle : A'.Le (asmC noGraph O P)) {Te : Ty}
    {Γ : Id → Option Kind} {a a' : Expr} {ka : Kind} {u : Bool}
    (hE : Encodes N S Te Γ a a' ka u) (hu : u = true)
    (hka : ka = .bool ∨ Inox.FMono.propForm a = true) {env env' : Env}
    (hT : O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v')
    {fuel : Int}
    (h1 : ∀ v', fevalA A' noGraph O P fuel env' a' = .Ok v' →
      ∃ v, fevalA A noGraph O Ps fuel env a = .Ok v)
    (h2 : Inox.FMono.propForm a = true → ∀ r, ftruthA A' noGraph O P fuel env' a' = .Ok r →
      ∃ r', ftruthA A noGraph O Ps fuel env a = .Ok r')
    {r : Bool} (hr : ftruthA A' noGraph O P fuel env' a' = .Ok r) :
    ftruthA A noGraph O Ps fuel env a = .Ok r := by
  by_cases hf : Inox.FMono.propForm a = true
  · obtain ⟨r', h⟩ := h2 hf r hr
    cases fwd_truth hB hSo hF hA hle hE hu hka hT hΓ h hr
    exact h
  · have hf' : Inox.FMono.propForm a = false := by simpa using hf
    rcases hka with rfl | hka
    · have hr0 := hr
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rw [encodes_propForm hE]; exact hf')] at hr
      cases hv' : fevalA A' noGraph O P fuel env' a' with
      | Ok v' =>
        obtain ⟨v, ev⟩ := h1 v' hv'
        cases fwd_rel hB hSo hF hA hle hE hu hT hΓ ev hv'
        rw [Inox.FMono.ftruth_of_bool hv'] at hr0
        cases hr0
        exact Inox.FMono.ftruth_of_bool ev
      | Stuck => rw [hv'] at hr; cases hr
      | OutOfFuel => rw [hv'] at hr; cases hr
    · exact absurd hka hf

theorem primOp_symm {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK}
    {k : Inox.Prim.PrimK} (hp : Inox.Prim.PrimOp e e' es es' ks k) :
    Inox.Prim.PrimOp e' e es' es ks k := by
  cases hp <;> constructor

theorem str_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {cs : List Int}
    (h : fevalA A noGraph O Q fuel env e = .Ok (.StringV cs)) :
    feval_stringA A noGraph O Q fuel env e = .Ok cs := by
  simp only [feval_stringA, h]

theorem int_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {i : Int}
    (h : fevalA A noGraph O Q fuel env e = .Ok (.IntV i)) :
    feval_intA A noGraph O Q fuel env e = .Ok i := by
  simp only [feval_intA, h]

theorem set_of_eval {A : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {t : Ty}
    {xs : List Value} (h : fevalA A noGraph O Q fuel env e = .Ok (.SetV t xs)) :
    feval_setA A noGraph O Q fuel env e = .Ok (.SetV t xs) := by
  simp only [feval_setA, h]

/-- The converse of `encodes_both`, for the encodings without operations of bags: where the
encoded term evaluates, or has a truth, at some fuel, the term of the input does at that fuel,
given that where an encoded quantifier has a truth, the quantifier of the input has one
(`hA'`). -/
theorem encodes_back (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd A O P N K E T0 Ko S)
    (hle : A'.Le (asmC noGraph O P))
    (hA' : AsmBack A A' O P N K E T0 Ko S) :
    ∀ (n : Nat) {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te Γ e e' k u → u = true →
      (∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v' : Value),
          fevalA A' noGraph O P fuel env' e' = .Ok v' →
          ∃ v, fevalA A noGraph O Ps fuel env e = .Ok v) ∧
      (Inox.FMono.propForm e = true → ∀ (env env' : Env),
        O.resolve_all (env_types env) [Te] = [T0] ∧
          O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A' noGraph O P fuel env' e' = .Ok r →
          ∃ r', ftruthA A noGraph O Ps fuel env e = .Ok r') := by
  have hO := hB.sound
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Te Γ e e' k u h
  induction h with
  | var x k hx =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w, w', h1, h2, hR⟩ := hΓ x k hx
    exact ⟨w, by simp only [fevalA, h1]⟩
  | int n =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.IntV n, by simp only [fevalA]⟩
  | bool b =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.BoolV b, by simp only [fevalA]⟩
  | plus ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | minus ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | lt ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | gt ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | le ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | ge ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | times ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | idiv ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | irem ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | imod ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | uminus ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | not ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      exact ⟨_, by simp only [fevalA, bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | andNil =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA]; rw [feval_andA]⟩
  | andCons ha hr iha ihr =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    rw [feval_andA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      cases b with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (ihr hu).1 env env' hT hΓ fuel hfn v' (by simp only [fevalA]; exact hv')
        refine ⟨w, ?_⟩
        simp only [fevalA] at ew ⊢
        rw [feval_andA]
        simp only [bool_of_eval ea, dite_true, ew]
      | false =>
        exact ⟨_, by simp only [fevalA]; rw [feval_andA]; simp [bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | orNil =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA]; rw [feval_orA]⟩
  | orCons ha hr iha ihr =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    rw [feval_orA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      cases b with
      | false =>
        simp at hv'
        obtain ⟨w, ew⟩ := (ihr hu).1 env env' hT hΓ fuel hfn v' (by simp only [fevalA]; exact hv')
        refine ⟨w, ?_⟩
        simp only [fevalA] at ew ⊢
        rw [feval_orA]
        simp [bool_of_eval ea, ew]
      | true =>
        exact ⟨_, by simp only [fevalA]; rw [feval_orA]; simp [bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | implies ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next a ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok ha')
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok ha')
      cases a with
      | true =>
        simp only [dite_true] at hv'
        split at hv'
        · next b hb' =>
          obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb')
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (eval_bool_ok hb')
          exact ⟨_, by simp [fevalA, bool_of_eval ea, bool_of_eval eb]; rfl⟩
        · cases hv'
        · cases hv'
      | false =>
        exact ⟨_, by simp [fevalA, bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | ite hc ha hb ihc iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨vc, ec⟩ := (ihc hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hc')
      cases fwd_rel hB hSo hF hA hle hc hu hT hΓ ec (eval_bool_ok hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (iha hu).1 env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [fevalA, bool_of_eval ec, ew]⟩
      | false =>
        simp at hv'
        obtain ⟨w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [fevalA, bool_of_eval ec, ew]⟩
    · cases hv'
    · cases hv'
  | let_ x ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (iha hu).1 env env' hT hΓ fuel hfn w' hw'
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ ew hw'
      obtain ⟨v, ev⟩ := (ihb hu).1 (env_bind env x w) (env_bind env' x w')
        (by cases env; cases env'; exact hT)
        (fun y k hy => by
          by_cases hyx : y = x
          · subst hyx
            simp only [ite_true, Option.some.injEq] at hy
            subst hy
            cases env; cases env'
            exact ⟨w, w', by simp [env_bind, env_vars, lookup_var],
              by simp [env_bind, env_vars, lookup_var], hR⟩
          · simp only [hyx, ite_false] at hy
            obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k hy
            cases env; cases env'
            exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
              by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩)
        fuel hfn v' hv'
      exact ⟨v, by simp only [fevalA, ew]; exact ev⟩
    · cases hv'
    · cases hv'
  | assume hp hb ihp ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨vc, ec⟩ := (ihp hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hc')
      cases fwd_rel hB hSo hF hA hle hp hu hT hΓ ec (eval_bool_ok hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [fevalA, bool_of_eval ec, ew]⟩
      | false => simp at hv'
    · cases hv'
    · cases hv'
  | empty => intro hu; cases hu
  | single => intro hu; cases hu
  | singleZero => intro hu; cases hu
  | singleIf => intro hu; cases hu
  | add => intro hu; cases hu
  | union => intro hu; cases hu
  | difference => intro hu; cases hu
  | intersection => intro hu; cases hu
  | mult => intro hu; cases hu
  | callAt => intro hu; cases hu
  | mapMerge => intro hu; cases hu
  | tupleNil =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA, feval_listA]; rfl⟩
  | tupleCons he hr ihe ihr =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨vs', hvs', rfl⟩ := list_of_tuple hv'
    rw [feval_listA] at hvs'
    split at hvs'
    · next w' hw' =>
      split at hvs'
      · next ws' hws' =>
        cases hvs'
        obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
        obtain ⟨t, et⟩ := (ihr hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hws')
        obtain ⟨ts, hts, rfl⟩ := list_of_tuple et
        exact ⟨.TupleV (w :: ts), by simp only [fevalA]; rw [feval_listA]; simp only [ew, hts]⟩
      · cases hvs'
      · cases hvs'
    · cases hvs'
    · cases hvs'
  | tupleSelect i ht hk iht =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next tv' htv' =>
      obtain ⟨tv, etv⟩ := (iht hu).1 env env' hT hΓ fuel hfn tv' htv'
      have hR := fwd_rel hB hSo hF hA hle ht hu hT hΓ etv htv'
      obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
      obtain ⟨v, hv⟩ := nth_back (rel_tuple_len hR) hv'
      exact ⟨v, by simp only [fevalA, etv]; exact hv⟩
    · cases hv'
    · cases hv'
  | eq hS hk hN hub ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        have hRa := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        have hRb := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        split at hv'
        · next same hsame =>
          have e := rel_value_eq_back hB hN hRa (hub hu) hRb hsame
          exact ⟨_, by simp only [fevalA, ea, eb, e]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | adt tps hc htps ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      obtain ⟨ts, hts, rfl⟩ := list_of_tuple et
      exact ⟨_, by simp only [fevalA, hts, construct_ctor (hB.ctorS _ _ _ hc)]; rfl⟩
    · cases hv'
    · cases hv'
  | adtApp tps tps' hc ha _ _ iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      obtain ⟨ts, hts, rfl⟩ := list_of_tuple et
      exact ⟨_, by simp only [fevalA, hts, construct_ctor (hB.pctorS _ _ _ hc)]; rfl⟩
    · cases hv'
    · cases hv'
  | sel sel he hk ihe =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_inv hv'
    obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
    cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
    | @adt c _ fs tps vs vs' hc hr =>
    obtain ⟨hps', hsel'⟩ := sel_eval (hB.ctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_eval (hB.ctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨v, by rw [hsel]; exact hv⟩
  | selApp sel he hk ihe =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_inv hv'
    obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
    cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
    | @app c _ fs _ tps tps' vs vs' hc hr =>
    obtain ⟨hps', hsel'⟩ := sel_eval (hB.pctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_eval (hB.pctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨v, by rw [hsel]; exact hv⟩
  | isCtor c he ihe =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
      cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
      | adt hc hr => exact ⟨_, by simp only [fevalA, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | isCtorApp c he ihe =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
      cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
      | app hc hr => exact ⟨_, by simp only [fevalA, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | @callPoly Γ u f Ap ks k es es' hf hu0 ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨params, body, body', hFS, hFP, hEnc, _⟩ := hF.1 _ _ _ _ _ hf
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨hpos, bs', hbs', hbody'⟩ := call_inv hFP hv'
      obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu)).1
        (Env.Env (bind_types [Ap] [Te] (env_types env)) bs)
        (Env.Env (bind_types [Ap] [Te] (env_types env')) bs')
        (by
          have hte := teOk_of_simple (N := N) hO hB.elemTy.simple
            (fun s h => (hB.adtK s h).2) hT.1
          have hb := TysRel.bind hT.2.2 [Ap] (tps := [Te]) (by simp [noBags, hte.2])
          simp only [encTys, hte.1] at hb
          simpa [env_types, resolve_bind hO] using And.intro hT.1 (And.intro hT.2.1 hb))
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
      refine ⟨v, ?_⟩
      simp only [fevalA, eval_tuple_inv et]
      rw [call_fun hFS hpos _ _ hbs]
      exact ev
    · cases hv'
    · cases hv'
  | @callMono Γ u f Tf ks k tps es es' hf hu0 ha _ iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ _ hf
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨hpos, bs', hbs', hbody'⟩ := call_inv hFP hv'
      obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu)).1
        (Env.Env (bind_types [] tps (env_types env)) bs)
        (Env.Env (bind_types [] [] (env_types env')) bs')
        ⟨by simpa [env_types, bind_types] using hTf rfl, by simpa [env_types, bind_types] using hTf rfl,
          by simp only [env_types, bind_types]; exact TysRel.nil N⟩
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
      refine ⟨v, ?_⟩
      simp only [fevalA, eval_tuple_inv et]
      rw [call_fun hFS hpos _ _ hbs]
      exact ev
    · cases hv'
    · cases hv'
  | lambda =>
    intro _
    exact ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩,
      fun hp => by simp [Inox.FMono.propForm] at hp⟩
  | app hf ha ihf iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next fv' hfv' =>
      split at hv'
      · next vs' hvs' =>
        obtain ⟨fv, efv⟩ := (ihf hu).1 env env' hT hΓ fuel hfn fv' hfv'
        obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
        have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
        obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
        cases h1
        cases fwd_rel hB hSo hF hA hle hf hu hT hΓ efv hfv' with
        | @closure Tc Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
            hv1 hv2 =>
          rw [fapplyA] at hv'
          by_cases hf0 : fuel ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv'
            cases hv'
          · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv'
            split at hv'
            · next bs' hbs' =>
              obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids ps) (vs := vs)
                (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
              obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hR hbs
              rw [hp, hbs'] at hbs''
              cases hbs''
              cases n with
              | zero => omega
              | succ m =>
              obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hb rfl).1
                (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
                (by simpa [env_types] using hTc)
                (fun x kx hx => by
                  simp only [List.lookup_append] at hx
                  simp only [env_vars]
                  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
                  · exact hl x _ hz
                  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
                    obtain ⟨g1, g2⟩ := hn x hz
                    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩)
                (fuel - 1) (by omega) v' hv'
              refine ⟨v, ?_⟩
              simp only [fevalA, efv, eval_tuple_inv et]
              rw [fapplyA, dite_eq_right_of_eq_false (eq_false hf0)]
              simp only [hbs]
              exact ev
            · cases hv'
            · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | @uninterp Γ u p f ks k es es' hf hu0 ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨params, body, body', Tu, hIS, hIP, hEnc, hTu⟩ := hF.2.1 _ _ _ _ hf
    have hr : ∀ tys, O.resolve_all tys [Te] = [T0] →
        O.resolve_all tys (if p then [Te] else []) = if p then [T0] else [] := by
      intro tys h
      cases p
      · simp [hO.resolve_all]
      · exact h
    have hr' : ∀ tys, O.resolve_all tys [Te] = [T0] →
        erase_all (O.resolve_all tys (if p then [Te] else [])) = if p then [T0] else [] := by
      intro tys h
      rw [hr tys h]
      cases p
      · simp
      · exact SimpleTy.erase_all hB.elemTy.simple
    obtain ⟨vs', hvs', hpos, bs', hbs', hbody'⟩ := uninterp_inv hIP (hr' _ hT.2.1) hv'
    obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
    have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
    obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
    cases n with
    | zero => omega
    | succ m =>
    obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu)).1
      (Env.Env [] bs) (Env.Env [] bs') ⟨hTu, hTu, TysRel.nil N⟩
      (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
    refine ⟨v, ?_⟩
    rw [uninterp_fun hIS (hr' _ hT.1) (eval_tuple_inv et) hpos hbs]
    exact ev
  | error k =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    cases hv'
  | frac n d =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨v', by simp only [fevalA] at hv' ⊢; exact hv'⟩
  | bvLit sg w x =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.BVV sg w x, by simp only [fevalA]⟩
  | strLit cs =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨.StringV cs, by simp only [fevalA]⟩
  | div ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [fevalA, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | toSigned ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | toUnsigned ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | strConcat ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next y hy =>
        obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
        obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (estr_of hy)
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (estr_of hy)
        exact ⟨v', by simp only [fevalA, str_of_eval ea, str_of_eval eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | strLen ha iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
      exact ⟨v', by simp only [fevalA, str_of_eval ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | substr ha hb hc iha ihb ihc =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next i hi =>
        split at hv'
        · next j hj =>
          obtain ⟨va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
          obtain ⟨vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (eint_of hi)
          obtain ⟨vc, ec⟩ := (ihc hu).1 env env' hT hΓ fuel hfn _ (eint_of hj)
          cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (eint_of hi)
          cases fwd_rel hB hSo hF hA hle hc hu hT hΓ ec (eint_of hj)
          exact ⟨v', by
            simp only [fevalA, str_of_eval ea, int_of_eval eb, int_of_eval ec]; exact hv'⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | primOp hp ha hk iha =>
    intro hu
    subst hk
    refine ⟨?_, fun h => by simp [primOp_propForm hp] at h⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨ws', hws'⟩ := Inox.Prim.primOp_args (primOp_symm hp) hv'
    obtain ⟨t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hws')
    have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hws')
    obtain ⟨ws, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    cases rel_primKinds hR
    exact ⟨v', Inox.Prim.primOp_cong (primOp_symm hp) hws' (eval_tuple_inv et) hv'⟩
  | mapEmpty hk hv hkt hvt hd ihd =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA, feval_map_entriesA] at hv'
    split at hv'
    · next dv' hd' =>
      obtain ⟨dv, ed⟩ := (ihd hu).1 env env' hT hΓ fuel hfn dv' hd'
      exact ⟨_, by simp only [fevalA, feval_map_entriesA, ed]; rfl⟩
    · cases hv'
    · cases hv'
  | mapApply hm hk ihm ihk =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        obtain ⟨mv, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn mv' hm'
        obtain ⟨kv, ek⟩ := (ihk hu).1 env env' hT hΓ fuel hfn kv' hk'
        have hR2 := fwd_rel hB hSo hF hA hle hk hu hT hΓ ek hk'
        cases fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm' with
        | map kt vt xs d hkk hkv hks hws hd =>
        have h2 := rel_set_elem hkk hR2
        subst h2
        simp only [] at hv'
        rw [← map_get_same hB hkk hR2 d hks] at hv'
        exact ⟨v', by simp only [fevalA, em, ek]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | mapUpdated hm hk hw ihm ihk ihw =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        split at hv'
        · next wv' hw' =>
          obtain ⟨mv, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn mv' hm'
          obtain ⟨kv, ek⟩ := (ihk hu).1 env env' hT hΓ fuel hfn kv' hk'
          obtain ⟨wv, ew⟩ := (ihw hu).1 env env' hT hΓ fuel hfn wv' hw'
          have hR2 := fwd_rel hB hSo hF hA hle hk hu hT hΓ ek hk'
          have hR3 := fwd_rel hB hSo hF hA hle hw hu hT hΓ ew hw'
          cases fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm' with
          | map kt vt xs d hkk hkv hks hws hd =>
          have h2 := rel_set_elem hkk hR2
          subst h2
          have h3 := rel_set_elem hkv hR3
          subst h3
          refine ⟨v', ?_⟩
          simp only [fevalA, em, ek, ew]
          simp only [map_put] at hv' ⊢
          rw [map_remove_same hB hkk hR2 hks]
          exact hv'
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setEmpty hk =>
    intro _
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [fevalA, feval_listA, set_insert_all]; rfl⟩
  | setAdd ha he iha ihe =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next sa' ha' =>
      split at hv'
      · next ve' he' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_rel hB hSo hF hA hle he hu hT hΓ ee he'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        have h2 := rel_set_elem hk hR2
        subst h2
        refine ⟨v', ?_⟩
        simp only [fevalA, set_of_eval ex, ee]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_insert_same hB hk hR2 hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | member he ha ihe iha =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next ve' he' =>
      split at hv'
      · next sa' ha' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_rel hB hSo hF hA hle he hu hT hΓ ee he'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        have h2 := rel_set_elem hk hR2
        subst h2
        refine ⟨v', ?_⟩
        simp only [fevalA, set_of_eval ex, ee]
        simp only [set_elems] at hv' ⊢
        rw [set_contains_same hB hk hR2 hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | subset ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems] at hv' ⊢
        rw [subset_same hB hk hys hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setUnion ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_insert_all_same hB hk hxs hys]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setInter ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_filter_same hB hk hys true hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setDiff ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [fevalA, set_of_eval ex, set_of_eval ey]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_filter_same hB hk hys false hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | forall_ hk hkb hb ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    cases hq : A' env' _ _ with
    | none => rw [hq] at hr; cases hr
    | some c =>
      obtain ⟨r', hr'⟩ := hA'.1 (.forall_ (u := true) hk hkb hb) env env' hT hΓ c hq
      exact ⟨r', by rw [ftruthA, hr']⟩
  | forallUnused hps hne hnf hkb hb ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    cases hq : A' env' _ _ with
    | none => rw [hq] at hr; cases hr
    | some c =>
      obtain ⟨r', hr'⟩ := hA'.1 (.forallUnused (u := true) hps hne hnf hkb hb) env env' hT hΓ c hq
      exact ⟨r', by rw [ftruthA, hr']⟩
  | propNot hka ha iha =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hp env env' hT hΓ fuel hfn) hc
      exact ⟨_, by rw [ftruthA, ea]⟩
    · cases hr
    · cases hr
  | propImplies hka ha hkb hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hp env env' hT hΓ fuel hfn) hc
      split at hr
      · next hct =>
        subst hct
        have eb := operand_back hB hSo hF hA hle hb hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hp env env' hT hΓ fuel hfn) hr
        exact ⟨r, by rw [ftruthA, ea]; exact eb⟩
      · next hct =>
        exact ⟨true, by rw [ftruthA, ea]; simp [hct]⟩
    · cases hr
    · cases hr
  | propEquals hka ha hkb hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      split at hr
      · next d hd =>
        have ea := operand_back hB hSo hF hA hle ha hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hp env env' hT hΓ fuel hfn) hc
        have eb := operand_back hB hSo hF hA hle hb hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hp env env' hT hΓ fuel hfn) hd
        exact ⟨_, by rw [ftruthA, ea, eb]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | propIf hkc hc hka ha hkb hb ihc iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next t ht =>
      have ec := operand_back hB hSo hF hA hle hc hu hkc hT hΓ ((ihc hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihc hu).2 hp env env' hT hΓ fuel hfn) ht
      split at hr
      · next htt =>
        subst htt
        have ea := operand_back hB hSo hF hA hle ha hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hp env env' hT hΓ fuel hfn) hr
        exact ⟨r, by rw [ftruthA, ec]; exact ea⟩
      · next htt =>
        have eb := operand_back hB hSo hF hA hle hb hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hp env env' hT hΓ fuel hfn) hr
        exact ⟨r, by rw [ftruthA, ec]; simp only [htt]; exact eb⟩
    · cases hr
    · cases hr
  | propAndNil =>
    intro _
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    exact ⟨true, by rw [ftruthA, ftruth_allA]⟩
  | propAndCons hka ha hr iha ihr =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr'
    rw [ftruthA, ftruth_allA] at hr'
    split at hr'
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hp env env' hT hΓ fuel hfn) hc
      split at hr'
      · next hct =>
        subst hct
        obtain ⟨r2, er⟩ := (ihr hu).2 rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr')
        rw [ftruthA] at er
        exact ⟨r2, by rw [ftruthA, ftruth_allA, ea]; exact er⟩
      · next hct =>
        exact ⟨false, by rw [ftruthA, ftruth_allA, ea]; simp [hct]⟩
    · cases hr'
    · cases hr'
  | propOrNil =>
    intro _
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    exact ⟨false, by rw [ftruthA, ftruth_anyA]⟩
  | propOrCons hka ha hr iha ihr =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [fevalA]⟩, fun _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr'
    rw [ftruthA, ftruth_anyA] at hr'
    split at hr'
    · next c hc =>
      have ea := operand_back hB hSo hF hA hle ha hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hp env env' hT hΓ fuel hfn) hc
      split at hr'
      · next hct =>
        exact ⟨true, by rw [ftruthA, ftruth_anyA, ea]; simp [hct]⟩
      · next hct =>
        obtain ⟨r2, er⟩ := (ihr hu).2 rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr')
        rw [ftruthA] at er
        exact ⟨r2, by rw [ftruthA, ftruth_anyA, ea]; simp only [hct]; exact er⟩
    · cases hr'
    · cases hr'
  | propAssume hkp hp hb _ ihb =>
    intro hu
    refine ⟨?_, fun hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next hc =>
      obtain ⟨r', hr'⟩ := hA'.2 hp hu hkp env env' hT hΓ true hc
      have h1 := hA.2 hp hkp env env' hT hΓ r' hr'
      have h2 := hle.2 env' _ true hc
      rw [h2] at h1; cases h1
      obtain ⟨w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
      exact ⟨w, by simp only [fevalA, hr', ew]⟩
    · cases hv'
    · cases hv'

/-- Where an encoded quantifier has a truth at a depth, the quantifier of the input has one, given
that the input program has the typing of its values that is well-founded (`hTS`): the
hypothesis `hA'` of `encodes_back`, by induction on the depth, with `encodes_back` for the
instances, which are read at the depths below. For total programs (`hpt`): with partial
functions, an encoded instance that gets stuck is skipped, and that the instance of the input
is skipped too needs that it gets stuck where the encoded one does. -/
theorem encodes_asm_back (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hTS : O.TypingWF Ps) (hpt : partialFns Ps = false) :
    ∀ (d : Depth), AsmBack (asmC noGraph O Ps) (asmD noGraph O P d) O P N K E T0 Ko S := by
  have hO := hB.sound
  have hA : AsmFwd (asmC noGraph O Ps) O P N K E T0 Ko S := encodes_asm hB hSo hF (dstar noGraph O Ps)
  intro d
  induction d with
  | zero =>
    exact ⟨fun _ _ _ _ _ r hr => by simp [asmD] at hr,
      fun _ _ _ _ _ _ _ r hr => by simp [asmD] at hr⟩
  | node g ih =>
    refine ⟨?fa, ?as⟩
    case as =>
      intro Te Γ p p' kp u hp hu hkp env env' hT hΓ r hr
      obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv hr
      rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
      have back := encodes_back hB hSo hF hA (Inox.FMono.asmD_le_asmC hO _) (ih (capture env' p') [] p' []) m.toNat hp hu
      have ep := operand_back hB hSo hF hA (Inox.FMono.asmD_le_asmC hO _) hp hu hkp hT hΓ
        (back.1 env env' hT hΓ m (Int.self_le_toNat m))
        (fun hpp => back.2 hpp env env' hT hΓ m (Int.self_le_toNat m)) hm
      exact ⟨r, (Inox.FMono.asmC_as_iff hO).2 ⟨m, ep⟩⟩
    intro Te Γ ps ps' body body' u henc env env' hT hΓ r hr
    have hc := Inox.FMono.asmD_node_inv hr
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    cases henc with
    | @forall_ _ _ _ _ _ _ ks kb hk hkb hb =>
      have alike := params_alike hB hSo hF.2.2.2 (tys := tys) (tys' := tys') hT.1 hT.2.1 hk
      have inst : ∀ vs vs', Rel O P N K E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs') →
          ∀ (c : Bool) (m : Int),
            ftinstanceA (asmD noGraph O P (g (capture (.Env tys' vars') (.Forall ps' body'))
              ps' body' vs')) noGraph O P m (.Env tys' vars') ps' vs' body' = .Ok c →
            ftinstance noGraph O Ps m (.Env tys vars) ps vs body = .Ok c := by
        intro vs vs' hg c m hm
        simp only [ftinstanceA] at hm ⊢
        split at hm
        · next bs' hbs' =>
          obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by
            rw [← alike.ids, bind_all_len hbs', rel_tuple_len hg])
          obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hg hbs
          rw [alike.ids, hbs''] at hbs'
          cases hbs'
          have back := encodes_back (A := asmC noGraph O Ps) hB hSo hF hA
            (Inox.FMono.asmD_le_asmC hO _)
            (ih (capture (.Env tys' vars') (.Forall ps' body')) ps' body' vs') m.toNat hb rfl
          have hΓ' : ∀ x k, (((param_ids ps).zip ks).lookup x).or (Γ x) = some k →
              ∃ v v', lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v ∧
                lookup_var (env_vars (.Env tys' (append_env bs' vars'))) x = .Ok v' ∧
                Rel O P N K E T0 Ko S k v v' := by
            intro x kx hx
            simp only [env_vars]
            rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
            · exact hl x _ hz
            · obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              obtain ⟨g1, g2⟩ := hn x hz
              exact ⟨u1, u1', by rw [g1]; exact h1, by rw [g2]; exact h2, h3⟩
          have hT' : O.resolve_all (env_types (.Env tys (append_env bs vars))) [Te] = [T0] ∧
              O.resolve_all (env_types (.Env tys' (append_env bs' vars'))) [Te] = [T0] ∧
              TysRel N (env_types (.Env tys (append_env bs vars)))
                (env_types (.Env tys' (append_env bs' vars'))) := by
            simpa [env_types] using hT
          rw [hbs]
          exact operand_back hB hSo hF hA (Inox.FMono.asmD_le_asmC hO _) hb rfl hkb hT' hΓ'
            (back.1 _ _ hT' hΓ' m (Int.self_le_toNat m))
            (fun hp => back.2 hp _ _ hT' hΓ' m (Int.self_le_toNat m)) hm
        · cases hm
        · cases hm
      rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
      · rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        simp only [capture] at hvs
        obtain ⟨vs', hvsS, hr⟩ := alike.back (sort_bindings (trim_vars
          (.Forall ps (.BooleanLiteral true)) [] vars)) _ vs hvs
        have hi := inst vs' vs hr _ _ hm
        refine ⟨false, (Inox.FMono.asmC_false_iff hO).2 ?_⟩
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        exact ⟨vs', hTS.wfc (alike.wfS _ vs'), hvsS, m, hi⟩
      · refine ⟨true, (Inox.FMono.asmC_true_iff hO).2 ?_⟩
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        refine fun vs hvs _ => ?_
        obtain ⟨vs', hvsP, hr⟩ := alike.fwd _ (sort_bindings (trim_vars
          (.Forall ps' (.BooleanLiteral true)) [] vars')) vs (hvs (hTS.wfc (alike.wfS _ vs)))
        obtain ⟨m, hm⟩ := hall vs' (fun _ => by simpa only [capture] using hvsP)
          (fun hp => by rw [← hB.partialP, hpt] at hp; cases hp)
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        exact ⟨m, inst vs vs' hr _ _ hm⟩
    | primOp hp _ _ => cases hp
    | @forallUnused _ _ _ _ _ kb hps hne hnf hkb hb =>
      have hn : ∀ s, T0 ≠ .ADTType s [] := fun s h => hne s (hB.adtK s h).1
      have r1 : O.resolve tys Te = T0 := by
        have := hT.1
        simp only [hO.resolve_all, env_types, List.cons.injEq] at this
        exact this.1
      have r2 : O.resolve tys' Te = T0 := by
        have := hT.2.1
        simp only [hO.resolve_all, env_types, List.cons.injEq] at this
        exact this.1
      obtain ⟨vsS, hvsS⟩ := params_inhab hO Ps hB.elemTyS hn tys r1 ps hps
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))
      obtain ⟨vsP, hvsP⟩ := params_inhab hO P hB.elemTy hn tys' r2 ps hps
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars'))
      have hwS := fun vs => params_inhab_wf hO Ps hB.elemTyS tys r1 ps hps hnf
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars)) vs
      have inst : ∀ vs vs', O.params_have_types Ps (.Env tys (sort_bindings (trim_vars
          (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps = true →
          ∀ (c : Bool) (m : Int),
            ftinstanceA (asmD noGraph O P (g (capture (.Env tys' vars') (.Forall ps body'))
              ps body' vs')) noGraph O P m (.Env tys' vars') ps vs' body' = .Ok c →
            ftinstance noGraph O Ps m (.Env tys vars) ps vs body = .Ok c := by
        intro vs vs' hg c m hm
        obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs
          (by rw [param_ids_length, pht_len hO Ps _ vs ps hg])
        simp only [ftinstanceA] at hm ⊢
        split at hm
        · next bs' hbs' =>
          simp only [hbs]
          have back := encodes_back (A := asmC noGraph O Ps) hB hSo hF hA
            (Inox.FMono.asmD_le_asmC hO _)
            (ih (capture (.Env tys' vars') (.Forall ps body')) ps body' vs') m.toNat hb rfl
          have hΓ' : ∀ x k, (if x ∈ param_ids ps then none else Γ x) = some k →
              ∃ v v', lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v ∧
                lookup_var (env_vars (.Env tys' (append_env bs' vars'))) x = .Ok v' ∧
                Rel O P N K E T0 Ko S k v v' := by
            intro x kx hx
            simp only [env_vars]
            split at hx
            · cases hx
            · next hxn =>
              obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              exact ⟨u1, u1', by rw [lookup_other hbs vars x hxn]; exact h1,
                by rw [lookup_other hbs' vars' x hxn]; exact h2, h3⟩
          have hT' : O.resolve_all (env_types (.Env tys (append_env bs vars))) [Te] = [T0] ∧
              O.resolve_all (env_types (.Env tys' (append_env bs' vars'))) [Te] = [T0] ∧
              TysRel N (env_types (.Env tys (append_env bs' vars)))
                (env_types (.Env tys' (append_env bs' vars'))) := by
            simpa [env_types] using hT
          exact operand_back hB hSo hF hA (Inox.FMono.asmD_le_asmC hO _) hb rfl hkb hT' hΓ'
            (back.1 _ _ hT' hΓ' m (Int.self_le_toNat m))
            (fun hp => back.2 hp _ _ hT' hΓ' m (Int.self_le_toNat m)) hm
        · cases hm
        · cases hm
      rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
      · rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        have hi := inst vsS vs hvsS _ _ hm
        refine ⟨false, (Inox.FMono.asmC_false_iff hO).2 ?_⟩
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        exact ⟨vsS, hTS.wfc (hwS vsS), hvsS, m, hi⟩
      · refine ⟨true, (Inox.FMono.asmC_true_iff hO).2 ?_⟩
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        refine fun vs hvs _ => ?_
        have hvs' := hvs (hTS.wfc (hwS vs))
        obtain ⟨m, hm⟩ := hall vsP (fun _ => by simpa only [capture] using hvsP)
          (fun hp => by rw [← hB.partialP, hpt] at hp; cases hp)
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        exact ⟨m, inst vs vsP hvs' _ _ hm⟩

/-- Where an encoded term without operations of bags evaluates at some fuel, the term of the
input evaluates at that fuel, to a value that relates. -/
theorem encodes_eval_back (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hTS : O.TypingWF Ps) (hpt : partialFns Ps = false)
    {Te : Ty} {Γ : Id → Option Kind}
    {e e' : Expr} {k : Kind} (h : Encodes N S Te Γ e e' k true) {env env' : Env}
    (hT : O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v')
    {fuel : Int} {v' : Value} (hv' : feval noGraph O P fuel env' e' = .Ok v') :
    ∃ v, feval noGraph O Ps fuel env e = .Ok v ∧ Rel O P N K E T0 Ko S k v v' := by
  have hA : AsmFwd (asmC noGraph O Ps) O P N K E T0 Ko S :=
    encodes_asm hB hSo hF (dstar noGraph O Ps)
  have hle : (asmC noGraph O P).Le (asmC noGraph O P) := Asm.Le.refl _
  obtain ⟨v, hv⟩ := (encodes_back hB hSo hF hA hle
    (encodes_asm_back hB hSo hF hTS hpt (dstar noGraph O P)) fuel.toNat h rfl).1 env env' hT hΓ fuel
    (Int.self_le_toNat fuel) v' hv'
  exact ⟨v, hv, fwd_rel hB hSo hF hA hle h rfl hT hΓ hv hv'⟩

/-- An encoded proposition without operations of bags has the truth of the proposition of the
input, where it has one. With `encodes_truth`, both have the same truths. -/
theorem encodes_truth_back (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hTS : O.TypingWF Ps) (hpt : partialFns Ps = false)
    {Te : Ty} {Γ : Id → Option Kind}
    {e e' : Expr} {k : Kind} (h : Encodes N S Te Γ e e' k true)
    (hk : k = .bool ∨ Inox.FMono.propForm e = true) {env env' : Env}
    (hT : O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v')
    {fuel : Int} {r : Bool} (hr : ftruth noGraph O P fuel env' e' = .Ok r) :
    ftruth noGraph O Ps fuel env e = .Ok r := by
  have hA : AsmFwd (asmC noGraph O Ps) O P N K E T0 Ko S :=
    encodes_asm hB hSo hF (dstar noGraph O Ps)
  have hle : (asmC noGraph O P).Le (asmC noGraph O P) := Asm.Le.refl _
  have back := encodes_back hB hSo hF hA hle
    (encodes_asm_back hB hSo hF hTS hpt (dstar noGraph O P)) fuel.toNat h rfl
  exact operand_back hB hSo hF hA hle h rfl hk hT hΓ
    (back.1 env env' hT hΓ fuel (Int.self_le_toNat fuel))
    (fun hp => back.2 hp env env' hT hΓ fuel (Int.self_le_toNat fuel)) hr

end Back

end Inox.Encoded
