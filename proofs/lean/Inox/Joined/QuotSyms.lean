/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.MapFree
public import Inox.Joined.WfTypes
public import Inox.Joined.LamFirstOrder
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The typing symbols of sets, maps and tuples of quotients

The query guards a quantifier over sets, maps or tuples that hold values of quotients by the typing symbol of the
type of its parameter: not every value of the sort of the parameter is what a value of the input is lowered to, as
the values of a quotient are lowered to one member of their class. The graph `typSymsBy` answers the symbols of
`LSig.typSyms` by whether a value of the type of the input is lowered to their argument (`SymHolds`). It answers
with the same value for arguments that are the same SMT value (`graphTy_sym`), where the values of the sort have no maps, and
the quantifiers then hold where those of the input do, as each value that a symbol holds of is lowered from one of
the type of the parameter (`symsUp_of`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)
open Classical

/-! ## Values without maps -/

private theorem forall₂_mem_left'' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .head _, h⟩
    · obtain ⟨y, hy, r⟩ := ih hx; exact ⟨y, .tail _ hy, r⟩

/-- A value of a type without maps has no entries of maps to drop. -/
theorem mapFree_nrm [FunTyping] {D : List Data} {ns : List Id} (hM : MapFreeD D ns) :
    ∀ (n : Nat) (u : Value) (T : Ty), sizeOf u < n → mapFreeIn ns T = true → HasV D u T →
      AllKeysC u ∧ nrm u = u
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, u, T, hs, hT, hu => by
    have hl : ∀ {us : List Value}, (∀ x ∈ us, AllKeysC x ∧ nrm x = x) → AllKeysCl us ∧ nrms us = us := fun h =>
      ⟨allKeysCl_iff.mpr fun x hx => (h x hx).1, by
        rw [nrms_eq_map]; exact (List.map_congr_left fun x hx => (h x hx).2).trans (List.map_id _)⟩
    have hp : IsPrim u = true → AllKeysC u ∧ nrm u = u := fun h =>
      ⟨by (cases u <;> trivial), nrm_prim h⟩
    rcases fragTy_cases (hasV_fragTy hu) with
      rfl | rfl | rfl | ⟨sg, bw, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int hu; exact hp rfl
    · obtain ⟨i, rfl⟩ := hasV_bool hu; exact hp rfl
    · obtain ⟨i, rfl⟩ := hasV_real hu; exact hp rfl
    · obtain ⟨x, rfl, _⟩ := hasV_bv hu; exact hp rfl
    · cases u <;> first | exact hp rfl | (simp only [HasV] at hu)
    · obtain ⟨c, us, d1, i, fs, rfl, hc1, hs1, hus⟩ := hasV_data hu
      obtain ⟨h1, h2⟩ := hl (us := us) fun x hx => by
        obtain ⟨U, hU, hxU⟩ := forall₂_mem_left'' hus hx
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
        refine mapFree_nrm hM n x _ (by
          have := List.sizeOf_lt_of_mem hx
          simp only [Value.ADTV.sizeOf_spec] at hs
          omega) ?_ hxU
        exact hM d1 (findCtor_spec hc1).1 (hs1 ▸ List.contains_iff_mem.mp hT) (_, fs)
          (List.mem_of_getElem? (findCtor_spec hc1).2) f hf
      exact ⟨h1, by rw [nrm, h2]⟩
    · obtain ⟨B1, us, rfl, -, -, hus⟩ := hasV_set hu
      obtain ⟨h1, h2⟩ := hl (us := us) fun x hx => mapFree_nrm hM n x A (by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hs
        omega) hT (hus x hx)
      exact ⟨h1, by rw [nrm, h2]⟩
    · simp [mapFreeIn] at hT
    · simp [mapFreeIn] at hT
    · obtain ⟨us, rfl, hus⟩ := hasV_tuple hu
      obtain ⟨h1, h2⟩ := hl (us := us) fun x hx => by
        obtain ⟨U, hU, hxU⟩ := forall₂_mem_left'' hus hx
        exact mapFree_nrm hM n x U (by
          have := List.sizeOf_lt_of_mem hx
          simp only [Value.TupleV.sizeOf_spec] at hs
          omega) (mapFreesIn_iff.mp hT U hU) hxU
      exact ⟨h1, by rw [nrm, h2]⟩

/-- No two of the types are the same. -/
def distinctTys : List Ty → Bool
  | [] => true
  | T :: Ts => Ts.all (!Inox.tyBeq T ·) && distinctTys Ts

theorem distinctTys_nodup : ∀ {Ts : List Ty}, distinctTys Ts = true → Ts.Nodup
  | [], _ => List.nodup_nil
  | T :: Ts, h => by
    simp only [distinctTys, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, distinctTys_nodup h.2⟩
    have := h.1 _ hm
    rw [Inox.tyBeq_refl] at this
    cases this

/-- A value is lowered to each value of a type without maps that is the SMT value of one that it is lowered to. -/
theorem vk_right_mapFree [FunTyping] {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns) {K : CMap} {C : Codes}
    {CT : DCodes} {k : LK} {x a b : Value} {T : Ty} (hT : mapFreeIn ns T = true) (ha : HasV D a T) (hb : HasV D b T)
    (h : VK K C k x a CT) (he : trV D a = trV D b) : VK K C k x b CT := by
  obtain ⟨h1, h2⟩ := mapFree_nrm hM _ b T (Nat.lt_succ_self _) hT hb
  have := vk_nrm h (canonD_of_trV hD hM _ a a b T (Nat.lt_succ_self _) hT ha hb rfl he) (keysK_allKeysC k b h1)
  rwa [h2] at this

/-! ## The answers to the typing symbols -/

section
variable (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)

/-- A value of the type `T` of the input, of the kind `k`, is lowered to `w`. -/
def SymHolds (T : Ty) (k : LK) (w : Value) : Prop :=
  ∃ v, (∀ E, env_types E = [] → O.has_type Ps E v T = true) ∧ Has S.kinds Cd k v ∧ VK S.cmap C k v w CT

/-- The answer to the typing symbol of the type `T` of the input, of values of the kind `k`. -/
noncomputable def symG (T : Ty) (k : LK) : List Value → Result Value
  | [w] => .Ok (.BoolV (decide (SymHolds O Ps S C Cd CT T k w)))
  | _ => .Stuck

/-- The graph that answers the typing symbols `ss` by whether a value of their type is lowered to their argument, and
the other functions as `G`. -/
noncomputable def typSymsBy (ss : List (Ty × LK × Id × Ty)) (G : Graph) : Graph where
  call g := match ss.find? (·.2.2.1 == g) with
    | some (T, k, _, _) => some (symG O Ps S C Cd CT T k)
    | none => G g
  app := G.app
  sel := G.sel

end

section
variable {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes} {G : Graph}
  {ss : List (Ty × LK × Id × Ty)}

instance [h : G.Unfolds] : (typSymsBy O Ps S C Cd CT ss G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance [h : G.Reads] : (typSymsBy O Ps S C Cd CT ss G).Reads := ⟨h.sel⟩

theorem typSymsBy_none {g : Id} (h : ∀ e ∈ ss, e.2.2.1 ≠ g) : typSymsBy O Ps S C Cd CT ss G g = G g := by
  show (match ss.find? (·.2.2.1 == g) with | some (T, k, _, _) => _ | none => G g) = G g
  rw [List.find?_eq_none.mpr fun e he => by simpa using h e he]

theorem typSymsBy_mem (hn : (ss.map (·.2.2.1)).Nodup) {T : Ty} {k : LK} {g : Id} {A : Ty} (h : (T, k, g, A) ∈ ss) :
    typSymsBy O Ps S C Cd CT ss G g = some (symG O Ps S C Cd CT T k) := by
  show (match ss.find? (·.2.2.1 == g) with | some (T, k, _, _) => _ | none => G g) = _
  cases hf : ss.find? (·.2.2.1 == g) with
  | none => exact absurd (List.find?_eq_none.mp hf _ h) (by simp)
  | some e =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : e.2.2.1 = g := by simpa using List.find?_some hf
    obtain rfl := List.inj_on_of_nodup_map hn h1 h h2
    rfl

/-- The answers to a typing symbol whose argument is of a type without maps are Booleans, the same for arguments that
are the same SMT value. -/
theorem graphTy_sym [FunTyping] {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns) {s : Sig} {T A : Ty} {k : LK}
    (hG : G s.name = some (symG O Ps S C Cd CT T k)) (hp : s.params.map Prod.snd = [A]) (hr : s.ret = .BooleanType)
    (hA : mapFreeIn ns A = true) : GraphTy G D s := by
  refine ⟨_, hG, ?_⟩
  rw [hp, hr]
  intro vs v hvs hv
  match vs, hvs with
  | [w], .cons hw .nil =>
    simp only [symG, Result.Ok.injEq] at hv
    subst hv
    refine ⟨trivial, fun vs' v' hvs' heq hv' => ?_⟩
    match vs', hvs' with
    | [w'], .cons hw' .nil =>
      simp only [symG, Result.Ok.injEq] at hv'
      subst hv'
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      have h : SymHolds O Ps S C Cd CT T k w ↔ SymHolds O Ps S C Cd CT T k w' :=
        ⟨fun ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, vk_right_mapFree hD hM hA hw hw' h3 heq⟩,
          fun ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, vk_right_mapFree hD hM hA hw' hw h3 heq.symm⟩⟩
      simp only [h]

end

/-! ## The types of the arguments of the symbols -/

/-- The type is made of types of `keptTy`, of sorts of `qd` without type arguments, and of tuples, sets, bags and maps
of such types, `n` deep. -/
def symArgTy (qd : Id → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .ADTType s [] => qd s
    | .SetType A | .BagType A => symArgTy qd n A
    | .MapType A B => symArgTy qd n A && symArgTy qd n B
    | .TupleType Ts => Ts.all (symArgTy qd n)
    | T => keptTy T

section
variable {O : Oracle} {P : Program} {qd : Id → Bool}

/-- The typing of values at types of `symArgTy` is well-founded where it is at the sorts of `qd`. -/
theorem wf_symArgTy (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) :
    ∀ (n : Nat) (T : Ty), symArgTy qd n T = true → ∀ env v, O.WF (.has_type P env v T)
  | 0, _, h, _, _ => by cases h
  | n + 1, T, h, env, v => by
    have ih := wf_symArgTy hQW n
    unfold symArgTy at h
    split at h
    · exact hQW _ h env v
    · cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
      rename_i b xs
      have hw := wf_all_of (vs := xs) (env := env) fun w _ => ih _ h env w
      exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]; rw [hw.agree hqa Oracle.consistent_detAnswer]
    · cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
      rename_i b xs
      have hw := wf_bag_of (xs := xs) (env := env) fun w _ _ => ih _ h env w
      exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]; rw [hw.agree hqa Oracle.consistent_detAnswer]
    · simp only [Bool.and_eq_true] at h
      cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
      rename_i a b xs d
      have hd := ih _ h.2 env d
      have hw := wf_map_of (xs := xs) (env := env) fun x y _ => ⟨ih _ h.1 env x, ih _ h.2 env y⟩
      exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]
        rw [hw.agree hqa Oracle.consistent_detAnswer, hd.agree hqa Oracle.consistent_detAnswer]
    · have h := List.all_eq_true.mp h
      cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
      rename_i xs
      have hw := wf_have_types_of (vs := xs) (env := env) fun w _ U hU => ih U (h U hU) env w
      exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]; rw [hw.agree hqa Oracle.consistent_detAnswer]
    · exact Oracle.WF.intro fun qa _ => by rw [rhs_kept qa h, rhs_kept _ h]

mutual
theorem symArgTy_closed : ∀ {n : Nat} {T : Ty}, symArgTy qd n T = true → Inox.Local.tyClosed T = true
  | 0, _, h => by cases h
  | n + 1, T, h => by
    cases T with
    | ADTType s Ts => cases Ts <;> simp_all [symArgTy, keptTy, Inox.Local.tyClosed]
    | SetType A => exact symArgTy_closed (n := n) (T := A) (by simpa only [symArgTy] using h)
    | BagType A => exact symArgTy_closed (n := n) (T := A) (by simpa only [symArgTy] using h)
    | MapType A B =>
      have h := Bool.and_eq_true_iff.mp h
      simp [Inox.Local.tyClosed, symArgTy_closed h.1, symArgTy_closed h.2]
    | TupleType Ts => exact symArgTys_closed (n := n) h
    | _ => first | rfl | cases h
theorem symArgTys_closed : ∀ {n : Nat} {Ts : List Ty}, Ts.all (symArgTy qd n) = true → Inox.Local.tysClosed Ts = true
  | _, [], _ => rfl
  | n, T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [Inox.Local.tysClosed, symArgTy_closed h.1, symArgTys_closed h.2]
end

/-- The values that the program types at a type of `symArgTy`, with the types that they hold. -/
theorem symArgTy_inv (hO : O.Sound) (hTP : O.TypingWF P) {n : Nat} {T : Ty} {v : Value} {E : Env}
    (h : symArgTy qd (n + 1) T = true) (ht : O.has_type P E v T = true) :
    (∃ s c ts xs, T = .ADTType s [] ∧ v = .ADTV c ts xs) ∨
      (∃ A b xs, T = .SetType A ∧ v = .SetV b xs ∧ erase b = A) ∨
      (∃ A b xs, T = .BagType A ∧ v = .BagV b xs ∧ erase b = A) ∨
      (∃ A B a b xs d, T = .MapType A B ∧ v = .MapV a b xs d ∧ erase a = A ∧ erase b = B) ∨
      (∃ Ts vs, T = .TupleType Ts ∧ v = .TupleV vs ∧ Ts.all (symArgTy qd n) = true ∧
        List.Forall₂ (fun v T => O.has_type P E v T = true) vs Ts) ∨ WitV.WitV0 v T := by
  have hres : ∀ {T : Ty}, symArgTy qd n T = true → erase (O.resolve (env_types E) T) = T :=
    fun h => by rw [Inox.Local.resolve_closed hO _ (symArgTy_closed h), Inox.Local.erase_closed (symArgTy_closed h)]
  unfold symArgTy at h
  split at h
  · exact .inl ⟨_, by
      obtain ⟨c, ts, xs, rfl⟩ := (sort_unique hO hTP ht ht).1
      exact ⟨c, ts, xs, rfl, rfl⟩⟩
  · obtain ⟨b, xs, rfl, hb, -⟩ := (has_type_set hO hTP).mp ht
    exact .inr (.inl ⟨_, b, xs, rfl, rfl, hb.trans (hres h)⟩)
  · obtain ⟨b, xs, rfl, hb, -⟩ := (has_type_bag hO hTP).mp ht
    exact .inr (.inr (.inl ⟨_, b, xs, rfl, rfl, hb.trans (hres h)⟩))
  · obtain ⟨a, b, xs, d, rfl, ha, hb, -⟩ := (has_type_map hO hTP).mp ht
    have h := Bool.and_eq_true_iff.mp h
    exact .inr (.inr (.inr (.inl ⟨_, _, a, b, xs, d, rfl, rfl, ha.trans (hres h.1), hb.trans (hres h.2)⟩)))
  · obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTP).mp ht
    exact .inr (.inr (.inr (.inr (.inl ⟨_, vs, rfl, rfl, h, hvs⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (witV0_of_has hO h ht)))))

theorem witV0_unique {v : Value} {A B : Ty} (h1 : WitV.WitV0 v A) (h2 : WitV.WitV0 v B) : A = B := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  cases A <;> simp only [keptTy, Bool.false_eq_true] at a1 <;> cases v <;>
    simp only [prim_has_type, Bool.false_eq_true] at a2 <;>
    cases B <;> simp only [keptTy, Bool.false_eq_true] at b1 <;>
    simp only [prim_has_type, Bool.false_eq_true] at b2 <;> try rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at a2 b2
  grind

mutual
/-- A value that the program types at two types of `symArgTy` is of one. -/
theorem symArgTy_unique (hO : O.Sound) (hTP : O.TypingWF P) : ∀ (n m : Nat) {A B : Ty} {v : Value} {E E' : Env},
    symArgTy qd n A = true → symArgTy qd m B = true → O.has_type P E v A = true → O.has_type P E' v B = true → A = B
  | 0, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, 0, _, _, _, _, _, _, h, _, _ => by cases h
  | n + 1, m + 1, A, B, v, E, E', hA, hB, h1, h2 => by
    have hW : ∀ {v : Value} {T : Ty}, WitV.WitV0 v T → IsPrim v = true := fun h => witV0_prim h
    rcases symArgTy_inv hO hTP hA h1 with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ |
        ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, a1, a2⟩ | a <;>
      rcases symArgTy_inv hO hTP hB h2 with ⟨_, _, _, _, rfl, hv⟩ | ⟨_, _, _, rfl, hv, rfl⟩ | ⟨_, _, _, rfl, hv, rfl⟩ |
        ⟨_, _, _, _, _, _, rfl, hv, rfl, rfl⟩ | ⟨_, _, rfl, hv, b1, b2⟩ | b <;>
      first
        | exact witV0_unique a b
        | (cases hv; done)
        | (subst hv; exact absurd (hW a) (by simp [IsPrim]))
        | exact absurd (hW b) (by simp [IsPrim])
        | (cases hv; rfl)
        | rw [(sort_unique hO hTP h1 h2).2]
        | (cases hv; rw [symArgTys_unique hO hTP n m a1 b1 a2 b2])
theorem symArgTys_unique (hO : O.Sound) (hTP : O.TypingWF P) : ∀ (n m : Nat) {As Bs : List Ty} {vs : List Value} {E E' : Env},
    As.all (symArgTy qd n) = true → Bs.all (symArgTy qd m) = true →
    List.Forall₂ (fun v T => O.has_type P E v T = true) vs As →
    List.Forall₂ (fun v T => O.has_type P E' v T = true) vs Bs → As = Bs
  | _, _, [], [], [], _, _, _, _, _, _ => rfl
  | _, _, [], _ :: _, _, _, _, _, _, h1, h2 => by cases h1; cases h2
  | _, _, _ :: _, [], _, _, _, _, _, h1, h2 => by cases h2; cases h1
  | n, m, A :: As, B :: Bs, v :: vs, E, E', hA, hB, .cons h1 r1, .cons h2 r2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hA hB
    rw [symArgTy_unique hO hTP n m hA.1 hB.1 h1 h2, symArgTys_unique hO hTP n m hA.2 hB.2 r1 r2]
end

/-- A tuple of primitive values that the program types at a type of `symArgTy` is of one of `tupKinds`. -/
theorem symArgTy_prims (hO : O.Sound) (hTP : O.TypingWF P) {n : Nat} : ∀ {Ts : List Ty} {vs : List Value} {E : Env},
    Ts.all (symArgTy qd n) = true → List.Forall₂ (fun v T => O.has_type P E v T = true) vs Ts →
      (∀ v ∈ vs, IsPrim v = true) → (tupKinds Ts).isSome = true
  | [], [], _, _, _, _ => rfl
  | T :: Ts, v :: vs, E, h, .cons h1 r, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := symArgTy_prims hO hTP h.2 r fun v hv => hp v (.tail _ hv)
    have hv := hp v (.head _)
    have hk : (witKind T).isSome = true := by
      cases n with
      | zero => cases h.1
      | succ n =>
        rcases symArgTy_inv hO hTP h.1 h1 with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, a1, a2⟩ | a
        all_goals first
          | exact witKind_isSome.trans a.1
          | (exact absurd hv (by simp [IsPrim]))
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp ih
    simp [tupKinds, hk, hks]

end

/-! ## The values of the input that the symbols hold of -/

section
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}

/-- The symbols of `S.typSyms` are of types of `symArgTy`, each of its own, and the graph answers them. -/
def SymsOk (G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (qd : Id → Bool) :
    Prop :=
  (∀ e ∈ S.typSyms, symArgTy qd 100 e.2.2.2 = true) ∧ (S.typSyms.map (·.2.2.2)).Nodup ∧
    ∀ T k g A, (T, k, g, A) ∈ S.typSyms → G g = some (symG O Ps S C Cd CT T k)

/-- **Each value that a typing symbol holds of is lowered from one of the type of the symbol**: the values of the
input that `up` gives for the sorts of datatypes give some for the sorts of the symbols too. -/
theorem typSymsUp_of (hO : O.Sound) (hTP : O.TypingWF P) {qd : Id → Bool}
    (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) (hS : SymsOk G O Ps S C Cd CT qd)
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpPairs O Ps P S C Cd CT up M)
    (hT : TypFnsUp G O Ps P S C Cd CT up) :
    ∃ up, UpPairs O Ps P S C Cd CT up M ∧ TypFnsUp G O Ps P S C Cd CT up ∧ TypSymsUp G O Ps P S C Cd CT up := by
  obtain ⟨hc, hn, hg⟩ := hS
  -- the symbol that a value is of, and the value that it is lowered from
  let Q := fun (v' v : Value) => ∃ T k g A E', (T, k, g, A) ∈ S.typSyms ∧ symSort A = true ∧
    O.has_type P E' v' A = true ∧ (∀ E, env_types E = [] → O.has_type Ps E v T = true) ∧ Has S.kinds Cd k v ∧
      VK S.cmap C k v v' CT
  let up' := fun v' => if h : ∃ v, Q v' v then h.choose else up v'
  have hno : ∀ {v'}, (¬ ∃ v, Q v' v) → up' v' = up v' := fun h => dite_eq_right h
  have hADT : ∀ {v' E s}, O.has_type P E v' (.ADTType s []) = true → up' v' = up v' := fun ht => by
    refine hno ?_
    rintro ⟨v, T, k, g, A, E', hm, hs, hA, -⟩
    obtain ⟨_, _, _, rfl⟩ := (sort_unique hO hTP ht ht).1
    have := symArgTy_inv hO hTP (hc _ hm) hA
    cases A <;> simp [symSort] at hs <;> simp [WitV.WitV0, keptTy] at this
  refine ⟨up', ⟨fun v hv => ?_, fun vs hvs => ?_, fun v' s Ts s' E E' hm hE ht => ?_⟩,
    ⟨fun v' T g s' E tenv => hT.total v' T g s' E tenv, fun v' T g s' E E' hm hE ht hc => ?_⟩, fun e he => wf_symArgTy hQW _ _ (hc e he),
    fun v' T k g A E tenv hm _ => ⟨decide (SymHolds O Ps S C Cd CT T k v'), 1, fun f hf => ?_⟩, fun v' T k g A E E' hm hs hE ht => ?_⟩
  · rw [hno, hU.prim v hv]
    rintro ⟨x, T, k, g, A, E', hm, hs, hA, -⟩
    have := symArgTy_inv hO hTP (hc _ hm) hA
    cases A <;> simp [symSort] at hs <;> simp [WitV.WitV0, keptTy] at this
    all_goals cases v <;> simp [IsPrim] at hv <;> simp at this
  · rw [hno, hU.tuple vs hvs]
    rintro ⟨x, T, k, g, A, E', hm, hs, hA, -⟩
    have h := symArgTy_inv hO hTP (hc _ hm) hA
    cases A <;> simp [symSort] at hs <;> simp [WitV.WitV0, keptTy] at h
    have := symArgTy_prims hO hTP (by simpa using h.1) h.2 hvs
    rw [hs] at this; cases this
  · rw [hADT ht]; exact hU.data v' s Ts s' E E' hm hE ht
  · rw [hADT ht]; exact hT.guarded v' T g s' E E' hm hE ht hc
  · rw [fcall_graph (hg _ _ _ _ hm) (by omega)]; rfl
  · rintro ⟨f, tenv, hf⟩
    have h0 : ¬ f ≤ 0 := fun h => by rw [fcallA, dite_eq_left h] at hf; cases hf
    rw [fcall_graph (hg _ _ _ _ hm) h0] at hf
    simp only [symG, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq] at hf
    obtain ⟨v, h1, h2, h3⟩ := hf
    have hq : ∃ v, Q v' v := ⟨v, T, k, g, A, E', hm, hs, ht, h1, h2, h3⟩
    obtain ⟨T1, k1, g1, A1, E1, hm1, hs1, ht1, r1, r2, r3⟩ := hq.choose_spec
    have hA := symArgTy_unique hO hTP 100 100 (hc _ hm1) (hc _ hm) ht1 ht
    cases List.inj_on_of_nodup_map hn hm1 hm hA
    rw [show up' v' = hq.choose from dite_eq_left hq]
    exact ⟨r1 E hE, r2, r3⟩

/-- The components of a tuple are lowered to those of what it is lowered to. -/
theorem tuple_nth {K : CMap} {T : Id → List Ty → Option (Id × List LK)} : ∀ {ks : List LK} {vs vs' : List Value},
    Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT → ∀ {i : Int} {k : LK} {v : Value}, 1 ≤ i →
      ks[(i - 1).toNat]? = some k → nth vs i = .Ok v → ∃ w, nth vs' i = .Ok w ∧ Has T Cd k v ∧ VK K C k v w CT
  | [], _, _, _, _, i, k, v, _, hk, _ => by simp at hk
  | k0 :: ks, [], _, _, h, _, _, _, _, _, _ => by simp [VKs] at h
  | k0 :: ks, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [VKs] at h
  | k0 :: ks, v0 :: vs, v0' :: vs', .tupleCons hh hr, h, i, k, v, hi, hk, hv => by
    simp only [VKs] at h
    unfold nth at hv ⊢
    by_cases h1 : i = 1
    · subst h1
      simp only [Int.sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [dite_true, Result.Ok.injEq] at hv
      subst hv
      exact ⟨v0', by simp, hh, h.1⟩
    · obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 2 := ⟨(i - 2).toNat, by omega⟩
      rw [dite_eq_right h1, show (n : Int) + 2 - 1 = n + 1 by omega] at hv
      rw [dite_eq_right h1, show (n : Int) + 2 - 1 = n + 1 by omega]
      refine tuple_nth hr h.2 (by omega) ?_ hv
      rw [show ((n : Int) + 2 - 1).toNat = n + 1 by omega, List.getElem?_cons_succ] at hk
      rwa [show ((n : Int) + 1 - 1).toNat = n by omega]

/-- A typing symbol holds of what the values of its type are lowered to. -/
theorem symG_true {T : Ty} {k : LK} {g : Id} (hG : G g = some (symG O Ps S C Cd CT T k)) {v w : Value}
    (h1 : ∀ E, env_types E = [] → O.has_type Ps E v T = true) (h2 : Has S.kinds Cd k v) (h3 : VK S.cmap C k v w CT)
    {m : Int} (hm : 1 ≤ m) (tenv : List TypeBinding) : fcall G O P m g [] tenv [w] = .Ok (.BoolV true) := by
  rw [fcall_graph hG (by omega)]
  simp only [symG, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
  exact ⟨v, h1, h2, h3⟩

end

end Inox.Joined
