/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Build
public import Inox.Joined.LinkModel
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.Proofs.Canonical.Maps
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# What a typing symbol says of its term where it holds

The query calls typing symbols on terms: where such a call is true, the term holds the lowering of a
value of the type of the symbol. `symRefs` gives these typings of the terms, each unless the call is
false, for the steps and the clauses of `Inox.TypedTerms.Clauses` to follow: the value is of the
refinements of the type, its parts are of the types of the parts, and function values that are applied
to the term may give results of the types of their results.

The symbol says that a value of the same SMT value as that of the term is the lowering of a value of
the type (`typingGS_true`). For the datatypes of integers, Booleans and such datatypes, it is then the
value that the query gives the term (`vk_of_trV`). For the scalars and for the sets, maps and tuples of
them, that lowering is itself a value of the type of the query (`hasV_of_vk`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined
open Inox.Encoded (IsPrim)

/-- The type of the query is that of the integers, that of the Booleans or a datatype of `N`. -/
def symField (N : List Id) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s [] => N.contains s
  | _ => false

/-- The fields of the constructors of the datatype `s`, not one of tuples, are of `symField N`, and
the constructors are of `F`. -/
def symData (F : Id → Bool) (D : List Data) (N : List Id) (s : Id) : Bool :=
  match findData D s with
  | some d => !d.tuple && d.ctors.all fun c => F c.1 && c.2.all fun f => symField N f.2
  | none => false

/-- The datatypes of `N` that remain where those that `symData` doesn't hold of are left out, at
most `n` times. -/
def symDataOf (F : Id → Bool) (D : List Data) : Nat → List Id → List Id
  | 0, N => N
  | n + 1, N =>
    let N' := N.filter (symData F D N)
    if N'.length == N.length then N else symDataOf F D n N'

/-- The datatypes of integers, Booleans and such datatypes. -/
def symDatas (F : Id → Bool) (D : List Data) : List Id := symDataOf F D (D.length + 1) (D.map (·.name))

/-- The type `T` of the input is the scalar type `B` without its refinements. -/
def scalTy : Ty → Ty → Bool
  | .RefinementType _ T _, B => scalTy T B
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .StringType, .StringType
  | .RealType, .RealType => true
  | .BVType s w, .BVType s' w' => s == s' && w == w'
  | _, _ => false

/-- Primitive values of the kind are lowered to themselves. -/
def scalK (k : LK) : Bool := k.primLike || match k with
  | .any => true
  | _ => false

/-- The values of the scalar type `T` of the input are lowered at the kind `k` to their codes or their
bits, which are of the type `B` of the query. -/
def codeTy : LK → Ty → Ty → Bool
  | k, .RefinementType _ T _, B => codeTy k T B
  | .sbv w, .BVType true w1, .BVType false w2 => decide (w1 = w) && decide (w2 = w)
  | .char, .CharType, .BVType false w => decide (w = 16)
  | .unit, .UnitType, .TupleType [] => true
  | .fp e s, .FPType e' s', .BVType false w => decide (e' = e) && decide (s' = s) && decide (w = e + s)
  | .rm, .RoundingModeType, .BVType false w => decide (w = 3)
  | _, _, _ => false

/-- The keys of maps of the type `A` of the query, at the kind `k`: scalars, whose SMT values tell
them apart. -/
def symKey : LK → Ty → Bool
  | .int, .IntegerType | .bool, .BooleanType | .real, .RealType | .str, .StringType => true
  | _, _ => false

mutual
/-- The type `T` of the input is `B` without its refinements, and one of scalars, of sets or maps of
scalars, or of tuples or dependent pairs of such types, at the kind `k`: a value of `T` of a lowering `w'` at the kind
`k` also has a lowering that is a value of `B` of the SMT value of `w'` (`hasV_of_vk`). -/
def collTy : LK → Ty → Ty → Bool
  | k, .RefinementType _ T _, B => collTy k T B
  | .mset _ e, .SetType T, .SetType B => scalK e && scalTy T B
  | .mmap K _ a b, .MapType T U, .MapType A B =>
    (K.all (fun K => !countless K) || countless A) && symKey a A && scalK b && scalTy T A && scalTy U B
  | .any, .TupleType Ts, .TupleType Bs => collTys (List.replicate Ts.length .any) Ts Bs
  | .tuple ks, .TupleType Ts, .TupleType Bs => collTys ks Ts Bs
  | .any, .SigmaType ps U, .TupleType Bs =>
    collPs (fun k B => collTy k U B) (List.replicate (ps.length + 1) .any) ps Bs
  | .tuple ks, .SigmaType ps U, .TupleType Bs => collPs (fun k B => collTy k U B) ks ps Bs
  | k, T, B => scalK k && scalTy T B || codeTy k T B
/-- `collTy`, position by position. -/
def collTys : List LK → List Ty → List Ty → Bool
  | [], [], [] => true
  | k :: ks, T :: Ts, B :: Bs => collTy k T B && collTys ks Ts Bs
  | _, _, _ => false
/-- `collTy` of the components of a dependent pair, where `f` is that of the last one. -/
def collPs (f : LK → Ty → Bool) : List LK → List Param → List Ty → Bool
  | [k], [], [B] => f k B
  | k :: ks, .Param _ T :: ps, B :: Bs => collTy k T B && collPs f ks ps Bs
  | _, _, _ => false
end

/-- The kind at which the lowerings of values of the type `T` of the input, at the kind `k`, have the
values of the type `B` of the query of their SMT values: that of any value, where the values of `B` are
determined by their SMT values among these lowerings, or `k`. The type `T` isn't one of function
values. -/
def symKind (N : List Id) (k : LK) (T B : Ty) : Option LK :=
  if isFnTy T then none
  else if symField N B && kindLe k .any then some .any
  else if collTy k T B && k.noFn then some k else none

/-- The typing of the term of the call `t` of the typing symbol `g` of the type `T` at the kind `k`, where
the variables of `ctx` have the values of their terms: unless the call is false or the term has no value
of the type of the parameter. -/
def symRef (c : BuildSig) (N : List Id) (g : Id) (k : LK) (T : Ty) (ctx : List CVar) (t : SmtTerm) :
    Option (List SmtTerm × TRef) :=
  match t, c.sigs.find? (fun s => s.name == g) with
  | .Apply h z, some s => match s.params.map Prod.snd with
    | [B] =>
      if decide (h = .UConst (nm s.name) (s.toDef c.data).ty) && !s.prop then
        (c.vals B z).bind fun V => (symKind N k T B).map fun k' =>
          (V ++ [.not (.Apply h z)], ⟨[], ctx, z, k', T, B⟩)
      else none
    | _ => none
  | _, _ => none

/-- The typings of the terms of the calls `cs` of the typing symbol `g` of the type `T` at the kind `k`
(`symRef`), whose variables are those of `ctx`. -/
def symRefsIn (c : BuildSig) (cs : List SmtTerm) (g : Id) (k : LK) (T : Ty) (ctx : List CVar) :
    List (List SmtTerm × TRef) :=
  let N := symDatas c.names.anyF c.data
  if N.all (symData c.names.anyF c.data N) then cs.filterMap (symRef c N g k T ctx) else []

/-- The typings of the terms of the calls `cs` of typing symbols of closed types (`symRef`). -/
def symRefs (c : BuildSig) (cs : List SmtTerm) : List (List SmtTerm × TRef) :=
  let N := symDatas c.names.anyF c.data
  if N.all (symData c.names.anyF c.data N) then
    cs.filterMap fun t => (c.tys.map (·.1)).findSome? fun g =>
      (c.tys.find? (·.1 == g)).bind fun (_, k, T) => symRef c N g k T [] t
  else []

/-- The arguments of a constructor of SMT-LIB are those of its value. -/
theorem applyVs_ctor_inj {s s' : native_String} {dd dd' : SmtDatatypeDecl} {i i' : Nat} :
    ∀ (as bs : List SmtValue), applyVs (.DtCons s dd i) as = applyVs (.DtCons s' dd' i') bs →
      as = bs := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro bs h
    rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
    · rfl
    · rw [List.concat_eq_append, applyVs_snoc] at h; cases h
  | append_singleton as a ih =>
    intro bs h
    rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
    · rw [applyVs_snoc] at h; cases h
    · rw [List.concat_eq_append, applyVs_snoc, applyVs_snoc] at h
      injection h with h1 h2
      rw [ih bs' h1, h2, List.concat_eq_append]

section Sound
variable [FunTyping] {D : List Data} {K : CMap} {C : Codes} {CT CT' : DCodes}

/-- The values of the SMT values of the constructors of a datatype that isn't one of tuples are its
constructions. -/
theorem trV_eq_ctor {D : List Data} (hD : DataOk D) {d : Data} (hdm : d ∈ D) (htup : d.tuple = false)
    {c : Id} {i : Nat} {fs : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs)) {vs : List Value}
    {w' : Value} (h : trV D w' = applyVs (.DtCons (nm d.name) d.decl i) (vs.map (trV D))) :
    ∃ tps' vs', w' = .ADTV c tps' vs' ∧ vs'.map (trV D) = vs.map (trV D) := by
  have hh := congrArg __smtx_apply_head_value h
  rw [head_applyVs] at hh
  cases w' with
  | ADTV c' tps' vs' =>
    cases hf : findCtor D c' with
    | none => simp [trV, hf, __smtx_apply_head_value] at hh
    | some q =>
      obtain ⟨d', i', fs'⟩ := q
      have h' := h
      simp only [trV, hf, trVs_eq] at h' hh
      rw [head_applyVs] at hh
      simp only [__smtx_apply_head_value, SmtValue.DtCons.injEq] at hh
      obtain ⟨hn, -, rfl⟩ := hh
      have hd := data_eq_of_name hD.nodup (findCtor_spec hf).1 hdm (nm_inj hn)
      subst hd
      have e := (findCtor_spec hf).2.symm.trans (findCtor_spec hc).2
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact ⟨tps', vs', rfl, applyVs_ctor_inj _ _ h'⟩
  | TupleV vs' =>
    exfalso
    cases hf : findTuple D ((trVl D vs').map __smtx_typeof_value) with
    | none => simp [trV, hf, __smtx_apply_head_value] at hh
    | some d' =>
      simp only [trV, hf, trVs_eq] at hh
      rw [head_applyVs] at hh
      simp only [__smtx_apply_head_value, SmtValue.DtCons.injEq] at hh
      have hs := findTuple_spec hf
      have hd := data_eq_of_name hD.nodup hs.1 hdm (nm_inj hh.1)
      subst hd
      simp [tupSorts, htup] at hs
  | _ => simp [trV, __smtx_apply_head_value] at hh

/-- What a value of any kind is lowered to that has the SMT value of a primitive value. -/
theorem any_of_trV {v w' w : Value} (hw : (∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b)
    (hr : Own.VK K C .any v w' CT) (h : trV D w' = trV D w) : w' = w := by
  have hh := congrArg __smtx_apply_head_value h
  have hclo : ∀ ps b e, w' ≠ .ClosureV ps b e := by
    rintro ps b e rfl
    cases Own.vk_any.mp hr with
    | prim hp => simp [IsPrim] at hp
    | @kind k _ _ hk _ hr =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp hr
      all_goals cases v <;> exact hr.elim
  rcases hw with ⟨i, rfl⟩ | ⟨b, rfl⟩ <;> cases w' <;> first
    | exact absurd rfl (hclo _ _ _)
    | (simp [trV] at h; done)
    | (simp only [trV, SmtValue.Numeral.injEq, SmtValue.Boolean.injEq] at h; subst h; rfl)
    | (simp only [trV] at hh
       split at hh <;> simp [trVs_eq, head_applyVs, __smtx_apply_head_value] at hh)

omit [FunTyping] in
mutual
/-- A kind like one of any values is one of any values. -/
theorem like_any : ∀ {k k' : LK}, k.like k' = true → Lowered.Sub k .any = true → Lowered.Sub k' .any = true
  | .tuple ks, k', h, hs => by
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at h
    simp only [Lowered.Sub] at hs ⊢
    exact likes_any h hs
  | .mset _ _, k', h, hs | .mmap _ _ _ _, k', h, hs => by
    have ht := like_tabFree h (by simpa only [Lowered.Sub] using hs)
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at h
    simpa only [Lowered.Sub] using ht
  | .fn _ _, _, _, hs | .tupd _ _, _, _, hs => by simp [Lowered.Sub] at hs
  | .int, k', h, hs | .prim, k', h, hs | .any, k', h, hs | .data _, k', h, hs | .code _, k', h, hs
  | .wrap _, k', h, hs | .bool, k', h, hs | .bv _ _, k', h, hs | .char, k', h, hs | .real, k', h, hs
  | .unit, k', h, hs | .sbv _, k', h, hs | .fp _ _, k', h, hs | .rm, k', h, hs | .str, k', h, hs => by
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at h
    exact hs
/-- `like_any` of lists. -/
theorem likes_any : ∀ {ks ks' : List LK}, LK.likes ks ks' = true → SubAny ks = true →
    SubAny ks' = true
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, h, hs => by
    simp only [LK.likes, Bool.and_eq_true] at h
    simp only [SubAny, Bool.and_eq_true] at hs ⊢
    exact ⟨like_any h.1 hs.1, likes_any h.2 hs.2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [LK.likes] at h
end

omit [FunTyping] in
/-- What the kind of any value lowers a tuple to. -/
theorem own_any_tuple_inv {vs : List Value} {t : Value} (h : Own.VK K C .any (.TupleV vs) t CT) :
    ∃ vs', t = .TupleV vs' ∧ Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) vs vs' := by
  cases Own.vk_any.mp h with
  | prim hp => simp [IsPrim] at hp
  | tuple hs => exact ⟨_, rfl, hs⟩
  | @kind k _ _ hc _ r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
    case data => cases Own.vk_data.mp r
    all_goals exact r.elim

omit [FunTyping] in
/-- The kind of any value reads no codes of a dispatcher where a value is lowered to a primitive one. -/
theorem any_prim_codes {v w : Value} (hw : IsPrim w = true) (hr : Own.VK K C .any v w CT) :
    Own.VK K C .any v w CT' := by
  cases Own.vk_any.mp hr with
  | prim hp => exact Own.vk_any.mpr (.prim hp)
  | code h hb => exact Own.vk_any.mpr (.code h hb)
  | adt _ _ | tuple _ | prop _ _ _ _ => simp [IsPrim] at hw
  | @kind k _ _ hk _ hr =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    · cases Own.vk_data.mp hr; simp [IsPrim] at hw
    all_goals cases v <;> cases w <;> first | exact hr.elim | simp [IsPrim] at hw

omit [FunTyping] in
/-- What the dispatchers accept codes of is lowered so where all codes are accepted. -/
theorem vk_allCodes {k : LK} {v w : Value} (h : Own.VK K C k v w CT) : Own.VK K C k v w :=
  Own.vk_mono (codesLe_refl C) (fun g => by
    rw [codesAt_all]
    refine ⟨fun j B x hj hB => ?_, rfl⟩
    simp only [codesAt, Option.map_eq_some_iff] at hj
    obtain ⟨B0, hj, rfl⟩ := hj
    exact ⟨B0, hj, hB.1⟩) h

omit [FunTyping] in
theorem vks_any' : ∀ {ks : List LK} {vs vs' : List Value}, SubAny ks = true → Own.VKs K C ks vs vs' CT →
    Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) vs vs'
  | [], [], [], _, _ => .nil
  | _ :: _, _ :: _, _ :: _, hs, h => by
    simp only [SubAny, Bool.and_eq_true] at hs
    exact .cons (Own.vk_any.mp (Own.vk_sub hs.1 h.1)) (vks_any' hs.2 h.2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by
    simp [Own.VKs] at h

omit [FunTyping] in
theorem any_adt_fields (hKs : AnyFields K) {v : Value} {c' : Id} {tps' : List Ty} {vs' : List Value}
    (hF : K.anyF c' = true) (hr : Own.VK K C .any v (.ADTV c' tps' vs') CT) :
    ∃ c tps vs θ, v = .ADTV c tps vs ∧ K c θ = some c' ∧
      Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) vs vs' := by
  cases Own.vk_any.mp hr with
  | prim hp => simp [IsPrim] at hp
  | adt hc hs => exact ⟨_, _, _, _, rfl, hc, hs⟩
  | @kind k _ _ hk _ hr =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    · cases Own.vk_data.mp hr with
      | mk hc hk hs =>
        exact ⟨_, _, _, _, rfl, hc, vks_any' (hKs _ _ _ _ _ hc hF hk) (Own.vks_rels.mpr hs)⟩
    all_goals cases v <;> exact hr.elim

mutual
/-- A value of the input that has a lowering of the same SMT value as a value `w` of a type of
`symField` has the lowering `w`, whichever codes the dispatchers accept. -/
theorem vk_of_trV (hD : DataOk D) (hKs : AnyFields K) {N : List Id}
    (hN : N.all (symData K.anyF D N) = true) :
    ∀ (w v w' : Value) (B : Ty), symField N B = true → HasV D w B → Own.VK K C .any v w' CT →
      trV D w' = trV D w → Own.VK K C .any v w CT'
  | .IntV i, v, w', B, hB, hw, hr, h => any_prim_codes rfl (any_of_trV (.inl ⟨i, rfl⟩) hr h ▸ hr)
  | .BoolV b, v, w', B, hB, hw, hr, h => any_prim_codes rfl (any_of_trV (.inr ⟨b, rfl⟩) hr h ▸ hr)
  | .ADTV c tps vs, v, w', B, hB, hw, hr, h => by
    cases B <;> try simp [HasV] at hw
    next s args =>
    cases args with
    | cons _ _ => simp [symField] at hB
    | nil =>
    simp only [HasV] at hw
    obtain ⟨rfl, d, i, fs, hc, rfl, hvs⟩ := hw
    simp only [symField, List.contains_iff_mem] at hB
    have hp := List.all_eq_true.mp hN _ hB
    have hdm := (findCtor_spec hc).1
    unfold symData at hp
    split at hp
    swap
    · cases hp
    next d0 hd0 =>
    obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
    have := data_eq_of_name hD.nodup hd0m hdm hd0n
    subst this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hfs := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hp.2 _ (List.mem_of_getElem? (findCtor_spec hc).2))
    have h' := h
    conv at h' => rhs; simp only [trV, hc, trVs_eq]
    obtain ⟨tps', vs', rfl, hm⟩ := trV_eq_ctor hD hdm hp.1 hc h'
    obtain ⟨c0, tps0, us, θ, rfl, hK, hs⟩ := any_adt_fields hKs hfs.1 hr
    refine Own.vk_any.mpr (.adt hK (vks_of_trV hD hKs hN vs _ vs' (fs.map Prod.snd) (fun T hT => ?_) hvs hs hm))
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
    exact List.all_eq_true.mp hfs.2 f hf
  | .UnitV, _, _, B, hB, hw, _, _ | .CharV _, _, _, B, hB, hw, _, _ | .RealV _ _, _, _, B, hB, hw, _, _
  | .StringV _, _, _, B, hB, hw, _, _ | .BVV _ _ _, _, _, B, hB, hw, _, _
  | .FPV _ _ _, _, _, B, hB, hw, _, _ | .RoundingModeV _, _, _, B, hB, hw, _, _
  | .GenericV _ _, _, _, B, hB, hw, _, _
  | .TupleV _, _, _, B, hB, hw, _, _ | .SetV _ _, _, _, B, hB, hw, _, _
  | .BagV _ _, _, _, B, hB, hw, _, _ | .MapV _ _ _ _, _, _, B, hB, hw, _, _
  | .ClosureV _ _ _, _, _, B, hB, hw, _, _ | .PropV _ _, _, _, B, hB, hw, _, _ => by
    cases B <;> first | (simp [symField] at hB; done) | simp [HasV] at hw
/-- `vk_of_trV` of lists. -/
theorem vks_of_trV (hD : DataOk D) (hKs : AnyFields K) {N : List Id}
    (hN : N.all (symData K.anyF D N) = true) :
    ∀ (ws vs ws' : List Value) (Bs : List Ty), (∀ B ∈ Bs, symField N B = true) → HasVs D ws Bs →
      Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) vs ws' → ws'.map (trV D) = ws.map (trV D) →
      Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT') vs ws
  | [], _, _, _, _, _, hr, h => by
    cases hr with
    | nil => exact .nil
    | cons _ _ => simp at h
  | w :: ws, _, _, B :: Bs, hB, hw, hr, h => by
    cases hr with
    | nil => simp at h
    | cons h1 h2 =>
      simp only [HasVs] at hw
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons (Own.vk_any.mp (vk_of_trV hD hKs hN w _ _ B (hB _ (by simp)) hw.1 (Own.vk_any.mpr h1) h.1))
        (vks_of_trV hD hKs hN ws _ _ Bs (fun T hT => hB T (by simp [hT])) hw.2 h2 h.2)
  | _ :: _, _, _, [], _, hw, _, _ => by simp [HasVs] at hw
end

omit [FunTyping] in
omit [FunTyping] in
theorem scalK_eq {k : LK} (hk : scalK k = true) {v w : Value} (hp : IsPrim v = true)
    (h : Own.VK K C k v w CT) : w = v := by
  unfold scalK at hk
  rcases Bool.or_eq_true_iff.mp hk with hk | hk
  · exact Own.vk_primLike_eq hk h
  · split at hk
    · exact Own.any_prim h hp
    · cases hk

omit [FunTyping] in
theorem scalK_refl {k : LK} (hk : scalK k = true) {v w : Value} (hp : IsPrim v = true)
    (h : Own.VK K C k v w CT) : Own.VK K C k v v CT' := by
  cases scalK_eq hk hp h
  cases k <;> first
    | exact h
    | exact any_prim_codes hp h
    | simp [scalK, LK.primLike] at hk

/-- A kind of primitive values that has one of the values of a type has each of them. -/
theorem scalK_type {k : LK} (hk : scalK k = true) {B : Ty} {x y : Value} (hx : IsPrim x = true)
    (hy : IsPrim y = true) (hxB : HasV D x B) (hyB : HasV D y B) (h : Own.VK K C k x x CT) :
    Own.VK K C k y y CT := by
  cases k <;> simp only [scalK, LK.primLike, Bool.or_false, Bool.false_or, Bool.false_eq_true] at hk
  case any => exact Own.vk_any.mpr (.prim hy)
  case prim => exact ⟨hy, rfl⟩
  all_goals simp only [Own.VK] at h
  case int | bool =>
    obtain ⟨⟨_, rfl⟩, -⟩ := h
    cases B <;> simp only [HasV] at hxB
    cases y <;> simp_all [HasV, Own.VK]
  case real =>
    obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h
    cases B <;> simp only [HasV] at hxB
    cases y <;> simp only [HasV] at hyB
    obtain ⟨q, rfl, rfl⟩ := hyB
    exact ⟨⟨_, _, rfl, rat_canon q⟩, rfl⟩
  case bv =>
    obtain ⟨⟨_, rfl, -⟩, -⟩ := h
    cases B <;> simp only [HasV] at hxB
    cases y <;> simp only [HasV] at hyB
    obtain ⟨rfl, rfl, -⟩ := hxB
    obtain ⟨rfl, rfl, hb⟩ := hyB
    exact ⟨⟨_, rfl, hb⟩, rfl⟩
  case str =>
    obtain ⟨⟨_, rfl, -⟩, -⟩ := h
    cases B <;> simp only [HasV] at hxB
    cases y <;> simp only [HasV] at hyB
    exact ⟨⟨_, rfl, hyB⟩, rfl⟩

/-- A value of a scalar type of the input is one of that of the query. -/
theorem hasV_of_scal {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {bs : List Binding} : ∀ {T B : Ty} {v : Value}, scalTy T B = true → FragTy D B →
      O.has_type P (.Env [] bs) v T = true → HasV D v B ∧ IsPrim v = true
  | .RefinementType _ T _, B, v, hc, hB, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simp only [scalTy] at hc
    exact hasV_of_scal hO hTW hc hB h.1
  | .IntegerType, B, v, hc, hB, h => by
    cases B <;> simp only [scalTy, Bool.false_eq_true] at hc
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp at h
    simp [HasV, IsPrim]
  | .BooleanType, B, v, hc, hB, h => by
    cases B <;> simp only [scalTy, Bool.false_eq_true] at hc
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp at h
    simp [HasV, IsPrim]
  | .StringType, B, v, hc, hB, h => by
    cases B <;> simp only [scalTy, Bool.false_eq_true] at hc
    have hv := (str_has_type_iff (D := D) hO).mp h
    exact ⟨hv, by cases v <;> first | rfl | simp [HasV] at hv⟩
  | .RealType, B, v, hc, hB, h => by
    cases B <;> simp only [scalTy, Bool.false_eq_true] at hc
    have hv := (real_has_type_iff (D := D) hO).mp h
    exact ⟨hv, by cases v <;> first | rfl | simp [HasV] at hv⟩
  | .BVType s n, B, v, hc, hB, h => by
    cases B <;> simp only [scalTy, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hv := hasV_bv_of_has_type hO hB h
    exact ⟨hv, by obtain ⟨x, rfl, -⟩ := hasV_bv hv; rfl⟩
  | .SetType _, _, _, hc, _, _ | .MapType _ _, _, _, hc, _, _ | .TupleType _, _, _, hc, _, _
  | .UnitType, _, _, hc, _, _ | .CharType, _, _, hc, _, _ | .FPType _ _, _, _, hc, _, _
  | .RoundingModeType, _, _, hc, _, _ | .TypeParameter _, _, _, hc, _, _
  | .BagType _, _, _, hc, _, _ | .ADTType _ _, _, _, hc, _, _
  | .FunctionType _ _, _, _, hc, _, _ | .PropType, _, _, hc, _, _
  | .PiType _ _, _, _, hc, _, _ | .SigmaType _ _, _, _, hc, _, _ => by
    simp [scalTy] at hc

/-- The code or the bits of a value of a scalar type of the input are a value of that of the query. -/
theorem hasV_of_code {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (k : LK) (T B : Ty)
    {v w : Value} {bs : List Binding} (hc : codeTy k T B = true) (hB : FragTy D B)
    (h : O.has_type P (.Env [] bs) v T = true) (hv : Own.VK K C k v w CT) :
    Own.VK K C k v w CT' ∧ HasV D w B := by
  unfold codeTy at hc
  split at hc
  · exact hasV_of_code hO hTW k _ B hc hB ((has_type_ref hO hTW).mp h).1 hv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨hv, ?_⟩
    obtain ⟨x, rfl, rfl, -⟩ := hv
    simp only [FragTy] at hB
    have h := (has_type_prim hO hTW (by simp)).mp h
    simp only [Inox.Semantics.prim_has_type, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [HasV]
    refine ⟨trivial, trivial, hB, ?_⟩
    rw [← pow2_eq (Int.le_of_lt hB)]
    exact h.2
  · simp only [decide_eq_true_eq] at hc
    subst hc
    refine ⟨hv, ?_⟩
    obtain ⟨x, rfl, rfl, -⟩ := hv
    have h := (has_type_prim hO hTW (by simp)).mp h
    simp only [Inox.Semantics.prim_has_type, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [HasV]
    exact ⟨trivial, trivial, by decide, h.1, by simpa using h.2⟩
  · refine ⟨hv, ?_⟩
    obtain ⟨rfl, rfl⟩ := hv
    exact hasV_tuple_of hB .nil
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    refine ⟨hv, ?_⟩
    obtain ⟨x, rfl, rfl, -⟩ := hv
    simp only [FragTy] at hB
    have h := (has_type_prim hO hTW (by simp)).mp h
    simp only [Inox.Semantics.prim_has_type, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [HasV]
    refine ⟨trivial, trivial, hB, ?_⟩
    rw [← pow2_eq (Int.le_of_lt hB)]
    exact h.2.1
  · simp only [decide_eq_true_eq] at hc
    subst hc
    refine ⟨hv, ?_⟩
    obtain ⟨m, rfl, rfl⟩ := hv
    simp only [HasV]
    cases m <;> simp [rmCode]
  · cases hc

/-- Keys of the kind of `symKey` are what they are lowered to, and those of the type, which are of the
kind. -/
theorem symKey_spec {a : LK} {A : Ty} (h : symKey a A = true) :
    (scalK a = true ∧ plainQField [] A = true) ∧
      (∀ {CT : DCodes} {x y : Value}, Own.VK K C a x y CT → x = y ∧ IsPrim y = true ∧ HasV D y A) ∧
      ∀ {x : Value}, HasV D x A → IsPrim x = true ∧ ∀ CT : DCodes, Own.VK K C a x x CT := by
  unfold symKey at h
  split at h
  · refine ⟨⟨rfl, rfl⟩, fun hr => ?_, fun {x} hx => ?_⟩
    · obtain ⟨⟨i, rfl⟩, rfl⟩ := hr; exact ⟨rfl, rfl, by simp [HasV]⟩
    · cases x <;> simp [HasV] at hx; exact ⟨rfl, fun _ => ⟨⟨_, rfl⟩, rfl⟩⟩
  · refine ⟨⟨rfl, rfl⟩, fun hr => ?_, fun {x} hx => ?_⟩
    · obtain ⟨⟨i, rfl⟩, rfl⟩ := hr; exact ⟨rfl, rfl, by simp [HasV]⟩
    · cases x <;> simp [HasV] at hx; exact ⟨rfl, fun _ => ⟨⟨_, rfl⟩, rfl⟩⟩
  · refine ⟨⟨rfl, rfl⟩, fun hr => ?_, fun {x} hx => ?_⟩
    · obtain ⟨⟨n, d, rfl, hc⟩, rfl⟩ := hr
      exact ⟨rfl, rfl, by simp only [HasV]; exact rat_of_canon hc.1 hc.2⟩
    · cases x <;> simp only [HasV] at hx
      obtain ⟨q, rfl, rfl⟩ := hx
      exact ⟨rfl, fun _ => ⟨⟨_, _, rfl, rat_canon q⟩, rfl⟩⟩
  · refine ⟨⟨rfl, rfl⟩, fun hr => ?_, fun {x} hx => ?_⟩
    · obtain ⟨⟨cs, rfl, hc⟩, rfl⟩ := hr
      exact ⟨rfl, rfl, by simp only [HasV]; exact hc⟩
    · cases x <;> simp only [HasV] at hx
      exact ⟨rfl, fun _ => ⟨⟨_, rfl, hx⟩, rfl⟩⟩
  · cases h

/-- Keys of the same SMT value are the same. -/
theorem symKey_inj (hD : DataOk D) {a : LK} {A : Ty} (h : symKey a A = true) {x y : Value} (hx : HasV D x A)
    (hy : ∃ x0, Own.VK K C a x0 y CT) (e : trV D x = trV D y) : x = y := by
  obtain ⟨x0, hy⟩ := hy
  have hs := symKey_spec (D := D) (K := K) (C := C) h
  exact trV_inj_plain hD (S := []) rfl _ _ A hs.1.2 hx (hs.2.1 hy).2.2 e

omit [FunTyping] in
/-- The lookups by SMT values of a key find what those by values find, where the SMT values tell the
keys of the entries from it. -/
theorem getE_mget {d k : Value} : ∀ {es : List MapEntry},
    (∀ a ∈ entryKeys es, trV D k = trV D a → k = a) → (∀ a ∈ entryKeys es, IsPrim a = true) →
      getE D d k es = mget es d k
  | [], _, _ => rfl
  | .MapEntry a b :: es, h, hp => by
    by_cases hk : trV D a = trV D k
    · cases h a (by simp [map_keys]) hk.symm
      simp [getE, entKey, entVal, mget, keyCls, entryKey, clsVal, entryVal]
    · have hne : canonD a ≠ canonD k := fun hc => hk (by
        rw [canonD_prim_eq (hp a (by simp [map_keys])) hc])
      simp only [getE, entKey, hk, ite_false]
      rw [getE_mget (fun a h' => h a (by simp [map_keys, h'])) fun a h' => hp a (by simp [map_keys, h'])]
      simp [mget, keyCls, entryKey, hne]

omit [FunTyping] in
theorem mget_off {es : List MapEntry} {d k : Value} (hk : IsPrim k = true) (h : k ∉ entryKeys es) :
    mget es d k = d := by
  rcases mget_mem es d k with h' | ⟨b, hm, hc⟩
  · exact h'
  · cases canonD_prim_eq hk hc.symm
    exact absurd (by rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, hm, rfl⟩) h

omit [FunTyping] in
/-- Maps of scalars that are related by their lookups find the same value at each scalar. -/
theorem lookRel_mget {a b : LK} (ha : scalK a = true) (hb : scalK b = true) {xs es : List MapEntry}
    {d d' : Value} (hpx : ∀ x, IsPrim (mget xs d x) = true) (hpd : IsPrim d = true)
    (h : LookRel (fun x x' => Own.VK K C a x x' CT) (fun x x' => Own.VK K C b x x' CT) xs d es d')
    (hka : ∀ x ∈ entryKeys es, ∀ x0, Own.VK K C a x0 x CT → x0 = x) {k : Value} (hk : IsPrim k = true) :
    mget es d' k = mget xs d k := by
  obtain ⟨h1, h2, h3, -⟩ := h
  cases scalK_eq hb hpd h1
  by_cases hm : k ∈ entryKeys es
  · obtain ⟨a0, -, hr, hw⟩ := h3 k hm
    cases hka k hm a0 hr
    exact scalK_eq hb (hpx _) hw
  · rw [mget_off hk hm]
    by_cases hx : k ∈ entryKeys xs
    · by_cases hc : canonD (mget xs d k) = canonD d
      · exact canonD_prim_eq (hpx _) hc
      · obtain ⟨a', hr, hw⟩ := h2 k hx hc
        cases scalK_eq ha hk hr
        rw [mget_off hk hm] at hw
        exact scalK_eq hb (hpx _) hw
    · rw [mget_off hk hx]

omit [FunTyping] in
/-- `lookRel_mget` at tables. -/
theorem tabRel_mget {a b : LK} (hb : scalK b = true) {L X : List Value}
    (hLp : ∀ x ∈ L, IsPrim x = true) {xs es : List MapEntry}
    {d d' : Value} (hpx : ∀ x, IsPrim (mget xs d x) = true)
    (h : TabRel (fun x x' => Own.VK K C a x x' CT) (fun x x' => Own.VK K C b x x' CT) L X xs d es d')
    (hka : ∀ x x0, Own.VK K C a x0 x CT → x0 = x) {k : Value} (hkL : k ∈ L) :
    mget es d' k = mget xs d k := by
  rw [tabRel_iff hLp] at h
  obtain ⟨a0, -, r0, rw0⟩ := h.1 k hkL
  cases hka k a0 r0
  exact scalK_eq hb (hpx _) rw0

omit [FunTyping] in
theorem mapLooks_mget {a b : LK} (ha : scalK a = true) (hb : scalK b = true) {A0 : Option Ty}
    {xs es : List MapEntry} {d d' : Value} (hpx : ∀ x, IsPrim (mget xs d x) = true)
    (hpd : IsPrim d = true)
    (h : MapLooks (fun x x' => Own.VK K C a x x' CT) (fun x x' => Own.VK K C b x x' CT) A0 a xs d es d')
    (hka : ∀ x x0, Own.VK K C a x0 x CT → x0 = x) {k : Value} (hk : IsPrim k = true)
    (hkt : ∀ L, Lowered.tabAt A0 a = some L → k ∈ L) :
    mget es d' k = mget xs d k := by
  cases hL : Lowered.tabAt A0 a
  · exact lookRel_mget ha hb hpx hpd ((mapLooks_none hL).mp h) (fun x _ => hka x) hk
  · exact tabRel_mget hb (fun _ => tabAt_prim hL) hpx ((mapLooks_some hL).mp h) hka (hkt _ hL)

omit [FunTyping] in
/-- The maps whose keys are of a kind of `symKey` are tables only over the Booleans. -/
theorem symKey_tabExtra {a : LK} {A : Ty} (h : symKey a A = true) : a.tabExtra = [] := by
  cases a <;> first | rfl | simp [symKey] at h

omit [FunTyping] in
theorem symKey_tab {a : LK} {A : Ty} (A0 : Option Ty) (h : symKey a A = true) :
    Lowered.tabAt A0 a = none ∨ A = .BooleanType := by
  cases a <;> cases A <;> simp [symKey, Lowered.tabAt, Lowered.tabAtB, LK.isTab] at h ⊢

omit [FunTyping] in
/-- The type of the elements of a set is told by its SMT value. -/
theorem trT_of_set {A B : Ty} {xs ys : List Value} (h : trV D (.SetV A xs) = trV D (.SetV B ys)) :
    trT D (erase A) = trT D (erase B) := by
  simp only [trV, Smtm.SmtValue.Set.injEq] at h
  have hl := congrArg Smtm.smt_map_default_leaf h
  rw [setOf_leaf, setOf_leaf, Smtm.SmtMap.default.injEq] at hl
  exact hl.1

/-- The components of tuples of the same SMT value are of the same SMT values. -/
theorem trVl_of_tuple {vs ws : List Value} {v : SmtValue} (hv : v ≠ .NotValue)
    (h1 : trV D (.TupleV vs) = v) (h2 : trV D (.TupleV ws) = v) :
    vs.map (trV D) = ws.map (trV D) := by
  subst h1
  cases hf : findTuple D ((trVl D vs).map __smtx_typeof_value) with
  | none => simp [trV, hf] at hv
  | some d =>
    cases hf' : findTuple D ((trVl D ws).map __smtx_typeof_value) with
    | none =>
      have := h2.symm
      simp only [trV, hf'] at this
      simp [trV, hf] at hv
      simp only [hf] at this
      exact absurd this hv
    | some d' =>
      simp only [trV, hf, hf', trVs_eq] at h2
      exact (applyVs_ctor_inj _ _ h2).symm

omit [FunTyping] in
theorem vks_replicate_any {vs ws : List Value} (h : Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) vs ws) :
    Own.VKs K C (List.replicate vs.length .any) vs ws CT := by
  induction h using Own.AnyRs.rec (motive_1 := fun _ _ _ => True) with
  | nil => trivial
  | cons h hs _ ih => exact ⟨Own.vk_any.mpr h, ih⟩
  | _ => trivial

omit [FunTyping] in
theorem anyRs_of_vks : ∀ {vs ws : List Value} {n : Nat},
    Own.VKs K C (List.replicate n .any) vs ws CT → Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) vs ws
  | [], [], 0, _ => .nil
  | _ :: _, _ :: _, _ + 1, h => .cons (Own.vk_any.mp h.1) (anyRs_of_vks h.2)
  | [], _, _ + 1, h | _ :: _, [], _ + 1, h | _ :: _, _, 0, h | [], _ :: _, 0, h => by simp [Own.VKs, List.replicate] at h

omit [FunTyping] in
theorem sigmaTyped_length {O : Oracle} {P : Program} : ∀ {ps : List Param} {env : Env}
    {vs : List Value} {U : Ty}, Inox.Lowered.SigmaTyped O P env vs ps U → vs.length = ps.length + 1
  | [], _, [_], _, _ => rfl
  | .Param _ _ :: _, _, _ :: _, _, h => by
    simp only [Inox.Lowered.SigmaTyped] at h
    simp only [List.length_cons, sigmaTyped_length h.2]
  | [], _, [], _, h | [], _, _ :: _ :: _, _, h | .Param _ _ :: _, _, [], _, h => by
    simp [Inox.Lowered.SigmaTyped] at h

omit [FunTyping] in
/-- A lookup of a map of Logos of entries at a key of the sort of its keys, where these are finite,
or at any key otherwise, is that of its entries: it needs no canonical entries. -/
theorem mapV_lookup_any {T : SmtType} (d : SmtValue) (es : List (SmtValue × SmtValue)) {x : SmtValue}
    (hx : finKey T = true → x ∈ keysOf T) : __smtx_map_lookup (mapV T d es) x = lookupE d x es := by
  cases hT : finKey T
  · rw [mapV_inf hT, mapOf_lookup_any]
  · rw [mapV_fin hT, tableOf, mapOf_lookup_any, lookupE_tableEs]
    simp only [hx hT, ↓reduceIte]

omit [FunTyping] in
/-- Equal maps of Logos are of one sort of keys. -/
theorem mapV_leaf_sort {T T' : SmtType} {d d' : SmtValue} {es es' : List (SmtValue × SmtValue)}
    (h : mapV T d es = mapV T' d' es') : T = T' := by
  obtain ⟨z, hz⟩ := mapV_leaf T d es
  obtain ⟨z', hz'⟩ := mapV_leaf T' d' es'
  have := congrArg Smtm.smt_map_default_leaf h
  rw [hz, hz', Smtm.SmtMap.default.injEq] at this
  exact this.1

set_option maxHeartbeats 1600000 in
mutual
/-- A value of the type `T` of the input of a lowering `w'` has a lowering of the SMT value of `w'`
that is a value of the type `B` that `collTy` relates to `T`, where a value of `B` has that SMT
value. -/
theorem hasV_of_vk {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (hD : DataOk D) :
    ∀ {T B : Ty} {k : LK} {v w' w : Value} {bs : List Binding}, collTy k T B = true → HasV D w B → FragTy D B →
      O.has_type P (.Env [] bs) v T = true → Own.VK K C k v w' CT → trV D w' = trV D w →
      ∃ w'', Own.VK K C k v w'' CT' ∧ HasV D w'' B ∧ trV D w'' = trV D w
  | .RefinementType _ T _, B, k, v, w', w, _, hc, hw, hB, h, hr, he => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact hasV_of_vk hO hTW hD (by simpa only [collTy] using hc) hw hB h.1 hr he
  | .SetType T, B, k, v, w', w, _, hc, hw, hB, h, hr, he => by
    unfold collTy at hc
    split at hc <;> try first
      | contradiction
      | (simp [scalTy, codeTy] at hc; done)
    next heq =>
    cases heq
    rename_i A0 e B
    rw [Bool.and_eq_true] at hc
    obtain ⟨hk, hT⟩ := hc
    simp only [FragTy] at hB
    obtain ⟨b, xs, rfl, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW).mp h
    cases w' <;> simp only [Own.VK] at hr
    rename_i b' ys
    have hx := fun x hx => hasV_of_scal (D := D) hO hTW hT hB.1 (hxs x hx)
    have hm : ∀ x, x ∈ ys ↔ x ∈ xs := fun x => by
      constructor
      · intro hy
        obtain ⟨x0, h0, hr'⟩ := hr.2 x hy
        cases scalK_eq hk (hx _ h0).2 hr'; exact h0
      · intro hx'
        obtain ⟨x0, h0, hr'⟩ := hr.1 x hx'
        cases scalK_eq hk (hx _ hx').2 hr'; exact h0
    refine ⟨.SetV B xs, ⟨fun x hx' => ⟨x, hx', ?_⟩, fun x hx' => ⟨x, hx', ?_⟩⟩,
      hasV_set_of hB.1 hB.2 fun x h => (hx x h).1, ?_⟩
    · obtain ⟨x0, -, hr'⟩ := hr.1 x hx'
      exact scalK_refl hk (hx _ hx').2 hr'
    · obtain ⟨x0, -, hr'⟩ := hr.1 x hx'
      exact scalK_refl hk (hx _ hx').2 hr'
    · obtain ⟨b1, zs, rfl, hb1, -, -⟩ := hasV_set hw
      have ht : trT D (erase b') = trT D (erase B) := by
        rw [trT_of_set he, hb1, erase_frag hB.1]
      rw [← he]
      refine ((trV_set_eq hD hB.1 (fun x h => (hx x h).1)
        fun x h => (hx x ((hm x).mp h)).1).mpr fun u => ?_).trans ?_
      · simp only [List.mem_map, hm]
      · simp only [trV, ht]
  | .MapType T U, B, k, v, w', w, _, hc, hw, hB, h, hr, he => by
    unfold collTy at hc
    split at hc <;> try first
      | contradiction
      | (simp [scalTy, codeTy] at hc; done)
    next heq =>
    cases heq
    rename_i A0 B0 a b A B
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hct, ha⟩, hb⟩, hT⟩, hU⟩ := hc
    simp only [FragTy] at hB
    obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, -⟩ := (Inox.Lowered.has_type_map hO hTW).mp h
    obtain ⟨A1, B1, es, dw, rfl, hA1, hB1, -, -, -, hdw, hes⟩ := hasV_map hw
    cases w' <;> simp only [Own.VK] at hr
    rename_i a2 b2 ys d'
    have htag : K.KeyTag A0 A := by
      rcases Bool.or_eq_true _ _ ▸ hct with h | h
      · intro X hX
        subst hX
        exact K.fin_keyTy _ _ (by simpa using h)
      · exact K.keyTag_countless _ (by rw [erase_frag hB.1]; exact h)
    replace hr := hr.2
    have hsa : scalK a = true := (symKey_spec (D := D) (K := K) (C := C) ha).1.1
    have hdv := hasV_of_scal (D := D) hO hTW hU hB.2.1 hd
    have hkv : ∀ x y, MapEntry.MapEntry x y ∈ xs → (HasV D x A ∧ IsPrim x = true) ∧
        (HasV D y B ∧ IsPrim y = true) := fun x y hm =>
      ⟨hasV_of_scal (D := D) hO hTW hT hB.1 (hxs x y hm).1,
        hasV_of_scal (D := D) hO hTW hU hB.2.1 (hxs x y hm).2⟩
    have hpx : ∀ x, IsPrim (mget xs d x) = true := fun x => by
      rcases mget_mem xs d x with h | ⟨y, hm, -⟩
      · rw [h]; exact hdv.2
      · exact (hkv _ _ hm).2.2
    -- keys of the kind of the map are what they are lowered to
    have hself : ∀ x x', Own.VK K C a x x' CT → x = x' ∧ IsPrim x' = true ∧ Own.VK K C a x' x' CT :=
      fun x x' hr => by
        obtain ⟨rfl, hp, -⟩ := (symKey_spec (D := D) ha).2.1 hr
        exact ⟨rfl, hp, hr⟩
    have hkA : ∀ x, HasV D x A → IsPrim x = true ∧ ∀ CT, Own.VK K C a x x CT := fun x hx =>
      (symKey_spec ha).2.2 hx
    have hmB : ∀ x, HasV D (mget xs d x) B := fun x => by
      rcases mget_mem xs d x with h | ⟨y, hm, -⟩
      · rw [h]; exact hdv.1
      · exact (hkv _ _ hm).2.1
    have hbb : ∀ y, IsPrim y = true → HasV D y B → Own.VK K C b y y CT' := fun y hp hy => by
      cases hL : Lowered.tabAt A0 a with
      | none => exact scalK_type hb hdv.2 hp hdv.1 hy (scalK_refl hb hdv.2 (mapLooks_default hL hr))
      | some L =>
        rcases symKey_tab A0 ha with h0 | rfl
        · rw [hL] at h0; cases h0
        have hx0 : Value.BoolV false ∈ L := Own.vk_tab_mem hL ((hkA _ (by simp [HasV])).2 CT)
        obtain ⟨a0, -, -, r⟩ :=
          ((tabRel_iff (fun _ => tabAt_prim hL)).mp ((mapLooks_some hL).mp hr)).1 _ hx0
        exact scalK_type hb (hpx a0) hp (hmB a0) hy (scalK_refl hb (hpx a0) r)
    have hys : ∀ x ∈ entryKeys ys, ∃ x0, Own.VK K C a x0 x CT := fun x hx =>
      (mapLooks_keys hr x hx).resolve_right (by rw [symKey_tabExtra ha]; simp)
    have hlk : ∀ x, HasV D x A → getE D d' x ys = getE D d x xs := fun x hx => by
      rw [getE_mget (fun y hy e => symKey_inj (K := K) (C := C) (CT := CT) hD ha hx (hys y hy) e)
          fun y hy => let ⟨_, h⟩ := hys y hy; (hself _ _ h).2.1,
        getE_mget (fun y hy e => by
          obtain ⟨z, hz⟩ := entryKeys_mem hy
          exact symKey_inj (K := K) (C := C) (CT := CT) hD ha hx ⟨y, (hkA y (hkv _ _ hz).1.1).2 _⟩ e)
          fun y hy => by obtain ⟨z, hz⟩ := entryKeys_mem hy; exact (hkv _ _ hz).1.2]
      exact mapLooks_mget hsa hb hpx hdv.2 hr (fun y y0 h => (hself _ _ h).1) (hkA x hx).1
        fun L hL => Own.vk_tab_mem hL ((hkA x hx).2 CT)
    have hE : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B := fun e hm => by
      obtain ⟨x, y⟩ := e; exact ⟨(hkv x y hm).1.1, (hkv x y hm).2.1⟩
    have hv : ∀ x, Own.VK K C b (mget xs d x) (mget xs d x) CT' := fun x => by
      rcases mget_mem xs d x with h | ⟨y, hm, -⟩
      · rw [h]; exact hbb d hdv.2 hdv.1
      · exact hbb _ (hkv _ _ hm).2.2 (hkv _ _ hm).2.1
    have hka' : ∀ x ∈ entryKeys xs, Own.VK K C a x x CT' := fun x hx => by
      obtain ⟨z, hz⟩ := entryKeys_mem hx; exact (hkA x (hkv _ _ hz).1.1).2 _
    have hkp : ∀ x ∈ entryKeys xs, IsPrim x = true := fun x hx => by
      obtain ⟨z, hz⟩ := entryKeys_mem hx; exact (hkv _ _ hz).1.2
    have hrel : MapLooks (fun x x' => Own.VK K C a x x' CT') (fun x x' => Own.VK K C b x x' CT') A0 a
        xs d xs d := by
      cases hL : Lowered.tabAt A0 a
      · exact (mapLooks_none hL).mpr ⟨hbb d hdv.2 hdv.1, fun x hx _ => ⟨x, hka' x hx, hv x⟩,
          fun x hx => ⟨x, .prim (hkp x hx), hka' x hx, hv x⟩,
          fun x y hm => ⟨y, hbb _ (hkv _ _ hm).2.2 (hkv _ _ hm).2.1⟩⟩
      · exact (mapLooks_some hL).mpr ⟨fun x hx => ⟨x, .prim (tabAt_prim hL hx),
            Own.vk_tab_refl hL (by cases a <;> first | rfl | simp [symKey] at ha) hx,
            by rw [mgetK_prim (tabAt_prim hL hx)]; exact hv x⟩,
          fun x hx _ => ⟨x, Own.vk_tab_mem hL (hka' x hx), hka' x hx,
            by rw [mgetK_prim (hkp x hx)]; exact hv x⟩,
          fun x hx => .inl (Own.vk_tab_mem hL (hka' x hx)), ⟨d, hbb d hdv.2 hdv.1⟩,
          fun x y hm => ⟨y, hbb _ (hkv _ _ hm).2.2 (hkv _ _ hm).2.1⟩⟩
    refine ⟨.MapV A B xs d, ⟨htag, hrel⟩,
      hasV_map_of hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2 hdv.1 hE, ?_⟩
    · rw [trV_map_retag (A := A) (B := B) es dw hA1 hB.1]
      have he' := he
      simp only [trV, Smtm.SmtValue.Map.injEq] at he'
      obtain ⟨_, _, _, _, -, -, -, -, -, hkO, -, -⟩ := hasV_map hw
      have hTs := mapV_leaf_sort he'
      rw [hTs, hA1] at he'
      have hget : ∀ a, HasV D a A → trV D (getE D d' a ys) = trV D (getE D dw a es) := fun a ha => by
        have hx : finKey (trT D A) = true → trV D a ∈ keysOf (trT D A) := fun hf =>
          mem_keysOf hf (agrees_trV hD default a A ha).1
        rw [trV_getE, trV_getE, ← mapV_lookup_any _ _ hx, ← mapV_lookup_any _ _ hx, he']
      refine trV_map_ext hD hB.1 hkO hdv.1 hdw hE hes (fun hI => ?_) fun u hu => ?_
      · have hl := congrArg Smtm.smt_map_default_leaf he'
        rw [mapV_inf hI.finKey, mapV_inf hI.finKey, mapOf_leaf, mapOf_leaf,
          Smtm.SmtMap.default.injEq] at hl
        rcases symKey_tab A0 ha with hL | rfl
        · rw [← scalK_eq hb hdv.2 (mapLooks_default hL hr)]; exact hl.2
        · simp [KeyInf, trT, infSort] at hI
      · rw [← hlk _ hu]; exact hget _ hu
  | .TupleType Ts, B, k, v, w', w, _, hc, hw, hB, h, hr, he => by
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    unfold collTy at hc
    split at hc <;> try first
      | contradiction
      | (simp [scalTy, codeTy] at hc)
    · next heq =>
      cases heq
      rename_i Bs
      obtain ⟨ws', rfl, hrs⟩ := own_any_tuple_inv hr
      obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
      have hl : vs.length = Ts.length := hvs.length_eq
      rw [← hl] at hc
      obtain ⟨us, h1, h2, h3⟩ := hasVs_of_vks hO hTW hD hc hws (by simp only [FragTy] at hB; exact hB.1)
        hvs (vks_replicate_any hrs) (trVl_of_tuple (trV_ne hD hw) he rfl)
      exact ⟨.TupleV us, Own.vk_any.mpr (.tuple (anyRs_of_vks h1)), hasV_tuple_of hB h2, trV_tuple_congr h3⟩
    · next heq =>
      cases heq
      rename_i Bs
      obtain ⟨ws', rfl, hrs⟩ := Own.vk_tuple_inv hr
      obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
      obtain ⟨us, h1, h2, h3⟩ := hasVs_of_vks hO hTW hD hc hws (by simp only [FragTy] at hB; exact hB.1)
        hvs hrs (trVl_of_tuple (trV_ne hD hw) he rfl)
      exact ⟨.TupleV us, h1, hasV_tuple_of hB h2, trV_tuple_congr h3⟩
  | .SigmaType ps U, B, k, v, w', w, _, hc, hw, hB, h, hr, he => by
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_sigma hO hTW).mp h
    unfold collTy at hc
    split at hc <;> try first
      | contradiction
      | (simp [scalTy, codeTy] at hc)
    · next heq =>
      cases heq
      rename_i Bs
      obtain ⟨ws', rfl, hrs⟩ := own_any_tuple_inv hr
      obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
      rw [← sigmaTyped_length hvs] at hc
      obtain ⟨us, h1, h2, h3⟩ := hasPs_of_vks hO hTW hD
        (fun hc hw hB h hr he => hasV_of_vk hO hTW hD hc hw hB h hr he) hc hws
        (by simp only [FragTy] at hB; exact hB.1)
        hvs (vks_replicate_any hrs) (trVl_of_tuple (trV_ne hD hw) he rfl)
      exact ⟨.TupleV us, Own.vk_any.mpr (.tuple (anyRs_of_vks h1)), hasV_tuple_of hB h2, trV_tuple_congr h3⟩
    · next heq =>
      cases heq
      rename_i Bs
      obtain ⟨ws', rfl, hrs⟩ := Own.vk_tuple_inv hr
      obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
      obtain ⟨us, h1, h2, h3⟩ := hasPs_of_vks hO hTW hD
        (fun hc hw hB h hr he => hasV_of_vk hO hTW hD hc hw hB h hr he) hc hws
        (by simp only [FragTy] at hB; exact hB.1)
        hvs hrs (trVl_of_tuple (trV_ne hD hw) he rfl)
      exact ⟨.TupleV us, h1, hasV_tuple_of hB h2, trV_tuple_congr h3⟩
  | .IntegerType, B, k, v, w', w, _, hc, hw, hB, h, hr, he | .BooleanType, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .StringType, B, k, v, w', w, _, hc, hw, hB, h, hr, he | .RealType, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .BVType _ _, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .UnitType, B, k, v, w', w, _, hc, hw, hB, h, hr, he | .CharType, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .FPType _ _, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .RoundingModeType, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .TypeParameter _, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .BagType _, B, k, v, w', w, _, hc, hw, hB, h, hr, he | .ADTType _ _, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .FunctionType _ _, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .PropType, B, k, v, w', w, _, hc, hw, hB, h, hr, he
  | .PiType _ _, B, k, v, w', w, _, hc, hw, hB, h, hr, he => by
    simp only [collTy, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | hc
    swap
    · obtain ⟨h1, h2⟩ := hasV_of_code (CT' := CT') hO hTW _ _ _ hc hB h hr
      exact ⟨_, h1, h2, he⟩
    obtain ⟨hv, hp⟩ := hasV_of_scal hO hTW hc.2 hB h
    cases scalK_eq hc.1 hp hr
    exact ⟨_, scalK_refl hc.1 hp hr, hv, he⟩
/-- `hasV_of_vk` of lists. -/
theorem hasVs_of_vks {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hD : DataOk D) {bs : List Binding} :
    ∀ {Ts Bs : List Ty} {ks : List LK} {vs ws' ws : List Value},
      collTys ks Ts Bs = true → List.Forall₂ (HasV D) ws Bs → FragTys D Bs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs Ts → Own.VKs K C ks vs ws' CT →
      ws'.map (trV D) = ws.map (trV D) →
      ∃ us, Own.VKs K C ks vs us CT' ∧ List.Forall₂ (HasV D) us Bs ∧ us.map (trV D) = ws.map (trV D)
  | [], [], [], _, _, _, _, .nil, _, .nil, _, _ => ⟨[], trivial, .nil, rfl⟩
  | T :: Ts, B :: Bs, k :: ks, _ :: _, _ :: _, _, hc, .cons hw hws, hB, .cons h hs, hr, he => by
    simp only [collTys, Bool.and_eq_true] at hc
    simp only [FragTys] at hB
    simp only [Own.VKs] at hr
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨u, h1, h2, h3⟩ := hasV_of_vk hO hTW hD hc.1 hw hB.1 h hr.1 he.1
    obtain ⟨us, g1, g2, g3⟩ := hasVs_of_vks hO hTW hD hc.2 hws hB.2 hs hr.2 he.2
    exact ⟨u :: us, ⟨h1, g1⟩, .cons h2 g2, by simp [h3, g3]⟩
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, hr, _ => by simp [Own.VKs] at hr
  | [], _ :: _, _, _, _, _, hc, _, _, _, _, _ | _ :: _, [], _, _, _, _, hc, _, _, _, _, _
  | [], [], _ :: _, _, _, _, hc, _, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, hc, _, _, _, _, _ => by
    simp [collTys] at hc
/-- `hasV_of_vk` of the components of a dependent pair, where it holds of the last one. -/
theorem hasPs_of_vks {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hD : DataOk D) {U : Ty}
    (hU : ∀ {B : Ty} {k : LK} {v w' w : Value} {bs : List Binding}, collTy k U B = true → HasV D w B →
      FragTy D B → O.has_type P (.Env [] bs) v U = true → Own.VK K C k v w' CT → trV D w' = trV D w →
      ∃ w'', Own.VK K C k v w'' CT' ∧ HasV D w'' B ∧ trV D w'' = trV D w) :
    ∀ {ps : List Param} {Bs : List Ty} {ks : List LK} {vs ws' ws : List Value} {bs : List Binding},
      collPs (fun k B => collTy k U B) ks ps Bs = true → List.Forall₂ (HasV D) ws Bs → FragTys D Bs →
      Inox.Lowered.SigmaTyped O P (.Env [] bs) vs ps U → Own.VKs K C ks vs ws' CT →
      ws'.map (trV D) = ws.map (trV D) →
      ∃ us, Own.VKs K C ks vs us CT' ∧ List.Forall₂ (HasV D) us Bs ∧ us.map (trV D) = ws.map (trV D)
  | [], [B], [k], [v], [w'], _, _, hc, .cons hw .nil, hB, h, hr, he => by
    simp only [collPs] at hc
    simp only [FragTys] at hB
    simp only [Own.VKs] at hr
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨u, h1, h2, h3⟩ := hU hc hw hB.1 (by simpa only [Inox.Lowered.SigmaTyped] using h) hr.1 he.1
    exact ⟨[u], ⟨h1, trivial⟩, .cons h2 .nil, by simp [h3]⟩
  | .Param x T :: ps, B :: Bs, k :: ks, v :: vs, _ :: _, _, _, hc, .cons hw hws, hB, h, hr, he => by
    simp only [collPs, Bool.and_eq_true] at hc
    simp only [FragTys] at hB
    simp only [Own.VKs] at hr
    simp only [Inox.Lowered.SigmaTyped] at h
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨u, h1, h2, h3⟩ := hasV_of_vk hO hTW hD hc.1 hw hB.1 h.1 hr.1 he.1
    obtain ⟨us, g1, g2, g3⟩ := hasPs_of_vks hO hTW hD hU hc.2 hws hB.2 (by simpa only [env_bind] using h.2)
      hr.2 he.2
    exact ⟨u :: us, ⟨h1, g1⟩, .cons h2 g2, by simp [h3, g3]⟩
  | [], _, _, [], _, _, _, _, _, _, h, _, _ | [], _, _, _ :: _ :: _, _, _, _, _, _, _, h, _, _
  | .Param _ _ :: _, _, _, [], _, _, _, _, _, _, h, _, _ => by simp [Inox.Lowered.SigmaTyped] at h
  | _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, hr, _ => by simp [Own.VKs] at hr
  | [], [], _, _, _, _, _, hc, _, _, _, _, _ | [], _ :: _ :: _, _, _, _, _, _, hc, _, _, _, _, _
  | [], _, [], _, _, _, _, hc, _, _, _, _, _ | [], _, _ :: _ :: _, _, _, _, _, hc, _, _, _, _, _
  | .Param _ _ :: _, [], _, _, _, _, _, hc, _, _, _, _, _
  | .Param _ _ :: _, _, [], _, _, _, _, hc, _, _, _, _, _ => by simp [collPs] at hc
end


variable {c : BuildSig} {O : Oracle} {M : SmtModel}

/-- The typing of `symRef` holds, where the graph interprets the typing symbol by `typingGS` where the
variables have the values `E`, and the terms of `ctx` have those of the variables of the type. -/
theorem symRef_ok (hp : C.Plain) (hO : O.Sound) {P Pq : Program} (hTW : O.TypingWF P) {G : Graph}
    (hS : SigOk c.data c.sigs) {CF : Codes} (hvals : ValsOk c.data M c.vals) (hKs : AnyFields c.names)
    {N : List Id} (hN : N.all (symData c.names.anyF c.data N) = true)
    {opn : Inox.Joined.Mng} {g : Id} {k : LK} {T : Ty} {ctx : List CVar} {bs E : List Binding}
    (hG : G g = some (typingGB opn c.data O P c.names CF (.Env [] E) k T))
    (hctx : CtxOk c.data O P c.names C CT M [] ctx bs)
    (hE : ∀ v, O.has_type P (.Env [] bs) v T = O.has_type P (.Env [] E) v T)
    (hle : CodesLe CF C) (hcalls : CallsOk G O Pq c.data c.sigs 1 M) {cl : SmtTerm}
    {Gs : List SmtTerm} {t : TRef} (ht : symRef c N g k T ctx cl = some (Gs, t)) :
    (∃ g ∈ Gs, __smtx_model_eval M g = .Boolean true) ∨ RefHold c.data O P c.names C CT M t := by
  unfold symRef at ht
  split at ht
  swap
  · cases ht
  next h z s hs =>
  split at ht
  swap
  · cases ht
  next B hB =>
  split at ht
  swap
  · cases ht
  next hok =>
  obtain ⟨V, hV, ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨k1, hsym, ht⟩ := Option.map_eq_some_iff.mp ht
  cases ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨rfl, hprop⟩ := hok
  have hsS := List.mem_of_find?_eq_some hs
  have hname : s.name = g := by simpa using List.find?_some hs
  rcases hvals _ _ _ hV with ⟨g, hg, hgt⟩ | ⟨w, hw, he⟩
  · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
  have hBf := hasV_fragTy hw
  suffices h : (∃ g ∈ [SmtTerm.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)],
      __smtx_model_eval M g = .Boolean true) ∨ _ from
    h.imp_left fun ⟨g, hg, hgt⟩ => ⟨g, List.mem_append_right _ hg, hgt⟩
  have hGg := hG
  subst hname
  obtain ⟨b, hb⟩ : ∃ b, typingGB opn c.data O P c.names CF (.Env [] E) k T [w] = .Ok (.BoolV b) :=
    ⟨_, rfl⟩
  have hcall : fcall G O Pq 1 s.name [] [] [w] = .Ok (.BoolV b) := by
    rw [fcall_graph hGg (by decide)]; exact hb
  have happ := hcalls.1 s hsS hprop [] [w] _ (by rw [hB]; exact .cons hw .nil) hcall
  have hev : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z) =
      .Boolean b := by
    rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
        = spine (.UConst (nm s.name) (s.toDef c.data).ty) [z] from rfl,
      eval_spine M _ _ rfl]
    simp only [List.map_cons, List.map_nil, he]
    simp only [List.map_cons, List.map_nil] at happ
    rw [happ]
    rfl
  cases b with
  | false =>
    refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    show __smtx_model_eval_not _ = _
    rw [hev]; rfl
  | true =>
    unfold symKind at hsym
    split at hsym
    · cases hsym
    next hfn =>
    obtain ⟨w', hv', k', hkk, v, hT⟩ := typingGB_noFn (Bool.not_eq_true _ ▸ hfn) hb
    replace hT := And.intro hT.1 ((vk_own (hle.2.symm.trans hp)).mp hT.2)
    split at hsym
    · next hk =>
      rw [Bool.and_eq_true] at hk
      cases hsym
      have hr : Own.VK c.names C .any v w' := Own.vk_sub (like_any hkk hk.2)
        (Own.vk_mono hle (fun _ => by simpa only [codesAt_all] using hle) hT.2)
      exact .inr ⟨bs, hctx, v, w, he, hw, ⟨(hE v).trans hT.1,
        (vk_own hp).mpr (vk_of_trV hS.data hKs hN w v w' B hk.1 hw hr hv')⟩,
        (vk_own hp).mpr (vk_of_trV hS.data hKs hN w v w' B hk.1 hw hr hv')⟩
    · split at hsym
      · next hk =>
        rw [Bool.and_eq_true] at hk
        cases hsym
        cases like_eq hk.2 hkk
        obtain ⟨w1, h1, h2, h3⟩ := hasV_of_vk (CT' := CT) hO hTW hS.data hk.1 hw hBf ((hE v).trans hT.1)
          (Own.vk_mono (CT' := DCodes.all) hle
            (fun _ => by simpa only [codesAt_all] using hle) hT.2) hv'
        exact .inr ⟨bs, hctx, v, w1, he.trans h3.symm, h2, ⟨(hE v).trans hT.1, (vk_own hp).mpr (vk_allCodes h1)⟩,
          (vk_own hp).mpr h1⟩
      · cases hsym

/-- The typings of `symRefsIn` hold (`symRef_ok`). -/
theorem symRefsIn_ok (hp : C.Plain) (hO : O.Sound) {P Pq : Program} (hTW : O.TypingWF P) {G : Graph}
    (hS : SigOk c.data c.sigs) {CF : Codes} (hvals : ValsOk c.data M c.vals) (hKs : AnyFields c.names)
    {opn : Inox.Joined.Mng} {g : Id} {k : LK} {T : Ty} {ctx : List CVar} {bs E : List Binding}
    (hG : G g = some (typingGB opn c.data O P c.names CF (.Env [] E) k T))
    (hctx : CtxOk c.data O P c.names C CT M [] ctx bs)
    (hE : ∀ v, O.has_type P (.Env [] bs) v T = O.has_type P (.Env [] E) v T)
    (hle : CodesLe CF C) (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (cs : List SmtTerm) :
    GHold c.data O P c.names C CT M (symRefsIn c cs g k T ctx) := by
  intro Gs t ht
  unfold symRefsIn at ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next hN =>
  obtain ⟨cl, -, ht⟩ := List.mem_filterMap.mp ht
  exact symRef_ok hp hO hTW hS hvals hKs hN hG hctx hE hle hcalls ht

/-- The typings of `symRefs` hold, where the graph interprets the typing symbols by `typingGS`, that
of each type `T` at the codes `CF T`. -/
theorem symRefs_ok (hp : C.Plain) (hO : O.Sound) {P Pq : Program} (hTW : O.TypingWF P) {G : Graph}
    (hS : SigOk c.data c.sigs) {CF : Ty → Codes}
    (hvals : ValsOk c.data M c.vals) (hKs : AnyFields c.names)
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O P c.names (CF T) (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C) (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (cs : List SmtTerm) :
    GHold c.data O P c.names C CT M (symRefs c cs) := by
  intro Gs t ht
  unfold symRefs at ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next hN =>
  obtain ⟨cl, -, ht⟩ := List.mem_filterMap.mp ht
  obtain ⟨g, -, ht⟩ := List.exists_of_findSome?_eq_some ht
  obtain ⟨⟨g1, k, T⟩, hf, ht⟩ := Option.bind_eq_some_iff.mp ht
  exact symRef_ok hp hO hTW hS hvals hKs hN (hG _ _ _ _ hf) (ctx := []) (bs := []) trivial (fun _ => rfl) (hle T)
    hcalls ht

end Sound

end Inox.TypedTerms
