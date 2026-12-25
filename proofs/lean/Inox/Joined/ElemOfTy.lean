/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemOnto
public import Inox.Joined.LowTyped
public import Inox.Joined.ParamTyping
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
# The values that Inox gives a type of elements

The values that Inox gives a type that has a kind, without function values (`kA`, `ekOf`), are of the
type for `OfTy`, at any depth and in any environment, where those of the datatypes in the type are
(`kA_ofTyE`, `ek_ofTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section
variable {O : Oracle} {P : Program} {vars : List Binding} {τ : List (Id × Id)} {ds : Insts}
  {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}

/-- The values, smaller than `n`, that Inox gives a type in an environment of `Q` are, for `OfTy`, of the
type that it is there, where this has a kind and those of the datatypes in it are. The environments of
the values of the type arguments are of `Q` too. -/
theorem kA_ofTyE (hO : O.Sound) (hTW : O.TypingWF P) {n : Nat} {Q : Env → Prop}
    (hQ : ∀ tys vs x y u uenv, Q (.Env tys vs) → lookup_type tys x = some (.TypeBinding y u uenv) →
      Q (.Env uenv []))
    (hQb : ∀ E x v, Q E → Q (env_bind E x v))
    (hd : ∀ s args E, Q E → dom s (O.resolve_all (env_types E) args) = true → ∀ v, sizeOf v < n →
        O.has_type P E v (.ADTType s args) = true →
          OfTy (pCs P) (pSs P) (.ADTType s (O.resolve_all (env_types E) args)) v) :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m → sizeOf v < n →
      Q E → O.has_type P E v T = true → ∀ {k : LK},
        kA τ dom nm (fun _ => none) (O.resolve (env_types E) T) = some k →
          OfTy (pCs P) (pSs P) (O.resolve (env_types E) T) v
  | 0, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, hs, hE, hv => by
    have hl : ∀ (Ts : List Ty) (vs : List Value), sizeOf (env_types E) + sizeOf Ts < m →
        (∀ v ∈ vs, sizeOf v < n) → List.Forall₂ (fun v t => O.has_type P E v t = true) vs Ts →
        ∀ {ks}, kAs τ dom nm (fun _ => none) (O.resolve_all (env_types E) Ts) = some ks →
          Inox.Simplified.OfTys (pCs P) (pSs P)
            ((O.resolve_all (env_types E) Ts).map (Param.Param "")) vs := by
      intro Ts vs hT hvs h
      induction h with
      | nil => intro ks _; rw [hO.resolve_all]; exact .nil
      | @cons v T vs Ts hv _ ih =>
        rw [hO.resolve_all]
        intro ks hk
        simp only [kAs] at hk
        split at hk <;> cases hk
        next hk hks =>
        simp only [List.cons.sizeOf_spec] at hT
        exact .cons (kA_ofTyE hO hTW hQ hQb hd m T E v (by omega) (hvs _ (.head _)) hE hv hk)
          (ih (by omega) (fun v h => hvs v (.tail _ h)) hks)
    intro hk
    have hp : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true →
        O.resolve (env_types E) T = T → (∀ E', O.has_type P E v T = O.has_type P E' v T) →
        OfTy (pCs P) (pSs P) (O.resolve (env_types E) T) v := fun h1 h2 h3 => by
      rw [h2]
      exact ofTy_of_typed (vars := []) hO hTW h1 ((h3 _).symm.trans hv)
    cases T with
    | IntegerType | BooleanType | StringType | RealType | CharType | UnitType | RoundingModeType =>
      exact hp (by simp [erase, tcvTyC]) (by rw [hO.resolve]) (fun E' => by
        rw [hO.has_type P E _ _ (by wf_leaf), hO.has_type P E' _ _ (by wf_leaf)])
    | BVType s w =>
      rw [hO.resolve] at hk
      simp only [kA] at hk
      split at hk
      · next h => exact hp (by simpa [erase, tcvTyC] using h) (by rw [hO.resolve]) (fun E' => by
        rw [hO.has_type P E _ _ (by wf_leaf), hO.has_type P E' _ _ (by wf_leaf)])
      · cases hk
    | FPType e s =>
      rw [hO.resolve] at hk
      simp only [kA] at hk
      split at hk
      · next h => exact hp (by simpa [erase, tcvTyC] using h) (by rw [hO.resolve]) (fun E' => by
        rw [hO.has_type P E _ _ (by wf_leaf), hO.has_type P E' _ _ (by wf_leaf)])
      · cases hk
    | TypeParameter a =>
      obtain ⟨tys, vars⟩ := E
      rw [hO.resolve] at hk ⊢
      (rw [(hTW.so hO).has_type] at hv <;> try twf)
      dsimp only at hk hv ⊢
      split at hk
      · next b u uenv hl =>
        have := lookup_type_size2 hl
        simp only [hl] at hv ⊢
        exact kA_ofTyE hO hTW hQ hQb hd m u (.Env uenv []) v (by
          have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
          show sizeOf uenv + sizeOf u < m
          omega) hs (hQ _ _ _ _ _ _ hE hl) hv hk
      · next hl =>
        simp only [hl] at hv ⊢
        cases v <;> simp at hv
        subst hv
        exact .tparam _ _
    | RefinementType y U p =>
      rw [hO.resolve] at hk ⊢
      exact .refine (kA_ofTyE hO hTW hQ hQb hd m U E v (by
        simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hs hE ((has_type_ref hO hTW).mp hv).1 hk)
    | ADTType s args =>
      rw [hO.resolve] at hk ⊢
      simp only [kA] at hk
      split at hk
      · next h => exact hd s args E hE h v hs hv
      · cases hk
    | TupleType Ts =>
      rw [hO.resolve] at hk ⊢
      obtain ⟨ks, hks, -⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
      refine .tuple (hl Ts vs (by simp only [Ty.TupleType.sizeOf_spec] at hm; omega) (fun x hx => ?_) hvs hks)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega
    | SigmaType ps U =>
      obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hv
      have hszv : ∀ x ∈ vs, sizeOf x < n := fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hs
        omega
      rw [hO.resolve] at hk ⊢
      rw [kA_sigma] at hk
      obtain ⟨ks, hks, -⟩ := Option.map_eq_some_iff.mp hk
      refine ofTy_sigma.mpr ?_
      have hm' : sizeOf (env_types E) + (sizeOf ps + sizeOf U) < m := by
        simp only [Ty.SigmaType.sizeOf_spec] at hm; omega
      clear hk hv hm hs hp hl
      generalize he : env_types E = tenv at hks hm' ⊢
      induction ps generalizing vs ks E with
      | nil =>
        rw [hO.resolve_params] at hks ⊢
        cases vs with
        | nil => exact hvs.elim
        | cons v vs =>
        cases vs with
        | cons _ _ => exact hvs.elim
        | nil =>
        simp only [param_types, List.nil_append, kAs] at hks ⊢
        split at hks <;> cases hks
        next hk1 _ =>
        subst he
        exact .cons (kA_ofTyE hO hTW hQ hQb hd m U E v (by omega) (hszv v (.head _)) hE hvs hk1) .nil
      | cons p ps ih =>
        obtain ⟨x, t⟩ := p
        rw [hO.resolve_params] at hks ⊢
        cases vs with
        | nil => exact hvs.elim
        | cons v vs =>
        simp only [SigmaTyped] at hvs
        simp only [param_types, List.cons_append, kAs] at hks ⊢
        split at hks <;> cases hks
        next hk1 hks1 =>
        simp only [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at hm'
        subst he
        exact .cons (kA_ofTyE hO hTW hQ hQb hd m t E v (by omega) (hszv v (.head _)) hE hvs.1 hk1)
          (ih (E := env_bind E x v) (hE := hQb _ _ _ hE) (hvs := hvs.2)
            (hszv := fun x hx => hszv x (.tail _ hx))
            (he := Inox.Simplified.env_types_bind ..) (hks := hks1) (hm' := by omega))
    | SetType A =>
      rw [hO.resolve] at hk ⊢
      obtain ⟨k', hk', -⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨b, xs, rfl, hb, hx, f, hdi⟩ := (has_type_set hO hTW).mp hv
      refine .set (fun x hx' => kA_ofTyE hO hTW hQ hQb hd m A E x (by
        simp only [Ty.SetType.sizeOf_spec] at hm; omega) ?_ hE (hx x hx') hk') hb
        fun hp => nodup_of_distinct_values hO hdi hp
      have := List.sizeOf_lt_of_mem hx'
      simp only [Value.SetV.sizeOf_spec] at hs
      omega
    | MapType A B =>
      rw [hO.resolve] at hk ⊢
      simp only [kA] at hk
      split at hk
      case h_2 => cases hk
      case h_1 hkk hkv =>
      obtain ⟨a, b, xs, d, rfl, ha, hb, hdt, hx, f, hdi⟩ := (has_type_map hO hTW).mp hv
      simp only [Ty.MapType.sizeOf_spec] at hm
      simp only [Value.MapV.sizeOf_spec] at hs
      have hsz := fun a b (h : MapEntry.MapEntry a b ∈ xs) => sizeOf_entries h
      simp only [entKey, entVal] at hsz
      exact .map (fun k w he => kA_ofTyE hO hTW hQ hQb hd m A E k (by omega) (by have := hsz k w he; omega) hE
          (hx k w he).1 hkk)
        (fun k w he => kA_ofTyE hO hTW hQ hQb hd m B E w (by omega) (by have := hsz k w he; omega) hE
          (hx k w he).2 hkv)
        (kA_ofTyE hO hTW hQ hQb hd m B E d (by omega) (by omega) hE hdt hkv) ha hb
        fun hp => nodup_of_distinct_values hO hdi hp
    | _ => rw [hO.resolve] at hk; simp [kA] at hk

/-- The values that Inox gives a type that has a kind are of it for `OfTy`, where those of the
datatypes in it are. -/
theorem ek_ofTy (hO : O.Sound) (hTW : O.TypingWF P)
    (hn : ∀ s, ds s = true → ds.name s [] = s) (hd : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ∀ vars v,
      O.has_type P (.Env [] vars) v (.ADTType s Us) = true → OfTy (pCs P) (pSs P) (.ADTType s Us) v)
    {A : Ty} {k : LK} (h : ekOf τ ds A = some k) {v : Value}
    (hv : O.has_type P (.Env [] vars) v A = true) : OfTy (pCs P) (pSs P) A v := by
  have := kA_ofTyE (n := sizeOf v + 1) (Q := fun E => env_types E = []) hO hTW
    (fun tys vs x y u uenv hE hl => by cases hE; simp [lookup_type] at hl)
    (fun E x v hE => by rw [Inox.Simplified.env_types_bind, hE])
    (fun s args E hE he v _ hv => by
      obtain ⟨tys, vars⟩ := E
      cases hE
      simp only [env_types, resolve_all_empty hO] at he ⊢
      exact hd s args _ (ekOf_dom hn he) vars v hv) _ A (.Env [] vars) v (Nat.lt_succ_self _) (Nat.lt_succ_self _) rfl hv
    (k := k) (by simpa only [env_types, resolve_empty hO] using ekOf_kA hn h)
  simpa only [env_types, resolve_empty hO] using this

end

end Inox.Joined
