import Quasigroup.HyperbolicNatural

/-! A small-index stabilizer list for every point of every finite action. The group may be supplied in any of the three concrete models. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable [Finite K] {C : Subgroup (Aut I K)} {b : ℝ}

theorem in_subtype (e : C = elementaryGroup s I) (P : Subgroup C)
    (p : 0 ≤ b) (r : 27000*(1+2*b) ≤ Fintype.card I)
    (i : Real.logb (Nat.card K) P.index ≤ b*(2*Fintype.card I)) :
    ∃ L : List (V I K), (L.length:ℝ) ≤ 26880*b+8 ∧
      ∀ g : C, (∀ z ∈ L, g.val z = z) → g ∈ P := by
  let H := P.map C.subtype
  have k : H.subgroupOf C = P := by
    rw [← Subgroup.comap_subtype]
    apply Subgroup.comap_map_eq_self
    rw [Subgroup.ker_subtype]
    exact bot_le
  have a : H.relIndex (elementaryGroup s I) = P.index := by
    rw [←e,Subgroup.relIndex,k]
  obtain ⟨L,n,d⟩ := small_index H (s := s) p r (by rwa [a])
  rw [←e] at d
  exact ⟨L,n,fun g f => k ▸ (show g ∈ H.subgroupOf C from d ⟨g.property,fixed_iff.mpr f⟩)⟩

theorem point_list {X : Type w} [Finite X] [MulAction C X] (x : X)
    (e : C = elementaryGroup s I) (p : 0 ≤ b) (r : 27000*(1+2*b) ≤ Fintype.card I)
    (i : Real.logb (Nat.card K) (Nat.card X) ≤ b*(2*Fintype.card I)) :
    ∃ L : List (V I K), L.length ≤ ⌊26880*b+8⌋₊ ∧
      ∀ g : C, (∀ z ∈ L, g.val z = z) → g • x = x := by
  let P := MulAction.stabilizer C x
  have t : P.index = Nat.card (MulAction.orbit C x) := by
    rw [Subgroup.index_eq_card,← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer C x)]
  have a : P.index ≤ Nat.card X := t.trans_le
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  letI : Nonempty (MulAction.orbit C x) := ⟨⟨x,1,one_smul _ x⟩⟩
  have l : 0 < P.index := t.symm ▸ Nat.card_pos
  obtain ⟨L,n,h⟩ := in_subtype e P p r ((Real.logb_le_logb_of_le
    (by exact_mod_cast (Finite.one_lt_card (α := K))) (by exact_mod_cast l)
      (by exact_mod_cast a)).trans i)
  exact ⟨L,Nat.le_floor n,h⟩

end QIso.Hyperbolic

