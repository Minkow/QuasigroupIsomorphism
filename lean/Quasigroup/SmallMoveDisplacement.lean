import Quasigroup.SmallMoveCopies

/-! Displacement size is constant on conjugacy classes. If it is at most p to the s then all displacement vectors are sums of s fixed directions with prime-field coefficients. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {S W : List G} {U : List X} {b n a s p : ℕ}

open Module

theorem unshift [Finite X] (x g : AddAut X) :
    Nat.card (moved (g*x*g⁻¹)) ≤ Nat.card (moved x) := by
  have l : moved (g*x*g⁻¹) ⊆ g '' moved x := by
    rintro _ ⟨v,rfl⟩
    refine ⟨_,⟨g⁻¹ v,rfl⟩,?_⟩
    rw [map_sub]
    change g (x (g⁻¹ v)) - g (g⁻¹ v) = g (x (g⁻¹ v)) - v
    rw [show g (g⁻¹ v) = v from g.apply_symm_apply v]
  exact (Set.ncard_le_ncard l).trans Set.ncard_image_le

theorem extend_basis (r : n ≤ s) (v : Fin n → X) (f : X → Fin n → ℕ)
    (P : Set X) (cover : ∀ t ∈ P, ∑ i, f t i • v i = t)
    (small : ∀ t i, f t i < p) (hp : 0 < p) :
    ∃ (u : Fin s → X) (c : X → Fin s → Fin p), ∀ t ∈ P, ∑ i, (c t i).val • u i = t := by
  let e := Fin.castLEEmb r
  let u := Function.extend e v (fun _ => 0)
  let c (t : X) := Function.extend e (fun i => (⟨f t i,small t i⟩ : Fin p))
    (fun _ => ⟨0,hp⟩)
  refine ⟨u,c,fun t ht => ?_⟩
  refine (Fintype.sum_of_injective e e.injective (fun i => f t i • v i)
    (fun j => (c t j).val • u j) ?_ ?_).symm.trans (cover _ ht)
  · intro i h
    simp only [u,Function.extend_apply' _ _ _ h,smul_zero]
  · intro i
    dsimp only
    rw [show u (e i) = v i from e.injective.extend_apply ..]
    dsimp only [c]
    rw [e.injective.extend_apply]

theorem basis_of_range [Fact p.Prime] [Module (ZMod p) X] [Finite X]
    (g : AddAut X) (h : Nat.card (moved g) ≤ p^s) :
    ∃ (u : Fin s → X) (c : X → Fin s → Fin p), ∀ x, ∑ i, (c x i).val • u i = g x - x := by
  let δ := g.toAddMonoidHom - AddMonoidHom.id X
  let D := AddSubgroup.toZModSubmodule p δ.range
  let f := finBasis (ZMod p) D
  have bound : finrank (ZMod p) D ≤ s := by
    apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    have b : Nat.card D = p ^ finrank (ZMod p) D := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [←b]
    exact h
  let val (x : X) : D := ⟨δ x,x,rfl⟩
  let t (x : D) (i) := (f.repr x i).val
  obtain ⟨u,c,expand⟩ := extend_basis bound (fun i => f i) t Set.univ
    (by
      intro x _
      simpa only [t,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] using f.sum_repr x)
    (fun _ _ => ZMod.val_lt _) (Fact.out : p.Prime).pos
  refine ⟨fun i => u i,fun x => c (val x),fun x => ?_⟩
  have e := congrArg D.subtype (expand (val x) (Set.mem_univ _))
  rw [map_sum] at e
  simp only [map_nsmul] at e
  exact e

end QIso.SmallMove

