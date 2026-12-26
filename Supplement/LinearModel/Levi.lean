import Supplement.LinearModel.Parallel
import Supplement.LinearModel.Slack

/-!
# The parallel relation inside a classical Levi subgroup

The order hypothesis here concerns the full isometry group, not just
the special linear group on which the representation is tested. The
stronger torus bounds absorb this loss down to the least allowed rank.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}
variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP (Ops V) p]
include p

theorem levi_vanish (room : 16 ≤ Fintype.card N) (proper : R.ker ≠ ⊤)
    (big : Nat.card V ^ 36 < Nat.card K ^ Levi.budget (Fintype.card N)) :
    CharP K p ∧ ParallelZero R := by
  letI := defining_of_order p (by omega) proper big (Levi.rectangle room)
  refine ⟨inferInstance,?_⟩
  by_contra bad
  have h : 7 ≤ Fintype.card N := by omega
  have m := moving h bad
  by_cases hi : 3 ≤ Nat.card K
  · obtain ⟨u,w⟩ := split_data p m h hi
    apply big.not_ge
    by_cases q : 5 ≤ Nat.card K
    · exact Levi.large_field room q u
    exact Levi.small_field room (by omega) w
  have q : Nat.card K = 2 := by have := Finite.one_lt_card (α := K); omega
  have t := binary_characteristic K p q
  subst p
  obtain ⟨a,x,c⟩ := binary_cubes m h
  haveI : Nontrivial (Fin (Fintype.card N / 2)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have u := c.alternative
  rw [Fintype.card_fin] at u
  rw [q] at big
  have force {s : ℕ} (e : Levi.budget (Fintype.card N) ≤ s*36)
      (v : 2^s ≤ Nat.card V) : False := by
    have z := Nat.pow_le_pow_left v 36
    rw [←pow_mul] at z
    exact big.not_ge ((Nat.pow_le_pow_right (by decide) e).trans z)
  exact u.elim (force (Levi.cubic room).1) (force (Levi.cubic room).2)

end QIso.Supplement.LinearModel
