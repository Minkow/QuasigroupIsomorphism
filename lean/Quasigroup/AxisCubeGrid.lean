import Quasigroup.AxisCubeChange

/-! Upgrade the cubic identity to three arbitrary elements from the three distinct rows. The coefficient group need not have exponent p. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisCube
open Planes Planes.PlanarSL Cross
universe u v w t
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {M : Type u} [AddCommGroup M] {G : Type t} [Group G]
    {p d : ℕ} [Fact p.Prime] [CharP K p] {a b c : I}
local notation "End" => AddMonoid.End
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 13700

variable (φ : (Fin 3 → SL K I) →* End M)
    [Finite M] (order : Nat.card M = p^d)
    (small : Nat.card M ^ 2 < p^(Fintype.card I ^ 3))
    (x : a ≠ b) (y : c ≠ a) (z : c ≠ b)
include order small x y z

theorem all_rows (g h k : SL K I) :
    (row φ 0 g-1) * (row φ 1 h-1) * (row φ 2 k-1) = 0 := by
  let R := compareRows (grid φ p) a b
  let D := fun i v => row φ i v - 1
  have cr {i j : Fin 3} (e : i ≠ j) v : Commute (row φ i v) (R j) :=
    compare_comm φ p a b e v
  have cd {i j : Fin 3} (e : i ≠ j) v w : Commute (row φ i v) (D j w) :=
    (separate_rows φ e v w).sub_right (Commute.one_right _)
  have c₀ : R 0 * (R 1 * R 2) = 0 := by
    rw [←mul_assoc]; exact grid_zero φ Fact.out order small _ _
  have c₁ : R 1 * (R 2 * D 0 g) = 0 := by
    apply rotate ((cr (by decide : (0:Fin 3) ≠ 1) g).sub_left (Commute.one_left _))
      ((cr (by decide : (0:Fin 3) ≠ 2) g).sub_left (Commute.one_left _))
    rw [mul_assoc]
    exact replace _ (row φ 0) x y z (fun v => (cr (by decide) v).mul_right (cr (by decide) v)) c₀ g
  have c₂ : R 2 * (D 0 g * D 1 h) = 0 := by
    apply rotate ((cr (by decide : (1:Fin 3) ≠ 2) h).sub_left (Commute.one_left _))
      ((cd (by decide : (1:Fin 3) ≠ 0) h g).sub_left (Commute.one_left _))
    rw [mul_assoc]
    exact replace _ (row φ 1) x y z (fun v => (cr (by decide) v).mul_right (cd (by decide) v g)) c₁ h
  rw [mul_assoc]
  apply rotate ((cd (by decide : (2:Fin 3) ≠ 0) k g).sub_left (Commute.one_left _))
    ((cd (by decide : (2:Fin 3) ≠ 1) k h).sub_left (Commute.one_left _))
  rw [mul_assoc]
  exact replace _ (row φ 2) x y z (fun v => (cd (by decide) v g).mul_right
    (cd (by decide) v h)) c₂ k

end QIso.AxisCube

