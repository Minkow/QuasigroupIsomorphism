import Quasigroup.CubicGrid

/-! Replacing the three ratios one at a time proves vanishing
for the original three single-plane differences. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {M : Type z} [AddCommGroup M]
variable {A : Fin 3 × I → End M} {r : K → End M} {v : M} {a b : I} {p d : ℕ}

namespace PlanarSL
open Matrix Cross
variable [Field K] [Fintype I] [DecidableEq I] {c : I}

local notation "Grid" => Fin 3 → SL K I
variable (φ : (Fin 3 → SL K I) →* End M)

def singleRow (p : ℕ) (a : I) (i : Fin 3) := φ (planeLetter K p i a) - 1

theorem compare_comm (p : ℕ) (a b : I) {i j : Fin 3} (e : i ≠ j) (g : SL K I) :
    Commute (row φ i g) (compareRows (grid φ p) a b j) :=
  (separate_rows φ e g _).sub_right (separate_rows φ e g _)

theorem active_comm (p : ℕ) (a : I) {i j : Fin 3} (e : i ≠ j) (g : SL K I) :
    Commute (row φ i g) (singleRow φ p a j) :=
  (separate_rows φ e g _).sub_right (Commute.one_right _)

theorem grid_direct [Finite M] [Fact p.Prime] [CharP K p] (order : Nat.card M = p^d)
    (small : Nat.card M ^ 2 < p^(Fintype.card I ^ 3))
    (x : a ≠ b) (y : c ≠ a) (z : c ≠ b) :
    tri (singleRow φ p a) = 0 := by
  let R := compareRows (grid φ p) a b
  let U := singleRow φ p a
  have convert (i : Fin 3) (X : End M) (s : ∀ g, Commute (row φ i g) X)
      (h : R i * X = 0) : U i * X = 0 :=
    one_plane X (row φ i) x y z s h
  have exchange (i j : Fin 3) (e : i ≠ j) : Commute (U i) (R j) :=
    (compare_comm φ p a b e _).sub_left (Commute.one_left _)
  have m : U 0 * (R 1 * R 2) = 0 := by
    refine convert 0 _ (fun g => (compare_comm φ p a b (by decide) g).mul_right
      (compare_comm φ p a b (by decide) g)) ?_
    rw [←mul_assoc]; exact grid_zero φ Fact.out order small _ _
  have n : U 1 * (U 0 * R 2) = 0 := by
    refine convert 1 _ (fun g => (active_comm φ p a (by decide) g).mul_right
      (compare_comm φ p a b (by decide) g)) ?_
    rw [←mul_assoc,←(exchange 0 1 (by decide)).eq,mul_assoc,m]
  have e : Commute (U 0) (U 1) :=
    (active_comm φ p a (i := 0) (j := 1) (by decide) _).sub_left (Commute.one_left _)
  have f : Commute (U 0*U 1) (U 2) :=
    ((active_comm φ p a (i := 2) (j := 0) (by decide) _).sub_left
      (Commute.one_left _)).symm.mul_left
      ((active_comm φ p a (i := 2) (j := 1) (by decide) _).sub_left (Commute.one_left _)).symm
  change U 0*U 1*U 2 = 0
  rw [f.eq]
  refine convert 2 _ (fun g => (active_comm φ p a (by decide) g).mul_right
    (active_comm φ p a (by decide) g)) ?_
  rw [←((exchange 0 2 (by decide)).mul_left (exchange 1 2 (by decide))).eq,
    e.eq,mul_assoc,n]

end PlanarSL
end QIso.Planes
