import Quasigroup.IntervalFrame
import Quasigroup.LayerMass

/-! The class estimate for an actual normal subgroup. The remaining
inputs concern small abelian layers and local changes of coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {p r : ℕ}

open Corners
variable {I : Type w} [Fintype I] {g : I → G}

def Thin (H : Subgroup G) [H.Normal] (p r i : ℕ) :=
  (Nat.card (piece H i))^10 < p^(r^2)

structure Geometry (H : Subgroup G) [H.Normal] (p r : ℕ) (g : I → G) : Prop where
  pair : ∀ i, 0 < i → Thin H p r i → PairFixed H g i
  layout : ∀ s n, (∀ j, Within s n j → Thin H p r j) →
    Nonempty ((concrete H s n).Layout g)

theorem below (big : 1 < p) (pos : 0 < r) [Group.IsNilpotent H]
    (hi : 0 < i) (m : i ∉ heavy H p r (Group.nilpotencyClass H)) :
    Thin H p r i := by
  by_cases h : i ≤ Group.nilpotencyClass H
  · exact lt_of_not_ge (fun k => m (charged.mpr ⟨⟨hi,h⟩,k⟩))
  have z : level H i = ⊥ :=
    (class_iff.mpr le_rfl : ClassLE H (Group.nilpotencyClass H)).kills (by omega)
  rw [Thin,trivial_size z,one_pow]
  exact Nat.one_lt_pow (by exact (pow_pos pos _).ne') big

theorem numeric {a b : ℕ} (h : a ≤ b) : classCap a ≤ classCap b :=
  Nat.add_le_add h (Nat.mul_le_mul (Nat.add_le_add_right h _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))

namespace Geometry
variable (d : Geometry H p r g) (base : 1 < p) (pos : 0 < r)
include d base pos

theorem bound [Group.IsNilpotent H] :
    Group.nilpotencyClass H ≤ classCap (heavy H p r (Group.nilpotencyClass H)).card := by
  apply Corners.bound.{u,w}
  intro s n le h
  have th (j : ℕ) (w' : Within s n j) : Thin H p r j :=
    below base pos w'.pos (h _ w'.1 w'.2)
  obtain ⟨t⟩ := d.layout s n th
  exact t.window (fun i m q => d.pair i m (below base pos m q)) (separated le)

theorem estimate [Finite G] (pg : IsPGroup p H) [Fact p.Prime] {w b : ℕ}
    (order_le : Nat.card H ≤ 2^w) (ratio : w*10 ≤ r^2*b) :
    ClassLE H (classCap b) := by
  haveI := pg.isNilpotent
  have t := (count order_le base (Group.nilpotencyClass H) r).trans ratio
  exact class_iff.mpr ((d.bound base pos).trans
    (numeric (Nat.le_of_mul_le_mul_left t (pow_pos pos _))))

end Geometry

end QIso.Weighted
