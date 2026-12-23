import Quasigroup.CutIntersection

/-! One ordinary derived subgroup after restricting all primitive images suffices. The total cost pays each primitive index and center once, irrespective of repeated simple factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {I : Type w} (B : I → Block.{u,v} G m)

variable [Finite G] [Fintype I] (t : Separates B)

include t

theorem joint_derived : residual m (⊤ : Subgroup G) = ⁅joint B,joint B⁆ := by
  have r := one_derived (row B) (fun i => (B i).type) (inside_row B) (row_sep B t)
    (inside_perfect B)
  rw [←inside_ambient B,r,map_commutator,←MonoidHom.range_eq_map,range_subtype]

theorem surplus : (residual m (⊤ : Subgroup G)).relIndex (joint B) ≤
    ∏ i, Nat.card (center (B i).R) :=
  center_cost (row B) (fun i => (B i).type) (inside_row B) (row_sep B t)

def price (B : I → Block.{u,v} G m) (i : I) :=
  Nat.card (center (B i).R) * (B i).R.index

theorem cost : (residual m (⊤ : Subgroup G)).index ≤ ∏ i, price B i := by
  rw [←relIndex_mul_index (contained B)]
  simpa only [price,Finset.prod_mul_distrib] using Nat.mul_le_mul (surplus B t) (index B)

theorem repeated {p : ℕ} {b : I → ℕ} (bound : ∀ i, price B i ≤ p^(b i)) :
    (residual m (⊤ : Subgroup G)).index ≤ p^(∑ i, b i) := by
  simp only [←Finset.prod_pow_eq_pow_sum]
  exact (cost B t).trans (Finset.prod_le_prod' fun i _ => bound i)

end QIso.Cut

