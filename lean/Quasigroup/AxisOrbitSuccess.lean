import Quasigroup.AxisOrbitMany

/-! Translate the centralizer estimate to a lower bound on the number of successful kernel conjugators. All letters use the same conjugator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

open MulAction
variable {W : Type v} [Group W] (π : G →* W) (H : Subgroup G)

variable [Finite G] [Fact p.Prime] [Fact q.Prime] {s : Fin 3 → G}
    (prime : IsPGroup p π.ker) (cop : q.Coprime p) (tame : Common s q)
    (pos : ∀ i, π (s i) ∈ H.map π)

variable (a : good π.ker H s)
    {d b : ℕ} (degree : H.index ≤ 2^d)
    (h : Light π.ker H (atPoint π H a) p d r)

include prime cop tame degree h in
theorem success (count : 0 < r) (fit : 6*d ≤ b*r) :
    Nat.card π.ker ≤ 2^b * Nat.card (good π.ker H s) := by
  let t := atPoint π H a
  let C := π.ker ⊓ Layer.axis H t
  have sub : C ≤ π.ker := inf_le_left
  have u : H.relIndex π.ker ≤ 2^b * H.relIndex C :=
    local_rate H prime cop t (same π H tame a) ((size_le π H).trans degree) h count fit
  have m := Nat.mul_le_mul_left (Nat.card (H.subgroupOf π.ker)) u
  rw [mul_left_comm _ (2^b)] at m
  refine (H.subgroupOf π.ker).card_mul_index.symm.trans_le (m.trans
    (Nat.mul_le_mul_left _ (many H _ sub a.val _ ?_)))
  intro x y i
  have v : y.val⁻¹ ∈ Layer.axis H t := (Layer.axis _ _).inv_mem y.property.2
  have cent : (t i).val*y.val⁻¹ = y.val⁻¹*(t i).val :=
    mem_centralizer_iff.mp v _ (Set.mem_range_self i)
  have eq : MulAut.conj y.val⁻¹ (t i).val = (t i).val := by
    rw [MulAut.conj_apply,←cent,mul_inv_cancel_right]
  change MulAut.conj (x.val.val*y.val⁻¹*a.val.val) (s i) ∈ H
  rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply]
  change MulAut.conj x.val.val (MulAut.conj y.val⁻¹ (t i).val) ∈ H
  rw [eq,MulAut.conj_apply]
  exact H.mul_mem (H.mul_mem x.property (t i).property) (H.inv_mem x.property)

end QIso.AxisOrbit

