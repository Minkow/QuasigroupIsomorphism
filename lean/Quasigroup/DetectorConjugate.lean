import Quasigroup.DetectorMove

/-! The conjugation action of the final group on each unipotent direction is recovered from the normalization law of the marker. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000


namespace Elementary
variable {Q : Type j} [Group Q]

variable (T : Marker p H P s)

include T in
theorem inside (h : H) (u : P) : h.val*u.val*h.val⁻¹ ∈ P := by
  obtain ⟨v,e⟩ := T.normalizes h⁻¹ u
  change u.val*h.val⁻¹ = h.val⁻¹*v.val at e
  rw [mul_assoc,e,mul_inv_cancel_left]
  exact v.property

def turn (h : H) : P →* P :=
  ((MulAut.conj h.val).toMonoidHom.comp P.subtype).codRestrict P (inside T h)

theorem turn_apply (h : H) (u : P) : (turn T h u).val = h.val*u.val*h.val⁻¹ := rfl

theorem turn_one (u : P) : turn T 1 u = u := by
  apply Subtype.ext
  rw [turn_apply,Subgroup.coe_one,one_mul,inv_one,mul_one]

theorem turn_mul (g h : H) (u : P) :
    turn T (g*h) u = turn T g (turn T h u) := by
  apply Subtype.ext
  simp only [turn_apply,Subgroup.coe_mul,mul_inv_rev,mul_assoc]

end Elementary

end QIso.Detector

