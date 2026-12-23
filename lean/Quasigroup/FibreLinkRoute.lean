import Quasigroup.FibreLinkBase

/-! The image of a coordinate kernel determines a relation on indices. Trivial slots can have identical kernels, so the argument uses inverse and composition laws without selecting a permutation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
variable {K : I → Type u} [∀ i, Group (K i)] {p : H →* G} (D : Extension K p)
  (B : Extension.Tests p J)
def Route (g : H) (i k : I) := ∀ x, D.byLift g x k = 1 ↔ x i = 1

namespace Route
variable {D} {g h : H} {i k l : I}

theorem comp (a : Route D g i k) (b : Route D h k l) : Route D (h*g) i l := by
  intro x
  rw [map_mul,MulAut.mul_apply]
  exact (b _).trans (a _)

theorem inv (a : Route D g i k) : Route D g⁻¹ k i := by
  intro x
  have e := a (D.byLift g⁻¹ x)
  rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one] at e
  exact e.symm

theorem inner (D : Extension K p) (z : ∀ i, K i) (i : I) : Route D (D.shift z) i i := by
  intro x
  rw [D.by_shift,MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply]
  constructor
  · intro a
    have u := congrArg (fun y => (z i)⁻¹ * y * z i) a
    simpa only [←mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,mul_one,
      mul_inv_cancel_right,inv_mul_cancel_right] using u
  intro e
  rw [e,mul_one,mul_inv_cancel]

theorem over (a : Route D g i k) (t : p g = p h) : Route D h i k := by
  obtain ⟨z,rfl⟩ := (D.adjust g h).mp t
  exact (inner D z i).comp a

theorem source (m : D.Respects) (g : H) (k : I) : ∃ i, Route D g i k := m g k

theorem target (m : D.Respects) (g : H) (i : I) : ∃ k, Route D g i k := by
  obtain ⟨k,h⟩ := source m g⁻¹ i
  exact ⟨k,by simpa using h.inv⟩

end Route
end QIso.FibreLink

