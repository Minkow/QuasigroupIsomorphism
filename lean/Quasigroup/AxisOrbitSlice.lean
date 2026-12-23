import Quasigroup.AxisOrbitSeries

/-! The contribution of a central step R ≤ L ≤ N to one N-orbit has denominator R(H ∩ L). This subgroup is normal inside L and invariant under H. No normality of the stabilizer H is assumed. -/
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

open Cross
variable (H : Subgroup G) [L.Normal] [R.Normal]

structure Layer (N L R : Subgroup G) : Prop where
  step : R ≤ L
  low : L ≤ N
  cent : ⁅N,L⁆ ≤ R

namespace Layer
variable (s : Layer N L R)

include s in
omit [L.Normal] [R.Normal] in
theorem normal : ((mid H L R).subgroupOf L).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have m := s.cent (commutator_mem_commutator (s.low g.property) x.property)
  have v : ⁅g.val,x.val⁆ * x.val ∈ mid H L R := (mid H L R).mul_mem (mem_sup_left m) hx
  rw [commutatorElement_def,inv_mul_cancel_right] at v
  exact v

theorem stable (g : H) : mid H L R ≤ (mid H L R).comap (MulAut.conj g.val) := by
  refine sup_le (fun y e => mem_sup_left ((inferInstance : R.Normal).conj_mem y e g.val)) ?_
  intro y e
  exact mem_sup_right (show g.val*y*g.val⁻¹ ∈ H ⊓ L from
    ⟨H.mul_mem (H.mul_mem g.property e.1) (H.inv_mem g.property),
      (inferInstance : L.Normal).conj_mem y e.2 g.val⟩)

def space (s : Layer N L R) : Type u :=
  letI := normal H s
  Additive (L ⧸ (mid H L R).subgroupOf L)

end Layer

end QIso.AxisOrbit

