import Quasigroup.FrobeniusPower

/-! Normalization works with every nonzero twisted map and every
solution of the one scalar equation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module SmallRoots
universe u v w t
variable {K : Type u} [Field K] [Finite K] {L : Type v} [Field L] [Finite L] [Algebra K L]
variable {V : Type w} [AddCommGroup V] [Module K V] (ι : L →ₐ[K] End K V)

namespace Model
variable {ι} (D : Model ι)
include D

omit [Finite K] in
theorem extract {y : End K V} (ne : y ≠ 0) (tw : Twisted ι y) :
    ∃ u : K, y ^ finrank K L = algebraMap K (End K V) u ∧ u ≠ 0 := by
  letI : FiniteDimensional K L := Module.Finite.of_finite
  obtain ⟨c,hc,t⟩ := D.coefficient ne tw
  exact ⟨_,D.scalar_power t,Algebra.norm_ne_zero_iff.mpr hc⟩

theorem normalize [Nontrivial V] (large : 1 < finrank K L)
    {y : End K V} (ne : y ≠ 0) (tw : Twisted ι y) {u : K}
    (sc : y ^ finrank K L = algebraMap K (End K V) u) :
    ι (takeNorm L u⁻¹) * y - 1 ≠ 0 ∧ ¬IsUnit (ι (takeNorm L u⁻¹) * y - 1) := by
  letI : FiniteDimensional K L := Module.Finite.of_finite
  obtain ⟨c,hc,t⟩ := D.coefficient ne tw
  have eu : Algebra.norm K c = u := (algebraMap K (End K V)).injective
    ((D.scalar_power t).symm.trans sc)
  let z := takeNorm L u⁻¹
  have good : Algebra.norm K (z*c) = 1 := by
    rw [map_mul,show Algebra.norm K z = u⁻¹ from right_inverse L _,← eu,
      inv_mul_cancel₀ (Algebra.norm_ne_zero_iff.mpr hc)]
  have acted (x : L) : (ι z*y) (D.e x) = D.e ((z*c)*x^(Nat.card K)) := by
    rw [End.mul_apply,t,D.scalar,mul_assoc]
  exact ⟨sub_ne_zero.mpr (D.identity_impossible acted large),D.singular acted good⟩

end Model
end QIso.CyclicMatrix
