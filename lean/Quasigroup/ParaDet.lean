import Quasigroup.ParaStabilizer
import Quasigroup.UnitMotion

/-! The portion of the index inside the setwise stabilizer divides
|Kˣ|. The determinant image need not be the whole group of units. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

namespace Frame
variable (B : Frame (I := I) s G)

variable (q : Quadratic (I := I) s G)

def determinant : fixHalf G I K →* Kˣ := (detMonoidHom.comp B.leftRep).toHomUnits

include q

theorem det_kernel :
    B.determinant.ker ≤ B.part.subgroupOf (fixHalf G I K) := by
  intro g m
  have d : (B.leftMatrix g.val).det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp m)
  let a : SpecialLinearGroup I K := ⟨_,d⟩
  have t (x : I → K) : ((B.levi a)⁻¹*g.val) • (x,(0 : I → K)) = (x,0) := by
    rw [MulAction.mul_smul,B.restricted g]
    change (B.levi a)⁻¹ • (a.val *ᵥ x,0) = _
    rw [←B.position,inv_smul_smul]
  have l : B.levi a ∈ B.part := le_sup_left (a := B.levi.range)
    (show B.levi a ∈ B.levi.range from ⟨_,rfl⟩)
  have r : (B.levi a)⁻¹*g.val ∈ B.part :=
    (le_sup_right : Subgroup.closure {y | ∃ X, s.Good X ∧ B.radical X = y} ≤ B.part)
      (Subgroup.subset_closure (B.pointwise q t))
  change g.val ∈ B.part
  simpa only [mul_inv_cancel_left] using B.part.mul_mem l r

theorem det_divides : B.part.relIndex (fixHalf G I K) ∣ Nat.card Kˣ := by
  apply (Subgroup.index_dvd_of_le (B.det_kernel q)).trans
  rw [Subgroup.index_ker,←Subgroup.card_top (G := Kˣ)]
  exact Subgroup.card_dvd_of_le le_top

theorem det_prime (p : ℕ) [Fact p.Prime] [CharP K p] [Finite K] :
    ¬ p ∣ B.part.relIndex (fixHalf G I K) :=
  fun h => Coefficient.good_units p K (h.trans (B.det_divides q))

end Frame
end QIso.Parabolic
