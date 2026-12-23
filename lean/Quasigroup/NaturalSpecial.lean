import Quasigroup.NaturalStar
import Quasigroup.SLGenerate

/-! Elementary shears generate every required determinant-one matrix inside the actual image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

theorem Full.contains (full : Full ρ) (M : Matrix I I K) (d : M.det = 1) :
    ∃ g, ρ g = M := by
  let H : Subgroup (SpecialLinearGroup I K) :=
    { carrier := {x | ∃ g, ρ g = x.val}
      one_mem' := ⟨1,map_one ρ⟩
      mul_mem' := by
        rintro x y ⟨g,a⟩ ⟨h,b⟩
        exact ⟨g*h,by rw [map_mul,a,b,SpecialLinearGroup.coe_mul]⟩
      inv_mem' := by
        rintro x ⟨g,e⟩
        refine ⟨g⁻¹,?_⟩
        apply ((Group.isUnit g).map ρ).mul_left_inj.mp
        rw [←map_mul,_root_.inv_mul_cancel,map_one,e,←SpecialLinearGroup.coe_mul,
          _root_.inv_mul_cancel,SpecialLinearGroup.coe_one] }
  have h : H = ⊤ := BlockTest.generated (fun i j n x => full i j n x)
  have w : (⟨M,d⟩ : SpecialLinearGroup I K) ∈ H := by rw [h]; trivial
  exact w

end QIso.Twins.Natural
