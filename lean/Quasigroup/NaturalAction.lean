import Quasigroup.TwinAxis

/-! Put any linear action together with its inverse transpose. The doubled space carries its evaluation pairing in every characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

def shape (K : Type v) [Field K] : Shape K :=
  ⟨RingEquiv.refl _,fun _ => rfl,1,one_mul _⟩

def doubled : DistribMulAction G (V I K) where
  smul g x := (ρ g *ᵥ x.1,(ρ g⁻¹)ᵀ *ᵥ x.2)
  one_smul x := by
    change (ρ 1 *ᵥ x.1,(ρ (1:G)⁻¹)ᵀ *ᵥ x.2) = x
    rw [inv_one,map_one,transpose_one,one_mulVec,one_mulVec]
  mul_smul g h x := by
    change (ρ (g*h) *ᵥ x.1,(ρ (g*h)⁻¹)ᵀ *ᵥ x.2) =
      (ρ g *ᵥ ρ h *ᵥ x.1,(ρ g⁻¹)ᵀ *ᵥ (ρ h⁻¹)ᵀ *ᵥ x.2)
    rw [_root_.mul_inv_rev,map_mul,map_mul,transpose_mul,mulVec_mulVec,mulVec_mulVec]
  smul_zero g := by
    change (ρ g *ᵥ (0 : I → K),(ρ g⁻¹)ᵀ *ᵥ (0 : I → K)) = _
    rw [mulVec_zero,mulVec_zero]; rfl
  smul_add g x y := by
    change (ρ g *ᵥ (x.1+y.1),(ρ g⁻¹)ᵀ *ᵥ (x.2+y.2)) = _
    rw [mulVec_add,mulVec_add]
    rfl

theorem dot (g : G) (x y : I → K) :
    (ρ g *ᵥ x) ⬝ᵥ ((ρ g⁻¹)ᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,←map_mul,inv_mul_cancel,map_one,one_mulVec]

theorem isometry (g : G) : letI := doubled ρ
    Signed.Isometry (shape K) I g := by
  letI := doubled ρ
  intro x y
  change (ρ g *ᵥ x.1) ⬝ᵥ ((ρ g⁻¹)ᵀ *ᵥ y.2) - 1 * (((ρ g⁻¹)ᵀ *ᵥ x.2) ⬝ᵥ (ρ g *ᵥ y.1)) =
    x.1 ⬝ᵥ y.2 - 1 * (x.2 ⬝ᵥ y.1)
  rw [dot,dotProduct_comm ((ρ g⁻¹)ᵀ *ᵥ x.2),dot,dotProduct_comm y.1]

theorem halves (g : G) (d : Side) : letI := doubled ρ
    Preserves K I d g := by
  letI := doubled ρ
  intro x
  cases d
  · change (ρ g *ᵥ x.1,(0 : I → K)) = (ρ g *ᵥ x.1,(ρ g⁻¹)ᵀ *ᵥ (0 : I → K))
    rw [mulVec_zero]
  change ((0 : I → K),(ρ g⁻¹)ᵀ *ᵥ x.2) = (ρ g *ᵥ (0 : I → K),(ρ g⁻¹)ᵀ *ᵥ x.2)
  rw [mulVec_zero]

end QIso.Twins.Natural
