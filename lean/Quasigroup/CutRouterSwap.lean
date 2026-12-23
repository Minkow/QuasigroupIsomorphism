import Quasigroup.AxisProductSplit

/-! A commutator in the stable derived group has the same action after either lift is changed by a kernel element. Neither action is assumed faithful. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open Subgroup Separation Short AxisSteps
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C] {L : Type w} [Group L]
    {π : G →* C} {ρ : G →* L} {J : Subgroup G}
    {x y t : G} (central : ⁅J,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 720000

include central

theorem swap (same : π x = π y) (m : t ∈ J) :
    ρ ⁅x,t⁆ = ρ ⁅y,t⁆ := by
  let a := y⁻¹*x
  have k : a ∈ π.ker := by
    rw [MonoidHom.mem_ker,show a = y⁻¹*x from rfl,map_mul,map_inv,same,inv_mul_cancel]
  have c : Commute (ρ t) (ρ a) := by
    rw [←commutatorElement_eq_one_iff_commute,←map_commutatorElement]
    exact MonoidHom.mem_ker.mp (central (commutator_mem_commutator m k))
  have e : x = y*a := (mul_inv_cancel_left y x).symm
  rw [map_commutatorElement,map_commutatorElement,e,map_mul,commutatorElement_def,
    commutatorElement_def,mul_inv_rev,mul_assoc _ (ρ a),←c.eq]
  simp only [←mul_assoc,mul_inv_cancel_right]

theorem replace (same : π x = π y) (m : t ∈ J) :
    ρ ⁅t,x⁆ = ρ ⁅t,y⁆ := by
  rw [←commutatorElement_inv,←commutatorElement_inv y,map_inv,map_inv,swap central same m]

end QIso.CutRouter

