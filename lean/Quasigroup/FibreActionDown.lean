import Quasigroup.FibreActionOrbit

/-! Each removed element acts trivially on all orbit labels. The converse will only be needed for elements in the independent product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable (B : Board H) (N : Subgroup H)

variable [N.Normal]

def down : H →* Perm (Classes B N) := {
    toFun g := {
      toFun := move B N g
      invFun := move B N g⁻¹
      left_inv := fun x => by rw [←mul,inv_mul_cancel,one]
      right_inv := fun x => by rw [←mul,mul_inv_cancel,one]
    }
    map_one' := Equiv.ext (one B N)
    map_mul' g h := Equiv.ext (mul B N g h)
  }

theorem fixes (g : H) (y : B.X) :
    down B N g (name B N y) = name B N y ↔ ∃ x ∈ N, B.act x y = B.act g y := by
  rw [eq_comm]
  exact eq B N y _

theorem killed {g : H} (h : g ∈ N) : down B N g = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨y,rfl⟩ := onto B N x
  exact (fixes B N g y).mpr ⟨_,h,rfl⟩

end QIso.FibreAction

