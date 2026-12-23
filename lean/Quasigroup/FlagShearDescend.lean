import Quasigroup.FlagShearNecessary
import Quasigroup.LiftAnswer

/-! When the kernel fixes all terminal positions, the quotient acts without requiring a homomorphic section. The same chosen lifts will be used to restore generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Shifts Short Schreier Shifts.Board
universe u v w z
variable {G : Type u} [Group G] {H N : Subgroup G} {e t : ℕ}
variable {D : Type v} [Group D] (π : G →* D) (onto : Function.Surjective π)

def back (π : G →* D) (onto : Function.Surjective π) (y : D) : G := (onto y).choose

theorem lifted (y : D) : π (back π onto y) = y := (onto y).choose_spec

variable (b : Board G) (fix : b.Fixed π.ker)
include fix

theorem equal_action {g f : G} (h : π g = π f) (x : b.X) : g • x = f • x := by
  have t : f⁻¹*g ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  exact inv_smul_eq_iff.mp (by rw [← mul_smul]; exact fix _ t _)

def induced (onto : Function.Surjective π) (b : Board G) (fix : b.Fixed π.ker) : MulAction D b.X where
  smul y x := back π onto y • x
  one_smul x := (equal_action π b fix ((lifted π onto 1).trans (map_one π).symm) x).trans
    (one_smul G x)
  mul_smul y z x := by
    have e : π (back π onto (y*z)) = π (back π onto y * back π onto z) := by
      rw [map_mul,lifted,lifted,lifted]
    exact (equal_action π b fix e x).trans (mul_smul _ _ _)

theorem actions (g : G) (x : b.X) :
    letI := induced π onto b fix
    π g • x = g • x := equal_action π b fix (lifted π onto _) x

theorem as_quotient (g : G) :
    letI := induced π onto b fix
    b.Match g ↔ ∀ x, b.source x = b.target (π g • x) := by
  letI := induced π onto b fix
  exact forall_congr' fun x => by rw [actions π onto b fix]

end QIso.FlagShear

