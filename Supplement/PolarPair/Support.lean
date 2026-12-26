import Supplement.PolarPair.Values
import Supplement.PolarPair.Rotation
import Supplement.Rotation.Filter

/-!
# The packet centralizes the first two coordinates
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 8 ≤ n}

theorem first_edge (m : 8 ≤ n) : site m 0 ≠ site m 1 := apart m (by decide)

namespace Packet
variable (B : Packet C m)

theorem clear {i j : Fin 8} (ri : i.val ≤ 1) (rj : j.val ≤ 1) (ij : site m i ≠ site m j)
    (c : K) : Commute B.matrix (linear C (BlockTest.move K ij c)) := by
  have e := B.fix_E (i := site m i) (apart m (by omega)) (apart m (by omega))
  have l := B.fix_F (i := site m j) (apart m (by omega)) (apart m (by omega))
    (before m (by omega))
  exact (elementary_step C ij c).commutes B.iso l (by rw [map_smul,e])

theorem rotation (c : K) :
    Commute (linear C (Rotation.rot (first_edge m).symm c)) B.matrix := by
  rw [Rotation.rot,map_mul,map_mul]
  exact ((B.clear (by decide) (by decide) (first_edge m).symm _).symm.mul_left
    (B.clear (by decide) (by decide) (first_edge m) _).symm).mul_left
    (B.clear (by decide) (by decide) (first_edge m).symm _).symm

end Packet

end QIso.Supplement.PolarPair
