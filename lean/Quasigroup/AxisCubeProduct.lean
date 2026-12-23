import Quasigroup.AxisCubeGrid

/-! A grid may be given by three individually specified homomorphisms. Their images only need to commute pairwise. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisCube
open Planes Planes.PlanarSL Cross
universe u v w t
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {M : Type u} [AddCommGroup M] {G : Type t} [Group G]
    {p d : ℕ} [Fact p.Prime] [CharP K p] {a b c : I}
local notation "End" => AddMonoid.End
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 13700

variable {Y : Type w} [Group Y] (u v w : Y →* G)
    (uv : ∀ x y, Commute (u x) (v y)) (uw : ∀ x y, Commute (u x) (w y))
    (vw : ∀ x y, Commute (v x) (w y))

def collect (uv : ∀ x y, Commute (u x) (v y)) (uw : ∀ x y, Commute (u x) (w y))
    (vw : ∀ x y, Commute (v x) (w y)) : (Fin 3 → Y) →* G where
  toFun x := u (x 0)*v (x 1)*w (x 2)
  map_one' := by simp
  map_mul' x y := by
    simp only [Pi.mul_apply,map_mul]
    rw [(uv _ _).mul_mul_mul_comm,((uw _ _).mul_left (vw _ _)).mul_mul_mul_comm]

include uv uw vw
theorem read_first (x : Y) : collect u v w uv uw vw (Pi.mulSingle 0 x) = u x := by
  simp [collect]

theorem read_second (x : Y) : collect u v w uv uw vw (Pi.mulSingle 1 x) = v x := by
  simp [collect]

theorem read_third (x : Y) : collect u v w uv uw vw (Pi.mulSingle 2 x) = w x := by
  simp [collect]

end QIso.AxisCube

