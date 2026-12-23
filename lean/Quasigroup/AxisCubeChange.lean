import Quasigroup.CubicDirect
import Quasigroup.AxisRankCopies

/-! A ratio of two plane tests normally generates its whole row. With a commuting tail, the first factor may therefore be replaced by an arbitrary row element. -/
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

variable (X : End M) (φ : SL K I →* End M)

theorem replace (x : a ≠ b) (y : c ≠ a) (z : c ≠ b)
    (comm : ∀ g, Commute (φ g) X)
    (zero : (φ (single a (PlanarSL.turn K p))-φ (single b (PlanarSL.turn K p)))*X = 0)
    (g : SL K I) : (φ g-1)*X = 0 := by
  haveI := hold_normal φ X comm
  have e := ratio_normal x y z (hold_ratio φ X _ _ zero)
  rw [sub_mul,one_mul,sub_eq_zero]
  exact (show g ∈ hold φ X by rw [e]; trivial)

omit [Fact p.Prime] [CharP K p] in
theorem rotate {A B C : End M} (h : Commute A B) (k : Commute A C)
    (zero : A*B*C = 0) : B*(C*A) = 0 := by
  rw [←mul_assoc,←(h.mul_right k).eq,←mul_assoc,zero]

end QIso.AxisCube

