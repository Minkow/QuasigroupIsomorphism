import Quasigroup.AxisCubeProduct

/-! Any three commuting images of sufficiently large even-dimensional special linear groups satisfy the cubic identity on the prescribed coefficient group. -/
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

variable (ρ : Rep G M) [Finite M]
    (f g h : SL K I →* G)
    (fg : ∀ x y, Commute (f x) (g y)) (fh : ∀ x y, Commute (f x) (h y))
    (gh : ∀ x y, Commute (g x) (h y))
    (order : Nat.card M = p^d) (small : 2*d < Fintype.card I ^ 3)
    (x : a ≠ b) (y : c ≠ a) (z : c ≠ b)

include fg fh gh order small x y z
theorem separated (u v w : SL K I) :
    (act ρ (f u)-1)*(act ρ (g v)-1)*(act ρ (h w)-1) = 0 := by
  let L := collect f g h fg fh gh
  have e : Nat.card M ^ 2 < p^(Fintype.card I ^ 3) := by
    rw [order,←pow_mul,mul_comm d]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt small
  have m := all_rows ((act ρ).comp L) order e x y z u v w
  change (act ρ (L (Pi.mulSingle 0 u))-1)*(act ρ (L (Pi.mulSingle 1 v))-1)*
    (act ρ (L (Pi.mulSingle 2 w))-1) = 0 at m
  rwa [show L = collect f g h fg fh gh from rfl,read_first,read_second,read_third] at m

end QIso.AxisCube

