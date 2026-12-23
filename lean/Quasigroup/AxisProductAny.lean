import Quasigroup.AxisProductGrid

/-! The original tests suffice for every triple of independent slot elements, without requiring the geometric markers themselves to have the prescribed test orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {a b m p : ℕ} {pn : ι → ℕ} (d : Design π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

variable (B : Subgroup (Row pn p (Covering π a)))
set_option synthInstance.maxHeartbeats 150000

open Mixed
variable {J : Type t}
local notation "Aut" => (AddMonoid.End V)ˣ

variable (quiet : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)

variable [Fact p.Prime] [IsSolvable π.ker] (large : 256*(b+1)^3 < a)
open Planes.PlanarSL
set_option maxHeartbeats 2220000
set_option synthInstance.maxHeartbeats 220000
local notation "End" => AddMonoid.End

variable (pass : ∀ t : Fin 3 → Match pn p, wordAct V (d.family large t) [0,1,2] = 0)

def operator (j : Fin 3) (i : Match pn p) : Cell p a →* End V :=
  (Cross.act (action d.chart central p)).comp (lane d large j i)

theorem observed (t : Fin 3 → Match pn p) (j : Fin 3) :
    operator d central large j (t j) (probe p a) = Cross.act (additiveRep G V) (d.family large t j) := by
  apply AddMonoidHom.ext
  intro x
  change Cross.act (motion d.chart central) (fill pn p _ (lane d large j (t j) (probe p a))) x = _
  rw [lane_value]
  exact sign_act d central large t j x

omit [IsSolvable π.ker] in
theorem apart {j k : Fin 3} (n : j ≠ k) (i t : Match pn p) (x y : Cell p a) :
    Commute (operator d central large j i x) (operator d central large k t y) :=
  (independent_slots d large n i t x y).map (Cross.act (action d.chart central p))

include pass in
theorem any_three (t : Fin 3 → Match pn p) (x : Fin 3 → Cell p a) :
    (operator d central large 0 (t 0) (x 0)-1)*
    (operator d central large 1 (t 1) (x 1)-1)*
    (operator d central large 2 (t 2) (x 2)-1) = 0 := by
  apply expand _ _ _ (apart d central large (by decide) _ _)
    (apart d central large (by decide) _ _) (apart d central large (by decide) _ _)
    (generates p a)
  rw [observed,observed,observed]
  exact (product_word (additiveRep G V) (d.family large t)).trans (pass t)

end QIso.AxisProduct

