import Quasigroup.AxisProductAny
import Quasigroup.CutRouterPair

/-! An obligation entirely in the internal covers. The retained natural index is charged, with no projection-kernel multiplier. The data do not refer to any input module. -/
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

variable {n : ℕ}
set_option maxHeartbeats 2630000

structure Geometry (d : Design π pn a b) (large : 256*(b+1)^3 < a)
    (p m n : ℕ) [Fact p.Prime] where
  keep : Subgroup (Row pn p (Covering π a))
  J : Type u
  test : Detector.Table p m keep J
  slot : ∀ i j, ∃ t : Match pn p, test.signs i j ∈ (lane d large i t).range
  cost : (keep.map (restrictNatural π a pn p)).index ≤ n
  route : CutRouter.Route π (source (extend keep)) a

namespace Geometry
variable (T : Geometry d large p m n)

include pass central in
theorem holds :
    letI := units V
    (T.test.map (action d.chart central p)).passes V := by
  letI := units V
  intro f
  choose t x e using fun i => show ∃ t : Match pn p, ∃ x,
      lane d large i t x = T.test.signs i (f i) from T.slot i (f i)
  have h := any_three d central large pass t x
  let r := Cross.act (action d.chart central p)
  change (r (lane d large 0 (t 0) (x 0))-1)*
    (r (lane d large 1 (t 1) (x 1))-1)*(r (lane d large 2 (t 2) (x 2))-1) = 0 at h
  rw [e,e,e] at h
  unfold wordAct
  rw [←product_word]
  exact h

omit [Finite G] [Fintype ι] [IsSolvable π.ker] in
theorem limit : (source (extend T.keep)).index ≤ n :=
  (exact_cost d.chart T.keep).le.trans T.cost

end Geometry

end QIso.AxisProduct

