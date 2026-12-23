import Quasigroup.AxisPlanPrice
import Quasigroup.CentralOrbitTable
import Quasigroup.CutRouterCompile

/-! Join the lifted tables. Every slot label is the image of an element of the prescribed prime-field special linear group in that same row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open AxisProduct SliceLift GridPanel CentralOrbit Separation Parabolic
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {pn : ι → ℕ} [∀ i, Fact (pn i).Prime]
    {a b m p N : ℕ} {k : ι → ℕ} {large : 256*(b+1)^3 < a}
    (d : Chart π pn a b)
    (A : ∀ i, Plan (roof π a i) (pn i) a b (k i) large)
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 208000
set_option synthInstance.maxSize 12000

variable [Fintype ι] (pos : ∀ i, 0 < k i) (vol : ∏ i, k i ≤ 2^N)

variable [Finite G] [Fact p.Prime] (room : 4*N ≤ m) (ok : 0 < m)
set_option maxHeartbeats 2710000
set_option synthInstance.maxHeartbeats 300000

def perRow (i : Match pn p) :
    Detector.Table p m (retained A i) Side := by
  letI : Finite (C i.val) := Finite.of_surjective _ (d.onto_roof i.val)
  exact CentralOrbit.table (InnerLayer.central _) (d.onto_roof i.val) (active A i.val i.property)
    (shows d A i) (commutes d A i) ok (component_bound pos vol room i.val)

def geometry (P : CutRouter.Presentation π) (w : P.Model) : Geometry (design d A) large p m (2^(28*N)) where
  keep := keep A p
  J := (i : Match pn p) × Side
  test := TableProduct.join (perRow d A pos vol room ok) ok
  slot := by
    rintro t ⟨i,j⟩
    exact ⟨i,take d A i t j,rfl⟩
  cost := cost d A pos vol p
  route := CutRouter.compile d A (fun i => (A i).roots) P w p

end QIso.AxisPlan

