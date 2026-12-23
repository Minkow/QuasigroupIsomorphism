import Quasigroup.LinearScanGate

/-! Transport the cached tests to the reference action over its own field, using only equivariance of the interpreted data. -/
set_option autoImplicit false
namespace QIso.LinearScan
open Module CyclicField KeySpace FlagScan Trim
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type v} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

noncomputable def splitBasis :=
  (basis D M).equivFun.trans (separate K (dim D))

theorem reads (a : G) (g : Y ≃ₗ[K] Y) (agree : ∀ y, ρ a y = g y) :
    (build D).test a = true ↔ Aligned (splitBasis D M) g := by
  rw [build_iff]
  have h (x : D.V) :
      ((front (coord D x) = 0 → a • x = x) ∧ back (coord D (a • x)) = back (coord D x)) ↔
        (((splitBasis D M) (M.e x)).1 = 0 → g (M.e x) = M.e x) ∧
          ((splitBasis D M) (g (M.e x))).2 = ((splitBasis D M) (M.e x)).2 := by
    rw [front_zero D M,back_eq D M,←M.e.injective.eq_iff (a := a • x) (b := x),
      M.equivariant,agree]
    rfl
  constructor
  · intro r y
    obtain ⟨x,rfl⟩ := M.e.surjective y
    exact (h x).mp (r x)
  · exact fun r x => (h x).mpr (r (M.e x))

end QIso.LinearScan

