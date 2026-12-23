import Quasigroup.RootScanChoice
import Quasigroup.RowScanPlanner

/-! A uniform executable planner. Classifying the branch, reading the natural coordinates and testing the resulting subgroup are all computed from the input list and decoded scalar table. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic Hyperbolic PlaneScan
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)
    (nz : c ≠ 0) (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))

def plan : RowScan.Gate G :=
  match FormScan.fast S D with
  | none => LinearScan.build D
  | some A =>
    let F := FormScan.read A
    gate D F (PlaneScan.solve S D F (Trim.pairs D.rank))

open Clifford Tensor Tensor.Problem
def planner (p : ℕ) [Fact p.Prime] : RowScan.Planner.{u} p where
  run _ _ S _ D := plan S D
  valid Q N S gen D T a wide _ b := by
    obtain ⟨P⟩ := a
    obtain ⟨M⟩ := b
    cases e : FormScan.fast S D with
    | none =>
      have h := FormScan.no_table T S gen D M P e
      simp only [plan,e]
      exact LinearScan.correct T h D M
    | some A =>
      obtain ⟨O,std,h,c,n,t⟩ := FormScan.table T S gen D M P e (by omega)
      simp only [plan,e]
      exact correct T S gen D M P O h _ c t std wide n

end QIso.RootScan

