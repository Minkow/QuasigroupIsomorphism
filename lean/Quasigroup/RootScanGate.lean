import Quasigroup.RootScanReader
import Quasigroup.RootScanAll
import Quasigroup.RowScanGate

/-! Compare membership of the original action to membership in the image of the embedded elementary group. The reader is run on the selected simple submodule. -/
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
variable (R : Points D) (listed : Lists D M c O C R)

def gate : RowScan.Gate G :=
  let U := reader D.table (generators D B R)
  ⟨fun g => query D.table U (MulAction.toPermHom G D.V g)⟩

theorem gate_iff (g : G) :
    (gate D B R).test g = true ↔ MulAction.toPermHom G D.V g ∈ groupOf (generators D B R) :=
  reader_iff _ _ _

theorem translate (g : G) (a : Y ≃ₗ[K] Y) (eq : ∀ y, ρ g y = a y) :
    MulAction.toPermHom G D.V g = lift D M a := by
  apply Equiv.ext
  intro x
  apply M.e.injective
  exact (M.equivariant g x).trans ((eq _).trans (under D M a x).symm)

variable [Nontrivial Y]
include nz t listed
theorem tests (g : G) (a : Y ≃ₗ[K] Y) (eq : ∀ y, ρ g y = a y) :
    (gate D B R).test g = true ↔ a ∈ (elementaryGroup O.s (Fin n)).map (Trim.embed C) := by
  rw [gate_iff,generated D B M c O C nz t R listed,translate D M g a eq,mapRoot,
    ←Subgroup.map_map]
  exact Subgroup.mem_map_iff_mem (faithful D M)

end QIso.RootScan

