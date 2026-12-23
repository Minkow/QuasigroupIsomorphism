import Quasigroup.KernelScanCompute
import Quasigroup.KernelScanCached

/-! Caching preserves the three lists, including the order and multiplicity of their entries. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
open QuotientScan NormalList
variable [Finite G] {Y : Type v} [MulAction G Y] [DecidableEq Y]
    (D : Data G) (U : List Y) (S : List G) (m n b : ℕ)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192

def fast : Files G :=
  letI := D.dec
  let T := stableKeys U m S b
  let K := (Sims.lifter D.view D.points U (n+m) S).kernel
  let N := (Sims.lifter D.view D.points U (n+m) T).kernel
  ⟨T,(Sims.memo U m K).selected,strip U m S b b (Sims.memo U m N).selected⟩

omit [Finite G] in
theorem fast_eq : fast D U S m n b = compute D U S m n b := by
  simp only [fast,stable_eq,Sims.chosen,strip_eq,compute,generate]

end QIso.KernelScan

