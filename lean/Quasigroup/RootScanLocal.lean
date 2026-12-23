import Quasigroup.RootScanPlanner
import Quasigroup.RowScanLocal
import Quasigroup.FlagScanEntry

/-! Single faithful action. The same list construction works whether all flag layers are short or a primitive analysis is needed. -/
set_option autoImplicit false
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {p l : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    [DistribMulAction G V] (A : Deck V) (S : List G) (gen : groupOf S = ⊤)
    (f : Function.Injective (SmallSlot.action G V)) (law : PrimitiveLaw.{u,u,u} p c)
    (cheap : needed c A.vectors.length ≤ l^2/2) (large : 8*A.vectors.length ≤ l^2/2)
def restrict (l : ℕ) (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) : List G :=
  RowScan.localKeys A S (FlagScan.assemble p S gen A) (planner p) l gen f law cheap large

include gen f law cheap large
theorem local_exact (wide : 19 ≤ l) :
    let R := restrict A S gen l f law cheap large
    (∃ M : WideCut G p A.vectors.length l, groupOf R = M.cut.domain) ∧
      2^R.length ≤ Nat.card G :=
  RowScan.local_exact A S gen (FlagScan.assemble p S gen A) (planner p)
    f law cheap large wide

end QIso.RootScan

