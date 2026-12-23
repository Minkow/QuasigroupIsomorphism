import Quasigroup.FlagScanBuild
import Quasigroup.FlagScanOutput

/-! Only a vector table and a generating list are supplied to the algorithm. The proof of the primitive order theorem is needed for correctness alone. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


variable [Finite G]
def assemble (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (S : List G)
    (gen : groupOf S = ⊤) (A : Deck V) : Equipped p G V :=
  letI := A.present
  run p S gen A.vectors.length V A (A.length p).ge

def compute (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (S : List G)
    (gen : groupOf S = ⊤) (A : Deck V) (l : ℕ) : List G :=
  Equipped.output A S gen (assemble p S gen A) l

theorem compute_exact {S : List G} (gen : groupOf S = ⊤) (A : Deck V)
    {c l : ℕ} (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) :
    let R := compute p S gen A l
    groupOf R = domain p l G ∧ 2^R.length ≤ Nat.card G :=
  Equipped.output_exact A S gen (assemble p S gen A) f law cheap large
end QIso.FlagScan

