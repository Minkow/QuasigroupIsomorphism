import Quasigroup.RowScanProjection
import Quasigroup.FlagScanCollect

/-! Compute projection kernels by sifting first on the local vector basis and then on the tagged basis of the joint action. The size parameter is a bound on the sum of the two action degrees. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000

open FlagScan
variable {Y : Type u} [MulAction W Y] [DecidableEq Y]
    (A : ∀ i, Deck (F.Q i).X) (U : List Y) (m : ℕ) (L : List (Source F l))


omit [Finite W] [Fintype I] [DecidableEq Y] in
theorem source_base (base : Sims.Base (⊤ : Subgroup W) U) :
    Sims.Base (⊤ : Subgroup (Source F l)) U :=
  fun g _ h => injective F l (base (forget F l g) (Subgroup.mem_top _) h)

omit [Finite W] [Fintype I] in
theorem local_base (i : I) : Sims.Base (⊤ : Subgroup (Row F l i)) (A i).vectors := by
  have f : Function.Injective (SmallSlot.action (Row F l i) (F.Q i).X) :=
    fun _ _ h => Subtype.ext (Subtype.ext (AddEquiv.ext (fun x => DFunLike.congr_fun h x)))
  exact (A i).base f p

def kernel (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (i : I) :=
  letI := (A i).dec
  (Sims.lifter (projection F vol room law i) (A i).vectors U m L).kernel

variable [Finite Y] (base : Sims.Base (⊤ : Subgroup W) U)
    (deg : ∀ i, Nat.card (F.Q i).X + Nat.card Y ≤ m)
    (gen : groupOf L = ⊤)
include vol room law base deg gen

theorem kernel_exact (i : I) :
    groupOf (kernel F A U m L vol room law i) = (projection F vol room law i).ker := by
  letI := (A i).dec
  letI := (A i).present
  have r := (Sims.lifter_exact (projection F vol room law i) (A i).vectors U (deg i)
    (local_base F A i) (source_base F U base) L).kernel
  rw [gen,top_inf_eq] at r
  exact r

omit base deg gen [Finite Y] in
theorem kernel_length (i : I) :
    (kernel F A U m L vol room law i).length ≤ ((A i).vectors.length+U.length)*m :=
  letI := (A i).dec
  Sims.kernel_length _ _ _ _ _
end QIso.RowScan

