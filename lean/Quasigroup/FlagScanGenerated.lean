import Quasigroup.FlagScanEntry
import Quasigroup.InsideList

/-! For a subgroup given by generators the output is in the original ambient group. No listing of the ambient group or equality test on it occurs in the input. -/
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


variable (S : List G) [Finite (groupOf S)] (A : Deck V)
def generated (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (l : ℕ) : List G :=
  (compute p (internal S) (internal_all S) A l).map (groupOf S).subtype

omit [Finite (groupOf S)] in
theorem restricted (f : Function.Injective (SmallSlot.action G V)) :
    Function.Injective (SmallSlot.action (groupOf S) V) :=
  fun _ _ e => Subtype.ext (f e)

theorem generated_exact {c l : ℕ} (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) :
    groupOf (generated S A p l) = (domain p l (groupOf S)).map (groupOf S).subtype ∧
    2^(generated S A p l).length ≤ Nat.card (groupOf S) := by
  obtain ⟨e,b⟩ := compute_exact (internal_all S) A (restricted S f) law cheap large
  exact ⟨(Sims.project _ _).trans (congrArg (Subgroup.map _) e),by simpa [generated] using b⟩
end QIso.FlagScan

