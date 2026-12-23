import Quasigroup.SLReindex
import Quasigroup.ShapePartition
import Quasigroup.ChangeSection

/-! Ordinary natural and dual tensors for the actual special
linear group, in the usual single-index coordinates.
The characteristic can divide the rank. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest.Standard
open Matrix Gluing Gluing.Patch
attribute [local instance] action naturalAction contra Tensor.diagonal
universe u v w
variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Finite K] [CharP K p]
    {N : Type v} [Fintype N] [DecidableEq N] (rank : 9 ≤ Fintype.card N)

include rank

theorem sl_natural :
    AllSections p (SpecialLinearGroup N K) (N → K) := by
  obtain ⟨a,b,r,⟨e⟩⟩ := partition rank
  apply (flatten K e).sections
  intro M _ _ _ _ D
  exact natural p K (sizes a b) r D

theorem sl_dual :
    AllSections p (SpecialLinearGroup N K) (Covector p (N → K)) := by
  obtain ⟨a,b,r,⟨e⟩⟩ := partition rank
  apply ((flatten K e).dual p).sections
  intro M _ _ _ _ D
  exact dual p K (sizes a b) r D

theorem sl_dual_tensor :
    AllSections p (SpecialLinearGroup N K) (Covector p (N → K) ⊗[ZMod p] Covector p (N → K)) := by
  obtain ⟨a,b,r,⟨e⟩⟩ := partition rank
  let T := (flatten K e).dual p
  apply (T.tensor p T).sections
  intro M _ _ _ _ D
  exact co_same p K (sizes a b) r D

variable [Module (ZMod p) K]

theorem sl_natural_tensor :
    AllSections p (SpecialLinearGroup N K) ((N → K) ⊗[ZMod p] (N → K)) := by
  obtain ⟨a,b,r,⟨e⟩⟩ := partition rank
  let T := flatten K e
  apply (T.tensor p T).sections
  intro M _ _ _ _ D
  exact same p K (sizes a b) r D

theorem sl_mixed :
    HOneZero (SpecialLinearGroup N K) (Covector p (N → K) ⊗[ZMod p] (N → K)) := by
  obtain ⟨a,b,r,⟨e⟩⟩ := partition rank
  let T := flatten K e
  exact ((T.dual p).tensor p T).pull (mixed p K (sizes a b) r)

theorem sl_reverse :
    HOneZero (SpecialLinearGroup N K) ((N → K) ⊗[ZMod p] Covector p (N → K)) := by
  obtain ⟨a,b,r,⟨e⟩⟩ := partition rank
  let T := flatten K e
  exact (T.tensor p (T.dual p)).pull (reversed p K (sizes a b) r)

end QIso.BlockTest.Standard
