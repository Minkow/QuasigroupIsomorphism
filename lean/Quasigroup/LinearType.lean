import Quasigroup.SLMixedSections
import Quasigroup.IdleTensor
import Quasigroup.ProductSections

/-! Vanishing on trivial modules and the three possible module
types seen by a single special linear factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest
open Gluing Gluing.Patch Matrix Standard Tensor
attribute [local instance] contra naturalAction Tensor.diagonal
universe u v w t d i
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]
    {N : Type v} [Fintype N] [DecidableEq N]
    {V : Type w} [AddCommGroup V] [DistribMulAction (SpecialLinearGroup N K) V]
    {W : Type t} [AddCommGroup W] [DistribMulAction (SpecialLinearGroup N K) W]

def LinearType (p : ℕ) (K N V : Type*) [Field K] [Fintype N] [DecidableEq N]
    [AddCommGroup V] [DistribMulAction (SpecialLinearGroup N K) V] :=
  (∀ (g : SpecialLinearGroup N K) v, g • v = (v : V)) ∨
    Nonempty (Change (MulEquiv.refl (SpecialLinearGroup N K)) V (N → K)) ∨
    Nonempty (Change (MulEquiv.refl (SpecialLinearGroup N K)) V (Covector p (N → K)))

namespace LinearType

omit [Fact p.Prime] in
theorem trivial (fix : ∀ (g : SpecialLinearGroup N K) (v : V), g • v = v)
    (large : 5 ≤ Fintype.card N) : AllSections p (SpecialLinearGroup N K) V := by
  intro M _ _ _ _ R P
  have f (g : SpecialLinearGroup N K) (w : M) : g • w = w := by
    obtain ⟨v,h⟩ := R.onto w
    have k := R.equiv g h
    rw [fix] at k
    exact R.unique k h
  apply P.all_zero
  apply generated
  intro i j h a
  obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 large i j i j
  change P.error (move K h a) = 0
  rw [←mul_one a,←across h ki.symm kj,commutatorElement_def]
  simp only [P.cocycle,P.inverse,f]
  abel

variable [Finite K] [CharP K p] (big : 9 ≤ Fintype.card N)

include big

theorem single (T : LinearType p K N V) : AllSections p (SpecialLinearGroup N K) V := by
  intro M _ _ _ _ R
  rcases T with fix|A|A
  · exact trivial (p := p) fix (by omega) R
  · exact (Classical.choice A).sections (p := p) (sl_natural p K big) R
  exact (Classical.choice A).sections (p := p) (sl_dual p K big) R

variable [Module (ZMod p) V] [Module (ZMod p) W] [Finite V] [Finite W]

theorem tensor (rank : ¬ p ∣ Nat.card N) (T : LinearType p K N V) (U : LinearType p K N W) :
    AllSections p (SpecialLinearGroup N K) (V ⊗[ZMod p] W) := by
  letI := primeSpace p K K
  intro M _ _ _ _ R
  rcases T with fix|T
  · exact AllSections.idle (p := p) fix (U.single big) R
  rcases U with fix|U
  · exact AllSections.idle_right (p := p) fix (single big (.inr T)) R
  rcases T with A|A <;> rcases U with B|B
  · exact ((Classical.choice A).tensor p (Classical.choice B)).sections (p := p) (sl_natural_tensor p K big) R
  · exact ((Classical.choice A).tensor p (Classical.choice B)).sections (p := p) (sl_reverse_sections p K big rank) R
  · exact ((Classical.choice A).tensor p (Classical.choice B)).sections (p := p) (sl_mixed_sections p K big rank) R
  exact ((Classical.choice A).tensor p (Classical.choice B)).sections (p := p) (sl_dual_tensor p K big) R

end LinearType
end QIso.BlockTest
