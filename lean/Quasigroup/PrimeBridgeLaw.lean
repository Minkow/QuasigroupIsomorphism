import Quasigroup.PrimeBridgeIndex

/-! One primitive-group input pays both the tensor restriction and the order estimate in the composition-factor theorem. No second linear order hypothesis is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.PrimeBridge
open Subgroup Tensor Tensor.Problem NaturalAction CyclicScan Gluing Clifford Moving
universe u v w
open Separation Diagonal
variable {G E : Type u} [Group G] [Group E] {c : ℕ}
set_option maxHeartbeats 530000

theorem log_le [Finite G] (bound : Nat.card G ≤ Nat.card E ^ c) :
    bits G ≤ (c:ℝ) * bits E := by
  have r : (Nat.card G : ℝ) ≤ (Nat.card E : ℝ)^c := by exact_mod_cast bound
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) r
  rw [Real.logb_pow] at h
  exact h

theorem linear (law : PrimeCuts.PrimitiveInput.{u} c) : PrimitiveLinear.{u} (c:ℝ) := by
  intro E g fin nt p e H irr empty
  letI : Fact p.Prime := ⟨e.prime⟩
  letI : CommGroup E := { g with mul_comm := e.comm }
  letI := fieldSpace e
  rcases dichotomy (law p) irr empty with small|⟨D,n,limit,s,a⟩
  · exact .inl (log_le small)
  refine .inr ⟨D,n,?_,s,a⟩
  rw [index_eq_card] at limit
  simpa using log_le limit

end QIso.Factors.PrimeBridge

