import Supplement.Grids.Cost
import Supplement.Trace.Conclusion

/-!
# The coefficient and saving in the operation-count theorem

These identities use the original order as the argument of the logarithm.
The batch call uses the shifted constant. The unshifted constant still
governs the representation hypothesis. The strict range for the saving
concerns the count only.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Filter KnownBoard AllOrders
universe u v

namespace Paper

def F (c : ℕ) : ℕ := 5569 + 32 * max c 6

def B (c : ℕ) : ℕ := 6 * (8*10^15) + 68 + F c

def ceiling (n c : ℕ) (ε : ℝ) : ℝ :=
  (2:ℝ)^((B c : ℝ) * (Real.logb 2 n)^((2:ℝ)-ε))

theorem local_coefficient (c : ℕ) : ShearBill.coefficient 2 c = (F c : ℝ) := by
  unfold ShearBill.coefficient PositionScan.extra PositionScan.coefficient
    Factors.Common.exponent F
  push_cast
  ring

theorem shift (c : ℕ) : F (BatchFee.step c) = F c + 32 := by
  unfold F BatchFee.step
  omega

theorem coefficient (c : ℕ) : Rebuilt.coefficient c = (B c : ℝ) := by
  rw [Rebuilt.coefficient,local_coefficient,shift]
  unfold B Agenda.coeff
  push_cast
  ring

theorem limit_eq (n c : ℕ) (ε : ℝ) : Rebuilt.limit n c ε = ceiling n c ε := by
  rw [Rebuilt.limit,coefficient]
  rfl

theorem bound_eq {k : ℕ} (D : Cut k) (n : ℕ) :
    D.bound n = D.factor * ceiling n 40 (1/10^12) := by
  have u : 1 ≤ Rebuilt.coefficient 40 := le_trans (by norm_num) Grids.two_le_coefficient
  rw [Cut.bound,max_eq_right u,coefficient]
  rfl

theorem range_iff (ε : ℝ) :
    (0 < ε ∧ FibreScale.tune ε < PrimeCuts.margin 1) ↔
      0 < 16*ε ∧ 16*ε < 25/10^12 := by
  have m : PrimeCuts.margin 1 = 25/10^12 := by
    norm_num [PrimeCuts.margin,PrimeCuts.τ]
  rw [m,FibreScale.tune,mul_comm ε]
  exact and_congr (by constructor <;> intro h <;> linarith) Iff.rfl

theorem uniform {c : ℕ} (law : Laws.{0} c) (k : ℕ) {ε : ℝ}
    (lo : 0 < 16*ε) (hi : 16*ε < 25/10^12) :
    ∀ᶠ n : ℕ in atTop, ∃ (w : FibreScale.Ready n c ε)
        (room : 3*(k+1) ≤ NameBoard.width n ε),
      Rebuilt.limit n c ε = ceiling n c ε ∧
      (∀ P Q : Table (Fin n), Rebuilt.Specification law w P Q ∧
        Colors.All.{u,v} law w P Q room) ∧ Trace.All.{u,v} law w room := by
  obtain ⟨pos,small⟩ := (range_iff ε).mpr ⟨lo,hi⟩
  filter_upwards [Rebuilt.eventually_checked law pos small,Colors.eventually_width k pos]
    with n t room
  obtain ⟨w,s⟩ := t
  exact ⟨w,room,limit_eq n c ε,fun P Q => ⟨s P Q,Colors.all law w P Q room⟩,
    Trace.all law w room⟩

end Paper

theorem Inputs.range (h : Inputs.{0}) (k : ℕ) {ε : ℝ}
    (lo : 0 < 16*ε) (hi : 16*ε < 25/10^12) :
    ∀ᶠ n : ℕ in atTop, ∃ (w : FibreScale.Ready n 40 ε)
        (room : 3*(k+1) ≤ NameBoard.width n ε),
      Rebuilt.limit n 40 ε = Paper.ceiling n 40 ε ∧
      (∀ P Q : Table (Fin n), Rebuilt.Specification h.laws w P Q ∧
        Colors.All.{u,v} h.laws w P Q room) ∧ Trace.All.{u,v} h.laws w room :=
  Paper.uniform h.laws k lo hi

end QIso.Supplement
