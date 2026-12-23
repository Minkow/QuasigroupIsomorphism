import Quasigroup.FibreLinkUniform
import Quasigroup.WideBoardModel

/-! Use an enlarged order to absorb growing group and position parameters. Its logarithm and its saving exponent will always be compared to the original order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000

open Filter

def enlarge (n : ℕ) (ε : ℝ) := n ^ (tableZ n ε ^ 7)
def tune (ε : ℝ) := ε * 16

theorem expands (w : NameBoard.Ready n c ε) : n ≤ enlarge n ε := by
  have z := w.many
  have h : 0 < tableZ n ε := by omega
  exact Nat.le_self_pow (pow_pos h 7).ne' n

structure Ready (n c : ℕ) (ε : ℝ) : Prop extends NameBoard.Ready n c ε where
  lifted : NameBoard.Ready (enlarge n ε) c (tune ε)

theorem eventually_ready (c : ℕ) (pos : 0 < ε) (small : tune ε < margin 1) :
    ∀ᶠ n : ℕ in atTop, Ready n c ε := by
  have a : ε < margin 1 := lt_of_le_of_lt (by unfold tune; linarith) small
  have b := NameBoard.eventually_ready c pos a
  have u := NameBoard.eventually_ready c (show 0 < tune ε by unfold tune; positivity) small
  obtain ⟨N,p⟩ := eventually_atTop.1 u
  filter_upwards [b,eventually_ge_atTop N] with n w h
  exact ⟨w,p _ (h.trans (expands w))⟩

theorem log_eq : Real.logb 2 (enlarge n ε) =
    (tableZ n ε:ℝ)^7 * Real.logb 2 n := by
  rw [enlarge,Nat.cast_pow,Real.logb_pow,Nat.cast_pow]

end QIso.FibreScale

