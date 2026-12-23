import Quasigroup.StackState

/-! The total parent radius is bounded directly by the current top. The reserve is nonnegative even immediately after a failed launch. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w

variable {s : Scale} {x y u v z f g b : ℝ} {L M : List Frame} {r q : Frame} {k : ℕ}

namespace Valid

theorem tail (p : Valid s x (r::L)) : Valid s x L := by cases p; assumption
theorem head (p : Valid s x (r::L)) : Fits s x L r := by cases p; assumption

theorem top_bounds (p : Valid s x L) : 1 ≤ top s L ∧ top s L ≤ s.d := by
  induction p with
  | nil => exact ⟨s.big,le_rfl⟩
  | cons _ h ih => exact ⟨h.positive,h.size.trans ih.2⟩

theorem parent (p : Valid s x L) : 0 ≤ top s L := zero_le_one.trans p.top_bounds.1

theorem exposure_bound (p : Valid s x L) :
    exposure s L + 4 * top s L ≤ 5*s.d := by
  induction p with
  | nil => rw [exposure,top]; linarith [s.dpos]
  | @cons L r _ h ih =>
    rw [exposure,top]
    by_cases e : L = []
    · subst L
      rw [exposure,top]
      have t := h.size
      rw [top] at t
      linarith
    linarith [h.shrink e]

theorem exposure_le (p : Valid s x L) : exposure s L ≤ 5*s.d := by
  linarith [p.exposure_bound,p.parent]

theorem debt_le (p : Valid s x L) : debt s x L ≤ 2*s.d*exposure s L := by
  induction p with
  | nil => rw [debt,exposure,mul_zero]
  | @cons L r h f ih =>
    rw [debt,exposure,mul_add]
    apply add_le_add ih
    rw [mul_comm (top s L)]
    exact mul_le_mul_of_nonneg_right (by linarith [f.nonneg,f.started,f.size,h.top_bounds.2]) h.parent

theorem enough (p : Valid s x L) (n : x ≤ s.d) : 0 ≤ reserve s x L := by
  have b := p.debt_le.trans (mul_le_mul_of_nonneg_left p.exposure_le
    (by linarith [s.dpos] : 0 ≤ 2*s.d))
  unfold reserve
  linarith [mul_nonneg (mul_nonneg s.rate_pos s.dpos.le) (sub_nonneg.mpr n)]

end Valid

theorem State.nonneg (A : State s) : 0 ≤ A.budget :=
  div_nonneg (A.valid.enough A.range.2) (by linarith [s.zpos])

def initial (s : Scale) := (10+s.rate)*s.d^2/(8*s.z)

theorem initial_budget (A : State s) (e : A.stack = []) : A.budget ≤ initial s := by
  unfold State.budget potential reserve initial
  rw [e,debt]
  apply div_le_div_of_nonneg_right _ (by linarith [s.zpos])
  linarith [mul_nonneg (mul_nonneg s.rate_pos s.dpos.le) A.range.1]

end QIso.Stack

