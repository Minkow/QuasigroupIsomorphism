import Quasigroup.PrimeCutsCensus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! A single exponential bound for all representative-list reads. Its seven input bounds are separate. The group itself can have order as large as two to the q. -/
set_option autoImplicit false
namespace QIso.PrimeCuts
variable {a q s v m len r u x : ℕ}
set_option maxHeartbeats 800000

def readPolynomial (u : ℕ) :=
  3 * Sims.allowance u (u*u) u (2*u*u) +
    (u+1)*(2*u*u*u)*(u*(2*(u*u)+1))

theorem readPolynomial_le (ge : 2 ≤ u) : readPolynomial u ≤ u^15 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
  unfold readPolynomial Sims.allowance Sims.perBuild Sims.perSift
  ring_nf
  omega

theorem read_envelope (ge : 2 ≤ u) (p : 2^a ≤ u) (o : q ≤ u)
    (l : s ≤ u) (b : v ≤ u) (d : m ≤ u) (g : len ≤ u) (t : r ≤ u) :
    readBudget a q s v m len r ≤ u^15 := by
  have dim : a ≤ u := (Nat.lt_two_pow_self (n := a)).le.trans p
  have h : u ≤ 2*u*u := by
    have pos : 1 ≤ u := by omega
    exact (show u ≤ 2*u by omega).trans (Nat.le_mul_of_pos_right _ pos)
  have one : Sims.allowance a (a*2^a) q s ≤ Sims.allowance u (u*u) u (2*u*u) := by
    have s' := l.trans h
    unfold Sims.allowance Sims.perBuild Sims.perSift
    gcongr
  have two : Sims.allowance v (v*m) q len ≤ Sims.allowance u (u*u) u (2*u*u) := by
    have l' := g.trans h
    unfold Sims.allowance Sims.perBuild Sims.perSift
    gcongr
  have three : Sims.allowance v (v*m) q (2*q*r) ≤ Sims.allowance u (u*u) u (2*u*u) := by
    unfold Sims.allowance Sims.perBuild Sims.perSift
    gcongr
  have four : (r+1)*(2*q*r*r)*(a*(2*(a*2^a)+1)) ≤
      (u+1)*(2*u*u*u)*(u*(2*(u*u)+1)) := by gcongr
  apply le_trans _ (readPolynomial_le ge)
  unfold readBudget passBound readPolynomial
  omega


theorem read_power (xpos : 1 ≤ x) (p : a ≤ x) (o : q ≤ 2^x)
    (l : s ≤ 2^x) (b : v ≤ 2^x) (d : m ≤ 2^x) (g : len ≤ 2^x) (t : r ≤ 2^x) :
    readBudget a q s v m len r ≤ 2^(15*x) := by
  rw [Nat.mul_comm 15,pow_mul]
  have ge : 2 ≤ 2^x := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) xpos
  exact read_envelope ge (Nat.pow_le_pow_right (by decide) p) o l b d g t

end QIso.PrimeCuts

