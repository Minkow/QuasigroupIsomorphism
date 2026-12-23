import Quasigroup.FibreActionReturn

/-! Every lower descent retains at most one new copy of the auxiliary labels and removes at least one bit of product order. This bounds simultaneous degree along any path. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Family.Call V a b O}
namespace Display
variable (A : Display C) (m : C.Ready) (f : C.A.Full)
def width := A.base.degree + (Nat.log2 C.activeSize + 1)*A.aux.degree

theorem covers : A.full.degree ≤ A.width := by
  rw [degree,width,add_mul,one_mul]
  omega

theorem first_width (p : C.BasePass) : (A.first p).width = A.width := rfl

theorem unary_width (p : C.UnaryPass) (bad : ¬C.A.Full) : (A.unary p).width ≤ A.width := by
  have h : Nat.log2 p.next.activeSize ≤ Nat.log2 C.activeSize := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (p.decrease bad).le
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _

theorem top_width (pos : 1 < C.activeSize) (proper : ¬entire C.K) :
    (A.top m f).width ≤ A.width := by
  have h : Nat.log2 (A.cut m f).top.activeSize ≤ Nat.log2 C.activeSize := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (children pos proper).1.2.le
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ h) (A.upper_degree m f)) _

theorem bottom_width (pos : 1 < C.activeSize) (proper : ¬entire C.K)
    (r : C.H) (h : (A.cut m f).top.ok ((A.cut m f).q r)) :
    (A.bottom m f r h).width ≤ A.width := by
  obtain ⟨⟨x,_⟩,y,_⟩ := children pos proper
  have e : Active.size (lower C.K) * 2 ≤ C.activeSize := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ x).trans_eq size_split.symm
  have l : Nat.log2 (Active.size (lower C.K)) + 1 ≤ Nat.log2 C.activeSize := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    have w := Nat.log_mono_right (b := 2) e
    rw [Nat.log_mul_base (by decide) (show Active.size (lower C.K) ≠ 0 by omega)] at w
    exact w
  refine (Nat.add_le_add (A.lower_degree m f r h) (Nat.mul_le_mul_right A.aux.degree l)).trans ?_
  rw [width,add_mul,one_mul]
  omega
end Display
end QIso.FibreAction

