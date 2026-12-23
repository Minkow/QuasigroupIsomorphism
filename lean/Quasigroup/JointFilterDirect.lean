import Quasigroup.JointFilterStep
import Quasigroup.RecordPoint

/-! An executable comparison by an orbit of matrices in the local group. This instantiation is intended for small groups. Its orbit bound is the group order. -/
set_option autoImplicit false
namespace QIso.JointFilter
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {H : Type v} [Group H] {I : Type w}

def action (H : Type v) [Group H] : MulAction (Double H) H where
  smul g x := g.1 * x * g.2⁻¹
  one_smul x := by change 1 * x * (1:H)⁻¹ = x; simp
  mul_smul g h x := by
    change g.1*h.1*x*(g.2*h.2)⁻¹ = g.1*(h.1*x*h.2⁻¹)*g.2⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

variable [DecidableEq H]

def direct (b : ℕ) : Solver H :=
  letI := action H
  fun S w => Records.comparePoint b 1 S 1 w

theorem direct_ok [Finite H] {b : ℕ} (h : Nat.card H ≤ b) :
    Good (direct (H := H) b) := by
  letI := action H
  intro S w g
  have z := Records.compare_correct b (1:Double H) S 1 w (Records.by_points _ _ _ h)
  refine Iff.trans ?_ (z g)
  change (_ ∧ _) ↔ (1:Double H)⁻¹*g ∈ groupOf S ∧ g.1*1*g.2⁻¹ = w
  rw [inv_one,one_mul,mul_one]

end QIso.JointFilter

