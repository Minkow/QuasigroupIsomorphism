import Quasigroup.NameLiftPath

/-! Project the computed subgroup answer and translate it by the original representative, preserving the full coset, length and price. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000

namespace Range
variable (b : Range G)

def restore {P : groupOf b.S → Prop} {T : G → Prop} (u : Response P n c ε)
    (inside : ∀ g, T g → b.has g) (eq : ∀ h, P h ↔ T (b.atKey h)) : Response T n c ε where
  state := Records.shift b.r (Sims.push (groupOf b.S).subtype u.state)
  spent := u.spent
  correct := by
    intro g
    rw [Records.shift_eq,Sims.push_iff]
    constructor
    · intro v
      obtain ⟨h,rfl⟩ := b.cover g (inside g v)
      exact ⟨h,(u.correct h).mp ((eq h).mpr v),(inv_mul_cancel_left _ _).symm⟩
    rintro ⟨h,p,q⟩
    have e : b.atKey h = g := (congrArg (b.r * ·) q).trans (mul_inv_cancel_left _ _)
    exact e ▸ (eq h).mp ((u.correct h).mpr p)
  compact := (u.compact.push _).shift _
  paid := u.paid

theorem any (h : groupOf b.S) : h ∈ coset 1 (groupOf (Short.internal b.S)) := by
  change (1:groupOf b.S)⁻¹*h ∈ groupOf (Short.internal b.S)
  rw [Short.internal_all]
  exact Subgroup.mem_top _
end Range

end QIso.NameLift

