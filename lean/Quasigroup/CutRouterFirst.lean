import Quasigroup.CutRouterTwo

/-! Storage and Schreier candidates in the ambient table. Its checked output includes generators of the whole kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open Subgroup Separation Short Gluing Gluing.Calls
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C]
    {π : G →* C} {S : Subgroup G} {a n : ℕ}
set_option maxHeartbeats 980000

namespace Presentation
variable (p : Presentation π) [Finite G]
open Sims.Target
attribute [local instance] QuotientScan.Data.dec

def ambient : Rows G p.data.X :=
  letI := Fintype.ofFinite p.data.X
  letI := MulAction.compHom p.data.X p.data.view
  prepare p.member p.data.points p.seeds

def volume₀ : ℕ :=
  letI := Fintype.ofFinite p.data.X
  letI := MulAction.compHom p.data.X p.data.view
  volume p.member p.data.points (select p.member p.seeds)

omit [Finite G] in
theorem table_read (x : p.data.C) :
    p.firstTable.back x =
      letI := MulAction.compHom p.data.X p.data.view
      follow p.ambient.rows (fun y => x • y) := rfl

theorem first_cost (mass : Nat.card G ≤ 2^a) :
    entries p.ambient ≤ p.data.points.length * Nat.card p.data.X ∧
    p.volume₀ ≤ p.data.points.length * (2*a*Nat.card p.data.X) := by
  letI := Fintype.ofFinite p.data.X
  letI := MulAction.compHom p.data.X p.data.view
  have e : (Nat.card G).log2 ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le Nat.card_pos.ne').trans mass)
  rw [Nat.card_eq_fintype_card]
  refine ⟨Sims.Target.stored _ _ _,?_⟩
  exact (volume_le p.exact p.data.points _ (Short.short p.exact p.seeds)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)))

end Presentation

end QIso.CutRouter

