import Quasigroup.CutRouterBack

/-! Expose the table actually read by the decomposition routine. The storage bound uses the degree and base length of the quotient action. -/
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
variable (p : Presentation π) [Finite G] (q : Seed S)
    (mass : Nat.card G ≤ 2^a) (pf : Perfect (S.map π))

open Sims.Target
attribute [local instance] QuotientScan.Data.dec

def sheet (a : ℕ) : Rows S p.data.X :=
  letI := Fintype.ofFinite p.data.X
  letI := MulAction.compHom p.data.X (p.data.view.comp S.subtype)
  prepare (p.check S) p.data.points (p.gens q a)

def loose (a : ℕ) : ℕ :=
  letI := Fintype.ofFinite p.data.X
  letI := MulAction.compHom p.data.X (p.data.view.comp S.subtype)
  volume (p.check S) p.data.points (select (p.check S) (p.gens q a))

include pf mass in
theorem read (full : π.ker ≤ S) (x : S) :
    (p.route q mass pf full).back x =
      letI := MulAction.compHom p.data.X (p.data.view.comp S.subtype)
      follow (p.sheet q a).rows (fun y => p.data.view x.val • y) := rfl

omit [Finite G] in
theorem stored (a : ℕ) :
    entries (p.sheet q a) ≤ p.data.points.length * Nat.card p.data.X := by
  letI := Fintype.ofFinite p.data.X
  letI := MulAction.compHom p.data.X (p.data.view.comp S.subtype)
  rw [Nat.card_eq_fintype_card]
  exact Sims.Target.stored _ _ _

include mass in
theorem candidates :
    p.loose q a ≤ p.data.points.length * (2*a*Nat.card p.data.X) := by
  letI := Fintype.ofFinite p.data.X
  letI := MulAction.compHom p.data.X (p.data.view.comp S.subtype)
  have e : (Nat.card S).log2 ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le Nat.card_pos.ne').trans (S.card_le_card_group.trans mass))
  rw [Nat.card_eq_fintype_card]
  exact (volume_le p.correct p.data.points _ (Short.short p.correct (p.gens q a))).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)))

end Presentation

end QIso.CutRouter

