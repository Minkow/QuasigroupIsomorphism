import Quasigroup.CutRouterInput

/-! Compute a short list for the stable derived subgroup of the cut. Perfection is required only of the natural image. -/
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

def gens (a : ℕ) : List S :=
  ResidualScan.list (p.check S) q.keys a

include mass in
theorem generated : groupOf (p.gens q a) = finalPart S a :=
  ResidualScan.generates p.correct (S.card_le_card_group.trans mass) q.generate

include mass in
theorem lengths : (p.gens q a).length ≤ a ∧ q.keys.length ≤ a := by
  refine ⟨ResidualScan.length p.correct (S.card_le_card_group.trans mass) _,?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (q.short.trans mass)

omit [Finite G] in
include pf in
theorem onto (x : S) : ∃ y ∈ finalPart S a, π (y : S).val = π x.val := by
  have e : (finalPart S a).map (π.comp S.subtype) = S.map π := by
    rw [finalPart,projection,←Subgroup.map_map,←MonoidHom.range_eq_map,
      Subgroup.range_subtype,pf.stays]
  exact show π x.val ∈ (finalPart S a).map (π.comp S.subtype) from
    e.symm ▸ (show π x.val ∈ S.map π from ⟨_,x.property,rfl⟩)

include mass pf in
theorem visible (x : S) :
    p.data.view x.val ∈ (groupOf (p.gens q a)).map (p.data.view.comp S.subtype) := by
  obtain ⟨y,m,e⟩ := onto (a := a) pf x
  rw [p.generated q mass]
  exact ⟨y,m,(p.same _ _).mpr e⟩

end Presentation

end QIso.CutRouter

