import Quasigroup.SpecialCriterion
import Quasigroup.CutSample

/-! The central quotient of a quasisimple group is centerless and itself quasisimple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Subgroup Moving Separation
universe u
variable {G : Type u} [Group G]

theorem not_comm [Nontrivial G] (p : Perfect (⊤ : Subgroup G)) : Diagonal.Nonabelian G := by
  by_contra h
  unfold Diagonal.Nonabelian at h
  push Not at h
  have b : ⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆ ≤ (⊥ : Subgroup G) :=
    commutator_le.mpr fun a _ b _ =>
      mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (h a b))
  exact top_ne_bot (le_bot_iff.mp (p ▸ b))

theorem shadow (q : Quasi G) : center (G ⧸ center G) = ⊥ ∧ Quasi (G ⧸ center G) := by
  letI := q.simple
  have p : Perfect (⊤ : Subgroup G) := q.perfect
  have t := p.image (QuotientGroup.mk' (center G))
  rw [map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at t
  have h := Diagonal.centerless (not_comm t)
  refine ⟨h,t,simple_center (h ▸ ?_) ?_⟩
  · exact bot_ne_top
  intro N n proper
  rw [n.eq_bot_or_eq_top.resolve_right proper]
  exact bot_le

end QIso.Special

