import Quasigroup.PlanePart

/-! Rank-one generation without classification, including symmetric
nonalternating forms in characteristic two. A transformation on an
orthogonal complement uses the very same ambient rank-one formula. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

namespace Form
variable (B : Form K V)

variable [Finite V] [Finite K]

theorem generate_aux (n : ℕ) (le : Nat.card V ≤ n) : B.generated = B.iso := by
  induction n generalizing V with
  | zero => exact (Nat.not_succ_le_zero _ (Nat.card_pos.trans_le le)).elim
  | succ n ih =>
    by_cases alt : B.Alternating
    · rcases subsingleton_or_nontrivial V with h|h
      · apply le_antisymm B.contained
        intro f _
        have e : f = 1 := LinearEquiv.ext (fun _ => Subsingleton.elim _ _)
        exact e.symm ▸ B.generated.one_mem
      obtain ⟨x,hx⟩ := exists_ne (0 : V)
      obtain ⟨y,xy⟩ := B.partner hx
      let D := B.planePart rfl alt x y xy
      exact D.generate (ih D.reduced (Nat.le_of_lt_succ (D.smaller.trans_le le)))
        (B.plane_transitive alt xy)
    unfold Alternating at alt
    obtain ⟨x,hx⟩ := not_forall.mp alt
    let D := B.linePart rfl x hx rfl
    exact D.generate (ih D.reduced (Nat.le_of_lt_succ (D.smaller.trans_le le)))
      (B.line_transitive hx)

theorem generate_all : B.generated = B.iso := B.generate_aux _ le_rfl

theorem generators :
    ∃ S : Set (V ≃ₗ[K] V), Subgroup.closure S = B.iso ∧ S.ncard ≤ Nat.card V * Nat.card K :=
  ⟨B.elementary,B.generate_all,B.count⟩

end Form
end QIso.Sesqui
