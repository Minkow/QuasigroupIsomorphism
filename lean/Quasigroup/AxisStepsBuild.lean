import Quasigroup.AxisStepsChain

/-! Realize the composition factors by the exact quotient actions used in the affine recurrence. The zero module has zero stages. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000
variable [Finite V]

theorem exists_chain {E : AddSubgroup V} (k : InvariantUnder G E) : Nonempty (Chain G E) := by
  by_cases n : E = ⊥
  · subst E
    exact ⟨⟨0,fun _ => ⊥,fun _ => k,rfl,rfl,fun _ => le_rfl,by simp⟩⟩
  obtain ⟨D,h,g⟩ := cut G n
  obtain ⟨C⟩ := exists_chain h
  exact ⟨prepend k g C⟩
termination_by Nat.card E
decreasing_by
  have := doubles g.1
  have z : 0 < Nat.card D := Nat.card_pos
  omega

def chain (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] [Finite V] :
    Chain G (⊤ : AddSubgroup V) :=
  Classical.choice (exists_chain (fun _ _ _ => AddSubgroup.mem_top _))

namespace Chain
variable (C : Chain G E)

theorem height : 2^C.length ≤ Nat.card E := by
  have step (j : ℕ) (h : j ≤ C.length) : 2^j * Nat.card (C.F j) ≤ Nat.card E := by
    induction j with
    | zero => rw [C.top,pow_zero,one_mul]
    | succ j ih =>
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (doubles (C.gap j h).1)).trans (ih (Nat.le_of_succ_le h))
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (step _ le_rfl)

omit [Finite V] in
theorem simple_at (j : ℕ) (h : j < C.length) :
    letI := Section.layerAct (C.stable (j+1)) (C.stable j)
    Simple G (Section.Layer (C.F (j+1)) (C.F j)) :=
  factor _ _ (C.gap j h)
end Chain

end QIso.AxisSteps

