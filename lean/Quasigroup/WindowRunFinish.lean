import Quasigroup.WindowRunReach
import Quasigroup.WindowRunBudget

/-! For any valid input, the list algorithm starting at zero returns the unique greatest minimum. The executable definition uses no real-valued comparison or real-valued loop bound. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

namespace Models
variable (m : Models T W X hP)
include m
variable [Fintype G] (Q : W.Selection X r)

omit [Nonempty Ω] [Fintype G] [DecidableEq G] in
theorem start : (↑T.start : Set G) = (W.trivialSpace r).code := by
  ext x
  rw [Input.start,m.origin,m.read,mem_coe,mem_singleton]
  constructor
  · rintro rfl
    exact (W.trivialSpace r).code_zero
  rintro ⟨i,rfl⟩
  rfl

include Q in
theorem finish (L : ℕ) (hL : p ≤ 2^L) (small : (L:ℝ) ≤ 5*(r:ℝ)/32) :
    W.Canonical X r ↑T.finish := by
  obtain ⟨A,ha,_⟩ := Q.unique
  have initial : W.length r ↑T.start := m.start.symm ▸ (W.trivialSpace r).feasible
  have sub : (↑T.start : Set G) ⊆ A := by
    rw [Input.start,m.origin,m.read,coe_singleton]
    exact Set.singleton_subset_iff.mpr ha.1.1.zero
  have cap : orderBits A ≤ orderBits (↑T.start : Set G) + (steps T.names.length r : ℝ) := by
    rw [m.start,Space.code_order,log_zero,zero_add,m.size]
    exact (Q.order_cap ha.1).trans (steps_ge Fintype.card_pos)
  rw [Input.finish,Input.run,m.reaches Q ha L hL small initial sub _ cap]
  exact ha

end Models

end QIso.WindowRun

