import Quasigroup.PrimeCutsPrices
import Quasigroup.CoverLoss

/-! The new kernel modulo the common old kernel is nilpotent of bounded class. The bound depends on the largest dimension and is independent of the number of primes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)

open Separation

theorem level_le {H U : Subgroup G} (h : H ≤ U) (n : ℕ) :
    level H (n+1) ≤ level U (n+1) := by
  induction n with
  | zero => exact h
  | succ n ih => exact commutator_mono ih h

omit [Fintype I] in
theorem image (i : I) : (kernel D).map (D i).view ≤ core (D i).p (D i).X :=
  Subgroup.map_le_iff_le_comap.mpr (iInf_le _ i)

omit [Fintype I] in
theorem test {U : Subgroup G} (h : ∀ i, U.map (D i).view ≤ ⊥) : U ≤ start D := by
  intro x m
  exact Subgroup.mem_iInf.mpr (fun i =>
    MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp (h i (mem_map_of_mem _ m))))

omit [Fintype I] in
theorem class_bound (m : ∀ i, (D i).d ≤ a) :
    level (kernel D) (a-1+1) ≤ start D := by
  apply test D
  intro i
  rw [←Cover.lower_image]
  exact (level_le (image D i) _).trans (Finest.properties (D i).faithful (m i)).2.2.1.le

omit [Fintype I] in
theorem derived_bound {r : ℕ} (m : ∀ i, (D i).d ≤ 2^r) :
    derived (kernel D) r ≤ start D := by
  apply test D
  intro i
  rw [Separation.projection]
  have h := (Finest.properties (p := (D i).p) (D i).faithful le_rfl).2.2.2
  exact (derived_mono (image D i) _).trans (h _ (m i)).le

omit [Fintype I] in
theorem contains : start D ≤ kernel D := by
  intro x u
  refine Subgroup.mem_iInf.mpr (fun i => ?_)
  rw [mem_comap,MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp u i)]
  exact one_mem _

omit [Fintype I] in
theorem normal : (kernel D).Normal := by
  apply normal_iInf_normal
  intro i
  haveI := core_invariant (D i).p (D i).X
  infer_instance

end QIso.PrimeCuts

