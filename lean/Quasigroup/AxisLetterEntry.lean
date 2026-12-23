import Quasigroup.AxisPlaceConclude
import Quasigroup.CrossPerm

/-! Read the entries of an inserted matrix, both on the prescribed coordinates and outside the supporting square. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisLetter
open Matrix AxisFrame Cross
universe u v w
variable {I N J : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Fintype J] [DecidableEq J] {K : Type v} [Field K]
    {l q p m a b r : ℕ} [Fact l.Prime] [CharP K l]
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 16800
set_option synthInstance.maxHeartbeats 220000

variable (e : I ↪ N) (x : SpecialLinearGroup I K)

omit [Fact l.Prime] [CharP K l] [Fintype N] in
theorem single (i : I) : (coord K e).left (Pi.single i 1) = Pi.single (e i) 1 := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨u,rfl⟩ := h
    rw [at_coord]
    by_cases m : u = i
    · subst u; simp
    rw [Pi.single_eq_of_ne m,Pi.single_eq_of_ne (e.injective.ne m)]
  rw [AxisFrame.outside _ h,Pi.single_eq_of_ne (by rintro rfl; exact h (Set.mem_range_self _))]

omit [Fact l.Prime] [CharP K l] in
theorem entry (i j : I) : ((coord K e).push x).val (e i) (e j) = x.val i j := by
  have g := (coord K e).effect x (Pi.single j 1)
  rw [single,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at g
  exact (congrFun g (e i)).trans (at_coord _ _)

omit [Fact l.Prime] [CharP K l] in
theorem inside : Inside (Set.range e) ((coord K e).push x) := by
  intro i j h
  have f := (coord K e).apply_push x (Pi.single j 1)
  rw [mulVec_single_one] at f
  have m : off ((coord K e).push x) i j =
      (coord K e).left (x.val *ᵥ (coord K e).right (Pi.single j 1) -
        (coord K e).right (Pi.single j 1)) i := by
    rw [off,sub_apply,sub_eq_iff_eq_add,add_comm]
    simpa only [Matrix.col_apply,Pi.add_apply,Matrix.one_apply,Pi.single_apply] using congrFun f i
  rw [m] at h
  constructor
  · exact by_contra fun v => h (AxisFrame.outside _ v)
  by_contra v
  have eq : (coord K e).right (Pi.single j 1) = 0 := by
    funext u
    rw [project,Pi.single_eq_of_ne (by rintro rfl; exact v (Set.mem_range_self _))]; rfl
  rw [eq,mulVec_zero,sub_zero,map_zero,Pi.zero_apply] at h
  exact h rfl

end QIso.AxisLetter

