import Quasigroup.FinestMaximum
import Quasigroup.FinestIrreducible

/-! Each block stabilizer in a finest decomposition is irreducible and primitive. A second local system would increase the block count multiplicatively. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction Clifford
namespace Layout
variable (D : Layout p G V) (irr : ¬ Reducible (⊤ : Subgroup G) p V)
  (best : D.Finest)

abbrev stabilizer (i : D.I) := stay D.coord D.maps i

abbrev perm := action D.coord D.maps

theorem kernel_le (i : D.I) : D.perm.ker ≤ D.stabilizer i :=
  inside _ _ _

variable [Finite G]

def row (i : D.I) : Tensor.Problem.{u,v,v} p :=
  letI := localAction D.coord D.maps i
  plain p (D.stabilizer i) D.U D.U

theorem row_size (i : D.I) : (D.row i).a = finrank (ZMod p) D.U := rfl

theorem positive (i : D.I) : 0 < (D.row i).a :=
  finrank_pos_iff.mpr D.pos

include irr in
theorem irreducible (i : D.I) : (D.row i).Irreducible :=
  local_irr D.coord D.maps i irr

include irr best in
theorem primitive (i : D.I) : Primitive (D.row i) := by
  letI := localAction D.coord D.maps i
  intro J E f t h l m n b u
  let T : Layout p G V := {
    I := D.I × J
    U := E
    coord := refinement D.coord D.maps irr i b
    maps := lifted D.coord D.maps irr i b u }
  have w := best T
  change Fintype.card (D.I × J) ≤ Fintype.card D.I at w
  rw [Fintype.card_prod] at w
  have z := Nat.mul_lt_mul_of_pos_left (Fintype.one_lt_card (α := J))
    (Fintype.card_pos (α := D.I))
  rw [mul_one] at z
  exact z.not_ge w

def representation (i : D.I) : D.stabilizer i →* (D.row i).Marginal :=
  (D.row i).singleMap

theorem full (i : D.I) : Function.Surjective (D.representation i) := by
  letI := localAction D.coord D.maps i
  exact (SmallSlot.action (D.stabilizer i) D.U).rangeRestrict_surjective

theorem dimension : ∑ i, (D.row i).a = finrank (ZMod p) V := by
  simp only [row_size,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact D.volume.symm

end Layout

end QIso.Finest

