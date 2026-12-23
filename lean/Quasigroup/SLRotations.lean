import Quasigroup.SLBlockLift
import Quasigroup.BlockCycle
import Quasigroup.RotationFamily

/-! Assemble actual determinant-one rotations on the blocks
from the two fixed companion matrices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Finite K] [CharP K p]
  {I : Type v} [Fintype I] {d : I → Shape} {i j : I}
attribute [local instance] action

abbrev letters (d : I → Shape) (i : I) := Fin (d i).size

instance inhabitedBlock (i : I) : Nonempty (letters d i) :=
  ⟨⟨0,by cases d i <;> decide⟩⟩

omit [Fintype I] [Finite K] [CharP K p] [Fact p.Prime] in
theorem local_law {N : Type*} [Fintype N] [DecidableEq N] {a : Shape}
    {A : Matrix N N K} (e : a.forward A = 0) :
    a.forward (Matrix.toLinAlgEquiv' A) = 0 := by
  have k := congrArg (Matrix.toLinAlgEquiv' (n := N)) e
  cases a <;> simpa only [Shape.forward,map_sub,map_pow,map_one,map_zero,map_add] using k

variable (p K d)
theorem pick (i : I) :
    ∃ s : GroupOf K (letters d), Nonempty (Axis K (Part K (letters d)) i (d i) s) ∧
      p.Coprime (orderOf s) := by
  obtain ⟨_,A,_,det,eq,_,ord⟩ := (d i).tame p K
  let a : Local K (letters d) i := ⟨A.val,det⟩
  have m := inserted i a
  refine ⟨insertBlock i a,⟨⟨Matrix.toLinAlgEquiv' A.val,local_law eq,m.1,m.2⟩⟩,?_⟩
  apply Nat.Coprime.of_dvd_right _ ord
  apply orderOf_dvd_of_pow_eq_one
  rw [←map_pow]
  have e : a ^ orderOf A = 1 := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_pow,SpecialLinearGroup.coe_one]
    exact congrArg Units.val (pow_orderOf_eq_one A)
  rw [e,map_one]

def family : Rotations p K (Part K (letters d)) (GroupOf K (letters d)) where
  shape := d
  s i := (pick p K d i).choose
  axis i := Classical.choice (pick p K d i).choose_spec.1
  ord i := (pick p K d i).choose_spec.2

end QIso.BlockTest.Standard
