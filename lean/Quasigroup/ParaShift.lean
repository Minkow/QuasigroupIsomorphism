import Quasigroup.ParaShape

/-! An elementary change of basis moves one endpoint of a paired entry.
When the two endpoints coincide, the same formula produces a trace diagonal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

namespace Shape
variable (s : Shape K)

variable [Fintype I]

def shift (k i : I) (t : K) (Z : Matrix I I K) :=
  transvection k i t * Z * transvection i k (s.σ t)

theorem move (ij : i ≠ j) (k : I) (t z : K) :
    s.shift k i t (s.pair i j z) = s.pair i j z + s.pair k j (t*z) := by
  have m : (single k i t : Matrix I I K) * s.pair i j z = single k j (t*z) := by
    rw [pair,Matrix.mul_add,single_mul_single_same,single_mul_single_of_ne _ _ _ _ ij,add_zero]
  have n : s.pair i j z * single i k (s.σ t) = single j k (s.star (t*z)) := by
    rw [pair,Matrix.add_mul,single_mul_single_of_ne _ _ _ _ ij.symm,
      single_mul_single_same,zero_add,s.star_mul]
  rw [shift,transvection,transvection,Matrix.add_mul,Matrix.one_mul,m,
    Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,n,
    single_mul_single_of_ne _ _ _ _ ij.symm,add_zero,add_assoc]
  rfl

theorem move_right (ij : i ≠ j) (k : I) (t z : K) :
    s.shift k j t (s.pair i j z) = s.pair i j z + s.pair i k (z*s.σ t) := by
  rw [s.exchange i j,s.move ij.symm,s.exchange k i,s.star_mul,s.star_star]

theorem make_diagonal (ij : i ≠ j) (z : K) :
    s.shift j i 1 (s.pair i j z) = s.pair i j z + s.pair j j z := by
  rw [s.move ij,one_mul]

theorem translate (ij : i ≠ j) (k : I) (t z : K) :
    s.Good (s.shift k i t (s.pair i j z)) := by
  rw [s.move ij]
  exact .add (.entry ..) (.entry ..)

end Shape
end QIso.Parabolic
