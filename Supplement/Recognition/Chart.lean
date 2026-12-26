import Supplement.Recognition.Frames

/-!
# Coordinates relative to a hyperbolic pair

The affine chart normalizes the pairing with u to one. The coefficient
of u is read by pairing with v. No division by two is involved.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

def chart (P : Pair O) (z : V) (a : K) := z + (P.v + a • P.u)

theorem chart_unit (P : Pair O) {z : V} (h : O.B z P.u = 0) (a : K) :
    O.B (chart P z a) P.u = 1 := by
  rw [chart,O.B.add_left,h,zero_add,O.B.add_left,P.vu,O.B.scale_left,P.uu,mul_zero,add_zero]

theorem chart_coeff (P : Pair O) {z : V} (h : O.B z P.v = 0) (a : K) :
    O.B P.v (chart P z a) = a := by
  rw [chart,O.B.add,O.B.flip_zero h,zero_add,O.B.add,P.vv,O.B.scale,P.vu,zero_add,mul_one]

theorem chart_unique (P : Pair O) {z w : V} {a b : K}
    (h : O.B z P.v = 0) (k : O.B w P.v = 0)
    (e : chart P z a = chart P w b) : z = w ∧ a = b := by
  have t : a = b := by rw [←chart_coeff P h a,e,chart_coeff P k]
  subst b
  exact ⟨add_right_cancel e,rfl⟩

theorem chart_exists (P : Pair O) {z : V} (h : O.B z P.u = 0) (k : O.B z P.v = 0) :
    ∃ a : K, Singular O (chart P z a) := by
  obtain ⟨a,b,q⟩ := correct_norm O P z (O.B.flip_zero h) (O.B.flip_zero k) 0
  exact ⟨a,b.trans (origin O).1,q.trans (origin O).2⟩

end QIso.Supplement.Recognition
