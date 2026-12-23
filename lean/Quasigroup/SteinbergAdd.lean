import Quasigroup.SteinbergPivot

/-! Exact addition and inversion in each lifted root group. Commutator collection turns a matrix identity into an identity in the extension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)

theorem distribute (q : Commute x ⁅y,z⁆) : ⁅x*y,z⁆ = ⁅y,z⁆*⁅x,z⁆ := by
  calc
    _ = x*⁅y,z⁆*x⁻¹*⁅x,z⁆ := by simp [commutatorElement_def,mul_assoc]
    _ = _ := by rw [q.eq,mul_inv_cancel_right]

theorem add_move (ij : i ≠ j) (a b : K) :
    move K ij a * move K ij b = move K ij (a+b) :=
  Subtype.ext (Matrix.transvection_mul_transvection_same i j ij a b)

theorem Cover.add (ij : i ≠ j) (a b : K) :
    E.root ij (a+b) = E.root ij a * E.root ij b := by
  obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 E.room i j i j
  have h := E.identify ki.symm kj
    (show E.π (E.root ki.symm b * E.root ki.symm a) = move K ki.symm (a+b) by
      rw [map_mul,E.image,E.image,add_move,add_comm b]) (E.image kj 1)
  have t : Commute (E.root ki.symm b) ⁅E.root ki.symm a,E.root kj 1⁆ := by
    rw [E.chain ij,mul_one]
    exact E.separate _ _ ij ki b a
  rw [distribute t,E.chain ij,E.chain ij,E.product ij,mul_one,mul_one,mul_one] at h
  exact h.symm

theorem Cover.zero (ij : i ≠ j) : E.root ij 0 = 1 := by
  have t := E.add ij 0 0
  rw [add_zero] at t
  exact mul_left_cancel ((mul_one (E.root ij 0)).trans t) |>.symm

theorem Cover.neg (ij : i ≠ j) (a : K) : E.root ij (-a) = (E.root ij a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←E.add,neg_add_cancel,E.zero]

end QIso.Steinberg

