import Quasigroup.OrdinaryCoordinates
import Quasigroup.PerfectLifts

/-! Elementary lifts in a central extension of the special linear group. Two commuting matrix units in noncomposable positions commute after lifting. A spare index makes this true even when the lifts were chosen independently. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

structure Cover (N : Type) (K : Type u) (G : Type u) [Fintype N] [DecidableEq N]
    [Field K] [Group G] where
  π : G →* SpecialLinearGroup N K
  onto : Function.Surjective π
  central : Central π.ker
  room : 5 ≤ Fintype.card N

theorem parallel (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k) (a b : K) :
    Commute (move K ij a) (move K kl b) := by
  show _ * _ = _ * _
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul,move,transvection,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,single_mul_single_of_ne _ _ _ _ il.symm,
    single_mul_single_of_ne _ _ _ _ jk]
  abel

variable (E : Cover N K G)

def Cover.lift (ij : i ≠ j) (a : K) : G := (E.onto (move K ij a)).choose

theorem Cover.lift_eq (ij : i ≠ j) (a : K) : E.π (E.lift ij a) = move K ij a :=
  (E.onto (move K ij a)).choose_spec

theorem Cover.commutes (r : Commute (E.π x) (E.π y)) (s : Commute (E.π x) (E.π z)) :
    Commute x ⁅y,z⁆ := by
  have q (g : G) (h : Commute (E.π x) (E.π g)) :
      E.π (MulAut.conj x g) = E.π g := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,h.eq,mul_inv_cancel_right]
  have eq : MulAut.conj x ⁅y,z⁆ = ⁅y,z⁆ := by
    rw [map_commutatorElement,same_left (π := E.π) E.central (q y r),same_right (π := E.π) E.central (q z s)]
  exact mul_inv_eq_iff_eq_mul.mp eq

theorem Cover.quiet (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k)
    (hx : E.π x = move K ij a) (hy : E.π y = move K kl b) : Commute x y := by
  obtain ⟨t,ti,tj,tk,tl⟩ := Coefficient.pick4 E.room i j k l
  have e : E.π y = E.π ⁅E.lift tk.symm b,E.lift tl 1⁆ := by
    rw [map_commutatorElement,E.lift_eq,E.lift_eq,across kl,mul_one,hy]
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [same_right (π := E.π) E.central e]
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  exact (E.commutes (by rw [hx,E.lift_eq]; exact parallel _ _ ti.symm jk _ _)
    (by rw [hx,E.lift_eq]; exact parallel _ _ il tj.symm _ _)).eq

end QIso.Steinberg

