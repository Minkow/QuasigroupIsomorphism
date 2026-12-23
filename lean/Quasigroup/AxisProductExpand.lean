import Quasigroup.AxisProductNormal

/-! Read a vanishing triple of normal generators as a vanishing triple of arbitrary elements of three mutually commuting factor images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Subgroup
universe u v w t i j
variable {K : Type v} [Group K] {V : Type u} [AddCommGroup V]
local notation "End" => AddMonoid.End
open Planes.PlanarSL
set_option maxHeartbeats 1000000

theorem cyclic {x y z : End V} (e : Commute x y) (k : Commute x z)
    (h : x*y*z = 0) : y*z*x = 0 := by
  rw [←(e.mul_right k).eq,←mul_assoc,h]

theorem expand (A B C : K →* End V)
    (ab : ∀ g h, Commute (A g) (B h)) (ac : ∀ g h, Commute (A g) (C h))
    (bc : ∀ g h, Commute (B g) (C h)) {s : K} (n : NormalTest s)
    (z : (A s-1)*(B s-1)*(C s-1) = 0) (x y w : K) :
    (A x-1)*(B y-1)*(C w-1) = 0 := by
  have e (g h) := (ab g h).sub_right (Commute.one_right _)
  have f (g h) := (ac g h).sub_right (Commute.one_right _)
  have k (g h) := (bc g h).sub_right (Commute.one_right _)
  have a : (A x-1)*(B s-1)*(C s-1) = 0 := by
    rw [mul_assoc]
    exact all_of_one A n _ (fun g => (e g s).mul_right (f g s)) ((mul_assoc ..).symm.trans z) x
  have b : (B y-1)*(C s-1)*(A x-1) = 0 := by
    rw [mul_assoc]
    refine all_of_one B n _ (fun g => (k g s).mul_right
      ((ab x g).symm.sub_right (Commute.one_right _))) ?_ y
    rw [←mul_assoc]
    exact cyclic ((e x s).sub_left (Commute.one_left _))
      ((f x s).sub_left (Commute.one_left _)) a
  have c : (C w-1)*(A x-1)*(B y-1) = 0 := by
    rw [mul_assoc]
    refine all_of_one C n _ (fun g => ((ac x g).symm.sub_right (Commute.one_right _)).mul_right
      ((bc y g).symm.sub_right (Commute.one_right _))) ?_ w
    rw [←mul_assoc]
    exact cyclic ((k y s).sub_left (Commute.one_left _))
      ((e x y).sub_left (Commute.one_left _)).symm b
  exact cyclic ((f x w).sub_left (Commute.one_left _)).symm
    ((k y w).sub_left (Commute.one_left _)).symm c

end QIso.AxisProduct

