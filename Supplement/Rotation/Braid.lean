import Supplement.Rotation.Block

/-!
# Elementary matrices from two overlapping rotations

The two products in the braid relation differ by one elementary
matrix. Conjugation transports its parameter and multiplies it
by the trace. Both identities work in arbitrary characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}

theorem pivot (e : i ≠ j) (a : K) (v : N → K) :
    (move K e a • v) i = v i + a * v j := by
  rw [Special.action,Pi.add_apply,Pi.single_eq_same]

theorem outside (e : i ≠ j) (a : K) (v : N → K) (p : k ≠ i) :
    (move K e a • v) k = v k := by
  rw [Special.action,Pi.add_apply,Pi.single_eq_of_ne p,add_zero]

theorem braid (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a : K) :
    rot ij a * rot jk a * rot ij a =
      move K ik.symm (a*(2-a)) * (rot jk a * rot ij a * rot jk a) := by
  apply Special.columns
  intro l
  simp only [MulAction.mul_smul]
  funext r
  by_cases x : r = i
  · subst r
    rw [outside _ _ _ ik,left,left,off _ _ _ ij ik,left,left,off _ _ _ ik.symm jk.symm]
  by_cases y : r = j
  · subst r
    rw [outside _ _ _ jk,right,off _ _ _ ij ik,left,left,off _ _ _ ik.symm jk.symm,left,
      off _ _ _ ik.symm jk.symm,right]
    ring
  by_cases z : r = k
  · subst r
    rw [pivot,off _ _ _ ik.symm jk.symm,right,right,off _ _ _ ik.symm jk.symm,
      right,right,off _ _ _ ik.symm jk.symm,off _ _ _ ij ik,left,right,
      off _ _ _ ij ik,left,left]
    ring
  simp only [outside _ _ _ z,off _ _ _ x y,off _ _ _ y z]

theorem forward (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : K) :
    rot jk a * move K ij.symm b = move K ik.symm b * rot jk a := by
  apply Special.columns
  intro l
  rw [MulAction.mul_smul,MulAction.mul_smul]
  funext r
  by_cases x : r = j
  · subst r
    rw [left,outside _ _ _ jk.symm,outside _ _ _ jk,left]
  by_cases y : r = k
  · subst r
    rw [right,pivot,outside _ _ _ jk.symm,pivot,right,off _ _ _ ij ik]
    ring
  rw [off _ _ _ x y,outside _ _ _ x,outside _ _ _ y,off _ _ _ x y]

theorem scale (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : K) :
    rot jk a * move K ik.symm b =
      move K ij.symm (-b) * move K ik.symm (a*b) * rot jk a := by
  apply Special.columns
  intro l
  simp only [MulAction.mul_smul]
  funext r
  by_cases x : r = j
  · subst r
    rw [left,pivot,pivot,outside _ _ _ jk,outside _ _ _ ik,left,off _ _ _ ij ik]
    ring
  by_cases y : r = k
  · subst r
    rw [right,outside _ _ _ jk,pivot,outside _ _ _ jk.symm,pivot,right,off _ _ _ ij ik]
    ring
  simp only [outside _ _ _ y,outside _ _ _ x,off _ _ _ x y]

end QIso.Supplement.Rotation
