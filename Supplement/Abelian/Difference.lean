import Supplement.Abelian.Periodic

/-!
# Mixed displacements

If one element fixes the displacement space of another, so does its
commutator with any element centralizing the second. We use this on
individual roots as well as on elements of a torus.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G]
variable {A : Type w} [Ring A] {R : G →* A} {x y z : G}

def diff (R : G →* A) (x : G) : A := R x - 1

def Apart (R : G →* A) (x y : G) : Prop := diff R x * diff R y = 0

theorem commute (R : G →* A) (h : Commute x y) : Commute (R x) (diff R y) :=
  (h.map R).sub_right (Commute.one_right _)

theorem mixed (R : G →* A) (h : Commute x y) : Commute (diff R x) (diff R y) :=
  (commute R h).sub_left (Commute.one_left _)

theorem Apart.flip (e : Apart R x y) (h : Commute x y) : Apart R y x :=
  (mixed R h.symm).eq.trans e

theorem apart : Apart R x y ↔ R x * diff R y = diff R y := by
  change (R x - 1) * diff R y = 0 ↔ _
  rw [sub_mul,one_mul,sub_eq_zero]

theorem Apart.mul (a : Apart R x y) (b : Apart R z y) : Apart R (x*z) y := by
  rw [apart,map_mul,mul_assoc,apart.mp b,apart.mp a]

theorem Apart.inv (a : Apart R x y) : Apart R x⁻¹ y := by
  apply apart.mpr
  calc
    _ = R x⁻¹ * (R x * diff R y) := by rw [apart.mp a]
    _ = _ := by rw [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]

theorem Apart.conj (a : Apart R x y) (h : Commute z y) : Apart R (z*x*z⁻¹) y := by
  apply apart.mpr
  rw [map_mul,map_mul,mul_assoc,(commute R h.inv_left).eq,←mul_assoc,
    mul_assoc (R z),apart.mp a,(commute R h).eq,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]

theorem Apart.left (a : Apart R x y) (h : Commute z y) : Apart R ⁅z,x⁆ y := by
  rw [commutatorElement_def]
  exact (a.conj h).mul a.inv

theorem Apart.right (a : Apart R x y) (h : Commute z y) : Apart R ⁅x,z⁆ y := by
  rw [←commutatorElement_inv]
  exact (a.left h).inv

theorem Apart.power (a : Apart R x y) (n : ℕ) : Apart R (x^n) y := by
  induction n with
  | zero => rw [apart,pow_zero,map_one,one_mul]
  | succ n ih => rw [pow_succ]; exact ih.mul a

end QIso.Supplement.Commuting
