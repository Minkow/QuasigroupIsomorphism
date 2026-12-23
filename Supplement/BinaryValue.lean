import Supplement.QuadraticSmall

/-!
# Matching anisotropic binary polynomials

The image of t ↦ t(1-t) consists of the parameters of reducible
X² + X + d. For each two-element fibre, send one point to that
parameter and the other to the corresponding change of coordinates
of a fixed irreducible polynomial. The singletons require no division
by two. An injection of the field into itself is surjective.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Binary
universe u
variable {K : Type u} [Field K]

def curve (t : K) := t * (1 - t)

def Irred (d : K) : Prop := ∀ t, curve t ≠ d

def shift (e t : K) := e + (1 - 4*e) * curve t

theorem fibre (x y : K) (eq : curve x = curve y) : x = y ∨ x = 1-y := by
  have h : (x-y) * (x-(1-y)) = 0 := by
    unfold curve at eq
    linear_combination -eq
  simpa only [sub_eq_zero] using mul_eq_zero.mp h

theorem regular {e : K} (h : Irred e) : 1-4*e ≠ 0 := by
  intro t
  apply h (2*e)
  unfold curve
  linear_combination e * t

theorem separate {e : K} (h : Irred e) (x y : K) (ny : 1-2*y ≠ 0) :
    curve x ≠ shift e y := by
  intro eq
  apply h ((x-y)/(1-2*y))
  unfold shift curve at eq
  unfold curve
  have c : 1 - (x-y)/(1-2*y) = ((1-2*y)-(x-y))/(1-2*y) := by
    rw [sub_div (1-2*y),div_self ny]
  rw [c,div_mul_div_comm,div_eq_iff (mul_ne_zero ny ny)]
  linear_combination eq

theorem cover [Finite K] {d e : K} (a : Irred d) (b : Irred e) :
    ∃ t, 1-2*t ≠ 0 ∧ d = shift e t := by
  let g := Function.invFun (curve : K → K)
  have alt (x : K) (h : x ≠ g (curve x)) : x = 1 - g (curve x) :=
    (fibre x _ (Function.invFun_eq (show ∃ z, curve z = curve x from ⟨x,rfl⟩)).symm).resolve_left h
  have reg (x : K) (h : x ≠ g (curve x)) : 1-2*x ≠ 0 := by
    intro t
    apply h
    linear_combination -alt x h - t
  let f (x : K) := if x = g (curve x) then curve x else shift e x
  have inj : Function.Injective f := by
    intro x y eq
    unfold f at eq
    split at eq <;> rename_i hx <;> split at eq <;> rename_i hy
    · exact hx.trans ((congrArg g eq).trans hy.symm)
    · exact (separate b x y (reg y hy) eq).elim
    · exact (separate b y x (reg x hx) eq.symm).elim
    have hit := mul_left_cancel₀ (regular b) (add_left_cancel eq)
    exact (alt x hx).trans ((congrArg (fun k => 1 - g k) hit).trans (alt y hy).symm)
  obtain ⟨t,eq⟩ := Finite.surjective_of_injective inj d
  unfold f at eq
  split at eq <;> rename_i h
  · exact (a _ eq).elim
  exact ⟨t,reg t h,eq.symm⟩

end QIso.Supplement.Binary
