import Quasigroup.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Boolean linear equivalence inside uncoloured Latin tables.
The carrier is the vector space crossed with a single bit. -/
namespace QIso.Binary
open Function
abbrev K := ZMod 2
abbrev Label (V : Type*) := V × K

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem two (x : K) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

@[simp] theorem twice (x : V) : x + x = 0 := by
  rw [← two_smul K, show (2:K) = 0 by decide, zero_smul]

@[simp] theorem cancel (x y : V) : x + (x+y) = y := by rw [← add_assoc, twice, zero_add]
@[simp] theorem cancel' (x y : V) : x + (y+x) = y := by rw [add_comm y, cancel]
@[simp] theorem sandwich (x y : V) : x+y+x = y := by rw [add_comm (x+y), cancel]
@[simp] theorem repeatR (x y : V) : x+y+y = x := by rw [add_assoc, twice, add_zero]
@[simp] theorem pair (x y : V) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + (x+y) := by rw [h, add_zero]
      _ = y := cancel _ _
  · rintro rfl
    exact twice _

theorem transfer (x y z : V) : x + y = z ↔ y = x + z :=
  ⟨fun h => h ▸ (cancel x y).symm, fun h => by rw [h, cancel]⟩

variable [DecidableEq V]

def twist (f : V → K) (x y : V) : K := if x = y then f x else 0

def op (a : V → V → K) (x y : Label V) : Label V :=
  (x.1 + y.1, x.2 + y.2 + a x.1 y.1)

def mul (f : V → K) := op (twist f)
def solve (f : V → K) : Label V → Label V → Label V :=
  op (fun z x => if z = 0 then f x else 0)

theorem comm (f : V → K) (x y : Label V) : mul f x y = mul f y x := by
  simp only [mul, op, twist]
  rw [add_comm x.1, add_comm x.2]
  by_cases h : x.1 = y.1
  · simp [h]
  · simp [h, Ne.symm h]

theorem square (f : V → K) (x : Label V) : mul f x x = (0, f x.1) := by
  simp [mul, op, twist]

theorem solve_eq (f : V → K) (z x y : Label V) :
    solve f z x = y ↔ mul f x y = z := by
  simp only [solve, mul, op, twist, Prod.ext_iff]
  constructor
  · rintro ⟨h,h'⟩
    rw [← h, ← h']
    have he : x.1 = z.1 + x.1 ↔ z.1 = 0 := by
      rw [← add_left_cancel_iff (a := x.1), twice, cancel', eq_comm]
    simp only [he, cancel', true_and]
    rw [← add_assoc x.2, cancel', repeatR]
  · rintro ⟨h,h'⟩
    rw [← h, ← h']
    simp only [pair, sandwich, true_and]
    rw [add_right_comm (x.2+y.2), sandwich, repeatR]

theorem solve_left (f : V → K) (x z : Label V) : mul f x (solve f z x) = z :=
  (solve_eq _ _ _ _).mp rfl

theorem solve_prod (f : V → K) (x y : Label V) : solve f (mul f x y) x = y :=
  (solve_eq _ _ _ _).mpr rfl

theorem left_bij (f : V → K) (x : Label V) : Bijective (mul f x) :=
  ⟨(show LeftInverse (fun z => solve f z x) (mul f x) from solve_prod f x).injective,
   (show RightInverse (fun z => solve f z x) (mul f x) from solve_left f x).surjective⟩

def table (f : V → K) : Table (Label V) where
  mul := mul f
  left := left_bij f
  right x := by simp_rw [comm f _ x]; exact left_bij f x

def Carries (f g : V → K) (A : V ≃ₗ[K] V) := ∀ x, f x = g (A x)

def lift (A : V ≃ₗ[K] V) : Equiv.Perm (Label V) := A.toEquiv.prodCongr (Equiv.refl K)

theorem lift_iso {f g : V → K} {A : V ≃ₗ[K] V} (h : Carries f g A) :
    (table f).Iso (table g) (lift A) := by
  intro x y
  change (A (x.1+y.1), x.2+y.2+twist f x.1 y.1) =
    (A x.1+A y.1, x.2+y.2+twist g (A x.1) (A y.1))
  simp only [map_add, twist, A.injective.eq_iff, h x.1]

omit [AddCommGroup V] [Module K V] [DecidableEq V] in
theorem size [Fintype V] : Fintype.card (Label V) = 2 * Fintype.card V := by
  rw [Fintype.card_prod, ZMod.card, Nat.mul_comm]

end QIso.Binary
