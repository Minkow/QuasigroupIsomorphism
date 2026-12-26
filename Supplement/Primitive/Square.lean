import Mathlib.GroupTheory.SemidirectProduct
import Supplement.Primitive.Estimates

/-!
# The wreath square

We use the sign group for the permutation of the two factors.
Its contribution to the order is exactly one bit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
variable {f : T →* G}
namespace Square
open SemidirectProduct

def interchange (G : Type u) [Group G] : ℤˣ →* MulAut (G × G) where
  toFun c := if c = 1 then 1 else MulEquiv.prodComm
  map_one' := if_pos rfl
  map_mul' c d := by
    rcases Int.units_eq_one_or c with rfl|rfl <;> rcases Int.units_eq_one_or d with rfl|rfl <;>
      simp
    exact MulEquiv.ext fun _ => rfl

abbrev W (G : Type u) [Group G] := SemidirectProduct (G × G) ℤˣ (interchange G)
def base (a b : G) : W G := inl (a,b)
def turn (G : Type u) [Group G] : W G := inr (-1)

def leftCopy : G →* W G := inl.comp (MonoidHom.inl G G)
def rightCopy : G →* W G := inl.comp (MonoidHom.inr G G)

theorem left_inj : Function.Injective (leftCopy (G := G)) :=
  fun _ _ h => congrArg Prod.fst (inl_injective h)

theorem split (w : W G) : ∃ a b, w = base a b ∨ w = base a b * turn G := by
  obtain ⟨⟨a,b⟩,c⟩ := w
  refine ⟨a,b,?_⟩
  rcases Int.units_eq_one_or c with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (mk_eq_inl_mul_inr _ _)

theorem base_forms (a b : G) : base a b = leftCopy a * rightCopy b := by
  change _ = (inl (a,1) : W G) * inl (1,b)
  simp [base,←map_mul]

theorem base_mul (a b c d : G) : base a b * base c d = base (a*c) (b*d) :=
  (map_mul inl (a,b) (c,d)).symm

theorem base_inv (a b : G) : (base a b)⁻¹ = base a⁻¹ b⁻¹ := (map_inv inl (a,b)).symm

theorem base_one : base (1 : G) 1 = 1 := rfl

theorem swap_base (a b : G) : turn G * base a b * (turn G)⁻¹ = base b a := by
  unfold base turn
  rw [← map_inv, ← inl_aut]
  simp [interchange]

theorem swap_left (a : G) :
    turn G * leftCopy a * (turn G)⁻¹ = rightCopy a := swap_base a 1

theorem conjugate_left (a b t : G) :
    base a b * leftCopy t * (base a b)⁻¹ = leftCopy (a * t * a⁻¹) := by
  change base a b * base t 1 * _ = base _ 1
  simp [base_mul,base_inv]

instance [Finite G] : Finite (W G) := Finite.of_equiv ((G × G) × ℤˣ) equivProd.symm

theorem order [Finite G] : bits (W G) = 1+2*bits G := by
  have c : Nat.card (W G) = 2 * Nat.card G ^ 2 := by
    rw [Nat.card_congr (equivProd : W G ≃ _), Nat.card_prod, Nat.card_prod,
      Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, sq, Nat.mul_comm]
  change lg _ = 1 + 2 * lg (Nat.card G)
  rw [c,lg_mul (by decide) (pow_pos Nat.card_pos _),lg_pow]
  simp [lg]

end Square

end QIso.Supplement.Primitive
