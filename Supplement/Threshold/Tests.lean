import Supplement.Threshold.Degree
import Supplement.Orders.Criterion
import Supplement.AutomorphismCounts

/-!
# Intrinsic order tests for the simple group

The minimum index, the order of any one element and the dimension
floor give lower bounds after division by the nonzero scalars.
Testing the automorphism group directly can use a better estimate
than the square obtained by two-generation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal Factors
namespace Threshold
open Overlap
variable {T : Type v} [Group T] [Nontrivial T]

def height (t : T) : ℕ := max (2^40) (max (leastIndex T) (orderOf t))

def Test (T : Type v) [Group T] [Nontrivial T] : Prop :=
  ∃ t : T, Nat.card (MulAut T) ≤ height t ^ 40

def Square (T : Type v) [Group T] [Nontrivial T] : Prop :=
  ∃ t : T, Nat.card T ≤ height t ^ 20

theorem Test.transport {U : Type*} [Group U] [Nontrivial U] (h : Test T) (e : T ≃* U) :
    Test U := by
  obtain ⟨t,l⟩ := h
  refine ⟨e t,?_⟩
  unfold height
  rw [←Nat.card_congr (MulAut.congr e).toEquiv,←leastIndex_iso e,MulEquiv.orderOf_eq]
  exact l

theorem Square.test [Finite T] [IsSimpleGroup T] (h : Square T)
    (two : PairGeneration.{v}) (na : Nonabelian T) : Test T := by
  obtain ⟨t,l⟩ := h
  have a := (Index.aut_two two na).trans (Nat.pow_le_pow_left l 2)
  rw [←pow_mul] at a
  exact ⟨t,a⟩

theorem square_of_order (h : OrderTest T) : Square T := by
  rcases h with a|⟨t,a⟩
  · refine ⟨1,a.trans (le_trans ?_ (Nat.pow_le_pow_left (le_max_left _ _) 20))⟩
    have aux {n r s : ℕ} (k : n ≤ r*s) : 2^n ≤ (2^r)^s := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) k
    exact aux (by decide)
  refine ⟨t,a.trans ((Nat.pow_le_pow_left (le_trans (le_max_right _ _) (le_max_right _ _)) _).trans
    (Nat.pow_le_pow_right ?_ (by decide : 19 ≤ 20)))⟩
  exact lt_of_lt_of_le (by decide : 0 < 2^40) (le_max_left _ _)

theorem binary {n : ℕ} (h : 2 ≤ n) : 2^40 * (n-1) ≤ n^40 := by
  have b : 2^2 * (n-1) ≤ n^2 := by
    have k : 2^2 * (n-1) + (n-2)^2 = n^2 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 2+a-1 = 1+a by omega,show 2+a-2 = a by omega]
      ring
    exact (Nat.le_add_right _ _).trans_eq k
  rw [show 40 = 38+2 by decide,pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h 38) b

variable {G D V : Type v} [Group G] [Field D] [AddCommGroup V] [Module D V]
  {ρ : G →* AddAut V}
variable [Finite V] [Nontrivial V] [Finite D] [Nontrivial (G ⧸ center G)]
  (faith : Function.Injective ρ)
  (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
  (dim : 40 ≤ finrank D V)
include faith lin d dim

theorem height_bound (t : G ⧸ center G) : height t * Nat.card Dˣ ≤ Nat.card V := by
  unfold height
  have mx (a b k : ℕ) : max a b * k = max (a*k) (b*k) :=
    (show Monotone (fun n => n*k) from fun _ _ l => Nat.mul_le_mul_right _ l).map_max
  rw [mx,mx]
  refine max_le ?_ (max_le (degree faith lin d) (Orders.scalar_powers faith lin t))
  letI : FiniteDimensional D V := Module.Finite.of_finite
  rw [Nat.card_units,Module.natCard_eq_pow_finrank (K := D) (V := V)]
  exact (binary Finite.one_lt_card).trans (Nat.pow_le_pow_right Nat.card_pos dim)

theorem Test.bound (h : Test (G ⧸ center G)) :
    Nat.card (MulAut (G ⧸ center G)) * Nat.card Dˣ ≤ Nat.card V ^ 40 := by
  obtain ⟨t,a⟩ := h
  apply le_trans _ (Nat.pow_le_pow_left (height_bound faith lin d dim t) 40)
  rw [mul_pow]
  exact Nat.mul_le_mul a (Nat.le_self_pow (by decide : 40 ≠ 0) _)

end Threshold
end QIso.Supplement
