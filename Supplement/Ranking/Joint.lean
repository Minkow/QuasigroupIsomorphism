import Supplement.Ranking.Components
import Supplement.Colors.Specification

/-!
# The stored vector gives both inputs to the search

The numbering of positions is fixed before any colors are read.
For the order used by the mathematical search, the two recovered
functions agree pointwise with its source and target ranks.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Ranking
open Colors
universe u v

variable {A : Type} [Fintype A] {k : ℕ} {I : Type u} (r : I → ℕ)
  {C : I → Type v} [∀ i, DecidableEq (C i)] (is : List I) (all : ∀ i, i ∈ is)
  (f h : Tables A r C)

def size (A : Type) [Fintype A] (k : ℕ) := 2 * Nat.card (Positions A k)

def join (k : ℕ) : Codes (size A k) :=
  (components C is all).encode (jointSlots (Positions A k))
    (Sum.elim (pack r k f) (pack r k h))

def source (a : Codes (size A k)) (x : Positions A k) :=
  lookup a (jointSlots (Positions A k) (.inl x))

def target (a : Codes (size A k)) (x : Positions A k) :=
  lookup a (jointSlots (Positions A k) (.inr x))

structure Stored (k : ℕ) (f h : Tables A r C) (a : Codes (size A k)) (t : ℕ) : Prop where
  first : source a = sourceRanks r f h k
  second : target a = targetRanks r f h k
  cost : work a ≤ size A k * (size A k * (t+1))

theorem store (k : ℕ) : Stored r k f h (join r is all f h k) is.length := by
  refine ⟨funext fun x => rank_by (pack r k f) (pack r k h) (components C is all) (.inl x),
    funext fun x => rank_by (pack r k f) (pack r k h) (components C is all) (.inr x),?_⟩
  exact (components C is all).work_bound _ _ (components_bound is all)

omit [∀ i, DecidableEq (C i)] in
theorem Stored.substitute {f h : Tables A r C} {a : Codes (size A k)} {t : ℕ}
    (z : Stored r k f h a t) {Y : Sort*}
    (run : (Positions A k → Fin (size A k)) → (Positions A k → Fin (size A k)) → Y) :
    run (source a) (target a) = run (sourceRanks r f h k) (targetRanks r f h k) := by
  rw [z.first,z.second]

def width (k : ℕ) := 2*(k+1)*3^k

theorem size_bound (A : Type) [Fintype A] (k : ℕ) {n : ℕ}
    (hn : 0 < n) (hA : Nat.card A ≤ 3*n) :
    size A k ≤ width k * n^k := by
  rw [size,card_positions]
  have h : ∑ i ∈ Finset.range (k+1), Nat.card A ^ i ≤
      ∑ _i ∈ Finset.range (k+1), (3*n)^k := by
    apply Finset.sum_le_sum
    intro i hi
    exact (Nat.pow_le_pow_left hA _).trans
      (Nat.pow_le_pow_right (by omega : 0 < 3*n) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,mul_pow,width]
  simp only [mul_assoc]

theorem join_bound (k : ℕ) {n : ℕ} (hn : 0 < n) (hA : Nat.card A ≤ 3*n) :
    work (join r is all f h k) ≤ (width k)^2*(is.length+1)*n^(2*k) := by
  have t := size_bound A k hn hA
  refine ((store r is all f h k).cost.trans
    (Nat.mul_le_mul t (Nat.mul_le_mul_right _ t))).trans_eq ?_
  rw [two_mul,pow_add,pow_two]
  ac_rfl

end QIso.Supplement.Ranking
