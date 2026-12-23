import Quasigroup.GreedyOffer
import Quasigroup.QuadSparse

/-! Skip points already present. Each time the scan actually tries scalar values, the number of stored pairs at least doubles. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
variable {R : Rows A n} (V : Good R)
variable [DecidableEq A] (x : A) (a : ZMod n)

def Has (R : Rows A n) (x : A) := ∃ a : ZMod n, (x,a) ∈ R

instance hasDecidable (R : Rows A n) (x : A) : Decidable (Has R x) :=
  inferInstanceAs (Decidable (∃ a : ZMod n, (x,a) ∈ R))

def next (R : Rows A n) (x : A) :=
  if Has R x then R else join R x (choose R x)

def opened (R : Rows A n) (x : A) : ℕ := if Has R x then 0 else 1

variable [Fintype A] [Module (ZMod n) A]
include V

theorem step : Good (next R x) ∧ R ⊆ next R x ∧ Has (next R x) x ∧
    2^(opened R x)*R.card ≤ (next R x).card := by
  unfold next opened
  by_cases h : Has R x
  · rw [if_pos h,if_pos h,pow_zero,one_mul]
    exact ⟨V,Subset.rfl,h,le_rfl⟩
  rw [if_neg h,if_neg h,pow_one]
  have a := choose_ok V x
  have u : R ⊆ join R x (choose R x) := extends_rows _ _
  have t := new_row x (choose R x) V.toClosed
  have w : V.group < a.group := lt_of_le_not_ge
    (show V.group ≤ a.group from fun _ j => u j) (fun i => h ⟨_,i t⟩)
  have b := Predictor.doubles w
  rw [V.toClosed.size,a.toClosed.size] at b
  exact ⟨a,u,⟨_,t⟩,b⟩

omit [Module (ZMod n) A] in
theorem trial (a : ZMod n) :
    (join R x a).card ≤ n * Fintype.card A := (work x a).trans (Nat.mul_le_mul_left _ V.size)

end QIso.Fourier.Greedy

