import Quasigroup.EntryTrace

/-! A matrix whose whole conjugation span has zero off-diagonal
entries is a scalar matrix centralizing K. The last normalization
uses the prime-to-p rank hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

variable {p : ℕ} [Fact p.Prime]

variable [Module (ZMod p) E]

variable {Z : Matrix N N E}

def NoCross (Z : Matrix N N E) := ∀ i j, i ≠ j → Z i j = 0

def Lost (ρ : K →+* E) (Z : Matrix N N E) :=
  NoCross Z ∧ ∀ i j, i ≠ j → ∀ a : K, NoCross (diff (single i j (ρ a)) Z)

namespace Lost
variable (h : Lost ρ Z)
include h

theorem entry (ij : i ≠ j) (a : K) : ρ a * Z j j = Z i i * ρ a := by
  have e := h.2 i j ij a i j ij
  rwa [diff_eq,h.1 j i ij.symm,mul_zero,zero_mul,sub_zero,sub_eq_zero] at e

theorem constant (i j : N) : Z j j = Z i i := by
  by_cases e : i = j
  · rw [e]
  simpa using h.entry e 1

theorem flat_eq (i : N) : Z = flat N (Z i i) := by
  ext j k
  by_cases e : j = k
  · subst k
    rw [flat,diagonal_apply_eq,h.constant i j]
  rw [h.1 _ _ e,flat,diagonal_apply_ne _ e]

variable [Fintype K] [CharP K p]

theorem recover (big : 5 ≤ Fintype.card N) (rank : ¬ p ∣ Nat.card N) :
    centralTrace ρ p Z = Z := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card N by omega)
  obtain ⟨j,ji,_,_,_⟩ := pick4 big i i i i
  have com (a : K) : ρ a * Z i i = Z i i * ρ a :=
    (h.entry ji a).trans (congrArg (· * ρ a) (h.constant i j))
  rw [central_eval]
  have e : Z.trace = ∑ _ : N, Z i i :=
    Finset.sum_congr rfl (fun j _ => h.constant i j)
  rw [e,map_sum,central_value ρ p com]
  exact (congrArg (flat N) (const_mean rank (Z i i))).trans (h.flat_eq i).symm

end Lost
end QIso.Coefficient
