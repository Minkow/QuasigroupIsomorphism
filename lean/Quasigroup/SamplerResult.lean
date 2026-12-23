import Quasigroup.SamplerCover

/-! Executable sampler for finite abelian groups with no decomposition or exponent input. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {xs : List X} {F : Finset (Finset X)} {A : Finset X} {b : ℕ}

def testsets (b : ℕ) (xs : List X) : Finset (Finset X) :=
  small (maps (Fintype.card X) xs) b

def probes (b : ℕ) (xs : List X) := sample b xs (testsets b xs)

theorem short_cover (b : ℕ) (xs : List X) :
    (testsets b xs).card ≤ (Fintype.card X^2+1)^bits (4*b) := by
  letI := AddCommGroup.zmodModule (annihilates (X := X))
  exact count_small _ _ (map_count _)

theorem supports (hb : 0 < b) (full : ∀ x, x ∈ xs) (dense : Fintype.card X ≤ b*A.card) :
    ∃ (a : X) (l : List X), l ≠ [] ∧ Wide b l ∧
      (∀ x ∈ l, x ∈ A ∧ x ∈ shift a (probes b xs)) := by
  letI := AddCommGroup.zmodModule (annihilates (X := X))
  exact extract hb full (thin _ _)
    (cover (m := Fintype.card X) b (all_maps full)) dense

theorem bit_bound {n k : ℕ} (h : n ≤ 2^k) : bits n ≤ k+1 := by
  cases n with
  | zero => simp [bits]
  | succ n =>
    exact Nat.succ_le_succ (Nat.le_of_lt_succ
      ((Nat.log2_lt (Nat.succ_ne_zero _)).mpr (h.trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))))

theorem square_cover (n k : ℕ) : (n^2+1)^k ≤ 2^(2*bits n*k) := by
  rw [pow_mul,mul_comm 2 (bits n),pow_mul]
  apply Nat.pow_le_pow_left
  exact (show n^2+1 ≤ (n+1)^2 by
    rw [add_sq]; simp only [one_pow]; omega).trans
    (Nat.pow_le_pow_left (ceiling n) 2)

def lengthCap (m b : ℕ) := 2*b*(2*bits m*bits (4*b)+1)

theorem short (b : ℕ) (xs : List X) :
    (probes b xs).length ≤ lengthCap (Fintype.card X) b := by
  rw [probes,size]
  exact Nat.mul_le_mul_left _ (bit_bound ((short_cover b xs).trans (square_cover _ _)))

end QIso.Sampler

