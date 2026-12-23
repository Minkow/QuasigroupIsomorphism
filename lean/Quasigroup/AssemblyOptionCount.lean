import Quasigroup.AssemblyOptions

/-! Count simultaneous basis images across all ordered pairs using the sizes of the individual target bins. The global target list need not be bounded in advance. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts Cluster
universe u v w s t i j l
variable {I : Type v} {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))]
open Numbering
variable {S : Finset (Token (V := V) p)} {n : I → I → ℕ} {g r : ℕ}
  {B : ∀ i j, Fin (n i j) → Matrix (V := V) p i j}
open Numbering.Paper
variable {T d b : ℕ}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

theorem option_bound (size : Fintype.card I ≤ 2*b) (m : ∀ i j, n i j ≤ r)
    (small : ∀ i j, (bin p S i j).card ≤ 2^matrixBits T) :
    (options p S n g).card ≤ ((2^matrixBits T)^r)^(4*b^2) := by
  let L := (2^matrixBits T)^r
  have cap (i j : I) :
      (bases (ZMod (p i)) ((p i)^g-1) (bin p S i j) (n i j)).card ≤ L :=
    (bases_count _ _ _).trans ((Nat.pow_le_pow_left (small i j) _).trans
      (Nat.pow_le_pow_right (by positivity) (m i j)))
  rw [options,Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : I, ∏ _j : I, L := by
      apply prod_le_prod'
      intro i _
      rw [Fintype.card_piFinset]
      exact prod_le_prod' (fun j _ => cap i j)
    _ = L^(Fintype.card I)^2 := by rw [prod_const,prod_const,card_univ,← pow_mul,sq]
    _ ≤ L^(4*b^2) := by
      apply Nat.pow_le_pow_right (by unfold L; positivity)
      simpa only [mul_pow,show (2:ℕ)^2=4 by decide] using Nat.pow_le_pow_left size 2

theorem all_batches (size : Fintype.card I ≤ 2*b) (m : ∀ i j, n i j ≤ r)
    (small : ∀ i j, (bin p S i j).card ≤ 2^matrixBits T)
    (t : 2 ≤ T) (cap : b ≤ T) (q : r ≤ 2*T) :
    (options p S n g).card^batches T ≤ 2^prefixBits T :=
  (Nat.pow_le_pow_left (option_bound p size m small) _).trans
    (combinations t cap q le_rfl)

end QIso.Assembly

