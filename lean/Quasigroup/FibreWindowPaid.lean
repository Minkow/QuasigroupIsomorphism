import Quasigroup.FibreWindowMass
import Quasigroup.FibreScaleInitial

/-! Only the order estimate pays for all retained slots. Using logarithmic order for the nonabelian mass here would introduce a growing factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open FibreScale Factors
variable [DecidableEq I] (R : Finset I) [Finite H] {O : Type u} [Group O]
    [Finite G] (σ : G →* O)

open Clifford PrimeCuts
variable [∀ i, Finite (E i)] {n k : ℕ}

theorem paid (base : Bound σ n k 0) (big : 2 ≤ n) (cap : ∀ i, Nat.card (E i) ≤ n^k)
    (room : R.card ≤ costLog n) : Paid (σ.comp (S.base R)) n k := by
  have u := log_kernel (S.base R) big (order S R cap)
  have h := base.size
  simp only [Nat.cast_zero,zero_mul,add_zero] at h
  constructor
  · refine (chain_size (S.base R)).trans ((add_le_add u h).trans ?_)
    have f : (R.card:ℝ) ≤ costLog n := Nat.cast_le.mpr room
    calc
      _ ≤ (costLog n:ℝ)*k*costLog n + k*(costLog n:ℝ)^2 := by gcongr
      _ = 2*(k:ℝ)*(costLog n:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(by positivity : 0 ≤ (k:ℝ))]) (sq_nonneg _)
  exact (mass S R σ).trans (base.paid (by decide)).mass

end QIso.FibreWindow

