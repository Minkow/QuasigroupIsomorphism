import Supplement.AllOrders.Cost
import Supplement.Colors.Capacity
import Quasigroup.RebuiltConclusion

/-!
# One uniform threshold for the direct and the large-order searches

The finite allowance depends only on the arity bound and the threshold.
It accounts for the initial segment of orders without evaluating a
single table. The exponent is that of the frozen operation count.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AllOrders
open Equiv Short Schreier Glue KnownBoard Latin Colors Filter

structure Cut (k : ℕ) where
  threshold : ℕ
  high : ∀ n, threshold ≤ n → FibreScale.Ready n 40 Rebuilt.saving ∧
    3*(k+1) ≤ NameBoard.width n Rebuilt.saving

theorem cut_exists (k : ℕ) : Nonempty (Cut k) := by
  have hp : 0 < Rebuilt.saving := by norm_num [Rebuilt.saving]
  have hs : FibreScale.tune Rebuilt.saving < PrimeCuts.margin 1 := by
    norm_num [Rebuilt.saving,FibreScale.tune,PrimeCuts.margin,PrimeCuts.τ]
  obtain ⟨t,h⟩ := eventually_atTop.1
    ((FibreScale.eventually_ready 40 hp hs).and (eventually_width k hp))
  exact ⟨⟨t,h⟩⟩

def reserve (k n : ℕ) :=
  let i := Mode.childLimit n
  let j := Mode.finalLimit n
  (Direct.budget n i 0 + Direct.budget n i (Nat.card (Positions (Fin n) k))) +
    (Direct.budget (3*n) j 0 + Direct.budget (3*n) j (Nat.card (Positions (Point (Fin n)) k)))

namespace Cut
variable {k n : ℕ} (D : Cut k)

def factor : ℕ := (∑ i ∈ Finset.range D.threshold, reserve k i) + 1

def bound (n : ℕ) : ℝ :=
  (D.factor : ℝ) * (2:ℝ)^(max 1 (Rebuilt.coefficient 40) * KnownBoard.exponent n Rebuilt.saving)

theorem power_pos (hn : 0 < n) : 0 ≤ KnownBoard.exponent n Rebuilt.saving := by
  have l : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  exact Real.rpow_nonneg l _

theorem large_bound (hn : 0 < n) : Rebuilt.limit n 40 Rebuilt.saving ≤ D.bound n := by
  have h : (1:ℝ) ≤ D.factor := by exact_mod_cast Nat.succ_pos _
  apply le_trans _ (le_mul_of_one_le_left (by positivity) h)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (power_pos hn))

theorem small_bound (hn : 0 < n) (low : n < D.threshold) :
    (reserve k n : ℝ) ≤ D.bound n := by
  have p := power_pos hn
  have a : reserve k n ≤ D.factor :=
    (Finset.single_le_sum (f := reserve k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr low)).trans (Nat.le_succ _)
  apply (Nat.cast_le.mpr a).trans
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num)
    (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) p))

variable {A : Type} [Fintype A] {N l : ℕ} (e : A ≃ Fin N)
  (F : Goal (Perm A)) (x : ℕ)
  (fast : FibreScale.Ready n 40 Rebuilt.saving →
    3*(k+1) ≤ NameBoard.width n Rebuilt.saving → Output A)

def dispatch : Output A :=
  if t : D.threshold ≤ n then fast (D.high n t).1 (D.high n t).2 else Direct.output F e x

theorem correct (hn : 0 < n) (size : Nat.card F.source ≤ 2^l)
    (budget : Direct.budget N l x ≤ reserve k n)
    (ok : ∀ w room, Correct (fast w room) F l (Rebuilt.limit n 40 Rebuilt.saving)) :
    Correct (D.dispatch e F x fast) F l (D.bound n) := by
  rw [dispatch]
  split
  · exact (ok _ _).enlarge (D.large_bound hn)
  · rename_i h
    exact (Direct.correct F e x size).enlarge
      ((Nat.cast_le.mpr budget).trans (D.small_bound hn (lt_of_not_ge h)))

end Cut
end QIso.Supplement.AllOrders
