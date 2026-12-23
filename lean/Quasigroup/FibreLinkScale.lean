import Quasigroup.FibreLinkBudget
import Quasigroup.NameBoardWindow

/-! An absolute bound on the number of row indices does not give an absolute coefficient for the logarithmic group order. Retain k in that coefficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
open Glue.Family FibrePass
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
open Clifford KnownBoard PrimeCuts
variable {c m : ℕ} {ε : ℝ} [Finite O] (w : NameBoard.Ready n c ε)
    (big : Fintype.card α ≤ n) (room : m ≤ costLog n)
    (order : Nat.card O ≤ 2^(6*costLog n*costLog n))

omit [Finite O] in
theorem enough (w : NameBoard.Ready n c ε) : 2*(6+1)*tableZ n ε ≤ costLog n := by
  have f : tableZ n ε ^ 15 ≤ costLog n := by
    exact_mod_cast w.core.ready.fit.trans (log_upper w.core.big)
  have z := w.many
  have a : tableZ n ε ^ 2 ≤ tableZ n ε ^ 15 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  exact le_trans (by nlinarith) (a.trans f)

theorem positive (w : NameBoard.Ready n c ε) : 0 < tableZ n ε := by
  have := w.many
  omega

def profile (w : NameBoard.Ready n c ε) (k : ℕ) : Limits :=
  ⟨6+k,6,costLog n,tableZ n ε,positive w,enough w⟩

omit [Finite O] in
include w big in
theorem positions (V : Family P) (i : Mode) :
    Nat.card (Index V 3 i) ≤ 2^(6*costLog n) := by
  refine (size i w.core.big big (by decide)).trans ?_
  have e := Nat.pow_le_pow_left (binary w.core.big) (2*3)
  rw [←pow_mul,Nat.mul_comm (costLog n)] at e
  exact e

end QIso.FibreLink

