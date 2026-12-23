import Quasigroup.FormScanGrow

/-! Thread the stored matrix as the value of the recursion. Returning an unevaluated table function could repeat the entire closure for each entry. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [DecidableEq V] (S : List G)
set_option maxHeartbeats 620000

def steps (A : Deck V) : ℕ → Finset V → Bank V → Bank V
  | 0, _, C => C
  | k+1, T, C =>
    let U := expand S T
    if U = T then C else
      steps A k U (store A (next S A T (read C)))

theorem steps_read (A : Deck V) (k : ℕ) (T : Finset V) (C : Bank V) :
    read (steps S A k T C) = iterate S A k T (read C) := by
  induction k generalizing T C with
  | zero => rfl
  | succ k ih =>
    rw [steps,iterate]
    split
    · rfl
    · exact ih _ _

end QIso.FormScan

