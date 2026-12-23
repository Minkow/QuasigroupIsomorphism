import Quasigroup.LayerBillDigit
import Quasigroup.CallCostSeries

/-! Accumulate a pair of counters at every prefix against the already proved sum of mixed charges. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1830000

variable (F : ℕ → AddSubgroup M) (stable : ∀ j, InvariantUnder G (F j))
    (down : ∀ j, F (j+1) ≤ F j) (top : F 0 = ⊤) {e : ℕ}
    (f : ∀ j, j < e → letI := Section.layerAct (stable (j+1)) (stable j)
      Task G (Section.Layer (F (j+1)) (F j)) b)
    (P : Patch G M) (w : M) (r : Record A n b)

variable (start : Bill r.charges.sum c)
    (fee : ∀ j (h : j < e), letI := Section.layerAct (stable (j+1)) (stable j); Detail (f j h) c)

def prefixFee : ∀ j (t : j ≤ e),
    Bill (trace F stable down top f P w r j t).charges.sum c
  | 0, _ => by rw [trace]; exact start
  | j+1, t => by
    rw [trace]
    let y := trace F stable down top f P w r j (Nat.le_of_succ_le t)
    exact step (stable (j+1)) (stable j) P w (f j t) y (fun _ a => a.2)
      (prefixFee j (Nat.le_of_succ_le t)) (fee j t)

def finish (bot : F e = ⊥) :
    Bill (CallCost.run F stable down top f P w r bot).charges.sum c :=
  prefixFee F stable down top f P w r start fee e le_rfl

end QIso.LayerBill

