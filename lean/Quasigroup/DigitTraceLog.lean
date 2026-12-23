import Quasigroup.CallCostSeries
import Quasigroup.LayerBillDocket

/-! Index the list by the exact counters already returned by the digit code. A transport may change a predicate or its ambient bound without changing any charged value. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DigitTrace
open CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n c : ℕ} {b : Prices}
set_option maxHeartbeats 1400000

structure Log (calls : ℕ) (b : Prices) where
  fees : List ℕ
  length : fees.length = calls
  limited : ∀ v ∈ fees, v ≤ b.mixed
  detail : MatrixCost.Bill fees.sum b.matrix

namespace Log

def empty (b : Prices) : Log 0 b := ⟨[],rfl,by simp,MatrixCost.Bill.empty _ _⟩

def cast (x : Log n b) (e : n = c) : Log c b :=
  ⟨x.fees,x.length.trans e,x.limited,x.detail⟩

def append (x : Log n b) (y : Log c b) : Log (n+c) b where
  fees := x.fees ++ y.fees
  length := by rw [List.length_append,x.length,y.length]
  limited v h := (List.mem_append.mp h).elim (x.limited v) (y.limited v)
  detail := by rw [List.sum_append]; exact x.detail.add y.detail

def put (x : Result A n) (L : Log x.calls b) : Record A n b.mixed :=
  ⟨x,L.fees,L.length,L.limited⟩

def take (b : Prices) (x : Record A n b.mixed) (z : MatrixCost.Bill x.charges.sum b.matrix) : Log x.result.calls b :=
  ⟨x.charges,x.length,x.each,z⟩

theorem total (x : Log n b) : x.fees.sum ≤ n*b.mixed := by
  simpa only [smul_eq_mul,x.length] using List.sum_le_card_nsmul x.fees b.mixed x.limited

theorem unused (x : Log 0 b) : x.fees = [] := List.length_eq_zero_iff.mp x.length

end Log

end QIso.DigitTrace

