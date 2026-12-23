import Quasigroup.DigitTraceMeter

/-! A reverse pass has an input and an output. Rejection propagates back for free. A successful output forces every available digit to have been visited. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

structure Trace (s r : State G) (n : ℕ) (l : Prices) where
  used : ℕ
  log : Log used l
  upper : used ≤ n
  reject : s = none → r = none ∧ used = 0
  full : r ≠ none → used = n

namespace Trace
variable {s r t : State G}

def empty (s : State G) (l : Prices) : Trace s s 0 l :=
  ⟨0,Log.empty _,le_rfl,fun h => ⟨h,rfl⟩,fun _ => rfl⟩

def join (x : Trace s r n l) (y : Trace r t m l) : Trace s t (m+n) l where
  used := x.used + y.used
  log := x.log.append y.log
  upper := (Nat.add_le_add x.upper y.upper).trans_eq (Nat.add_comm ..)
  reject e := by
    obtain ⟨h,q⟩ := x.reject e
    obtain ⟨u,v⟩ := y.reject h
    exact ⟨u,by rw [q,v,Nat.zero_add]⟩
  full h := by
    have b : r ≠ none := fun e => h (y.reject e).1
    rw [x.full b,y.full h,Nat.add_comm]

omit [Group G] in
theorem rejected_fees (x : Trace s r n l) (reject : s = none) : x.log.fees = [] :=
  List.length_eq_zero_iff.mp (x.log.length.trans (x.reject reject).2)

end Trace

end QIso.ShearBill

