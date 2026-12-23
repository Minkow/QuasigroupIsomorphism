import Quasigroup.ShearBillTrace

/-! Combine digit logs in execution order. A node budget only bounds the number of visited digits. Its slack creates no entries. -/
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

open MatrixCost
variable {k : ℕ}

structure Docket (l : Prices) (k n : ℕ) where
  used : ℕ
  log : Log used l
  bound : used ≤ k*n

namespace Docket

def empty (l : Prices) (k n : ℕ) : Docket l k n :=
  ⟨0,Log.empty _,Nat.zero_le _⟩

def ofTrace {s t : State G} (q : Trace s t n l) (h : n ≤ k) : Docket l k 1 :=
  ⟨q.used,q.log,by rw [mul_one]; exact q.upper.trans h⟩

def reserve (x : Docket l k n) (e : n ≤ m) : Docket l k m :=
  ⟨x.used,x.log,x.bound.trans (Nat.mul_le_mul_left _ e)⟩

def add (x : Docket l k n) (y : Docket l k m) : Docket l k (n+m) :=
  ⟨x.used+y.used,x.log.append y.log,by rw [mul_add]; exact Nat.add_le_add x.bound y.bound⟩

def sum {I : Type*} (L : List I) (f : I → ℕ) (x : ∀ i, Docket l k (f i)) :
    Docket l k (L.map f).sum := by
  induction L with
  | nil => exact empty _ _ 0
  | cons i L ih => exact (x i).add ih

def nodes {I : Type*} [Fintype I] (f : I → ℕ) (x : ∀ i, Docket l k (f i)) :
    Docket l k (∑ i, f i) :=
  (sum Finset.univ.toList f x).reserve (Finset.sum_map_toList ..).le

end Docket

end QIso.ShearBill

