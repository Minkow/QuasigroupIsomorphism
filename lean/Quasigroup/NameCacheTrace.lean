import Quasigroup.NameCacheReplay
import Quasigroup.NameCacheTouches
import Quasigroup.NameCacheBook

/-! Instrument a single requested parameter. Only the first stage reads the vector map. Later stages depend on the stored pairs from the preceding stage. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000
open NameLift NameBoard NameRounds Geometry Outline
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {j : ℕ} [Add V] [Add W] [Fintype V] [Fintype W] (A : Profile P V) (B : Profile Q W)
  (t : V ≃+ W)

def initialRun (x : AddAut V) :=
  run (first A) (first B) (sumCongr (Equiv.refl PUnit) (cross t x).toEquiv)
    (touches (first A) vectorsUsed)

def nextRun (j : ℕ) (k : Graph (Index A j) (Index B j)) :=
  run (later A j) (later B j) (change k.view) (touches (later A j) uses)

def trace (x : AddAut V) : (k : ℕ) → Log (Index A k) (Index B k)
  | 0 => initialRun A B t x
  | j+1 => (trace x j).thenDo (nextRun A B j)

theorem result (x : AddAut V) (j : ℕ) :
    (trace A B t x j).value = replay A B t x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [trace,Log.proj,ih,replay]
    rfl

def firstReads (n : ℕ) := 2 * (n * (1+4*n^2))
def nextReads (n : ℕ) := 2 * (n * ((3*n+1)*2))

theorem tariff (h : Bounds A B n) (x : AddAut V) (k : ℕ) :
    (trace A B t x k).calls ≤ firstReads n + k * nextReads n ∧
    (trace A B t x k).pairs ≤ (k+1)*n := by
  induction k with
  | zero =>
    rw [trace,zero_mul,add_zero,zero_add,one_mul]
    exact ⟨(cost _ _ _ _).trans (Nat.mul_le_mul_left 2 (first_cap h)),
      (stored _ _ _ _).trans ((NameRounds.size A _).trans h.source)⟩
  | succ k ih =>
    rw [trace,Nat.succ_mul,Nat.succ_mul,←add_assoc]
    have p := (trace A B t x k).add (nextRun A B k) (nextReads n) n
      (fun _ => (cost _ _ _ _).trans (Nat.mul_le_mul_left 2 (next_cap h k)))
      (fun _ => (stored _ _ _ _).trans ((NameRounds.size A _).trans h.source))
    exact ⟨p.1.trans (Nat.add_le_add_right ih.1 _),p.2.trans (Nat.add_le_add_right ih.2 _)⟩
end QIso.NameCache

