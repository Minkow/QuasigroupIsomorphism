import Quasigroup.OrbitRoom

/-! Charge every test for a full scan, including the pass on which no new coset is found. The final selection of Schreier generators is charged separately. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u v w
variable {G : Type u} [Group G] {test : G → Bool} {S T : List G} {b n m : ℕ}

def batchSize (S T : List G) := (edges S T).length * T.length

def queries (test : G → Bool) (S : List G) : ℕ → List G → ℕ
  | 0, _ => 0
  | n+1, T => batchSize S T +
    match next test S T with
    | none => 0
    | some x => queries test S n (x::T)

theorem batch_le (h : T.length ≤ b) :
    batchSize S T ≤ 2*S.length*b*b := by
  rw [batchSize,edge_count]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h

theorem visits (h : (grow test S n T).length ≤ b) :
    queries test S n T ≤ n*(2*S.length*b*b) := by
  induction n generalizing T with
  | zero => simp [queries]
  | succ n ih =>
    have len : T.length ≤ b := (grow_length ..).trans h
    rw [queries,Nat.succ_mul,Nat.add_comm (n*_)]
    apply Nat.add_le_add (batch_le len)
    rw [grow] at h
    cases e : next test S T with
    | none => exact Nat.zero_le _
    | some x => rw [e] at h; exact ih h

def trialCost (test : G → Bool) (S : List G) (n : ℕ) :=
  queries test S n [1] + batchSize S (tour test S n)

theorem scan_cost (h : (tour test S n).length ≤ b) :
    trialCost test S n ≤ (n+1)*(2*S.length*b*b) := by
  rw [trialCost,Nat.succ_mul]
  exact Nat.add_le_add (visits h) (batch_le h)

end QIso.Schreier

