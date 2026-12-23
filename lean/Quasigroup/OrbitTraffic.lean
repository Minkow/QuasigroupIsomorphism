import Quasigroup.OrbitVisits

/-! Count every potential list inspection for queries on the actual passes and on the final Schreier list. The price may depend on the particular group element. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u
variable {G : Type u} [Group G] {test : G → Bool} {S T : List G} {b n m : ℕ}

theorem charge_map {X : Type*} {f : X → ℕ} (h : ∀ x, f x ≤ b) (L : List X) :
    (L.map f).sum ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*b)]
    exact Nat.add_le_add (h x) ih

def batchReads (price : G → ℕ) (S T : List G) :=
  ((edges S T).map (fun x => (T.map fun t => price (t⁻¹*x)).sum)).sum

def traffic (test : G → Bool) (price : G → ℕ) (S : List G) : ℕ → List G → ℕ
  | 0, _ => 0
  | n+1, T => batchReads price S T +
    match next test S T with
    | none => 0
    | some x => traffic test price S n (x::T)

def fullReads (test : G → Bool) (price : G → ℕ) (S : List G) (n : ℕ) :=
  traffic test price S n [1] + batchReads price S (tour test S n)

variable {price : G → ℕ} (h : ∀ x, price x ≤ b)
include h

theorem batchReads_le (S T : List G) : batchReads price S T ≤ batchSize S T * b := by
  rw [batchSize,mul_assoc]
  exact charge_map (f := fun x => (T.map fun t => price (t⁻¹*x)).sum)
    (fun x => charge_map (fun t => h (t⁻¹*x)) _) _

theorem traffic_le (test : G → Bool) (S : List G) (n : ℕ) (T : List G) :
    traffic test price S n T ≤ queries test S n T * b := by
  induction n generalizing T with
  | zero => simp [traffic,queries]
  | succ n ih =>
    rw [traffic,queries,Nat.add_mul]
    apply Nat.add_le_add (batchReads_le h _ _)
    cases next test S T with
    | none => exact Nat.zero_le _
    | some x => exact ih _

theorem fullReads_le (test : G → Bool) (S : List G) (n : ℕ) :
    fullReads test price S n ≤ trialCost test S n * b := by
  rw [fullReads,trialCost,Nat.add_mul]
  exact Nat.add_le_add (traffic_le h _ _ _ _) (batchReads_le h _ _)

end QIso.Schreier

