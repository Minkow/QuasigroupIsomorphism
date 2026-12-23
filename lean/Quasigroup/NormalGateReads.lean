import Quasigroup.NormalGateTest
import Quasigroup.OrbitTraffic

/-! Count membership and sifting work on the actual normal-closure loop. A sweep pays for every candidate even when the first failure ends it. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

open NormalList
variable (member : G → List G → Bool) (price : G → List G → ℕ)

def selectReads : List G → ℕ
  | [] => 0
  | g::L => selectReads L + price g (select member L)

def sweepReads (S T : List G) := ((sweep S T).map fun g => price g T).sum

def buildReads (S : List G) : ℕ → List G → ℕ
  | 0,_ => 0
  | n+1,L => sweepReads price S L + match missing member S L with
    | none => 0
    | some g => buildReads S n (g::L)

def closureReads (S U : List G) (b : ℕ) :=
  selectReads member price U + buildReads member price S b (select member U)

variable {member price} [Finite G] {p : ℕ}
  (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
  (room : Nat.card G < 2^(b+1))
  (small : ∀ g L, L.length ≤ b → price g L ≤ p)

include room in
theorem span_short (len : 2^T.length ≤ Nat.card (groupOf T)) : T.length ≤ b :=
  Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((len.trans (in_G T)).trans_lt room))

include room yes small

theorem selects (U : List G) : selectReads member price U ≤ U.length*p := by
  induction U with
  | nil => simp [selectReads]
  | cons g L ih =>
    rw [selectReads,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (small _ _ (span_short room (Short.short yes L)))

theorem builds (S : List G) (n : ℕ) (len : 2^T.length ≤ Nat.card (groupOf T)) :
    buildReads member price S n T ≤ n*(2*S.length*b*p) := by
  induction n generalizing T with
  | zero => simp [buildReads]
  | succ n ih =>
    have u := span_short room len
    rw [buildReads,Nat.succ_mul,add_comm (n*_)]
    refine Nat.add_le_add ?_ ?_
    · refine (Schreier.charge_map (fun g => small g T u) (sweep S T)).trans ?_
      rw [candidates]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)
    cases h : missing member S T with
    | none => exact Nat.zero_le _
    | some g => exact ih (add_one yes h len)

theorem closes (S U : List G) :
    closureReads member price S U b ≤ U.length*p + b*(2*S.length*b*p) :=
  Nat.add_le_add (selects yes room small _) (builds yes room small S b (Short.short yes U))

end QIso.NormalGate

