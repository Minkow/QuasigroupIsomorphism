import Quasigroup.NormalGateReads

/-! Account for normal closure of every pair list, the reverse inclusion test and the early termination branch in the derived series. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

open NormalList
variable (member : G → List G → Bool) (price : G → List G → ℕ)

def roundReads (S : List G) (b : ℕ) : ℕ → List G → ℕ
  | 0,_ => 0
  | n+1,L =>
    let T := derive member S b L
    closureReads member price S (pairs L) b + (L.map fun g => price g T).sum +
      if L.all (fun g => member g T) then 0 else roundReads S b n T

def perRound (b s p : ℕ) :=
  b^2*p + b*(2*s*b*p) + b*p

variable {member price} [Finite G] {p : ℕ}
  (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
  (room : Nat.card G < 2^(b+1))
  (small : ∀ g L, L.length ≤ b → price g L ≤ p)
  (gen : groupOf S = ⊤)

include yes room gen

theorem closure_short (U : List G) : (compute member S U b).length ≤ b :=
  Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((NormalList.exact yes gen b room U).2.trans_lt room))

theorem last_short (n : ℕ) (len : T.length ≤ b) :
    (halt member S b n T).2.length ≤ b := by
  induction n generalizing T with
  | zero => exact len
  | succ n ih =>
    rw [halt]
    dsimp only
    split
    · exact len
    exact ih (closure_short yes room gen _)

include small

theorem rounds (n : ℕ) (len : T.length ≤ b) :
    roundReads member price S b n T ≤ n * perRound b S.length p := by
  induction n generalizing T with
  | zero => simp [roundReads]
  | succ n ih =>
    let U := derive member S b T
    have h : U.length ≤ b := closure_short yes room gen _
    rw [roundReads,Nat.succ_mul,add_comm (n*_)]
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · refine (closes yes room small S (pairs T)).trans ?_
        rw [pair_count]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len 2)) _
      exact (Schreier.charge_map (fun g => small g U h) T).trans (Nat.mul_le_mul_right _ len)
    split
    · exact Nat.zero_le _
    exact ih h

end QIso.NormalGate

