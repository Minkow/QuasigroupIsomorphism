import Quasigroup.NormalGateRound

/-! An individual query is charged for normal closure, every derived stage and the final comparison with the trivial group. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

open NormalList
variable (member : G → List G → Bool) (price : G → List G → ℕ)

def probeReads (S T : List G) (b : ℕ) (g : G) :=
  let U := defects T g
  let L := compute member S U b
  closureReads member price S U b + roundReads member price S b b L +
    ((halt member S b b L).2.map fun x => price x []).sum

def perProbe (b s p : ℕ) :=
  b*p + b*(2*s*b*p) + b*perRound b s p + b*p

variable {member price} [Finite G] {p : ℕ}
  (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
  (room : Nat.card G < 2^(b+1))
  (small : ∀ g L, L.length ≤ b → price g L ≤ p)
  (gen : groupOf S = ⊤)

include yes room small gen

theorem individual (l : T.length ≤ b) (g : G) :
    probeReads member price S T b g ≤ perProbe b S.length p := by
  have w := closure_short yes room gen (defects T g)
  have u := last_short yes room gen b w
  have v : (defects T g).length ≤ b := by simpa only [defects,List.length_map] using l
  refine Nat.add_le_add (Nat.add_le_add ?_ (rounds yes room small gen b w)) ?_
  · exact (closes yes room small S _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ v) _)
  exact (Schreier.charge_map (fun x => small x [] (Nat.zero_le _)) _).trans
    (Nat.mul_le_mul_right _ u)

end QIso.NormalGate

