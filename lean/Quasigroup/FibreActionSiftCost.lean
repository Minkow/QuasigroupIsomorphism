import Quasigroup.FibreActionSift
import Quasigroup.SiftInspections

/-! Measure table construction on precisely the two concatenated lists used for a lift. The number of candidate-list reads is polynomial in degree and in the length of the supplied generator list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
namespace Board
variable (A : Board G) (B : Board H) (π : H →* G) (L : List H)

def slots := A.labels.entries.map (Sum.inl (β := B.X)) ++ B.labels.entries.map Sum.inr

theorem width : (A.slots B).length = A.degree + B.degree := by
  rw [slots,List.length_append,List.length_map,List.length_map,alphabet_size,alphabet_size]
  rfl

def buildReads :=
  letI := A.action
  letI := B.action
  letI := A.labels.dec
  letI := B.labels.dec
  letI := Sims.joined π A.X B.X
  Sims.buildCost (A.slots B) (A.labels.entries.length+B.labels.entries.length) L

theorem budget {M q : ℕ} (h : A.degree+B.degree ≤ M) (l : L.length ≤ q) :
    A.buildReads B π L ≤ Sims.perBuild M (M*M) q := by
  letI := A.action
  letI := B.action
  letI := A.labels.dec
  letI := B.labels.dec
  letI := Sims.joined π A.X B.X
  refine (Sims.build_bound l (A.slots B) (A.labels.entries.length+B.labels.entries.length)).trans ?_
  rw [width,alphabet_size,alphabet_size]
  have z := Nat.mul_le_mul h h
  exact Nat.mul_le_mul (Nat.mul_le_mul z
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ z)
      (Nat.succ_le_succ z)) _)) (Nat.mul_le_mul h (Nat.succ_le_succ (Nat.mul_le_mul_left _ z)))
end Board
end QIso.FibreAction

