import Quasigroup.NormalGateProbe
import Quasigroup.NormalGateScan

/-! Count every potential test on each pass actually visited and the final Schreier list, charging a full weight even for pairs skipped after a match. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

open NormalList
variable (member : G → List G → Bool) (price : G → List G → ℕ)

def visitReads (S T : List G) (b : ℕ) :=
  let test := check member S T b
  let fee := probeReads member price S T b
  let R := (trial member S T b).1
  Schreier.fullReads test fee S (2^(b+1)) +
    selectReads member price (Schreier.raw test S R)

def perVisit (b s p r : ℕ) :=
  (r+1)*(2*s*r*r)*perProbe b s p + 2*s*r*p

variable {member price} [Finite G] {p : ℕ}
  (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
  (room : Nat.card G < 2^(b+1))
  (small : ∀ g L, L.length ≤ b → price g L ≤ p)
  (gen : groupOf S = ⊤)

variable {J : Subgroup G} (h : Restriction N J) (span : groupOf T = N)

include yes room small gen h span

theorem visits (l : T.length ≤ b) :
    visitReads member price S T b ≤ perVisit b S.length p J.index := by
  obtain ⟨a,u⟩ := traffic h yes room gen span
  refine Nat.add_le_add ?_ ((selects yes room small _).trans (Nat.mul_le_mul_right _ u))
  exact (Schreier.fullReads_le (individual yes room small gen l) _ _ _).trans
    (Nat.mul_le_mul_right _ a)

end QIso.NormalGate

