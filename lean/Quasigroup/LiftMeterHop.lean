import Quasigroup.LiftMeterOne
import Quasigroup.VectorChainWalk

/-! Use the zero-call plan for a silent layer. Otherwise the exact quotient compression changes the final board but does not add any prime calls. -/
set_option autoImplicit false
namespace QIso.LiftMeter
open VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)
variable [Finite G] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {cost : ℕ → ℕ} (small : ∀ i, Small ⊤ (derived H i) (cost i))
variable (gen : groupOf S = ⊤)
variable {n : ℕ → ℕ}
    (quot : ∀ i, n i = Nat.card (Q (derived H (i+1)) (derived H i)))
set_option synthInstance.maxSize 8192

variable {z M : ℕ} (pol : Adic.Policy G z d M) (room : Nat.card G ≤ 2^z)


noncomputable def hopPlan (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H (i+1)))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal) (p : A.board.degree ≤ M) :
    Plan (hop cap v power ok small gen quot i A fix f eq) (LayerModuli.bill P d (n i)) := by
  rw [hop]
  split
  · exact Plan.skip _ _ _ _
  · let c := LayerModuli.lower cap _ (factor power i) (quot i)
    let L := one cap ok A (n i) c (v.groups i) fix (small i)
    let M := forLayer cap ok A (n i) c (v.groups i) fix (small i) pol room p
    exact M.copy (IndexBoard.choose ok gen (v.groups i) (small i)
      L.last L.route.fixed L.test L.good i)

end QIso.LiftMeter

