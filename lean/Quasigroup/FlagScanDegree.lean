import Quasigroup.FlagScanPowers
import Quasigroup.FlagScanPoints

/-! The tagged action has degree at most p to the total dimension. It has a base of exactly that dimension. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


namespace Equipped
variable (E : Equipped p G V)

def pointsFinite : Finite E.Points :=
  letI : ∀ i, Fintype (E.flag.A i).V := fun i => (E.layer i).present
  inferInstanceAs (Finite (Σ i, (E.flag.A i).V))

theorem degree : Nat.card E.Points ≤ p^(finrank (ZMod p) V) := by
  letI : ∀ i, Fintype (E.flag.A i).V := fun i => (E.layer i).present
  rw [Points,Nat.card_sigma,← E.flag.dimension]
  have e (i : E.flag.I) : Nat.card (E.flag.A i).V = p^(E.flag.A i).size := by
    rw [(E.layer i).order p,Deck.length _ p]
    rfl
  simp_rw [e]
  exact sum_powers p _ (fun i => (E.flag.A i).positive) _

theorem count : E.probes.length = finrank (ZMod p) V := by
  letI := E.order.dec
  have eq : E.order.entries.toFinset = Finset.univ := by
    ext i
    simp [E.order.all]
  rw [probes,List.length_flatMap,← E.flag.dimension]
  simp only [List.length_map,Deck.length _ p]
  rw [← eq,List.sum_toFinset _ E.order.once]
  rfl

end Equipped
end QIso.FlagScan

