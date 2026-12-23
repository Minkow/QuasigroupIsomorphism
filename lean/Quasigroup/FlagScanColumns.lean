import Quasigroup.FlagScanGenerated
import Quasigroup.FlagScanScaled

/-! An equivalent input interface using an array of basis vectors. The representation proof and its inverse are erased. The list of values is built using coefficients from zero through p minus one. -/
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


variable {a : ℕ} [DecidableEq V] (b : Fin a → V)
def IsBasis (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (b : Fin a → V) :=
  ∃ e : Module.Basis (Fin a) (ZMod p) V, (fun i => e i) = b

def tabulate (h : IsBasis p b) : Deck V :=
  Deck.ofList (SmallMove.space p b) (by
    obtain ⟨e,rfl⟩ := h
    exact SmallMove.space_covers e)

theorem dim (h : IsBasis p b) : (tabulate b h).vectors.length = a := by
  rw [Deck.length _ p]
  obtain ⟨e,_⟩ := h
  rw [finrank_eq_card_basis e,Fintype.card_fin]

variable (S : List G) [Finite (groupOf S)]
def columns (h : IsBasis p b) (l : ℕ) := generated S (tabulate b h) p l

theorem columns_exact (h : IsBasis p b) {c l : ℕ}
    (f : Function.Injective (SmallSlot.action G V)) (law : PrimitiveLaw.{u,u,u} p c)
    (cheap : needed c a ≤ l^2/2) (large : 8*a ≤ l^2/2) :
    groupOf (columns b S h l) = (domain p l (groupOf S)).map (groupOf S).subtype ∧
    2^(columns b S h l).length ≤ Nat.card (groupOf S) :=
  generated_exact S (tabulate b h) f law (by rwa [dim]) (by rwa [dim])
end QIso.FlagScan

