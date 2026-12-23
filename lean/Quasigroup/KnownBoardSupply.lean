import Quasigroup.KnownBoardTransport
import Quasigroup.KnownBoardAllocation
import Quasigroup.ShortAnswer

/-! The algorithm accepts a supplied generating list. The existence proof from a subgroup predicate alone uses the whole finite group and is separated from the structural charge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}

structure Supply (G : Type u) [Group G] [Finite G] (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  cover : Cover G (space l).T
  keys : List cover.joint
  generate : groupOf keys = ⊤
  short : 2^keys.length ≤ Nat.card cover.joint
  order : bits cover.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n
  mass : xi cover.matrices.ker ≤ allowance n c ε

variable [Finite G]
theorem Funded.supplied (h : Funded G l n c ε) : Nonempty (Supply G l n c ε) := by
  obtain ⟨D,order,weight,_⟩ := h
  obtain ⟨L,_,a,b⟩ := Short.subset (Set.univ : Set D.joint)
  rw [Subgroup.closure_univ] at a b
  exact ⟨D,L,a,b.trans (Nat.card_le_card_of_injective _ (⊤ : Subgroup D.joint).subtype_injective),
    order,weight⟩

theorem Supply.length (p : Supply G l n c ε) (big : 2 ≤ n) :
    p.keys.length ≤ 6*costLog n^2 :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (p.short.trans (group_order p.cover big p.order))

end QIso.KnownBoard

