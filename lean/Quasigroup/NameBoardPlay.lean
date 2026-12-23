import Quasigroup.NameBoardModel

/-! Each input list is compressed using its own subgroup action on the register. Subgroup generators for later calls need not have been compressed earlier. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Factors AxisLift
variable {l : List Axis.{u}}
variable [Finite G] (a : Model G l n) (w : Ready n c ε) (law : Laws.{u} c)

namespace Model
def member (g : G) (L : List G) : Bool := by
  letI := a.action
  exact Sims.member (AxisLift.base l) (Nat.card (Register l)) g L

omit [Finite G] in
theorem yes (g : G) (L : List G) : a.member g L = true ↔ g ∈ groupOf L := by
  letI := a.action
  exact Sims.decides le_rfl a.based g L

def short (S : List G) := Short.select a.member S

omit [Finite G] in
theorem generates (S : List G) : groupOf (a.short S) = groupOf S :=
  Short.generates a.yes S

include w in
theorem length (S : List G) : (a.short S).length ≤ 6*costLog n^2 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_two,←Nat.mul_assoc]
  exact (Short.short a.yes S).trans
    ((Nat.card_le_card_of_injective _ (groupOf (a.short S)).subtype_injective).trans (a.order w))

def play (S : List G) (gen : groupOf S = ⊤) (b : Board G)
    (degree : b.degree ≤ limit n ε) : Result b n c ε := by
  letI := a.action
  apply NameBoard.compare w law a.rows _ ((a.generates S).trans gen)
    (AxisLift.base l) b _ (AxisLift.separated l) _ _ a.based (a.degree w) degree
  · exact (AxisLift.sum_size l).trans_le (KnownBoard.tuples w.core.big a.room)
  · rw [a.kernel]
    infer_instance
  · rw [a.kernel,Nat.card_unique]
    exact one_le_pow₀ (by decide)

def subplay (S : List G) (b : Board (groupOf S)) (degree : b.degree ≤ limit n ε) :
    Result b n c ε :=
  (a.restrict (groupOf S)).play w law (Short.internal S) (Short.internal_all S) b degree
end Model

end QIso.NameBoard

