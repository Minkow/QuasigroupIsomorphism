import Quasigroup.FibreTrailRepair

/-! The corrected row uses its own position and the short derivations of its at most a input coordinates. Its dual boundary is supported on the common set. The sum is unchanged on all relations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

namespace Recovery
variable {U : Finset V.Names} (C : Recovery L U h)

def used (j : V.Strip a) := insert j (j.val.biUnion C.R)

theorem short (j : V.Strip a) : (C.used j).card ≤ 1 + a*(2*h+1) := by
  rw [add_comm 1]
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_biUnion_le_card_mul _ C.R _ (fun i _ => C.size i)).trans
    (Nat.mul_le_mul_right _ j.property.2)

def part (l : Dual k (Space L.D)) (j : V.Strip a) :=
  C.fix.dualMap (onSlot k L.D j (atSlot k L.D j l))

theorem local_part (l : Dual k (Space L.D)) (j : V.Strip a) : Based (C.used j) (C.part l j) := by
  intro y hy
  have v : read k E j.val (C.B y) = 0 := by
    funext i
    exact C.localizes i.val y (fun t ht =>
      hy t (mem_insert_of_mem (mem_biUnion.mpr ⟨_,i.property,ht⟩)))
  rw [part,LinearMap.dualMap_apply,on_apply,C.eval,Pi.sub_apply,L.value,v,map_zero,
    hy j (mem_insert_self _ _),sub_zero,map_zero]

theorem basic (l : Dual k (Space L.D)) (j : V.Strip a) :
    Based U (L.boundary.dualMap (C.part l j)) := by
  intro x hx
  rw [part,LinearMap.dualMap_apply,LinearMap.dualMap_apply,C.kill x hx,map_zero]

theorem cancel (l : Dual k (Space L.D)) (hl : L.boundary.dualMap l = 0) :
    ∑ j, C.part l j = l := by
  unfold part
  rw [← map_sum,dual_parts,C.preserves l hl]

end Recovery

end QIso.FibreTrail

