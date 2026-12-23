import Quasigroup.FibreActionRoot
import Quasigroup.FibreEntryRow
import Quasigroup.BatchFeeRate

/-! The base at the first row call acts on old points and vectors. A single further action on k-tuples of table elements suffices for the whole recursive computation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Glue.Family Short Equiv Outline Gluing.Patch
universe u v w
variable {α β G δ : Type u} [Fintype α] [Group G] [Finite G]
    {P : Table α} {V : Family P} {n l k : ℕ} (U : Base V G)
    (Q : Table β) (c : Follow.Ink δ) (i : α → δ) (j : β → δ) (e : α ≃ β)
    (small : BatchSeed.Cap V k) (lim : Fintype.card α ≤ 2^l) (f : Perm α)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 19000
open Clifford KnownBoard
variable (A : Board G) (h : A.Based)
def initial : Display (FibreEntry.entry U Q c i j e small lim f) where
  base := A
  aux := tuples k (U.point (source c i))
  based := h
  detects := marked U _ small

def maximum (n k : ℕ) := n+n^2+(costLog n*k*n+1)*n^k

variable (big : 2 ≤ n) (room : Fintype.card α ≤ n) (size : A.degree ≤ n+n^2)

include big room small in
omit [Finite G] in
theorem active : Nat.log2 (Active.size (U.factors (source c i))) ≤ costLog n*k*n := by
  have h := U.product_size (source c i) small (room.trans (binary big))
  exact h.trans (Nat.mul_le_mul_left _ room)

def frame : Frame (FibreEntry.entry U Q c i j e small lim f) (maximum n k) where
  A := initial U Q c i j e small lim f A h
  paid := Nat.add_le_add size (Nat.mul_le_mul
    (Nat.succ_le_succ (active U c i small big room))
    ((tuple_degree k (U.point (source c i))).trans_le (Nat.pow_le_pow_left room _)))
end QIso.FibreAction

