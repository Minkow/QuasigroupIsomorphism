import Quasigroup.FibreSlotOriginal
import Quasigroup.SlotSupport
import Quasigroup.ModelChart
import Quasigroup.FibreTrailMatrix

/-! The tracked permutation induces the required block action on the actual linear chart. A shift fixes every label, even after a quotient has killed a coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSlot
open Glue Glue.Active Glue.Family Equiv FibreArchive
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 18500

variable {β δ : Type u} {Q : Table β} {w : Follow.Ink δ}
    {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : FibreRead.Origin D Q w u v e n k) (q : FibreArchive.Path D C n k)

variable {p : ℕ} [Fact p.Prime] (c : Chart p C.K)

omit [Fact p.Prime] in
theorem encoded (g : C.H) (x : Gluing.Space c.E) :
    c.encode ((C.D.linear c).action p g x) = C.D.byLift g (c.encode x) := by
  apply C.D.inj
  rw [C.D.conjugate]
  exact (C.D.linear c).conjugate p g x

theorem single (g : C.H) : Gluing.BlockMap ((C.D.linear c).action p g) (names U q g).symm := by
  intro x i hi
  apply (c.e i).injective
  rw [c.zero]
  have t := congrFun (encoded c g x) i
  change c.encode ((C.D.linear c).action p g x) i = _
  rw [t,(follows U q g i) _]
  change c.e _ (x _) = _
  rw [hi,c.zero]

def slots : Slots (C.D.linear c) p where
  back g := (names U q g).symm
  id := by rw [map_one]; rfl
  mul g h := by rw [map_mul]; rfl
  fixed x := by
    rw [stops U q (g := (C.D.linear c).shift x)
      (by rw [(C.D.linear c).projected,map_one])]
    rfl
  single := single U q c

theorem fixed {g : C.H} (e : C.σ (C.proj g) = 1) : (slots U q c).back g = id := by
  change ⇑(names U q g).symm = _
  rw [stops U q e]
  rfl

end QIso.FibreSlot

