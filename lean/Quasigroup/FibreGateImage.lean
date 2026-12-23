import Quasigroup.FibreGateStart
import Quasigroup.FibreArchiveBasic
import Quasigroup.FibrePinView

/-! Restrict to a subgroup specified by its generators and recover lifts and kernel generators over its actual image. The underlying table is a single stabilizer chain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGate
open Short Schreier Glue Glue.Family Glue.Active Equiv FibreNode FibreArchive
open FibreAction FibreLink FibrePass
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C F : Call V a b O}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 370000
variable (A : Display C) (S : List C.H) (p : Source F C) (r : C.H)

def map := C.proj.rangeRestrict.comp (groupOf S).subtype
abbrev Image := (map S).range
def into := (map S).rangeRestrict
def board := A.base.pull (C.proj.range.subtype.comp (Image S).subtype)
def part := A.full.pull (groupOf S).subtype

theorem based : (board A S).Based := fun g h =>
  Subtype.ext (Subtype.ext (A.based g.val.val h))

theorem faithful : (part A S).Based := fun g h => Subtype.ext (A.faithful g.val h)

def seeds := Gluing.Patch.subgroupList (groupOf S) S rfl
theorem spans : groupOf (seeds S) = ⊤ := Gluing.Patch.subgroup_gen _ rfl
def table := (board A S).table (part A S) (into S) (seeds S)

theorem right (g : Image S) : into S ((table A S).back g) = g :=
  (board A S).returns _ _ _ (based A S) (faithful A S) (spans S) g
    ((map S).rangeRestrict_surjective g)

theorem kernel : groupOf (table A S).kernel = (into S).ker := by
  have e := ((board A S).precise (part A S) (into S) (seeds S)
    (based A S) (faithful A S)).kernel
  rwa [spans,top_inf_eq] at e

def keysOf := (seeds S).map (into S)
theorem generates : groupOf (keysOf S) = ⊤ := by
  rw [keysOf,Sims.project,spans]
  exact Subgroup.map_top_of_surjective _ (map S).rangeRestrict_surjective

end QIso.FibreGate

