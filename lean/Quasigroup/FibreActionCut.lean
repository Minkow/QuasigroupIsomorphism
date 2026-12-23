import Quasigroup.FibreActionDisplay
import Quasigroup.FibreActionCache
import Quasigroup.FibreDriveTop

/-! Use the image on a base and on orbit labels as the quotient itself. No representatives of cosets in the full extension enter its definition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Family.Call V a b O}
namespace Display
variable (A : Display C) (m : C.Ready) (f : C.A.Full)
def combined :=
  letI := C.D.normal C.moves
  view C.D A.aux A.base

theorem removes : A.combined.ker = C.D.denominator := by
  letI := C.D.normal C.moves
  exact kernel _ _ _ A.based A.detects

def cut : C.Split where
  ready := m
  full := f
  Q := A.combined.range
  q := A.combined.rangeRestrict
  L := ⟨A.combined.rangeRestrict_surjective,by rw [MonoidHom.ker_rangeRestrict,A.removes]⟩

def upperBoard : Board (A.cut m f).Q :=
  let T := fill A.aux _ (FibreDrive.extra C)
    ((FibreDrive.kernel (A.cut m f)).trans (A.cut m f).L.kernel)
  { X := Classes A.aux C.D.denominator
    labels := T.labels
    index := T.index
    act := (MonoidHom.snd _ _).comp A.combined.range.subtype }

theorem reads (i : V.Names) : ∃ y, Reads (A.cut m f).L.coarse (A.upperBoard m f) i y := by
  letI := C.D.normal C.moves
  obtain ⟨y,r⟩ := A.detects i
  refine ⟨name _ _ y,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := representation (K := C.K) x
  change (A.upperBoard m f).act ((A.cut m f).L.coarseShift _) _ = _ ↔ _
  rw [(A.cut m f).L.coarse_eq]
  exact (quotient_read r z).trans (Extension.lower_point z i).symm

def top : Display (A.cut m f).top where
  base := A.base
  aux := A.upperBoard m f
  based := A.based
  detects := A.reads m f
end Display
end QIso.FibreAction

