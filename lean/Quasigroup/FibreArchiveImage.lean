import Quasigroup.FibreArchivePath
import Quasigroup.FibreActionLift

/-! The image projection has a section computed by sifting. Its kernel is generated one axis at a time, independently of the depth of the call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
open FibreDrive FibrePass

variable {T : Type u} (t : Input C T n k) (A : FibreAction.Display C)

def axes (C : Call V a b O) := FibreLift.singles C.D (fun i => BatchSlice.list (C.K i))

theorem axes_ker : groupOf (axes C) = C.proj.rangeRestrict.ker := by
  have w : ∀ i z, z ∈ BatchSlice.list (C.K i) ↔ z ∈ (⊤ : Subgroup (C.K i)) :=
    fun _ _ => iff_of_true (BatchSlice.present _) (Subgroup.mem_top _)
  rw [axes,FibreLift.product C.D _ w]
  ext g
  rw [Subgroup.mem_map,MonoidHom.mem_ker]
  change (∃ x, _ ∧ C.D.shift x = g) ↔ C.proj.rangeRestrict g = 1
  constructor
  · rintro ⟨x,_,rfl⟩
    exact Subtype.ext (C.D.projected x)
  intro e
  obtain ⟨x,rfl⟩ := (C.D.fiber g).mp (congrArg Subtype.val e)
  exact ⟨x,(Subgroup.mem_pi _).mpr fun _ _ => Subgroup.mem_top _,rfl⟩

include t in
theorem axes_size : (axes C).length ≤ block V n k :=
  FibreLift.length C.D _ fun i => (BatchSlice.size (C.K i)).trans_le (t.cap i)

variable (p : Source D C)

def image : Cover D.H C.proj.range :=
  p.B.quotient C.proj.rangeRestrict (fun y => (A.sectionMap t).lift y.val y.property)
    (fun y => Subtype.ext ((A.sectionMap t).right y.val y.property)) (axes C) axes_ker

theorem image_size : (image t A p).keys.length ≤ block V n k + p.B.keys.length := by
  rw [image,Cover.quotient_length]
  exact Nat.add_le_add_right (axes_size t) _

end QIso.FibreArchive

