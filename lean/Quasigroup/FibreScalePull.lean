import Quasigroup.FibreScaleWindow
import Quasigroup.UseReserve

/-! Pull a joint model through a map with a kernel. The incremental charges for the full order and for the matrix kernel use two different invariants of the same kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
open Carry
variable {G O Γ : Type u} [Group G] [Group O] [Group Γ]
    (E : Cover O Γ) (π : G →* O)

def forget : (E.parent π).ker →* π.ker :=
  ((E.pull π).point.comp (E.parent π).ker.subtype).codRestrict _ fun x => by
    have h : E.parent π x.val = 1 := x.property
    exact congrArg (fun a : E.joint => a.val.1) h

theorem faithful : Function.Injective (forget E π) := by
  intro x y e
  have same (t : (E.parent π).ker) : t.val.val.2 = 1 := by
    have h : E.parent π t.val = 1 := t.property
    exact congrArg (fun a : E.joint => a.val.2) h
  exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val e)
    ((same x).trans (same y).symm)))

def restrict : (E.pull π).matrices.ker →* E.matrices.ker :=
  ((E.parent π).comp (E.pull π).matrices.ker.subtype).codRestrict _
    fun x => x.property

def silent : (restrict E π).ker →* (E.parent π).ker :=
  ((E.pull π).matrices.ker.subtype.comp (restrict E π).ker.subtype).codRestrict _
    fun x => congrArg Subtype.val (show restrict E π x.val = 1 from x.property)

theorem embedded : Function.Injective (silent E π) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : (E.parent π).ker => a.val) h))

variable [Finite G] [Finite O] [Finite Γ]

theorem pull_size : bits (E.pull π).joint ≤ bits π.ker + bits E.joint :=
  (Family.Funded.cost (E.parent π)).trans
    (add_le_add (Factors.bits_mono _ (faithful E π)) le_rfl)

theorem pull_mass :
    xi (E.pull π).matrices.ker ≤ xi π.ker + xi E.matrices.ker :=
  (xi_le_extension (restrict E π)).trans (add_le_add
    ((xi_injective _ (embedded E π)).trans (xi_injective _ (faithful E π))) le_rfl)

end QIso.FibreScale

