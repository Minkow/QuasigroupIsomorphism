import Quasigroup.FibrePinPositions
import Quasigroup.FibreArchiveBasic

/-! Take the full inverse image of the subgroup fixing one coordinate kernel. The known kernel generators and a section from the base display give generators of this inverse image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
open Family FibreArchive FibrePass
variable {α O T : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C F : Call V a b O} {i j : V.Names}

structure Cut (C : Call V a b O) (i : V.Names) where
  r : C.H
  keys : List C.proj.range
  stable : ∀ x, C.proj.rangeRestrict x ∈ groupOf keys → Route C.D x i i

namespace Cut
variable (t : Input C T n k) (A : Display C) (s : Cut C i)

abbrev part := (groupOf s.keys).comap C.proj.rangeRestrict

def lifted := (FibreArchive.image t A (Source.start C)).pull s.keys

theorem lifts : groupOf (s.lifted t A) = s.part :=
  (FibreArchive.image t A (Source.start C)).generates s.keys

def seeds := Gluing.Patch.subgroupList _ _ (s.lifts t A)

theorem spans : groupOf (s.seeds t A) = ⊤ := Gluing.Patch.subgroup_gen _ (s.lifts t A)

theorem over (x : ∀ j, C.K j) : C.D.shift x ∈ s.part := by
  have h : C.proj.rangeRestrict (C.D.shift x) = 1 := Subtype.ext (C.D.projected x)
  change C.proj.rangeRestrict _ ∈ groupOf _
  rw [h]
  exact Subgroup.one_mem _

def point := mark C.D A.aux i A.detects

theorem reads : Reads C.D A.aux i (point (i := i) A) := marked C.D _ _ A.detects

def zone := {y : A.aux.X | ∃ x : s.part, A.aux.act x.val (point (i := i) A) = y}

theorem center : point (i := i) A ∈ s.zone A :=
  ⟨1,by rw [Subgroup.coe_one,map_one,Perm.one_apply]⟩

theorem zone_iff (x : s.part) (p : A.aux.X) :
    p ∈ s.zone A ↔ A.aux.act x.val p ∈ s.zone A := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨x*y,by rw [Subgroup.coe_mul,map_mul,Perm.mul_apply]⟩
  rintro ⟨y,e⟩
  exact ⟨x⁻¹*y,by rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,Perm.mul_apply,e,
    Perm.inv_apply_self]⟩

end Cut

end QIso.FibrePin

