import Quasigroup.ResidueControl

/-! An explicit product after quotienting by the intersection with a normal subgroup mapping onto the target. The second projection agrees with the original map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {Y Z : Type u} [Group Y] [Group Z]

variable (f : G →* Y) (H : Subgroup G) [H.Normal]
namespace Product

abbrev N := H ⊓ f.ker
def pair := (QuotientGroup.mk' H).prod f

theorem exact : (pair f H).ker = N f H := by
  ext x
  rw [MonoidHom.mem_ker,N,mem_inf,MonoidHom.mem_ker]
  change ((QuotientGroup.mk x : G ⧸ H),f x) = (1,1) ↔ _
  rw [Prod.mk.injEq,QuotientGroup.eq_one_iff]

theorem onto (s : H.map f = ⊤) : Function.Surjective (pair f H) := by
  rintro ⟨q,y⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H q
  obtain ⟨h,m,e⟩ := mem_map.mp (show (f x)⁻¹*y ∈ H.map f by rw [s]; trivial)
  refine ⟨x*h,Prod.ext ?_ ?_⟩
  · change QuotientGroup.mk' H (x*h) = QuotientGroup.mk' H x
    rw [map_mul,show QuotientGroup.mk' H h = 1 from (QuotientGroup.eq_one_iff h).mpr m,mul_one]
  change f (x*h) = y
  rw [map_mul,e,mul_inv_cancel_left]

def equiv (s : H.map f = ⊤) : G ⧸ N f H ≃* (G ⧸ H) × Y :=
  (QuotientGroup.quotientMulEquivOfEq (exact f H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (pair f H) (onto f H s))

theorem entry (s : H.map f = ⊤) (x : G) :
    equiv f H s (QuotientGroup.mk x) = (QuotientGroup.mk x,f x) := by
  rw [equiv,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end Product

end QIso.PrimeCuts

