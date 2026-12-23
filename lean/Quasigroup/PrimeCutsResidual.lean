import Quasigroup.PrimeCutsQuotient

/-! Identify the first factor of the split quotient with the precise quotient of the soluble kernel. Coset representatives are only used in the proof of surjectivity. -/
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

def left := (QuotientGroup.mk' H).comp f.ker.subtype

theorem left_onto (s : H.map f = ⊤) : Function.Surjective (left f H) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H z
  obtain ⟨h,m,e⟩ := mem_map.mp (show f x ∈ H.map f by rw [s]; trivial)
  refine ⟨⟨x*h⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,mul_inv_cancel])⟩,?_⟩
  change QuotientGroup.mk' H (x*h⁻¹) = _
  rw [map_mul,map_inv,show QuotientGroup.mk' H h = 1 from
    (QuotientGroup.eq_one_iff h).mpr m,inv_one,mul_one]

theorem left_ker : (left f H).ker = (N f H).subgroupOf f.ker := by
  ext x
  change (QuotientGroup.mk x.val : G ⧸ H) = 1 ↔ x.val ∈ H ⊓ f.ker
  rw [QuotientGroup.eq_one_iff,mem_inf,and_iff_left x.property]

abbrev F := f.ker ⧸ (N f H).subgroupOf f.ker

def first (s : H.map f = ⊤) : F f H ≃* (G ⧸ H) :=
  (QuotientGroup.quotientMulEquivOfEq (left_ker f H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (left f H) (left_onto f H s))

theorem first_entry (s : H.map f = ⊤) (x : f.ker) :
    first f H s (QuotientGroup.mk x) = QuotientGroup.mk x.val := by
  rw [first,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

def direct (s : H.map f = ⊤) : G ⧸ N f H ≃* F f H × Y :=
  (equiv f H s).trans ((first f H s).symm.prodCongr (MulEquiv.refl _))

theorem agrees (s : H.map f = ⊤) (x : G) :
    (direct f H s (QuotientGroup.mk x)).2 = f x :=
  congrArg Prod.snd (entry f H s x)

theorem on_kernel (s : H.map f = ⊤) (x : f.ker) :
    direct f H s (QuotientGroup.mk x.val) = (QuotientGroup.mk x,1) := by
  rw [direct,MulEquiv.trans_apply,entry]
  change ((first f H s).symm (QuotientGroup.mk x.val),f x.val) = _
  rw [←first_entry f H s x,MulEquiv.symm_apply_apply,MonoidHom.mem_ker.mp x.property]

theorem on_group (s : H.map f = ⊤) {x : G} (m : x ∈ H) :
    direct f H s (QuotientGroup.mk x) = (1,f x) := by
  rw [direct,MulEquiv.trans_apply,entry]
  change ((first f H s).symm (QuotientGroup.mk x),f x) = _
  rw [(QuotientGroup.eq_one_iff x).mpr m,map_one]

end Product

end QIso.PrimeCuts

