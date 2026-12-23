import Quasigroup.AxisOrbitLocal

/-! Test the projected stabilizer on the orbit of the base coset under the kernel. Membership in that orbit is exactly membership in the base fibre of the projected coset space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

open MulAction
variable {W : Type v} [Group W] (π : G →* W) (H : Subgroup G)

abbrev part := MulAction.orbit π.ker (↑(1:G) : G ⧸ H)

theorem size : Nat.card (part π H) = H.relIndex π.ker := by
  let x : G ⧸ H := ↑(1:G)
  have h : stabilizer π.ker x = H.subgroupOf π.ker := by
    ext g
    change g.val ∈ stabilizer G (↑(1:G) : G ⧸ H) ↔ g.val ∈ H
    rw [stabilizer_quotient]
  rw [part,Nat.card_congr (orbitEquivQuotientStabilizer π.ker x),h]
  rfl

theorem part_iff (g : G) : (↑g : G ⧸ H) ∈ part π H ↔ π g ∈ H.map π := by
  rw [part,mem_orbit_iff]
  constructor
  · rintro ⟨n,h⟩
    change (↑(n.val*1) : G ⧸ H) = ↑g at h
    rw [mul_one,QuotientGroup.eq] at h
    exact ⟨_,h,by rw [map_mul,map_inv,MonoidHom.mem_ker.mp n.property,inv_one,one_mul]⟩
  rintro ⟨a,m,e⟩
  refine ⟨⟨g/a,MonoidHom.mem_ker.mpr (by rw [map_div,e,div_self'])⟩,?_⟩
  change (↑(g/a * 1) : G ⧸ H) = ↑g
  rw [mul_one,div_eq_mul_inv,QuotientGroup.mk_mul_of_mem _ (H.inv_mem m)]

theorem stays {g : G} (pos : π g ∈ H.map π) (y : G ⧸ H) :
    g • y ∈ part π H ↔ y ∈ part π H := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
  change (↑(g*a) : G ⧸ H) ∈ part π H ↔ _
  rw [part_iff,part_iff,map_mul,mul_mem_cancel_left pos]

theorem size_le [Finite G] : H.relIndex π.ker ≤ H.index := by
  rw [←size,index_eq_card]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

end QIso.AxisOrbit

