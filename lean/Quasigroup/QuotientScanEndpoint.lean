import Quasigroup.QuotientScanPack
import Quasigroup.PrimeCutsSeries

/-! A separating endpoint only depends on the kernel once the quotient is restricted to its image. Transport the endpoint along equality of the source subgroups and equality of the two ambient kernels. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000

theorem along (f : G →* C) (g : G →* W) (k : f.ker = g.ker)
    (e : Endpoint g b t Q) : Endpoint f.rangeRestrict b t Q := by
  have ke : f.rangeRestrict.ker = g.ker := by
    rw [←k]
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  refine ⟨?_,?_,?_⟩
  · apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
    have v : g x ∈ (finalPart G b).map g := e.full.symm ▸ mem_top _
    obtain ⟨z,hz,h⟩ := mem_map.mp v
    have m : z⁻¹ * x ∈ f.ker := by
      rw [k,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at m
    exact mem_map.mpr ⟨z,hz,Subtype.ext m⟩
  · rw [removed,ke]
    exact e.stops
  · rw [removed,ke]
    exact e.primes

theorem transfer {J H : Subgroup G} (eq : J = H)
    (f : J →* C) (g : H →* W)
    (k : f.ker.map J.subtype = g.ker.map H.subtype)
    (e : Endpoint g b t Q) : Endpoint f.rangeRestrict b t Q := by
  subst H
  exact along f g (Subgroup.map_injective J.subtype_injective k) e

end QIso.QuotientScan

