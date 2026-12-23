import Quasigroup.FibreLinkRoute

/-! A single axis uses the same correction in all rows. The two intermediate rows are chosen by their common target, independently of the coordinate-kernel relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
variable {K : I → Type u} [∀ i, Group (K i)] {p : H →* G} (D : Extension K p)
  (B : Extension.Tests p J)
def At (i : I) (g : H) := ∀ j, ∃ h, B.ok h j ∧ D.same i g h

variable {D B} {x y z : H} {i k j : I}

theorem triple (a : Route D x i j) (b : Route D y k j)
    (r : At D B i x) (s : At D B k y) (t : At D B k z) : At D B i (z*y⁻¹*x) := by
  intro l
  obtain ⟨o,e⟩ := (B.perm y).surjective (B.perm x l)
  obtain ⟨_,u,X,rfl,hX⟩ := r l
  obtain ⟨_,v,Y,rfl,hY⟩ := s o
  obtain ⟨_,w,Z,rfl,hZ⟩ := t o
  have ok := B.merge _ _ _ o l (by rwa [D.perm_fixed,D.perm_fixed]) w v u
  refine ⟨_,ok,D.byLift (x⁻¹*y) (Z*Y⁻¹) * X,?_,?_⟩
  · rw [map_mul,D.conjugate,map_mul,map_inv]
    group
  rw [Pi.mul_apply,hX,mul_one]
  exact (b.comp a.inv _).mpr (by rw [Pi.mul_apply,Pi.inv_apply,hZ,hY,inv_one,one_mul])

variable (D B)

def axes : Matrix G I I where
  edge i j b := ∃ g, p g = b ∧ Route D g i j ∧ At D B i g
  merge := by
    rintro i k j l a b c ⟨x,rfl,m,r⟩ ⟨y,rfl,n,s⟩ ⟨z,rfl,h,t⟩
    exact ⟨z*y⁻¹*x,by rw [map_mul,map_mul,map_inv],m.comp (n.inv.comp h),triple m n r s t⟩
end QIso.FibreLink

