import Quasigroup.FibreLinkMatrix
import Quasigroup.FibrePassRequest

/-! A base comparison retains one row and its image, then forgets every kernel coordinate. The image of a row depends only on the projected element. -/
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
def rows : Matrix G J J where
  edge i j b := ∃ g : H, p g = b ∧ B.ok g i ∧ B.perm g i = j
  merge := by
    rintro i k j l x y z ⟨r,rfl,a,f⟩ ⟨s,rfl,b,q⟩ ⟨t,rfl,c,h⟩
    refine ⟨t*s⁻¹*r,by rw [map_mul,map_mul,map_inv],B.merge t s r k i (q.trans f.symm) c b a,?_⟩
    rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,f,←q,Perm.inv_apply_self,h]

theorem base [Nonempty J] (g : G) : (rows B).covers g ↔ g ∈ p '' B.projected := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty J›
    obtain ⟨_,r,rfl,_,_⟩ := h.1 i
    refine ⟨r,fun j => ?_,rfl⟩
    obtain ⟨_,z,t,c,_⟩ := h.1 j
    exact ⟨z,t,c⟩
  rintro ⟨r,a,rfl⟩
  constructor
  · intro i
    obtain ⟨s,b,c⟩ := a i
    exact ⟨_,s,b,c,rfl⟩
  intro j
  obtain ⟨i,hi⟩ := (B.perm r).surjective j
  obtain ⟨s,x,y⟩ := a i
  exact ⟨i,s,x,y,by rw [B.base x,hi]⟩
end QIso.FibreLink

