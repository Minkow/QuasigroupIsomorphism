import Quasigroup.WideAxisKernel
import Quasigroup.BatchMoveStage
import Quasigroup.PointCodeModel

/-! Extend an old root motion by the identity off the old subtable. Two accepted point records over the same sheet determine the required element of its displayed source group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBase
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {V W : Type u} [Add V] [Add W]
    {A : Profile P V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))

def push : Perm A.Root →* Perm δ :=
  Perm.extendDomainHom (p := (· ∈ H.S)) (NameSeed.old a)

omit [Fintype δ] [Add V] in
theorem here (u : Perm A.Root) (x : A.Root) :
    push a u (a.i x.val) = a.i (u x).val :=
  Perm.extendDomain_apply_image u (NameSeed.old a) x

omit [Fintype δ] [Add V] in
theorem there (u : Perm A.Root) (x : δ) (h : x ∉ H.S) : push a u x = x :=
  Perm.extendDomain_apply_not_subtype u (NameSeed.old a) h

omit [Fintype δ] [Add V] in
theorem injective : Function.Injective (push a) := by
  intro g h e
  apply Equiv.ext
  intro x
  apply Subtype.ext
  apply a.i.injective
  rw [←here,←here,e]

omit [Fintype δ] in
theorem supports (r : Carry.Hit o) (u : (a.gate b o).slope p.old) :
    push a u ∈ r.group := by
  obtain ⟨g,s,t⟩ := p.old
  obtain ⟨h,v,d⟩ := u.property
  obtain ⟨x,hx,w⟩ := (r.read_iff _).mp s
  obtain ⟨y,hy,z⟩ := (r.read_iff _).mp v
  have q : x⁻¹ * y ∈ r.group := r.group.mul_mem (r.group.inv_mem hx) hy
  have m : push a u = x⁻¹ * y := by
    ext k
    by_cases i : k ∈ H.S
    · obtain ⟨j,rfl⟩ := a.hit i
      rw [here,Perm.mul_apply]
      apply x.injective
      rw [Perm.apply_inv_self]
      apply r.r.injective
      rw [w _ (a.old _),z _ i,t,d]
      rfl
    rw [there _ _ _ i,r.outside q _ i]
  exact m.symm ▸ q

end QIso.BatchBase

