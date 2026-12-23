import Quasigroup.NameSeedRoot

/-! The old record is used through its literal representative and generators. A permutation of the forgotten complement has no effect on the root mapping. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
open Follow
variable {V W : Type u} {A : Profile P V} {B : Profile Q W}
    (a : Place A H H') (b : Place B K K') (o : Sheet H K)

variable (r : Range (Perm δ))

omit [Fintype δ]

theorem posted (z : o.data.out = some (r.r,r.S)) (g : Perm δ) (p : r.has g) :
    g ∈ o.data.read.accepts := by
  have v : Raw o.data.out g := by
    rw [z]
    exact ⟨_,List.mem_singleton_self _,p⟩
  exact ⟨g,v,fun _ _ => rfl⟩

def path (z : o.data.out = some (r.r,r.S)) : r.Way A.Root B.Root where
  map g p := restrict a b o (posted o r z g p)
  triple := by
    intro g h k t p q u v l x
    let m := restrict a b o (posted o r z h q)
    let y := m.symm (restrict a b o (posted o r z k u) x)
    have e := over a b o (posted o r z h q) y
    change h (a.i y.val) = b.i (m (m.symm _)).val at e
    rw [apply_symm_apply,← over] at e
    apply Subtype.ext
    apply b.i.injective
    rw [← over,← over,l,Perm.mul_apply,Perm.mul_apply,←e,Perm.inv_apply_self]

theorem covers (z : o.data.out = some (r.r,r.S)) (e : A.Root ≃ B.Root) :
    e ∈ (a.gate b o).accepts ↔ ∃ g, ∃ p : r.has g, (path a b o r z).map g p = e := by
  constructor
  · rintro ⟨f,⟨g,h,u⟩,v⟩
    rw [z] at h
    obtain ⟨q,m,h⟩ := h
    have l : q = (r.r,r.S) := List.mem_singleton.mp m
    subst q
    refine ⟨g,h,Equiv.ext fun x => Subtype.ext (b.i.injective ?_)⟩
    exact (over a b o (posted o r z _ h) x).symm.trans ((u _ (a.old x)).trans (v x))
  rintro ⟨g,p,rfl⟩
  exact accepts a b o (posted o r z g p)

end QIso.NameSeed

