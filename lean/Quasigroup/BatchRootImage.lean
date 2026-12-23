import Quasigroup.BatchRootSides

/-! A row map sends the closure of any subset of the input to the closure of its image. This compares two different seeds without assuming the unknown map on the whole carrier. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

variable {M N : Table α} {X Y A B : Set α} {f : α → α}

theorem generate (h : RowMap M N X Y f) (i : A ⊆ M.gen X) :
    f '' M.gen A = N.gen (f '' A) := by
  have lo := M.gen_le (M.gen_closed _) i
  apply Set.Subset.antisymm
  · have closed : M.Closed (M.gen X ∩ f ⁻¹' N.gen (f '' A)) := by
      intro x y u v
      refine ⟨M.gen_closed _ u.1 v.1,?_⟩
      change f (M.mul x y) ∈ N.gen _
      rw [h.prod _ u.1 _ v.1]
      exact N.gen_closed _ u.2 v.2
    rintro _ ⟨x,hx,rfl⟩
    exact (M.gen_le closed (fun y hy => ⟨i hy,N.seed _ ⟨y,hy,rfl⟩⟩) hx).2
  apply N.gen_le _ (Set.image_mono (M.seed A))
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨_,M.gen_closed _ hx hy,h.prod _ (lo hx) _ (lo hy)⟩

theorem transfer (h : RowMap M N X Y f) (src : M.gen A = M.gen X) (dst : f '' A = B) :
    RowMap M N A B f := by
  have i : A ⊆ M.gen X := src ▸ M.seed A
  have d := generate h i
  rw [src,dst,h.bij.image_eq] at d
  constructor
  · rw [src,←d]
    exact h.bij
  rw [src]
  exact h.prod

theorem reflects (h : RowMap M N X Y f) (onto : f '' X = Y) {x : α} (m : x ∈ M.gen X) :
    x ∈ X ↔ f x ∈ Y := by
  rw [←onto]
  exact ⟨Set.mem_image_of_mem _,fun ⟨u,b,e⟩ => h.bij.injOn (M.seed X b) m e ▸ b⟩
end QIso.BatchRoot

