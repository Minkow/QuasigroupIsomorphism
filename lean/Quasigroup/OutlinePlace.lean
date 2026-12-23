import Quasigroup.OutlineRun
import Quasigroup.FollowFaithful

/-! Place a local extension inside the ambient table. Transport the old point coset to the root fibres by restriction, allowing distinct local point types. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
variable {D : Gate A.Root B.Root}
open Follow
variable {δ : Type u} [Fintype δ] {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
  {f r : Perm δ}

structure Place (A : Profile P V) (H H' : Stage M) where
  i : α ↪ δ
  prod : ∀ x y, i (P.mul x y) = M.mul (i x) (i y)
  all : Set.range i = ↑H'.S
  root : i '' (A.H.S : Set α) = ↑H.S

namespace Place
variable (a : Place A H H') (t : Place B K K') (o : Sheet H K)

omit [Fintype δ] [Add V]

theorem old (x : A.Root) : a.i x.val ∈ H.S := by
  change a.i _ ∈ (H.S : Set δ)
  rw [← a.root]
  exact ⟨x.val,(A.name_zero _).mp x.property,rfl⟩

theorem hit {x : δ} (h : x ∈ H.S) : ∃ y : A.Root, a.i y.val = x := by
  obtain ⟨y,i,rfl⟩ := a.root.symm.subset h
  exact ⟨⟨y,(A.name_zero _).mpr i⟩,rfl⟩

omit [Fintype α]

theorem mem (x : α) : a.i x ∈ H'.S := a.all.subset ⟨x,rfl⟩

theorem lift {x : δ} (h : x ∈ H'.S) : ∃ y, a.i y = x := a.all.symm.subset h

def gate : Gate A.Root B.Root where
  accepts := {p | ∃ f ∈ o.data.read.accepts, ∀ x : A.Root, f (a.i x.val) = t.i (p x).val}
  close := by
    rintro p q r ⟨u,v,i⟩ ⟨w,n,j⟩ ⟨z,m,k⟩
    refine ⟨_,o.data.read.closed z m w n u v,fun x => ?_⟩
    change z (w⁻¹ (u (a.i x.val))) = _
    have e := j (q.symm (p x))
    rw [apply_symm_apply] at e
    rw [i,← e,Perm.inv_apply_self,k]
    rfl

def Over (e : α ≃ β) (f : Perm δ) := ∀ x, f (a.i x) = t.i (e x)

end Place

end QIso.Outline

