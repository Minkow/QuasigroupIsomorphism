import Quasigroup.SweepProblem

/-! Adjoin one point to a partial bijection. Its image is prescribed and must be outside the previous image. All old images remain unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
variable {x y : α} (hx : x ∉ A) (hy : y ∉ B)

def here (x : α) (A : Set α) : ↥(insert x A) := ⟨x,Or.inl rfl⟩
def oldPoint (x : α) (a : ↥A) : ↥(insert x A) := ⟨a.val,Or.inr a.property⟩

omit [Fintype α] in
theorem splitPoint (z : ↥(insert x A)) : z = here x A ∨ ∃ a : ↥A, z = oldPoint x a := by
  rcases z.property with h|h
  · exact Or.inl (Subtype.ext h)
  exact Or.inr ⟨⟨_,h⟩,rfl⟩

def withRoot (e : ↥A ≃ ↥B) (z : ↥(insert x A)) : ↥(insert y B) :=
  if i : z.val ∈ A then oldPoint y (e ⟨z.val,i⟩) else here y B

def add (e : ↥A ≃ ↥B) : ↥(insert x A) ≃ ↥(insert y B) where
  toFun := withRoot e
  invFun := withRoot e.symm
  left_inv z := by
    rcases splitPoint z with rfl|⟨t,rfl⟩
    · simp [withRoot,here,hx,hy]
    simp [withRoot,oldPoint]
  right_inv z := by
    rcases splitPoint z with rfl|⟨t,rfl⟩
    · simp [withRoot,here,hx,hy]
    simp [withRoot,oldPoint]

omit [Fintype α] in
theorem add_here (e : ↥A ≃ ↥B) : add hx hy e (here x A) = here y B :=
  dif_neg hx

omit [Fintype α] in
theorem add_old (e : ↥A ≃ ↥B) (z : ↥A) :
    add hx hy e (oldPoint x z) = oldPoint y (e z) :=
  dif_pos z.property

end QIso.Sweep

