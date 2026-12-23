import Quasigroup.FibreLeafSmall

/-! Separate the terminal point problem from finding one realization over a specified point. The shift set has a list presentation. The same contract works for both kinds of terminal reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLeaf
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
open FibreDrive
variable {R : C.Reduction}

structure Data (R : C.Reduction) where
  answer : Small R.points
  lift : ∀ y ∈ R.points, {g : C.H // C.proj g = y ∧ C.ok g}
  shifts : List C.H
  all : {x | x ∈ shifts} = R.shifts
  once : shifts.Nodup

theorem closed (R : C.Reduction) : Consistency.Closed R.points := by
  rw [R.image]
  rintro _ ⟨x,rfl,hx⟩ _ ⟨y,rfl,hy⟩ _ ⟨z,rfl,hz⟩
  refine ⟨x*y⁻¹*z,by rw [map_mul,map_mul,map_inv],?_⟩
  intro j
  obtain ⟨l,e⟩ := (C.B.perm y).surjective (C.B.perm z j)
  exact C.B.merge _ _ _ l j e (hx l) (hy l) (hz j)

theorem available (R : C.Reduction) : Nonempty (Data R) := by
  obtain ⟨s⟩ := small _ (closed R)
  have p (y : C.G) (h : y ∈ R.points) : ∃ x, C.proj x = y ∧ C.ok x := by
    rw [R.image] at h
    exact h
  exact ⟨s,fun y h => ⟨_,(p y h).choose_spec⟩,list R.shifts,list_eq _,Finset.nodup_toList _⟩

variable (d : Data R) {z : C.G} {L : List C.G}
    (e : R.points = coset z (groupOf L))

include e in
theorem hit : z ∈ R.points := (Set.ext_iff.mp e _).mpr
  (mem_coset.mpr ⟨_,Subgroup.one_mem _,mul_one _⟩)

include e in
theorem shifted (y : {x // x ∈ L}) : z*y.val ∈ R.points := (Set.ext_iff.mp e _).mpr
  (mem_coset.mpr ⟨_,Subgroup.subset_closure y.property,rfl⟩)

def base := (d.lift z (hit e)).val
def lift (y : {x // x ∈ L}) := (d.lift (z*y.val) (shifted e y)).val
def keys := L.attach.map (fun y => (base d e)⁻¹*lift d e y) ++ d.shifts

end QIso.FibreLeaf

