import Quasigroup.PerfectSlices

/-! A literal pullback of groups. Neither the axes of this group
nor their generators appear in the input of the reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
variable {ι : Type u} {C W : ι → Type u} [∀ i, Group (C i)] [∀ i, Group (W i)]
    (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i)

def square : Subgroup (G × (∀ i, W i)) where
  carrier := {x | ∀ i, π x.1 i = z i (x.2 i)}
  one_mem' _ := by simp
  mul_mem' {x y} a b i := by simp [a i,b i]
  inv_mem' {x} a i := by simp [a i]

def back : square π z →* G :=
  (MonoidHom.fst _ _).comp (square π z).subtype

def up : square π z →* ∀ i, W i :=
  (MonoidHom.snd _ _).comp (square π z).subtype

theorem coord (x : square π z) (i : ι) :
    π (back π z x) i = z i (up π z x i) := x.property i

theorem back_sur (hz : ∀ i, Function.Surjective (z i)) : Function.Surjective (back π z) := by
  intro g
  choose a h using fun i => hz i (π g i)
  exact ⟨⟨(g,a),fun i => (h i).symm⟩,rfl⟩

theorem up_sur (h : Function.Surjective π) : Function.Surjective (up π z) := by
  intro a
  obtain ⟨g,e⟩ := h (fun i => z i (a i))
  exact ⟨⟨(g,a),fun i => congrFun e i⟩,rfl⟩

abbrev above (b : ℕ) (i : ι) := component (up π z) b i
abbrev inside (b : ℕ) (i : ι) := above π z b i ⊓ (up π z).ker
abbrev image (b : ℕ) (i : ι) := (above π z b i).map (back π z)
abbrev part (b : ℕ) (i : ι) := (inside π z b i).map (back π z)

theorem lower (b : ℕ) (i : ι) : part π z b i ≤ image π z b i ⊓ π.ker := by
  rintro _ ⟨x,m,rfl⟩
  refine ⟨⟨x,m.1,rfl⟩,?_⟩
  apply MonoidHom.mem_ker.mpr
  funext j
  rw [coord,show up π z x = 1 from m.2,Pi.one_apply,map_one,Pi.one_apply]

theorem slices (sur : Function.Surjective π) (hz : ∀ i, Function.Surjective (z i))
    (perfect : ∀ i, Perfect (⊤ : Subgroup (W i))) (b : ℕ) :
    Slices π (image π z b) := by
  have q := components (up_sur π z sur) perfect b
  constructor
  · intro i
    exact (q.normal i).map _ (back_sur π z hz)
  · rintro i _ ⟨x,m,rfl⟩ j h
    rw [coord,q.off _ _ m _ h,map_one]
  intro i a
  obtain ⟨y,e⟩ := hz i a
  obtain ⟨x,m,r⟩ := q.covers i y
  exact ⟨_,⟨x,m,rfl⟩,by rw [coord,r,e]⟩

end Cover
end QIso.Separation
