import Quasigroup.ClosedLifting

/-! A central extension can have a larger target than the group being lifted. Use the exact pullback and take its perfect residue. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.Extension
open Subgroup
universe u v w z
variable {G W : Type u} [Group G] [Group W] {D : Type v} [Group D]

theorem Closed.lifts [Finite G] [Finite W] (h : Closed G) (p : Perfect (⊤ : Subgroup G))
    (π : W →* D) (c : Central π.ker) (f : G →* D) (im : f.range ≤ π.range) :
    ∃ g : G →* W, ∀ x, π (g x) = f x := by
  let H : Subgroup (G × W) := (f.comp (MonoidHom.fst G W)).eqLocus
    (π.comp (MonoidHom.snd G W))
  let a := (MonoidHom.fst G W).comp H.subtype
  let b := (MonoidHom.snd G W).comp H.subtype
  have sq (z : H) : f (a z) = π (b z) := z.property
  have sur : Function.Surjective a := by
    intro x
    obtain ⟨y,e⟩ := im (show f x ∈ f.range from ⟨x,rfl⟩)
    exact ⟨⟨(x,y),show f x = π y from e.symm⟩,rfl⟩
  have cent : Central a.ker := by
    apply central_iff.mpr
    intro x m
    have t : a x = 1 := m
    have n : b x ∈ π.ker := by rw [MonoidHom.mem_ker,←sq,t,map_one]
    apply mem_center_iff.mpr
    intro y
    apply Subtype.ext
    apply Prod.ext
    · change a y * a x = a x * a y
      rw [t,mul_one,one_mul]
    exact mem_center_iff.mp (central_iff.mp c n) (b y)
  obtain ⟨r,k⟩ := h.splits p a sur cent
  exact ⟨b.comp r,fun x => (sq (r x)).symm.trans (congrArg f (k x))⟩

end QIso.Separation.Extension

