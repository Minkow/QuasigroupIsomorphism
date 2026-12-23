import Quasigroup.ParityPolar

/-! A linear choice of the first summand on a subspace of a sum. The
radical membership test below is independent of this choice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parity
open Module Submodule
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {D E T : Submodule K V} {B : V →ₗ[K] Dual K V} {x y : V}

variable {X Y Z : Submodule K V} {n : ℕ} {Q : V → K}

theorem split (e : D ≤ Y ⊔ Z) :
    ∃ b : D →ₗ[K] V, ∀ u, b u ∈ Y ∧ u.val - b u ∈ Z := by
  let f := (Y.subtype.coprod Z.subtype).codRestrict (Y ⊔ Z) (fun t =>
    mem_sup.mpr ⟨t.1.val,t.1.property,t.2.val,t.2.property,rfl⟩)
  have full : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨v,m⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp m
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩
  obtain ⟨g,h⟩ := LinearMap.exists_rightInverse_of_surjective f full
  refine ⟨Y.subtype.comp ((LinearMap.fst K Y Z).comp (g.comp (inclusion e))),?_⟩
  intro u
  let t := g (inclusion e u)
  have eq : t.1.val + t.2.val = u.val :=
    congrArg Subtype.val (LinearMap.congr_fun h (inclusion e u))
  refine ⟨t.1.property,?_⟩
  change u.val - t.1.val ∈ Z
  rw [←eq,add_sub_cancel_left]
  exact t.2.property

theorem swap (m : x ∈ X) (l : y ∈ Y) (r : x - y ∈ Z) :
    y ∈ X ⊔ (Y ⊓ Z) ↔ x ∈ (X ⊓ Y) ⊔ (X ⊓ Z) := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sup.mp h
    have k : i ∈ Y := by simpa only [add_sub_cancel_right] using Y.sub_mem l hj.1
    have t : x-i ∈ Z := by
      rw [show x-i = (x-(i+j))+j by abel]
      exact Z.add_mem r hj.2
    exact mem_sup.mpr ⟨i,⟨hi,k⟩,_,⟨X.sub_mem m hi,t⟩,add_sub_cancel _ _⟩
  intro h
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sup.mp h
  have t : y-i ∈ Z := by
    rw [show y-i = j-(i+j-y) by abel]
    exact Z.sub_mem hj.2 r
  exact mem_sup.mpr ⟨i,hi.1,_,⟨Y.sub_mem l hi.2,t⟩,add_sub_cancel _ _⟩

end QIso.Parity
