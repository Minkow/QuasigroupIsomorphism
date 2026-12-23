import Quasigroup.CornersCentral

/-! A perfect group with central kernel is generated once the image is generated. Conjugating a test system upstairs only requires centralizing its projected tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
open Subgroup Separation Separation.Extension
universe u v w z
variable {W : Type u} [Group W] {D : Type v} [Group D] {G : Type w} [Group G]
    {I : Type z} {π : W →* D} {U : Subgroup W} {x y : W}

theorem whole (h : Central π.ker) (p : Perfect (⊤ : Subgroup W))
    (m : π.range ≤ U.map π) : U = ⊤ := by
  have get (x : W) : ∃ y ∈ U, π y = π x := m ⟨x,rfl⟩
  apply eq_top_iff.mpr
  rw [←p]
  apply commutator_le.mpr
  intro x _ y _
  obtain ⟨a,r,e⟩ := get x
  obtain ⟨b,s,f⟩ := get y
  rw [same_test h e.symm,←commutatorElement_inv,same_test h f.symm,commutatorElement_inv,
    commutatorElement_def]
  exact U.mul_mem (U.mul_mem (U.mul_mem r s) (U.inv_mem r)) (U.inv_mem s)

theorem Covers.rotated {a : I → G} (gen : Covers a) (h : Central π.ker)
    (f : G →* W) (l : ∀ i j, i ≠ j → twoSites (fun i => f (a i)) i j ≤ U)
    {r : D} (m : r ∈ π.range) (c : ∀ i, Commute r (π (f (a i)))) (g : G) :
    r * π (f g) * r⁻¹ ∈ U.map π := by
  obtain ⟨x,rfl⟩ := m
  let k := (MulAut.conj x).toMonoidHom.comp f
  have e (t : G) : π (k t) = π x * π (f t) * (π x)⁻¹ := by
    change π (x * f t * x⁻¹) = _
    rw [map_mul,map_mul,map_inv]
  refine ⟨k g,gen.received h l k ?_ g,e g⟩
  intro i
  rw [e,(c i).eq,mul_inv_cancel_right]

end QIso.Corners

