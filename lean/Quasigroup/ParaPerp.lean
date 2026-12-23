import Quasigroup.ParaPlane

/-! Every translated half is its own annihilator. Membership can
therefore be certified by orthogonality alone. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

include B

theorem perp (u : x ∈ plane I K g) (v : y ∈ plane I K g) : s.form x y = 0 := by
  obtain ⟨x,rfl⟩ := plane_iff.mp u
  obtain ⟨y,rfl⟩ := plane_iff.mp v
  rw [B.isometry]
  have f (z : I → K) : s.half z (0 : I → K) = 0 := by
    have k := s.add_half z 0 0
    rw [zero_add] at k
    exact add_eq_left.mp k.symm
  change s.half x 0 - s.η * s.half 0 y = 0
  rw [f,Shape.half_zero,mul_zero,sub_zero]

theorem member (e : ∀ x ∈ plane I K g, s.form x y = 0) : y ∈ plane I K g := by
  apply s.nondegenerate
  intro v
  have h := e _ (plane_iff.mpr ⟨v,rfl⟩)
  rw [←B.isometry g⁻¹,inv_smul_smul,Shape.form,Shape.half_zero,mul_zero,sub_zero] at h
  exact h

omit B [DecidableEq I] [Fintype I] in
theorem stable (f : ∀ t : thin G K a, t • point I K g = point I K g)
    {u : G} (m : u ∈ thin G K a) (v : x ∈ plane I K g) : u • x ∈ plane I K g := by
  have c : point I K (u*g) = point I K g := f ⟨u,m⟩
  rw [←same_plane.mp c]
  obtain ⟨z,rfl⟩ := plane_iff.mp v
  exact plane_iff.mpr ⟨z,MulAction.mul_smul _ _ _⟩

theorem upper_difference (f : ∀ t : thin G K a, t • point I K g = point I K g)
    {X : Matrix I I K} (m : s.Good X) (v : x ∈ plane I K g) :
    (X *ᵥ x.2,(0 : I → K)) ∈ plane I K g := by
  have t := (plane I K g).sub_mem (stable f (B.thin_radical a m) v) v
  rw [B.effect m,up_apply] at t
  have e : (x.1 + X *ᵥ x.2,x.2) - x = (X *ᵥ x.2,0) := Prod.ext (add_sub_cancel_left _ _) (sub_self _)
  rwa [e] at t

end Frame
end QIso.Parabolic
