import Quasigroup.CentralOrbitLift

/-! The unique Sylow subgroup of the inverse image contains every lifted seed, including in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralOrbit
open Moving Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W]
    {π : G →* W} {x y s t : G} {H P : Subgroup W}
    {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 770000

variable {R : Subgroup G} (z : Central π.ker)
    (stable : ∀ u ∈ R, s*u*s⁻¹ ∈ R)
    (pg : IsPGroup p (R.map π)) [Finite G]

include stable in
theorem preserves {S : Subgroup R} (h : S.Characteristic)
    (u : R) (m : u ∈ S) : rotation s R stable u ∈ S := by
  let τ := rotation s R stable
  have inj : Function.Injective τ := by
    intro a b e
    apply Subtype.ext
    exact mul_left_cancel (mul_right_cancel
      (show s*a.val*s⁻¹ = s*b.val*s⁻¹ from congrArg Subtype.val e))
  let e := MulEquiv.ofBijective τ ⟨inj,Finite.surjective_of_injective inj⟩
  exact Subgroup.characteristic_iff_le_comap.mp h e m

include z stable pg in
theorem power : IsPGroup p (orbitPart s R) := by
  let B := Classical.arbitrary (Sylow p R)
  have h := invariant π pg B z
  have inc : orbitPart s R ≤ (B : Subgroup R).map R.subtype := by
    apply (closure_le _).mpr
    rintro x ⟨m,e⟩
    obtain ⟨y,n,f⟩ := represents π pg B ⟨x,m⟩
    have a := preserves stable h y n
    refine ⟨_,(B : Subgroup R).mul_mem a
      ((B : Subgroup R).inv_mem (preserves stable h _ a)),?_⟩
    have k : rectify s y.val = x := (fixed z (show π y.val = π x from f)).trans (exact_word.mp e).symm
    change s*y.val*s⁻¹*(s*(s*y.val*s⁻¹)*s⁻¹)⁻¹ = x
    rw [←k]
    unfold rectify
    rw [commutatorElement_def]
    group
  exact (B.isPGroup'.map R.subtype).of_injective _ (Subgroup.inclusion_injective inc)

end QIso.CentralOrbit

