import Quasigroup.ParitySplit

/-! Compute the radical in ambient coordinates using the annihilator of the domain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parity
open Module Submodule
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {D E T : Submodule K V} {B : V →ₗ[K] Dual K V} {x y : V}

variable {X Y Z : Submodule K V} {n : ℕ} {Q : V → K}

variable (s : Polar n Q B) (a : Wall n Q X) (b : Wall n Q Y) (c : Wall n Q Z)
  {f : ↥(X ⊓ (Y ⊔ Z)) →ₗ[K] V} (pick : ∀ u, f u ∈ Y ∧ u.val - f u ∈ Z)
include s a b c pick

theorem alternating (u : ↥(X ⊓ (Y ⊔ Z))) : B (f u) u.val = 0 := by
  obtain ⟨m,l⟩ := pick u
  have t := s.pol (f u) (u.val - f u)
  rw [add_sub_cancel,a.zero _ u.property.1,b.zero _ m,c.zero _ l,zero_add,zero_add,
    map_sub,orth s b m m,sub_zero] at t
  exact t.symm

variable [FiniteDimensional K V]

theorem radical :
    (LinearMap.ker ((X ⊓ (Y ⊔ Z)).dualRestrict.comp (B.comp f))).map
      (X ⊓ (Y ⊔ Z)).subtype = (X ⊓ Y) ⊔ (X ⊓ Z) := by
  ext u
  rw [ker_test,domain_dual s a b c]
  constructor
  · rintro ⟨m,t⟩
    obtain ⟨l,r⟩ := pick ⟨u,m⟩
    obtain ⟨z,h,e⟩ := t
    have j : z = f ⟨u,m⟩ := s.inj e
    exact (swap m.1 l r).mp (j ▸ h)
  intro t
  have m : u ∈ X ⊓ (Y ⊔ Z) :=
    (sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_right)) :
        (X ⊓ Y) ⊔ (X ⊓ Z) ≤ X ⊓ (Y ⊔ Z)) t
  obtain ⟨l,r⟩ := pick ⟨u,m⟩
  exact ⟨m,_,(swap m.1 l r).mpr t,rfl⟩

theorem radical_size :
    finrank K (LinearMap.ker ((X ⊓ (Y ⊔ Z)).dualRestrict.comp (B.comp f))) +
      finrank K ↥(X ⊓ (Y ⊓ Z)) =
        finrank K ↥(X ⊓ Y) + finrank K ↥(X ⊓ Z) := by
  have h := finrank_sup_add_finrank_inf_eq (X ⊓ Y) (X ⊓ Z)
  have e : (X ⊓ Y) ⊓ (X ⊓ Z) = X ⊓ (Y ⊓ Z) := by
    rw [inf_assoc,inf_left_comm Y,← inf_assoc X X,inf_idem]
  rwa [←radical s a b c pick,finrank_map_subtype_eq,e] at h

end QIso.Parity
