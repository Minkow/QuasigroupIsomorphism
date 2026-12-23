import Quasigroup.CompressedRank

/-! Simultaneous compression of an additive group of matrices
of bounded rank. The field need not be finite, and the additive
group need not be a vector space over it. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open LinearMap Module
universe u v w t r s
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {D : Type w} [AddCommGroup D] [Module K D]
    {B : Type t} [AddCommGroup B] [Module K B]

variable [FiniteDimensional K A] [FiniteDimensional K D]

theorem compress (r : ℕ) (Y : AddSubgroup (A →ₗ[K] D))
    (h : ∀ y ∈ Y, finrank K (range y) ≤ r) :
    ∃ U : Submodule K A, ∃ W : Submodule K D,
      finrank K A ≤ finrank K U + 2*r ∧ finrank K W ≤ 2*r ∧
      ∀ y ∈ Y, ∀ x ∈ U, y x ∈ W := by
  induction r using Nat.strong_induction_on generalizing A D with
  | h r ih =>
    by_cases e : r = 0
    · subst r
      refine ⟨⊤,⊥,by simp,by simp,?_⟩
      intro y hy x _
      have t := range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (h y hy)))
      rw [t]
      exact Submodule.zero_mem _
    by_cases top : ∃ y ∈ Y, finrank K (range y) = r
    · obtain ⟨y,hy,rank⟩ := top
      have small : ∀ z ∈ Y.map (cut y), finrank K (range z) ≤ r / 2 := by
        rintro _ ⟨z,hz,rfl⟩
        have a := h z hz
        have b := h _ (Y.add_mem hz hy)
        have c := halving y z
        omega
      obtain ⟨U,W,a,b,c⟩ := ih (r/2) (by omega) _ small
      refine ⟨U.map (ker y).subtype,W.comap (range y).mkQ,?_,?_,?_⟩
      · rw [Submodule.finrank_map_subtype_eq]
        have d := y.finrank_range_add_finrank_ker
        omega
      · rw [dimension_lift]
        omega
      rintro z hz _ ⟨x,hx,rfl⟩
      exact c _ ⟨z,hz,rfl⟩ x hx
    have lower : ∀ y ∈ Y, finrank K (range y) ≤ r - 1 := by
      intro y hy
      have f : finrank K (range y) ≠ r := fun a => top ⟨_,hy,a⟩
      have t := h y hy
      omega
    obtain ⟨U,W,a,b,c⟩ := ih (r-1) (by omega) Y lower
    exact ⟨U,W,by omega,by omega,c⟩

end QIso.SmallIndex
