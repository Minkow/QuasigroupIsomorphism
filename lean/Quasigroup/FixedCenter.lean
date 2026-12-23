import Quasigroup.CentralIsomorphism

/-! Rank of the center scan. The fixed vectors carry one independent
base-field label for each surviving matrix component. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open Module
universe u v w t
variable (F : Type u) [Field F] [Finite F] {C : Type v} [CommRing C] [Algebra F C]
variable {I : Type w} {K : I → Type t} [∀ i, Field (K i)] (π : ∀ i, C →+* K i)

def evaluations : fixed F C →ₗ[F] (I → F) :=
  LinearMap.pi fun i => label F (π i)

theorem in_fixed (sep : Detects π) {x : C} (b : ∀ i, π i x = 0 ∨ π i x = 1) :
    x ∈ fixed F C := by
  rw [mem,← sub_eq_zero]
  apply sep
  intro i
  rw [map_sub,map_pow]
  rcases b i with h | h
  · rw [h,zero_pow Nat.card_pos.ne',sub_self]
  rw [h,one_pow,sub_self]

theorem read_vector (sep : Detects π) (all : Spots π) (i : I) :
    ∃ x : fixed F C, ∀ j, label F (π j) x = if j = i then 1 else 0 := by
  obtain ⟨x,h,k⟩ := all i
  have b (j : I) : π j x = 0 ∨ π j x = 1 := by
    by_cases e : j = i
    · exact Or.inr (e.symm ▸ h)
    exact Or.inl (k j e)
  let y : fixed F C := ⟨x,in_fixed F π sep b⟩
  refine ⟨y,?_⟩
  intro j
  apply (base F (π j)).injective
  rw [← eval]
  split
  · rename_i e
    subst j
    rw [map_one]
    exact h
  rename_i e
  rw [map_zero]
  exact k j e

def fixedModel [Fintype I] (sep : Detects π) (all : Spots π) : fixed F C ≃ₗ[F] (I → F) := by
  refine LinearEquiv.ofBijective (evaluations F π) ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply sep
    intro i
    rw [map_sub,eval,eval,show label F (π i) x = label F (π i) y from congrFun h i,sub_self]
  intro f
  choose x hx using read_vector F π sep all
  refine ⟨∑ i, f i • x i,?_⟩
  funext i
  change label F (π i) _ = _
  rw [map_sum]
  simp [map_smul,hx]

theorem fixed_dimension [Fintype I] (sep : Detects π) (all : Spots π) :
    finrank F (fixed F C) = Fintype.card I :=
  (fixedModel F π sep all).finrank_eq.trans (finrank_pi F)

end QIso.CentralSplit
