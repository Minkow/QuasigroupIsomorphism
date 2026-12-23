import Quasigroup.SliceLiftForeign

/-! If the kernel of a representation covers the whole large quotient, its image comes entirely from the original kernel. Perfection eliminates this image in the soluble case. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Separation Cross Subgroup
universe u v w
variable {G H W : Type u} [Group G] [Group H] [Group W] {p l a : ℕ}
    [Fact p.Prime] [Fact l.Prime] {N : Type w} [Fintype N] [DecidableEq N]
    {K : Type v} [Field K] [CharP K l] (f : H →* G)
set_option maxHeartbeats 1120000
variable {B : Type*} [Group B] (π : H →* W) (ρ : H →* B)

theorem from_kernel (full : ρ.ker.map π = ⊤) :
    Function.Surjective (ρ.rangeRestrict.comp π.ker.subtype) := by
  intro y
  obtain ⟨g,e⟩ := ρ.rangeRestrict_surjective y
  obtain ⟨x,k,w⟩ := show π g ∈ ρ.ker.map π from by rw [full]; trivial
  refine ⟨⟨g / x,MonoidHom.mem_ker.mpr (by rw [map_div,w,div_self'])⟩,?_⟩
  apply Subtype.ext
  change ρ (g / x) = y.val
  rw [map_div,MonoidHom.mem_ker.mp k,div_one]
  exact congrArg Subtype.val e

theorem silent [IsSolvable π.ker] (full : ρ.ker.map π = ⊤) : IsSolvable ρ.range :=
  solvable_of_surjective (from_kernel π ρ full)

theorem dies (pf : Perfect (⊤ : Subgroup H)) [IsSolvable ρ.range] : ρ.ker = ⊤ := by
  have h := (Subgroup.map_eq_bot_iff _).mp (pf.image ρ.rangeRestrict).dies
  rw [MonoidHom.ker_rangeRestrict] at h
  exact eq_top_iff.mpr h

open BlockTest
omit [CharP K l] in
theorem one_move [IsSolvable π.ker] (sur : Function.Surjective π)
    (pf : Perfect (⊤ : Subgroup H))
    (F : Matrix.SpecialLinearGroup N K →* W) (gen : GeneratesNormally F)
    {i j k : N} (d : i ≠ j) (e : i ≠ k) (t : k ≠ j)
    {x : H} (lift : π x = F (move K d 1)) (kill : x ∈ ρ.ker) : ρ.ker = ⊤ := by
  haveI := (inferInstance : ρ.ker.Normal).map π sur
  have m : move K d 1 ∈ (ρ.ker.map π).comap F := ⟨x,kill,lift⟩
  have eq := normal_move d e t m
  have all : F.range ≤ ρ.ker.map π := by
    rintro _ ⟨g,rfl⟩
    exact (show g ∈ (ρ.ker.map π).comap F by rw [eq]; trivial)
  haveI := silent π ρ (gen _ inferInstance all)
  exact dies ρ pf

end QIso.SliceLift

