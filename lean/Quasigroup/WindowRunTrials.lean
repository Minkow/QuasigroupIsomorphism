import Quasigroup.WindowRunExpand

/-! The retained finite codes give exactly the trials used in the convergence theorem. Repetition of requests has no effect on coverage. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

namespace Models
variable (m : Models T W X hP)
include m

omit [Nonempty Ω] in
theorem accept : T.admissible C D = true ↔
    (↑D : Set G) ⊆ W.shortValues r ∧ (↑D : Set G).ncard ≤ 2^r*(↑C : Set G).ncard := by
  rw [Input.admissible,decide_eq_true_eq,← m.short,Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact Iff.rfl

variable [Fintype G]

theorem trials (hx : W.Fits X 1) (room : 4*r ≤ W.radius) (hc : W.length r ↑C)
    (B : Set G) :
    B ∈ W.options X r ↑C ↔ ∃ D ∈ T.options C, (↑D : Set G) = B := by
  obtain ⟨V,g,f,S,e⟩ := hc
  rw [← e,← S.exact_trials hx room hP,Space.enumerate,mem_filter,e]
  constructor
  · rintro ⟨h,l,t⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    have a := m.expansion hx room S e.symm v
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,m.covered v,rfl⟩,
      m.accept.mpr (by rw [a]; exact ⟨l,t⟩)⟩,a⟩
  rintro ⟨D,h,rfl⟩
  obtain ⟨h',f'⟩ := List.mem_filter.mp h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h'
  exact ⟨mem_image.mpr ⟨v,mem_univ _,(m.expansion hx room S e.symm v).symm⟩,
    m.accept.mp f'⟩

end Models

end QIso.WindowRun

