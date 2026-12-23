import Quasigroup.AdjointImage

/-! A nonzero last quotient forces a nonzero word. Pull the detector
back one commutator at a time using only generation by commutators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

open Corners

omit [H.Normal] in
theorem find_pair (r : Read H (k+2) f) (m : x ∈ level H (k+2)) (e : f x ≠ 0) :
    ∃ y ∈ H, ∃ z ∈ level H (k+1), f ⁅y,z⁆ ≠ 0 := by
  have w : level H (k+2) = ⁅H,level H (k+1)⁆ := by rw [level,commutator_comm]
  by_contra! h
  rw [w,Subgroup.commutator_def] at m
  apply e
  apply AddSubgroup.mem_bot.mp
  refine r.on_closure ?_ ⊥ ?_ m
  · rintro _ ⟨y,a,z,b,rfl⟩
    rw [w]
    exact commutator_mem_commutator a b
  rintro _ ⟨y,a,z,b,rfl⟩
  exact AddSubgroup.mem_bot.mpr (h y a z b)

namespace Segment
variable (V : Segment H s n M)

theorem backtrack (k : ℕ) (b : AddMonoid.End M)
    (m : x ∈ level H (s+k+1)) (t : b (V.φ (s+k+1) x) ≠ 0) :
    ∃ a, Word V.L k a ∧ b*a ≠ 0 := by
  induction k generalizing b x with
  | zero =>
    refine ⟨1,.empty,?_⟩
    rw [mul_one]
    exact fun h => t (by rw [h]; rfl)
  | succ k ih =>
    obtain ⟨y,p,z,q,e⟩ := find_pair (k := s+k) ((V.read _).after b) m t
    have r : (b*V.ad 1 y) (V.φ (s+k+1) z) ≠ 0 := by
      change b (V.ad 1 y _) ≠ 0
      rw [V.apply (i := 1) p q (by omega),Nat.one_add]
      exact e
    obtain ⟨a,v,d⟩ := ih (b*V.ad 1 y) q r
    exact ⟨_,.step (V.entry (i := 1) (by decide) p) v,by rw [←mul_assoc]; exact d⟩

theorem word (p : level H (s+n+1) ≠ level H (s+n+2)) :
    ∃ a, Word V.L n a ∧ a ≠ 0 := by
  have h : ¬ level H (s+n+1) ≤ level H (s+n+2) :=
    fun q => p (le_antisymm q (decrease H (Nat.le_succ _)))
  obtain ⟨x,m,e⟩ := Set.not_subset.mp h
  have t : V.φ (s+n+1) x ≠ 0 := fun k => e (V.detects _ ⟨by omega,le_rfl⟩ x m k)
  obtain ⟨a,v,d⟩ := V.backtrack n 1 m t
  exact ⟨a,v,fun c => d (by rw [c,mul_zero])⟩

end Segment
end QIso.Weighted
