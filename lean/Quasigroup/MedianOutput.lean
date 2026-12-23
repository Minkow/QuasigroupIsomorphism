import Quasigroup.MedianCompute

/-! For a bounded family, return a short list of possible obstructions or the graph of a nearby homomorphism. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {U : AddSubgroup (X × Y)} {P : Finset (X × Y)} {xs : List X}
variable [Fintype Y] {ys : List Y} {K : ℕ} {F : Finset (X →+ Y)} {L : X →+ Y}

variable (h : L ∈ F) (bound : Bounded F K) (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys)
include h bound fx fy

theorem value_bound : (values (compute F L xs ys K)).card ≤ K^4 := by
  rw [names_card (value_iff (computes h bound fx fy))]
  exact (vertical_bound _ _).trans ((left _ _).trans (center_near h bound))

theorem test_bound : (tests xs (compute F L xs ys K)).card ≤ K^4 := by
  rw [tests_card fx (computes h bound fx fy)]
  exact (domain_bound _ _).trans ((right _ _).trans (center_near h bound))

theorem decoded (v : Clean xs (compute F L xs ys K)) :
    ∃ f : X →+ Y, (∀ x, f x = read (compute F L xs ys K) x) ∧
      f.graph = middle F ∧ ∀ g ∈ F, Cluster.volume (g-f) ≤ K^2 := by
  let f := unpack fx (computes h bound fx fy) v
  have e : f.graph = middle F := graph fx (computes h bound fx fy) v
  refine ⟨f,fun _ => rfl,e,fun g t => ?_⟩
  apply rank_bound
  rw [e,symmetry,← pow_mul,show 2*2=4 by decide]
  exact center_near t bound

theorem alternative :
    let P := compute F L xs ys K
    (values P).card ≤ K^4 ∧ (tests xs P).card ≤ K^4 ∧
    ((∃ y ∈ values P, y ≠ 0) ∨ (∃ c ∈ tests xs P, c ≠ 0) ∨
      ∃ f : X →+ Y, (∀ x, f x = read P x) ∧
        f.graph = middle F ∧ ∀ g ∈ F, Cluster.volume (g-f) ≤ K^2) := by
  refine ⟨value_bound h bound fx fy,test_bound h bound fx fy,?_⟩
  by_cases v : Clean xs (compute F L xs ys K)
  · exact Or.inr (Or.inr (decoded h bound fx fy v))
  unfold Clean at v
  by_cases e : ∀ y ∈ values (compute F L xs ys K), y = 0
  · have q : ¬ ∀ c ∈ tests xs (compute F L xs ys K), c = 0 := fun t => v ⟨e,t⟩
    push_neg at q
    exact Or.inr (Or.inl q)
  push_neg at e
  exact Or.inl e

end QIso.Median

