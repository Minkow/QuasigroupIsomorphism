import Quasigroup.ClusterSeparate
import Quasigroup.ClusterResidual

/-! One nonzero point on an output slot or a linear functional on an input slot detects every failure of the graph test. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {I : Type i} [Fintype I] {G : I → Type u} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] (p : I → ℕ) [∀ i, NeZero (p i)] [∀ i, Module (ZMod (p i)) (G i)]
  {X : Type v} [AddCommGroup X] {n : ℕ} [NeZero n] {S : Finset (X → ZMod n)}
  (ι : ∀ i, G i →+ X)
variable {Y : Type w} [AddCommGroup Y] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] {xs : List X} {ys : List Y}
  {A : Finset (X →+ Y)} {R r q : ℕ}
  {J : Type j} {V : J → Type s} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
  (π : ∀ j, Y →+ V j)

theorem clear_slots (t : Tight A q r R) (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys)
    (g : Generates ι) (sep : separates π)
    (lhs : ∀ i, ∀ f ∈ projected (ι i) (p i) (errors A R xs ys (R^(4*r))), f = 0)
    (rhs : ∀ j, ∀ y ∈ (outputs A R xs ys (R^(4*r))).image (π j), y = 0) :
    Clear A R xs ys (R^(4*r)) := by
  refine ⟨fun y m => sep (funext (fun j => ?_)),
    separates_rows p ι (actual_errors t fx fy) g lhs⟩
  exact (rhs j _ (mem_image_of_mem _ m)).trans (map_zero (π j)).symm

theorem bad_slot (t : Tight A q r R) (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys)
    (g : Generates ι) (sep : separates π) (bad : ¬Clear A R xs ys (R^(4*r))) :
    let K := R^(4*r)
    (∃ i, let E := projected (ι i) (p i) (errors A R xs ys K)
          E.card ≤ q^r*K^4 ∧ (∀ f ∈ E, ∃ L : G i →ₗ[ZMod (p i)] ZMod (p i), ⇑L = f) ∧
            ∃ f ∈ E, f ≠ 0) ∨
    (∃ j, let O := (outputs A R xs ys K).image (π j)
          O.card ≤ q^r*K^4 ∧ ∃ y ∈ O, y ≠ 0) := by
  intro K
  by_cases a : ∀ i, ∀ f ∈ projected (ι i) (p i) (errors A R xs ys K), f = 0
  · have z : ¬ ∀ j, ∀ y ∈ (outputs A R xs ys K).image (π j), y = 0 :=
      fun v => bad (clear_slots p ι π t fx fy g sep a v)
    push_neg at z
    obtain ⟨j,y,u,w⟩ := z
    exact Or.inr ⟨j,card_image_le.trans (outputs_bound t fx fy),y,u,w⟩
  push_neg at a
  obtain ⟨i,f,u,w⟩ := a
  exact Or.inl ⟨i,card_image_le.trans (errors_bound t fx fy),
    fun _ z => linear (ι i) (actual_errors t fx fy) z,f,u,w⟩

end QIso.Cluster

