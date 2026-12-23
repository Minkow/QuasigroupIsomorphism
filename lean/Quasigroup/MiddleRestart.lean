import Quasigroup.MiddleStop

/-! Test every first and second fiber. A fiber of at least K members and size less than a K-th of the alphabet becomes the next alphabet. Both tests are integer comparisons. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast Energy
variable {η ζ : ℝ} {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset X} (h : Conditions W g d η)
open Returns

abbrev Address (X : Type u) := ℕ × Bool × X

def sample (g : ℕ) (z : Address X) :=
  let B := sumsAt A (2^g) z.1
  if z.2.1 then first A B z.2.2 else second A B (2^g) z.2.2

def test (g : ℕ) (z : Address X) :=
  let n := (sample A g z).card
  decide (2^g ≤ n ∧ n*2^g < A.card)

def restart (g s : ℕ) (xs : List X) :=
  ((List.range (s+1)).product ([true,false].product xs)).find? (test A g)

def assign (e : X ≃+ Y) (z : Address X) : Address Y := (z.1,z.2.1,e z.2.2)

theorem sample_move (e : X ≃+ Y) {C : Finset Y} (c : carries e.toEquiv A C)
    (g : ℕ) (z : Address X) :
    carries e.toEquiv (sample A g z) (sample C g (assign e z)) := by
  obtain ⟨j,a,x⟩ := z
  cases a
  · exact second_move _ c (sums_move _ c j) x
  exact first_move c (sums_move _ c j) x

theorem smaller {xs : List X} {z : Address X} (u : restart A g s xs = some z) :
    sample A g z ⊆ A ∧ 2^g ≤ (sample A g z).card ∧
      (sample A g z).card*2^g < A.card := by
  have v := List.find?_some u
  rw [test] at v
  refine ⟨?_,of_decide_eq_true v⟩
  unfold sample
  dsimp only
  split <;> exact filter_subset _ _

theorem no_restart {xs : List X} (full : ∀ x, x ∈ xs)
    (halt : restart A g s xs = none) (k : j < s+1) (b : Bool) (x : X)
    (big : 2^g ≤ (sample A g (j,b,x)).card) :
    dyadic g*num A ≤ num (sample A g (j,b,x)) := by
  have m : (j,b,x) ∈ (List.range (s+1)).product ([true,false].product xs) := by
    cases b <;> simp [k,full]
  have u := List.find?_eq_none.mp halt _ m
  change ¬decide (_ ∧ _) = true at u
  rw [decide_eq_true_eq] at u
  have y := le_of_not_gt (fun h => u ⟨big,h⟩)
  rw [dyadic,inv_mul_eq_div,div_le_iff₀ (by positivity),num,num]
  exact_mod_cast y

theorem regular {xs : List X} (full : ∀ x, x ∈ xs)
    (halt : restart A g s xs = none) :
    Regular A (2^g) ((2^g:ℕ):ℝ) (dyadic g) (s+1) := by
  intro j _ h
  refine ⟨?_,?_,?_⟩
  · exact fun x v => Nat.cast_le.mpr ((in_rare _ _ _).mp v).2.le
  · exact fun x v => no_restart A full halt h true x ((in_hot _ _ _).mp v)
  exact fun x v => no_restart A full halt h false x ((in_keep _ _ _).mp v).2

end QIso.Middle

