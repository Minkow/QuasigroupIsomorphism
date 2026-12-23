import Quasigroup.Sampling
import Quasigroup.TranslateClass

/-!
# Greatest minimizer and quantitative bounds in a full abelian group

This is the structural part of the full-group proposition in §6. The
bound holds for any finite exponent, without a square-free assumption.
The input is an injection X, so the entropy law is uniform on its image.
The complexity of finding the minimizer is a different statement.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy
open Law Prob

variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [Fintype G]
  {P : ℕ} [NeZero P]

def BestGroup (ν : Law Ω) (X : Ω → G) (A : AddSubgroup G) :=
  ∀ D, psi ν.p X (ν.ent X) A ≤ psi ν.p X (ν.ent X) D

def LargestBest (ν : Law Ω) (X : Ω → G) (A : AddSubgroup G) :=
  BestGroup ν X A ∧ ∀ D, BestGroup ν X D → D ≤ A

theorem unique_largest (ν : Law Ω) (X : Ω → G) : ∃! A, LargestBest ν X A :=
  greatest ν.p X (ν.ent X) ν.pos

/-- This intermediate estimate also applies to nonuniform distributions. -/
theorem best_energy (ν : Law Ω) (X : Ω → G)
    (hP : ∀ x : G, P • x = 0) (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L)
    (n : ℝ) (hn : 1 ≤ n) (hs : Real.logb 2 (Fintype.card G) ≤ n)
    {A : AddSubgroup G} (hA : BestGroup ν X A) :
    psi ν.p X (ν.ent X) A ≤ 512*((L:ℝ)+Real.logb 2 (n+2))*ν.dR ν X X := by
  obtain ⟨J,h⟩ := sampling ν X hP L hLp hL n hn hs
  rw [← dist_eq_objective]
  have he := hA J
  rw [← dist_eq_objective,← dist_eq_objective] at he
  linarith

variable [Nonempty Ω]

def value (X : Ω → G) (J : AddSubgroup G) :=
  2*(Law.uniform Ω).ent (quotient J X) + bits J - Real.logb 2 (Fintype.card Ω)

omit [Fintype G] in
theorem value_eq (X : Ω → G) (hx : Function.Injective X) (J : AddSubgroup G) :
    value X J = psi (Law.uniform Ω).p X ((Law.uniform Ω).ent X) J := by
  rw [objective_eq,full_entropy X hx]
  rfl

omit [Fintype G] in
theorem value_counts (X : Ω → G) (J : AddSubgroup G) :
    value X J = score (label X J) (Nat.card J) := by
  rw [value,uniform_ker,bits,score]

/-- A direct bound on the order, on the number of occupied cosets, and
on the value of the greatest minimizer. P need only annihilate G. -/
theorem full_group (X : Ω → G) (hx : Function.Injective X)
    (hP : ∀ x : G, P • x = 0) (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L)
    (n : ℝ) (hn : 1 ≤ n) (hs : Real.logb 2 (Fintype.card G) ≤ n) :
    ∃! J : AddSubgroup G,
      ((∀ A, value X J ≤ value X A) ∧
        ∀ A, (∀ D, value X A ≤ value X D) → A ≤ J) ∧
      |bits J - Real.logb 2 (Fintype.card Ω)| ≤ value X J ∧
      logValues (quotient J X) ≤ value X J + doublingDeficit X ∧
      value X J ≤ 512*((L:ℝ)+Real.logb 2 (n+2))*doublingDeficit X := by
  obtain ⟨J,hJ,hu⟩ := unique_largest (Law.uniform Ω) X
  have hh := (Law.uniform Ω).order_and_labels X J
  rw [← value_eq X hx,full_entropy X hx] at hh
  have hk := best_energy _ _ hP L hLp hL n hn hs hJ.1
  rw [← value_eq X hx] at hk
  refine ⟨J,⟨?_,hh.1,?_,?_⟩,?_⟩
  · simp only [value_eq X hx]
    exact hJ
  · exact (log_translate X hx J).trans (add_le_add hh.2.1 le_rfl)
  · have ht := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ n+2 by linarith)
    exact hk.trans (mul_le_mul_of_nonneg_left (dR_bound X hx) (by positivity))
  · intro A h
    apply hu
    have e := h.1
    simp only [value_eq X hx] at e
    exact e

end QIso.Entropy
