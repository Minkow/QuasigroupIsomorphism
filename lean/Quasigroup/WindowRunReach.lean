import Quasigroup.WindowRunStay

/-! Each strict move increases logarithmic order by at least one. The argument applies to any number of remaining iterations, including zero. -/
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
variable [Fintype G] (Q : W.Selection X r)
variable {A : Set G} (ha : W.Canonical X r A)
open Entropy.Window.Selection
include Q ha
variable (L : ℕ) (hL : p ≤ 2^L) (small : (L:ℝ) ≤ 5*(r:ℝ)/32)
include hL small

theorem reaches (hc : W.length r ↑C) (sub : (↑C : Set G) ⊆ A)
    (t : ℕ) (h : orderBits A ≤ orderBits (↑C : Set G) + t) :
    (↑(T.step^[t] C) : Set G) = A := by
  have room := Q.room
  induction t generalizing C with
  | zero =>
    rw [Function.iterate_zero_apply]
    by_contra ne
    have g := hc.strict ha.1.1 (lt_of_le_of_ne sub ne) (by omega)
    rw [Nat.cast_zero] at h
    linarith
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hd,inc,le⟩ := m.inside Q ha hc sub
    refine ih hd le ?_
    rcases (show (↑C : Set G) ≤ ↑(T.step C) from inc).eq_or_lt with e|lt
    · have a := m.unique_fixed Q ha L hL small hc sub e.symm
      rw [← e,a]
      exact le_add_of_nonneg_right (by positivity)
    have g := hc.strict hd lt (by omega)
    rw [Nat.cast_succ] at h
    linarith

end Models

end QIso.WindowRun

