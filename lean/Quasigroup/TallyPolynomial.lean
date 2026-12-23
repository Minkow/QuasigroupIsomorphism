import Quasigroup.TallyTraversal
import Quasigroup.LatinSifts

/-! A common polynomial for compressing either the final coset of the outer tree or the output of the Latin-square reduction. Only the former has an additional linear dependence on the tree size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
open Stack
open Latin Latin.Mode Sims.Cache

def overhead (n : ℕ) :=
  let t := 3*n*(3*n)
  6*n^2*(childLimit n+1)+(t+finalLimit n)*width t (finalLimit n)

theorem factor (m : Mode) : m.calls n ≤ 6*n^2 := by
  unfold Mode.calls
  exact Nat.mul_le_mul_right _ (by cases m <;> decide)

theorem post (m : Mode) : m.ceiling n ≤ overhead n :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (factor m)) _

def individual (n : ℕ) :=
  childLimit n+1+(n*n+childLimit n)*width (n*n) (childLimit n)

theorem pre (p : 1 ≤ n) : individual n ≤ overhead n := by
  have u : 1 ≤ 6*n^2 := Nat.mul_pos (by decide) (pow_pos p _)
  have r : childLimit n ≤ finalLimit n :=
    (Nat.mul_le_mul_left _ (show n.log2+2 ≤ n.log2+3 by omega)).trans (Nat.le_add_left _ _)
  have d : n*n ≤ 3*n*(3*n) := by gcongr <;> omega
  dsimp only [individual,overhead,width]
  apply Nat.add_le_add (Nat.le_mul_of_pos_left _ u)
  exact Nat.mul_le_mul (Nat.add_le_add d r) (Nat.add_le_add r
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ d) (Nat.add_le_add_right d _)))

def envelope (n b : ℕ) :=
  let i := (b+1)*(b+2)
  let l := 3+(b+1)*(b+3)
  let t := 3*n*(3*n)
  6*n^2*(i+1)+(t+l)*width t l

theorem overhead_bound (a : 2 ≤ n) : overhead n ≤ n^20 := by
  have h : 1 ≤ n := by omega
  have b : overhead n ≤ envelope n n := by
    have := Nat.log2_le_self n
    dsimp only [overhead,envelope,childLimit,finalLimit,width]
    gcongr
  have w : 10000 ≤ n^14 :=
    (show 10000 ≤ 2^14 by decide).trans (Nat.pow_le_pow_left a 14)
  calc
    _ ≤ envelope n n := b
    _ ≤ 10000*n^6 := by
      unfold envelope width
      ring_nf
      have i : 1 ≤ n^6 := one_le_pow₀ h
      have l := Nat.le_self_pow (by decide : 6 ≠ 0) n
      have u (k : ℕ) (e : k ≤ 6) := Nat.pow_le_pow_right h e
      have := u 2 (by decide)
      have := u 3 (by decide)
      have := u 4 (by decide)
      have := u 5 (by decide)
      omega
    _ ≤ n^14*n^6 := Nat.mul_le_mul_right _ w
    _ = _ := by rw [← pow_add]

end QIso.Follow.Tally

