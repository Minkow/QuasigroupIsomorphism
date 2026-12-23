import Quasigroup.TranslationSeries

/-! Use a multiplicative weight to keep the exact eighth power at every step. This bound applies to every series built by the generic translation procedure. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G]
  {h s t n d : ℕ}

open Board
variable {H N : Subgroup G} {b : Board G}

def extent (n : ℕ) (b : Board G) := (n+1)*(b.degree+1)

theorem step_extent (p : Pass b H n) : extent n p.next ≤ (extent n b)^8 := by
  have m : b.degree+1 ≤ (b.degree+1)^8 := Nat.le_self_pow (by decide) _
  have s : b.degree^8 ≤ (b.degree+1)^8 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have u := p.size
  have t : p.next.degree+1 ≤ (n+1)*(b.degree+1)^8 := by
    rw [add_mul,one_mul]
    have y := Nat.mul_le_mul_right n s
    rw [Nat.mul_comm n]
    omega
  rw [extent,extent,mul_pow]
  refine (Nat.mul_le_mul_left (n+1) t).trans ?_
  rw [← Nat.mul_assoc,←pow_two]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

variable [Finite G] (test : G → List G → Bool)
    (valid : ∀ g L, test g L = true ↔ g ∈ groupOf L)

theorem all_steps (p : Series n H N t) (b : Board G) (k : b.Fixed H) :
    extent n (p.route test valid b k).last ≤ (extent n b)^(8^t) := by
  induction p generalizing b with
  | stop => simp [Series.route,Route.done]
  | @step H J L t a tail ih =>
    let w := a.eliminate test valid b k
    refine (ih w.next w.fixed).trans ?_
    rw [pow_succ',pow_mul]
    exact Nat.pow_le_pow_left (step_extent w) _

theorem size (p : Series n ⊥ N t) (b : Board G) (bound : extent n b ≤ 2^d) :
    (p.start test valid b).last.degree + 1 ≤ 2^(d*8^t) := by
  have z := (all_steps test valid p b b.first).trans (Nat.pow_le_pow_left bound _)
  rw [← pow_mul] at z
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans z

end QIso.FlagShear

