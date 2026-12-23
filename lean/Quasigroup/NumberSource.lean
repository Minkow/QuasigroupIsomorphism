import Quasigroup.ClusterCompute

/-! At each extension inspect only the coefficients of the already chosen tuple. A failed test exhibits a nonzero map of small image. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {K : Type w} [Field K] [Module K Y] {r n R : ℕ}
  {B : Fin n → X →+ Y} {L : X →+ Y}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [DecidableEq Y] [Fintype K]
  {A : List (X →+ Y)} {ks : List K}

def mix (B : Fin n → X →+ Y) (v : Fin n → K) := ∑ i, v i • B i

omit [Fintype X] [DecidableEq Y] [Fintype K] in
theorem mix_eq (B : Fin n → X →+ Y) (v : Fin n → K) : mix B v = combo K B v :=
  (Fintype.linearCombination_apply K B v).symm

def outside (K : Type w) [Field K] [Module K Y] [Fintype K]
    (B : Fin n → X →+ Y) (L : X →+ Y) := decide (∀ v : Fin n → K, L ≠ mix B v)

def close (R : ℕ) (B : Fin n → X →+ Y) (L : X →+ Y) (v : Fin n → K) :=
  decide ((univ.image (⇑(L - mix B v))).card ≤ R)

theorem free (e : outside K B L = true) : ∀ v, L ≠ combo K B v := by
  simpa only [outside,decide_eq_true_eq,mix_eq] using e

theorem complete (e : A.find? (outside K B) = none) :
    ∀ L ∈ A, ∃ v, L = combo K B v := by
  intro f h
  have t := List.find?_eq_none.mp e f h
  simp only [outside,decide_eq_true_eq,mix_eq] at t
  by_contra! no
  exact t no

omit [Fintype K] in
theorem nearby (v : Fin n → K) :
    close R B L v = true ↔ volume (L-combo K B v) ≤ R := by
  rw [close,decide_eq_true_eq,weight,mix_eq]

omit [Fintype X] [DecidableEq Y] [Fintype K] in
theorem step_value (B : Fin n → X →+ Y) (L : X →+ Y) (v : Fin n → K) :
    combo K (Fin.cons L B) (Fin.cons 1 (-v)) = L - combo K B v := by
  rw [split_sum,Fin.cons_zero,one_smul,Fin.tail_cons,map_neg,sub_eq_add_neg]

omit [Fintype X] [DecidableEq Y] [Fintype K] in
theorem step_mem (h : L ∈ A) (m : ∀ i, B i ∈ A) :
    ∀ i, (Fin.cons L B : Fin (n+1) → X →+ Y) i ∈ A :=
  fun i => Fin.cases (by rw [Fin.cons_zero]; exact h) (fun j => by rw [Fin.cons_succ]; exact m j) i

end QIso.Numbering

