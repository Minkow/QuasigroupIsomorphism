import Quasigroup.StackCoset
import Quasigroup.ZDensity

/-! Instantiate the driver for an actual pair of quasigroups. The local script and its exactness and price proofs remain explicit hypotheses. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

open Equiv Schreier
variable {α : Type v} {s : Scale} {a n z : ℕ}

def target (P Q : Table α) : Goal (Perm α) where
  source := P.aut
  accepts := P.Iso Q
  cosets r h g := by
    change _ ↔ g ∈ coset r P.aut
    rw [P.iso_coset Q h,mem_coset]
    rfl

open Geometry.ZScale
noncomputable def parameters (h : Ready n z) (a : ℕ) : Scale where
  d := Real.logb 2 n
  z := z
  a := a
  positive := by exact_mod_cast h.largeZ.pos
  wide := by
    have b : (16:ℝ) ≤ z := by exact_mod_cast le_trans (by decide : 16 ≤ (10:ℕ)^36) h.largeZ
    have t := pow_le_pow_right₀ (show (1:ℝ) ≤ z by linarith) (by decide : 2 ≤ 15)
    nlinarith [h.fit]
  power := (pow_le_pow_right₀ (show (1:ℝ) ≤ z by exact_mod_cast h.largeZ.pos)
    (by decide : 7 ≤ 15)).trans h.fit
  constant := by positivity

def solve (D : Script X (Perm α × List (Perm α))) (a n : ℕ) (x : X) :=
  combine (run D (fuel a n) x)

variable {D : Script X (Perm α × List (Perm α))} {q : X → Option (State s)}
  {P Q : Table α} {R : X → Perm α → Prop} {x : X}

theorem solve_ok (H : Correct D q R x (target P Q)) (m : 0 < n)
    (d : s.d = Real.logb 2 n) (c : s.a ≤ a) :
    (target P Q).Matches (solve D a n x) ∧
    ((run D (fuel a n) x).empty = true ↔ ¬ ∃ g, P.Iso Q g) ∧
    ((run D (fuel a n) x).nodes : ℝ) ≤ (2:ℝ)^((2*s.a+9)*s.d^2/s.z) := by
  have e := enough_fuel m d c
  exact ⟨H.result e,H.rejects e,(H.price.nodes H.fresh _).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (cap_bound s))⟩

theorem table_result {ε w : ℝ} (h : Ready n (exponent n ε))
    {q : X → Option (State (parameters h a))} (H : Correct D q R x (target P Q))
    (e : 0 < ε) (t : ε ≤ 1/15) (v : 0 ≤ w)
    (node : w ≤ (2:ℝ)^((a:ℝ)*(Real.logb 2 n)^2/(exponent n ε:ℝ))) :
    (target P Q).Matches (solve D a n x) ∧
    ((run D (fuel a n) x).empty = true ↔ ¬ ∃ g, P.Iso Q g) ∧
    ((run D (fuel a n) x).nodes : ℝ)*w ≤ (2:ℝ)^((6*a+18)*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  obtain ⟨u,b,_⟩ := solve_ok (a := a) (n := n) H
    (lt_of_lt_of_le (by decide : 0 < 2) h.lowerN) rfl le_rfl
  exact ⟨u,b,H.price.work H.fresh e (by linarith) rfl v node _⟩

end QIso.Stack

