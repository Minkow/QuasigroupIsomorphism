import Quasigroup.FrameMoveCharges

/-! Exact replies, generator counts, simultaneous-congruence dimensions and total listed workload for a finite collection of target tables. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Assembly Palette
variable {m n d T : ℕ} (e₀ : Move s t) (L : Constraints s t)
open Numbering.Paper Restriction Forecast
variable {J : Type w} {H : Finset J} {g : J → Cell t → Z} {F : Cell s → Z} {U : J → Suite s t}

structure Solved (e₀ : Move s t) (H : Finset J) (g : J → Cell t → Z) (F : Cell s → Z)
    (T d n : ℕ) (U : J → Suite s t) : Prop where
  valid : Valid H g F T d U
  output : ∀ j ∈ H, (reply (solve e₀ n (U j))).Correct
    (fun a => ∀ x, g j ((e₀.based a).act x) = F x)
  size : ∀ j a S, solve e₀ n (U j) = some (a,S) → S.length ≤ (d*T)^2
  primes : Fintype.card (Primary.Key n) ≤ T
  dimensions : (∑ i : Primary.Key n, Primary.dimension i (Cell s)) ≤ 2*(d*T)
  forms : total H U (fun l => fields e₀ l n) ≤ T*(2^(prefixBits T+footprint d)+2^prefixBits T*(T+1))
  scalars : total H U (fun l => (queries e₀ l).length) ≤ 2^(prefixBits T+footprint d)
  capacity : ∀ l v, v ∈ queries e₀ l → v.bound ≤ 2^(d*T)

theorem verified (sq : Squarefree n) (kill : ∀ x : Cell s, n • x = 0)
    (base : n ≤ 2^T) (len : s.length ≤ T) (size : ∀ i : Focus s, Fintype.card i.axis.V ≤ 2^d)
    (v : Valid H g F T d U) : Solved e₀ H g F T d n U := by
  have b : Fintype.card (Cell s) ≤ 2^(d*T) := by
    rw [mul_comm]; exact QIso.Correct.cells len size
  refine ⟨v,fun j m => solve_ok e₀ sq kill _ F (g j) (v.1 j m).2.2,?_,
    Primary.keys sq base,Primary.dimensions sq kill (by rwa [Nat.card_eq_fintype_card]),
    total_forms e₀ v sq base len,total_queries e₀ v,?_⟩
  · intro j a S h
    rw [pow_two]
    exact compressed e₀ _ b h
  intro l t m
  exact ((orbit_count e₀ l).2 t m).trans_le b

theorem Solved.actual (h : Solved e₀ H g F T d n U) {j : J} (m : j ∈ H) (e : Move s t) :
    (∀ x, g j (e.act x) = F x) ↔ (reply (solve e₀ n (U j))).denotes (e₀.based.symm e) := by
  simpa only [Equiv.apply_symm_apply] using h.output j m (e₀.based.symm e)

end QIso.Plot.Move

