import Quasigroup.FrameMoveCoarse
import Quasigroup.PrimaryDimension

/-! A simultaneous system on fixed slots needs one doubled congruence per prime, followed by one bounded orbit query per scalar. No abstract coarse subgroup solver remains. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Assembly Palette
variable {m n d T : ℕ} (e₀ : Move s t) (L : Constraints s t)
variable (sq : Squarefree n) (kill : ∀ x : Cell s, n • x = 0)

def solve (n : ℕ) (U : Suite s t) := finish e₀ U (coarseAnswer e₀ n)

include sq kill in
theorem solve_ok (U : Suite s t) (F : Cell s → Z) (y : Cell t → Z)
    (h : ∀ e : Move s t, (∃ l ∈ U, Meets e.act l) ↔ ∀ x, y (e.act x) = F x) :
    (reply (solve e₀ n U)).Correct (fun a => ∀ x, y ((e₀.based a).act x) = F x) :=
  finished e₀ U _ F y (available e₀ sq kill U) h

theorem compressed (U : Suite s t) (h : Fintype.card (Cell s) ≤ 2^m) {a : Move s s}
    {R : List (Move s s)} (v : solve e₀ n U = some (a,R)) : R.length ≤ m*m :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((finish_size e₀ U (coarseAnswer e₀ n) v).trans (small_group s h))

def fields (n : ℕ) :=
  ∑ i : Primary.Key n, Fintype.card (Doubling.Index (Primary.tests e₀.act (augment e₀ L) i))

theorem field_count : fields e₀ L n =
    Fintype.card (Primary.Key n)*(L.length+s.length+1) := by
  simp only [fields,Primary.count,length_augment,sum_const,card_univ,smul_eq_mul]

def queries := ScalarOrbit.tests e₀.act (Move s s) L

theorem orbit_count : (queries e₀ L).length ≤ L.length ∧
    ∀ v ∈ queries e₀ L, v.bound = Fintype.card (Cell s) :=
  ScalarOrbit.test_size _ _ _

end QIso.Plot.Move

