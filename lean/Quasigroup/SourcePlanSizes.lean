import Quasigroup.SourcePlanRounds

/-! Count the lists before any tests. The catalogue can grow with the depth. Its characteristic and its arity are bounded separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Geometry.Probe Geometry.Prefix Geometry.Updates
variable {X : Type u} [DecidableEq X] [Fintype X]
  {A : Finset X} {b s k C : ℕ} {z : X} {t : X → X → Finset X}

variable {n : ℕ}

theorem formats_le (hn : 2 ≤ n) (fit : b+3 ≤ s) (hs : s ≤ n) (hc : C ≤ n) :
    Fintype.card (Kind b C) ≤ n^(s+3) := by
  have pos : 0 < n := by omega
  rw [formats]
  have e : 2*(b+1)*C^(b+3) ≤ n^(s+2) :=
    (Nat.mul_le_mul (Nat.mul_le_mul hn (show b+1 ≤ n by omega))
      ((Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right pos fit))).trans_eq
        (by rw [pow_add]; ring)
  have g : 2 ≤ n^(s+2) := hn.trans (Nat.le_self_pow (by omega) _)
  calc
    _ ≤ 2*n^(s+2) := by omega
    _ ≤ n*n^(s+2) := Nat.mul_le_mul_right _ hn
    _ = _ := (pow_succ' n (s+2)).symm

theorem plus_le (hn : 2 ≤ n) {a : ℕ} (ha : a ≤ n) : a+1 ≤ n^2 := by
  nlinarith

theorem rows_le (hn : 2 ≤ n) (small : Fintype.card X ≤ n) :
    (rows X s).length ≤ n^(2*s) := by
  rw [rows,List.length_map,length_toList,pow_mul]
  exact (lists_bound _ _).trans (Nat.pow_le_pow_left (plus_le hn (by rwa [card_univ])) _)

theorem catalogue_le (hn : 2 ≤ n) (fit : b+3 ≤ s) (hs : s ≤ n) (hc : C ≤ n)
    (small : Fintype.card X ≤ n) :
    (Catalogue.sources A univ s (Kind b C)).card ≤ n^(5*s+3) := by
  have g := (lists_bound (pool A univ) s).trans (Nat.pow_le_pow_left
    (plus_le hn ((pool_bound _ _).trans (by rwa [card_univ]))) s)
  unfold Catalogue.sources
  simp only [card_product,card_univ]
  refine (Nat.mul_le_mul (formats_le hn fit hs hc) (Nat.mul_le_mul g g)).trans_eq ?_
  rw [← pow_mul,← pow_add,← pow_add,show s+3+(2*s+2*s) = 5*s+3 by omega]

end QIso.SourcePlan

