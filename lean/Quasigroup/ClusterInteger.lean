import Quasigroup.ClusterInvariant

/-! Integer budgets for all center descriptions and the size of their union of defects. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}

def spanCost (T d : ℕ) := 16*T*width T*radius d + 1
def listCost (T d : ℕ) := (2*T)^10 + spanCost T d
def centerBound (p T d : ℕ) := (p^radius d)^(4*width T)
def planCost (T d : ℕ) := (2*d*T+1)*(3*spanCost T d)

theorem graph_power (m : p ≤ 2^T) :
    (centerBound p T d)^4 < 2^spanCost T d := by
  rw [spanCost,centerBound,← pow_mul,← pow_mul]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left m _)
  rw [← pow_mul,show T*(radius d*(4*width T*4))=16*T*width T*radius d by ring]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem depth_ok (m : p ≤ 2^T) (pos : 0 < p) :
    bits ((centerBound p T d)^4) ≤ spanCost T d := by
  have e : 0 < (centerBound p T d)^4 := by unfold centerBound; positivity
  exact Nat.succ_le_of_lt ((Nat.log2_lt e.ne').mpr (graph_power m))

theorem small_union (m : p ≤ 2^T) :
    2^((2*T)^5) * T * p^width T * (centerBound p T d)^4 < 2^listCost T d := by
  have w : (2*T)^5 + T + T*width T ≤ (2*T)^10 := by
    have a : T ≤ T^5 := Nat.le_self_pow (by decide : 5 ≠ 0) _
    have b : T^5 ≤ T^10 := by
      by_cases h : T=0
      · simp [h]
      exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)
    unfold width
    rw [mul_pow,mul_pow,show T*(16*T^4)=16*T^5 by ring]
    omega
  have r : 2^((2*T)^5) * T * p^width T ≤ 2^((2*T)^10) := calc
    _ ≤ 2^((2*T)^5) * 2^T * (2^T)^width T :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left m _)
    _ ≤ _ := by rw [← pow_mul,← pow_add,← pow_add]; exact Nat.pow_le_pow_right (by decide) w
  rw [listCost,pow_add]
  exact (Nat.mul_le_mul_right _ r).trans_lt (Nat.mul_lt_mul_of_pos_left
    (graph_power m) (by positivity))

theorem trials {X : Type u} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {Y : Type v} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (f : X →+ Y) (xs : List X) (ys : List Y)
    (m : p ≤ 2^T) (pos : 0 < p)
    (u : Fintype.card X ≤ 2^(d*T)) (v : Fintype.card Y ≤ 2^(d*T)) :
    (Median.plans (xs.product ys) (Median.points f) (bits ((centerBound p T d)^4))).card ≤
       2^planCost T d := by
  apply (Median.plan_bound _ _ _).trans
  rw [planCost,pow_mul 2,Fintype.card_prod]
  apply le_trans _ (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ (depth_ok m pos)))
  apply Nat.pow_le_pow_left
  rw [pow_succ,show 2*d*T=d*T+d*T by ring,pow_add]
  have a := Nat.mul_le_mul u v
  have b : 0 < 2^(d*T) * 2^(d*T) := by positivity
  omega

end Paper
end QIso.Cluster

