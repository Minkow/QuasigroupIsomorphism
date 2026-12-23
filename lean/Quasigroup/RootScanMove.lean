import Quasigroup.RootScanTwist
import Quasigroup.RootScanFlat

/-! The computed root uses the recovered pairing without dividing by its unknown scale. Its effect is to rescale the second root parameter by the involution of that scalar. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic Hyperbolic PlaneScan
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)
    (nz : c ≠ 0) (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))

def push (τ : D.V → D.V) (a b z : D.V) :=
  z + D.mul (τ (B z a)) b - D.mul (B b z) a

variable {u v : V (Fin n) K} {a b : D.V}
    (ha : M.e a = Trim.front C u) (hb : M.e b = Trim.front C v)
include nz t ha hb

theorem apply_push (z : D.V) :
    M.e (push D B (twist D B).get a b z) =
    M.e z + O.s.σ (c * O.s.form u (Trim.coord C (M.e z)).1) • Trim.front C v -
      (c * O.s.form (Trim.coord C (M.e z)).1 v) • Trim.front C u := by
  rw [push,map_sub,map_add,t,t,twist_eq D B M c O nz t,M.acts,M.acts,ha,hb,
    left,right]

theorem action (z : D.V) :
    Trim.coord C (M.e (push D B (twist D B).get a b z)) =
    (move O.s u (O.s.σ c • v) (Trim.coord C (M.e z)).1,(Trim.coord C (M.e z)).2) := by
  rw [apply_push D B M c O C nz t ha hb,map_sub,map_add,map_smul,map_smul,
    Trim.front_entry,Trim.front_entry]
  apply Prod.ext
  · simp only [Prod.fst_sub,Prod.fst_add,Prod.smul_fst]
    rw [Hyperbolic.move,scale',O.s.invol,map_mul,neg_smul,sub_eq_add_neg,←mul_smul,
      mul_comm (O.s.σ c)]
  · simp

end QIso.RootScan

