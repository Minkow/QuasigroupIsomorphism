import Quasigroup.PrimeCutsModulus
import Quasigroup.PrimeCutsExplicit

/-! The room condition for the existing flag algorithm already implies the numerical rank test for the point supports. The two counts and the growing parameters are kept separate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

def slope (L A W z : ℕ) := 4*W*z*recursion L A z
def height (L A W d z : ℕ) := (W*d)*recursion L A z

structure Space (d z L A W : ℕ) : Prop where
  room : FlagRun.Room (L*d) (FlagRun.size (L*d))
  fields : ((L*z:ℕ):ℝ) ≤ ((L*d:ℕ):ℝ)^FlagRun.σ
  slots : arity (slope L A W z)+1 ≤ FlagRun.size (L*d)

theorem height_ok (P : Parameters c d z L A) :
    height L A W d z ≤ slope L A W z * ((rankCut d z-10)/2) := by
  have a := P.high
  have e : rankCut d z ≤ 4*((rankCut d z-10)/2) := by omega
  have t := (rounded (d := d) P.positive).1.trans (Nat.mul_le_mul_right _ e)
  apply (Nat.mul_le_mul_right (recursion L A z) (Nat.mul_le_mul_left W t)).trans_eq
  unfold slope
  ring

theorem Space.large (s : Space d z L A W) (lp : 0 < L) (zp : 0 < z) :
    2*(27000*(1+2*slope L A W z))+10 ≤ rankCut d z := by
  let k := slope L A W z
  let m := FlagRun.size (L*d)
  have low : L*z ≤ m := Nat.cast_le.mp (s.fields.trans (Nat.le_ceil _))
  have base : 34000 ≤ m := s.room.base
  have a : arity k+1 ≤ m := s.slots
  unfold arity at a
  have u : 2*(27000*(1+2*k))+10 ≤ 7000*m := by omega
  apply (Nat.le_div_iff_mul_le zp).mpr
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.le_of_mul_le_mul_right _ lp
  calc
    _ = (2*(27000*(1+2*k))+10)*(L*z) := by unfold k; ring
    _ ≤ 7000*m*m := Nat.mul_le_mul u low
    _ ≤ m*m*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = m^3 := by ring
    _ ≤ m^10 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ d*L := s.room.large.trans_eq (Nat.mul_comm _ _)

end QIso.PrimeCuts

