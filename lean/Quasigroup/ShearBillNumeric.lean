import Quasigroup.ShearBillTree
import Quasigroup.DigitTraceWork

/-! Absorb all inner and outer digits with a single relative-index bound. The number of possible shear slots is a multiplier, never an exponent per layer. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ShearBill
open PositionScan PrimeCuts Clifford DigitTrace CallCost
variable {n d z L c t a b h x y : ℕ}
set_option maxHeartbeats 1700000

theorem slots_small (r : FlagRun.Room x (FlagRun.size x)) :
    1 + available x ≤ 2^(2*units x) := by
  have p := r.pos.trans_le (ShearPlan.width r)
  have h := (Nat.pow_le_pow_right r.pos (by decide : 2 ≤ 10)).trans (r.large.trans (linear p))
  unfold available
  rw [Nat.add_comm 1]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _).trans Nat.lt_two_pow_self

theorem enlarged (r : FlagRun.Room x (FlagRun.size x))
    (actual : a ≤ available x*t) (old : t+b ≤ 2^h) :
    t+(a+b) ≤ 2^(h+2*units x) := by
  have y : t ≤ 2^h := (Nat.le_add_right _ _).trans old
  rw [pow_add,Nat.mul_comm (2^h)]
  calc
    _ = (t+b)+a := by omega
    _ ≤ (1+available x)*2^h := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add old (actual.trans (Nat.mul_le_mul_left _ y))
    _ ≤ _ := Nat.mul_le_mul_right _ (slots_small r)

def total {l : Prices} (t : ℕ) (p : Log n l) :=
  t + n + p.fees.sum + p.detail.requests + p.detail.work

theorem numeric (r : FlagRun.Room (L*d) (FlagRun.size (L*d)))
    (actual : a ≤ available (L*d)*t) (old : t+b ≤ 2^h)
    (p : Log (a+b) (prices d z L)) :
    total t p ≤ 2^(h+2*L*d^2/z+1)*2^(137*units (L*d)) := by
  have u := enlarged r actual old
  have pos := r.pos.trans_le ((ShearPlan.width r).trans (linear (r.pos.trans_le (ShearPlan.width r))))
  have v : p.fees.sum ≤ 2^(h+2*units (L*d))*ratePerDigit d z L :=
    p.total.trans (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans u))
  have y : t+(a+b) ≤ 2^(h+2*units (L*d))*ratePerDigit d z L :=
    u.trans (Nat.le_mul_of_pos_right _ (by unfold ratePerDigit; positivity))
  refine (p.factor pos (t+(a+b))).trans ((Nat.mul_le_mul_right _ (Nat.add_le_add y v)).trans ?_)
  rw [← two_mul,ratePerDigit,← pow_add,← pow_add,← pow_succ',← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end QIso.ShearBill

