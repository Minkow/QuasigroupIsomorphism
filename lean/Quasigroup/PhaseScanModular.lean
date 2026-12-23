import Quasigroup.CyclicCounts

/-! For a positive return time k, at most k trials solve k a = d. The quotient of k times the least residue by the modulus indexes the correct trial. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000

def possible (k : ℕ) (d : ZMod n) : Finset (ZMod n) :=
  (Finset.range k).image fun j => ((d.val + n*j)/k : ℕ)

omit [NeZero n] in
theorem possible_size (k : ℕ) (d : ZMod n) : (possible k d).card ≤ k :=
  Finset.card_image_le.trans (Finset.card_range _).le

theorem possible_complete {k : ℕ} (pos : 0 < k) {a d : ZMod n} (e : k • a = d) :
    a ∈ possible k d := by
  have v : (k*a.val : ℕ) % n = d.val := by
    rw [←ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,←nsmul_eq_mul,e]
  refine Finset.mem_image.mpr ⟨(k*a.val)/n,Finset.mem_range.mpr
    ((Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) pos)),?_⟩
  rw [←v,Nat.mod_add_div,Nat.mul_div_cancel_left _ pos,ZMod.natCast_zmod_val]

end QIso.PhaseScan

