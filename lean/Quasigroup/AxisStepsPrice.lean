import Quasigroup.AxisStepsMixed

/-! A common polynomial reserve for the matrix calls made on irreducible sections of a prime permutation module. It controls calls, not the bit cost of a matrix solver. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000

open Separation Cross
variable {K H : Subgroup G} [Fact p.Prime] (tor : ∀ v : V, p • v = 0) (simpV : Simple G V)

open SliceLift
variable {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {pn : ι → ℕ} {a : ℕ} [Finite G] [IsSolvable π.ker] [Finite V]
    (v : Chart π pn a b) (off : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1120000

open Mixed Soluble.Linear
variable [Fintype ι] {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {N : ℕ} (bound : Nat.card I ≤ N)
    {Y : Type w} [MulAction G Y] [Finite Y] [DecidableEq Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 8192
variable (hi : p ≤ m) (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)
    (C₀ : Chain G (⊤ : AddSubgroup V))

def slots (N m : ℕ) := N*(m.log2+1)
def reserve (N m : ℕ) := N*budget N (slots N m)

omit [Finite G] in
include hi bound R in
theorem slot_count : width V ≤ slots N m := by
  letI := Adic.perm σ (ZMod p)
  have j := R.size
  rw [Nat.card_fun,Nat.card_zmod] at j
  have h : Nat.card V ≤ 2^(slots N m) := by
    unfold slots
    rw [Nat.mul_comm N,pow_mul]
    exact j.trans ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos bound).trans
      (Nat.pow_le_pow_left (hi.trans (Nat.lt_log2_self (n := m)).le) _))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 Nat.card_pos.ne').trans h)

omit [Finite G] in
include hi bound R in
theorem total :
    C₀.length * budget N (width V) ≤ reserve N m := by
  have s := slot_count σ bound hi R
  have f := fits (Mixed.prime_killed σ R) σ R C₀
  refine Nat.mul_le_mul (f.trans bound) (Nat.mul_le_mul (Nat.pow_le_pow_left s 11) ?_)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.add_le_add_right s 1) (Nat.add_le_add_right s 1)) 10)) 1

end QIso.AxisSteps

