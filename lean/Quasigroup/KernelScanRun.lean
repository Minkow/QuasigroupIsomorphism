import Quasigroup.KernelScanRealized
import Quasigroup.KernelScanFast
import Quasigroup.QuotientScanResult

/-! Read the computed subgroup as the domain of the quotient. The bases come from the original faithful action and the stored vector points. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
open QuotientScan
variable [Finite G] {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y)
    (m n b : ℕ) (Z : QuotientScan.Result G)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192

def run : Files Z.J :=
  fast Z.data U (Isolation.asKeys (rfl : groupOf Z.lists.2 = Z.J)) m n b

structure Verified (Z : QuotientScan.Result G) (R : Files Z.J) (b t : ℕ) (Q : Finset ℕ) : Prop where
  correct : Correct Z.data b R
  height : R.rows.length ≤ t
  stored : R.count ≤ (R.rows.length+2)*b
  series : Nonempty (PrimeCuts.Series Z.data.view.rangeRestrict b R.rows.length Q)
  ascending : ∀ i, groupOf (term R.rows (R.rows.length-i)) =
    PrimeCuts.layer Z.data.view.rangeRestrict b R.rows.length i

variable [Finite Y] (deg : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U)
    (size : Nat.card G ≤ 2^b) (image : Nat.card Z.data.X ≤ n)
    (e : Endpoint Z.data.view.rangeRestrict b t Q)
include deg base size image e

theorem verified : Verified Z (run U m n b Z) b t Q := by
  have room : Nat.card Z.J < 2^(b+1) :=
    (Nat.card_le_card_of_injective _ Z.J.subtype_injective).trans_lt
      (size.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)))
  have bg : Sims.Base (⊤ : Subgroup Z.J) U :=
    fun x _ h => Subtype.ext (base x.val (mem_top _) h)
  obtain ⟨a,w,v,k,r⟩ := realized Z.data U _ m n b deg image bg
    (Isolation.all_keys (rfl : groupOf Z.lists.2 = Z.J)) room e
  rw [run,fast_eq]
  exact ⟨a,w,v,k,r⟩

end QIso.KernelScan

