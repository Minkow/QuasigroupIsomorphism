import Quasigroup.KernelScanCompute

/-! The early stopping code retains short lists even at a fixed point. Count the two outer lists and every stored layer. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
variable {H : Subgroup G} {member : G → List G → Bool} {S T : List G}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
open NormalList
variable [Finite G] (room : Nat.card G < 2^(b+1)) (gen : groupOf S = ⊤)

include ok room gen in
theorem halted (n : ℕ) (T : List G) [(groupOf T).Normal]
    (small : 2^T.length ≤ Nat.card G) : 2^(halt member S b n T).2.length ≤ Nat.card G := by
  induction n generalizing T with
  | zero => exact small
  | succ n ih =>
    rw [halt]
    split
    · exact small
    obtain ⟨e,k⟩ := NormalList.step ok gen room T
    haveI : (groupOf (derive member S b T)).Normal := by rw [e]; infer_instance
    exact ih _ k

include ok room gen in
theorem fast_length : (fast member S b).length ≤ b := by
  haveI : (groupOf (select member S)).Normal := by rw [generates ok,gen]; infer_instance
  have a := halted ok room gen b _ ((short ok S).trans (in_G _))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (a.trans_lt room))

def Files.count (R : Files G) :=
  R.residual.length + R.kernel.length + (R.rows.map List.length).sum

variable {D : QuotientScan.Data G} {R : Files G}

omit [Finite G] in
theorem Correct.bound (h : Correct D b R) (a : R.residual.length ≤ b) :
    R.count ≤ (R.rows.length+2)*b := by
  have k := h.series.storage
  have v := h.small
  rw [Files.count,Nat.add_mul,two_mul]
  omega

end QIso.KernelScan

