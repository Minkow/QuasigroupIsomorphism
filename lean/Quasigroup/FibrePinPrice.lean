import Quasigroup.FibreScaleInner

/-! The routing color comparison and the complete inner matrix together fit the outer tariff. Charge rejection even if the matrix is never opened. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000

open KnownBoard FibreScale
variable {n c : ℕ} {ε : ℝ} (w : FibreScale.Ready n c ε)
include w

theorem combined (d : ℕ) :
    NameBoard.budget (enlarge n ε) c (tune ε) +
      FibreMeter.price (profile w.toReady d) (inner n c ε) ≤
        KnownBoard.fee n (BatchFee.step c) ε := by
  let R := base n ε
  let F := KnownBoard.fee n c ε
  have p : 2 ≤ R := two w
  have u := (BatchFee.high w.lifted).trans (discount w)
  have v := each w d (inner n c ε) (FibreScale.one w c)
  have f : 1 ≤ F := FibreScale.one w c
  have q : F ≤ R^10*F := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  refine (add_le_add u v).trans ?_
  calc
    _ = F + R^10 * F := rfl
    _ ≤ R^11 * F := by
      rw [pow_succ R 10]
      nlinarith [mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ R^10*F)]
    _ ≤ _ := by
      unfold R F FibreScale.base KnownBoard.fee
      rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num),
        BatchFee.gap]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [exponent_ge w.core.toWindow]

end QIso.FibrePin

