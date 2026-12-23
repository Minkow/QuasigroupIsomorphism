import Quasigroup.PrimeCutsPrices

/-! Control the size of the whole matrix image using only the sizes of the prime spaces and the largest dimension. The preimage bound explicitly retains the common kernel. -/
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

theorem Input.order (E : Input G) : Nat.card E.X ≤ (E.p^E.d)^E.d := by
  let B := finBasis (ZMod E.p) E.V
  let h := SmallSlot.action E.X E.V
  let code := fun g : E.X => fun i => h g (B i)
  have inj : Function.Injective code := by
    intro x y e
    have t : (h x).toAddMonoidHom.toZModLinearMap E.p =
        (h y).toAddMonoidHom.toZModLinearMap E.p := B.ext (congrFun e)
    exact E.faithful (AddEquiv.ext fun v => DFunLike.congr_fun t v)
  have b := Nat.card_le_card_of_injective code inj
  rwa [Nat.card_fun,Nat.card_fin,E.size] at b

theorem start_price [Finite G] (cap : ∀ i, (D i).d ≤ b) :
    (start D).index ≤ (volume D)^b := by
  apply (Subgroup.index_iInf_le _).trans
  unfold volume
  rw [←Finset.prod_pow]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (D i).onto,card_top]
  exact (D i).order.trans (Nat.pow_le_pow_right
    (Nat.pow_pos (Fact.out : (D i).p.Prime).pos) (cap i))

variable {D}

theorem size_bound [Finite G] (vol : volume D ≤ 2^a) (cap : ∀ i, (D i).d ≤ b)
    (old : Nat.card (start D) ≤ 2^l) : Nat.card G ≤ 2^(l + a*b) := by
  rw [←(start D).card_mul_index,pow_add,pow_mul]
  exact Nat.mul_le_mul old ((start_price _ cap).trans (Nat.pow_le_pow_left vol _))

theorem faithful_order [Finite G] (vol : volume D ≤ 2^a) (faith : start D = ⊥) :
    Nat.card G ≤ 2^(a^2) := by
  have t : Nat.card (start D) ≤ 2^0 := by rw [faith,card_bot,pow_zero]
  simpa only [zero_add,sq] using size_bound vol (dimension vol) t

end QIso.PrimeCuts

