import Quasigroup.WiringCopies

/-! The logarithm of the expanded cell count is exactly twice the copy count times the original total. No factor for the number of shapes occurs in this identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

variable [Fintype I]

theorem volume (a : ℕ) : Nat.card (Points A a) = Nat.card (Tuple A) ^ (2 * (a+1)) := by
  rw [Points,Tuple,Tuple,Nat.card_pi,Nat.card_pi]
  simp only [Place,Label,Fintype.prod_prod_type,slots,axis,order,prod_const,card_univ,
    Fintype.card_fin,Fintype.card_bool]
  simp only [prod_pow,pow_mul]
  ring

theorem cells_size (a : ℕ) (size : Nat.card (Tuple A) ≤ 2^d) :
    Fintype.card (Cell (layout (slots A a))) ≤ 2^(d*(2*(a+1))) := by
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr (cells (slots A a))]
  change Nat.card (Points A a) ≤ _
  rw [volume,pow_mul 2 d]
  exact Nat.pow_le_pow_left size _

theorem group_size (size : Nat.card (Tuple A) ≤ 2^d) :
    Nat.card (Changes A) ≤ 2^(d*d) := by
  have v : Fintype.card (Cell (layout A)) ≤ 2^d := by
    rwa [← Nat.card_eq_fintype_card,← Nat.card_congr (cells A)]
  exact (Nat.card_le_card_of_injective _ (bijective A).1).trans (Move.small_group _ v)

end Copies
end QIso.Wiring

