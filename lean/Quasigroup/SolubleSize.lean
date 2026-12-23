import Quasigroup.ChiefCentralizer
import Quasigroup.WeightKernel
import Quasigroup.AbelianKernels

/-! One centralizer accounts for the chosen abelian group and the
remaining kernel. Only the price of small chief actions remains. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u v w
variable {G : Type u} [Group G] {A B C J Z : Subgroup G}
    {β : ℕ}

variable {Q : Type v} [Group Q] {π : G →* Q} {R T : Subgroup Q}

open Cross
variable {M : Type w} [AddCommGroup M] [Finite M] [Nontrivial M]
    {ρ : Rep G M} {p a N : ℕ}

theorem central_bound [Finite Q] [IsSolvable Q] (sur : Function.Surjective π)
    (mx : Largest π.ker) (cost : Price Q β) (free : FreeOn ρ π.ker) (size : Small M p a) :
    ∃ R : Subgroup Q, Paid R β ∧ Nat.card (cent R) ≤ a*a := by
  obtain ⟨R,paid,inside,cen⟩ := terminal sur mx cost
  have ab : ∀ x y : π.ker, x*y = y*x := fun x y =>
    Subtype.ext (mem_centralizer_iff.mp (mx.comm y.property) x.val x.property)
  have central : ∀ x : R.comap π, ∀ z : π.ker, Commute x.val z.val :=
    fun x z => mem_centralizer_iff.mp (cent_flip inside z.property) _ x.property
  have comm : ∀ t : cent R, ∀ x ∈ R.comap π, π x * t.val = t.val * π x :=
    fun t x h => mem_centralizer_iff.mp t.property _ h
  exact ⟨R,paid,residual ab central free π rfl sur (cent R) comm (inf_le_left.trans cen) size⟩

theorem quotient_size [Finite Q] [IsSolvable Q] (sur : Function.Surjective π)
    (mx : Largest π.ker) (cost : Price Q β) (free : FreeOn ρ π.ker) (size : Small M p a) :
    Nat.card Q ≤ (a*a)^(β+1) := by
  obtain ⟨R,paid,bound⟩ := central_bound sur mx cost free size
  have le := (Subgroup.card_le_of_le paid.comm).trans bound
  rw [pow_succ']
  exact paid.charged.trans (Nat.mul_le_mul bound (Nat.pow_le_pow_left le _))

variable [Finite G] [IsSolvable G]

theorem via_center (mx : Largest Z) (free : FreeOn ρ Z)
    (size : Small M p a) (limit : Nat.card Z ≤ N)
    (cost : letI := mx.normal; Price (G ⧸ Z) β) :
    Nat.card G ≤ (a*a)^(β+1)*N := by
  letI := mx.normal
  have b : Nat.card (G ⧸ Z) ≤ (a*a)^(β+1) :=
    quotient_size (ρ := ρ) (QuotientGroup.mk'_surjective Z)
      (by rw [QuotientGroup.ker_mk']; exact mx) cost
      (by rw [QuotientGroup.ker_mk']; exact free) size
  rw [Z.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.mul_le_mul b limit

theorem split_or_bounded (faith : Function.Injective ρ) (size : Small M p a)
    (cycle : Powers ρ N) (cost : ∀ Z : Subgroup G, ∀ mx : Largest Z,
      letI := mx.normal; Price (G ⧸ Z) β) :
    Breaks ρ ∨ Nat.card G ≤ (a*a)^(β+1)*N := by
  by_cases h : Breaks ρ
  · exact Or.inl h
  obtain ⟨Z,mx⟩ := largest G
  letI := mx.normal
  have ab : ∀ x y : Z, x*y = y*x := fun x y =>
    Subtype.ext (mem_centralizer_iff.mp (mx.comm y.property) x.val x.property)
  have f := free_of_unsplit ab faith h
  exact Or.inr (via_center mx f size (f.size cycle ab) (cost Z mx))

theorem bounded_action (faith : Function.Injective ρ) (size : Small M p a)
    (cycle : Powers ρ N) {b : ℝ} (order : PrimitivePrice.{u}) (linear : PrimitiveLinear.{u} b)
    (power : linearConstant b ≤ β) :
    Breaks ρ ∨ Nat.card G ≤ (a*a)^(β+1)*N := by
  apply split_or_bounded faith size cycle
  intro Z mx
  letI := mx.normal
  exact price order linear power

end QIso.Soluble.Linear
