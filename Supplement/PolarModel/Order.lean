import Supplement.PolarModel.Levi

/-!
# The order bound for the restricted representation

Factoring out the scalar center costs one power of the module
cardinality. Squaring the quotient bound avoids a rounding loss in
the isometry estimate. The chosen chart may leave up to four dimensions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting Moving
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {n : ℕ} {C : Chart O n}
  {i j k l : Fin n}
open LinearModel.Levi
variable [Finite V] [Finite K] [Finite W] [Nontrivial V]

theorem order (faith : Function.Injective ρ) (d : Dense ρ D)
    (big : Nat.card V ^ 19 < Nat.card G)
    (e : (G ⧸ center G) ≃* Projectivization (fullGroup O)) :
    Nat.card V ^ 36 < Nat.card K ^ budget (depth K W) := by
  letI := Implementer.finiteLinear K W
  have a : Nat.card V ^ 18 < Nat.card (Projectivization (fullGroup O)) := by
    rw [card_eq_card_quotient_mul_card_subgroup (center G),Nat.card_congr e.toEquiv,
      pow_succ] at big
    exact Nat.lt_of_mul_lt_mul_right (big.trans_le (Nat.mul_le_mul_left _ (center_size faith d)))
  have b : Nat.card (Projectivization (fullGroup O)) ≤ Nat.card O.B.iso :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective
      (center (Recognition.Derived O)))).trans (Subgroup.card_le_of_le
        (show Recognition.Derived O ≤ O.B.iso from fun _ t => (inside O t).1))
  have s := (Nat.pow_lt_pow_left (a.trans_le b) (by decide : 2 ≠ 0)).trans_le
    (Index.form_order O.B)
  rw [←pow_mul] at s
  apply s.trans_le
  apply Nat.pow_le_pow_right Nat.card_pos
  unfold budget depth
  exact Nat.mul_le_mul (by omega) (by omega)

variable {m : 4 < n} {f : Matrix.SpecialLinearGroup (Fin n) K →* G}

omit [Finite W] in
theorem Matches.parallel (p : ℕ) [Fact p.Prime] [CharP D p] (s : Matches C m π f)
    (faith : Function.Injective ρ) (room : 16 ≤ n)
    (big : Nat.card V ^ 36 < Nat.card K ^ budget n) :
    CharP K p ∧ LinearModel.ParallelZero (op (ρ.comp f)) := by
  letI : CharP (Ops V) p := char_ops p D
  apply LinearModel.levi_vanish p _ (s.proper faith)
  · rwa [Fintype.card_fin]
  rwa [Fintype.card_fin]

end QIso.Supplement.PolarModel
