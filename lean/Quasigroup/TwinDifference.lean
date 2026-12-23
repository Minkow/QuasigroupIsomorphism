import Quasigroup.TwinShadow

/-! The discrepancy between a lifted graph and the actual second
projection is a homomorphism into the second center. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}

namespace Pair
variable (T : Pair G A B)

variable {T} {e : A ≃* B} (a : T.Aligned e)

def Aligned.diff : G →* center B where
  toFun g := ⟨(e (T.x g))⁻¹ * T.y g,a g⟩
  map_one' := Subtype.ext (by change (e (T.x 1))⁻¹ * T.y 1 = 1; simp)
  map_mul' g h := by
    apply Subtype.ext
    change (e (T.x (g*h)))⁻¹ * T.y (g*h) =
      (e (T.x g))⁻¹ * T.y g * ((e (T.x h))⁻¹ * T.y h)
    rw [map_mul,map_mul,map_mul,mul_inv_rev,mul_assoc (e (T.x h))⁻¹,
      ← mul_assoc (e (T.x g))⁻¹,← mul_assoc,mem_center_iff.mp (a g),mul_assoc]

abbrev Aligned.exactPair := a.diff.ker

theorem Aligned.mem (g : G) : g ∈ a.exactPair ↔ e (T.x g) = T.y g := by
  rw [MonoidHom.mem_ker,Subtype.ext_iff]
  exact inv_mul_eq_one

theorem Aligned.price [Finite B] : a.exactPair.index ≤ Nat.card (center B) := by
  rw [exactPair,index_ker]
  exact a.diff.range.card_le_card_group

theorem Aligned.derived : ⁅(⊤ : Subgroup G),⊤⁆ ≤ a.exactPair := by
  apply commutator_le.mpr
  intro g _ h _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

end Pair

end QIso.Twins
