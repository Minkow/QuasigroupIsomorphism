import Quasigroup.EnergyDependence

/-! Unnormalized real counts used for incidence estimates. Indicators of arbitrary predicates are evaluated only on finite sets. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} {B : Type v} {C : Type w}

def num (S : Finset A) : ℝ := S.card

@[simp] theorem num_zero (S : Finset A) : 0 ≤ num S := Nat.cast_nonneg _
theorem num_pos {S : Finset A} : 0 < num S ↔ S.Nonempty := by
  rw [num,Nat.cast_pos,card_pos]

theorem num_mono {S T : Finset A} (v : S ⊆ T) : num S ≤ num T :=
  Nat.cast_le.mpr (card_le_card v)

theorem num_product (S : Finset A) (T : Finset B) : num (S ×ˢ T) = num S * num T := by
  rw [num,card_product,Nat.cast_mul]; rfl

theorem num_inj {S : Finset A} {T : Finset B} (f : A → B)
    (v : ∀ x ∈ S, f x ∈ T) (g : Set.InjOn f ↑S) : num S ≤ num T :=
  Nat.cast_le.mpr (card_le_card_of_injOn f v g)

theorem num_image (f : A → B) (S : Finset A) : num (S.image f) ≤ num S :=
  Nat.cast_le.mpr card_image_le

theorem num_union (S T : Finset A) : num (S ∪ T) ≤ num S + num T := by
  unfold num; exact_mod_cast card_union_le S T

theorem num_sum (S : Finset A) (p : A → Prop) [DecidablePred p] :
    num (S.filter p) = ∑ x ∈ S, tag (p x) := by
  rw [num,← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases e : p x <;> simp [tag,e]

theorem layer (S : Finset A) (T : Finset B) (p : A → B → Prop) [∀ x, DecidablePred (p x)]
    [DecidablePred fun z : A × B => p z.1 z.2] :
    num ((S ×ˢ T).filter (fun z => p z.1 z.2)) =
      ∑ x ∈ S, num (T.filter (p x)) := by
  simp_rw [num_sum,sum_product]

theorem num_const (S : Finset A) (b : ℝ) : ∑ _ ∈ S, b = num S * b := by
  rw [sum_const,nsmul_eq_mul,num]

theorem many {S : Finset A} {g : A → ℝ} {b : ℝ} (p : ∀ x ∈ S, b ≤ g x) :
    num S * b ≤ ∑ x ∈ S, g x :=
  (num_const S b).symm.trans_le (sum_le_sum p)

theorem few {S : Finset A} {g : A → ℝ} {b : ℝ} (p : ∀ x ∈ S, g x ≤ b) :
    ∑ x ∈ S, g x ≤ num S * b :=
  (sum_le_sum p).trans_eq (num_const S b)

theorem select {S : Finset A} {g : A → ℝ} {b : ℝ} (s : S.Nonempty)
    (p : num S * b ≤ ∑ x ∈ S, g x) :
    ∃ x ∈ S, b ≤ g x :=
  exists_le_of_sum_le s ((num_const S b).trans_le p)

end QIso.Energy

