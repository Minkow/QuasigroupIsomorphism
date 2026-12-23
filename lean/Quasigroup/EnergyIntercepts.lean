import Quasigroup.EnergyHorizontal

/-! A product injection into the subgroup bounds the number of distinct intercepts without tracking the projection index separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]
  [Fintype A] [Fintype B] {m : ℕ}
  (H : AddSubgroup (A × B)) (S : Finset (A × B)) (v : A × B)

variable (L : A →+ B)

def pack (t : (A × B) × B) := t.1 - v + (0,t.2-shift L v)

omit [Fintype A] [Fintype B] in
theorem packing_inj (g : UniqueInputs S) :
    Set.InjOn (pack v L) (↑(cut S H v ×ˢ intercepts H S v L)) := by
  rintro ⟨x,a⟩ h ⟨y,b⟩ j e
  have p := congrArg Prod.fst e
  simp only [pack,Prod.fst_add,Prod.fst_sub,add_zero] at p
  have t : x = y := g (subset S H v (mem_product.mp h).1)
    (subset S H v (mem_product.mp j).1) (sub_left_injective p)
  subst y
  have d := congrArg Prod.snd (add_left_cancel e)
  exact Prod.ext rfl (sub_left_injective d)

theorem capacity (g : UniqueInputs S) (h : horizontal H L) :
    num (cut S H v) * num (intercepts H S v L) ≤ Nat.card H := by
  let T := (univ : Finset (A × B)).filter fun z => z ∈ H
  have p : num T = Nat.card H := by
    rw [num,Nat.card_eq_fintype_card]
    exact_mod_cast (show T.card = Fintype.card H by simp [T,← Fintype.card_subtype])
  rw [← num_product,← p]
  refine num_inj _ ?_ (packing_inj H S v L g)
  intro q a
  obtain ⟨i,j⟩ := mem_product.mp a
  exact mem_filter.mpr ⟨mem_univ _,H.add_mem (mem_filter.mp i).2 (offset H S v L h j)⟩

theorem intercept (g : UniqueInputs S) (h : horizontal H L) (i : v ∈ S) :
    ∃ b ∈ intercepts H S v L, num (cut S H v)^2 ≤
      Nat.card H * freq S (shift L) b := by
  let C := cut S H v
  have y : v ∈ C := mem_filter.mpr ⟨i,by simp⟩
  have d : (intercepts H S v L).Nonempty := ⟨_,mem_image_of_mem _ y⟩
  obtain ⟨b,a,m⟩ := exists_max_image _ (freq S (shift L)) d
  have t := rare C (shift L) (freq S (shift L) b) (T := intercepts H S v L)
    (fun _ z => mem_image_of_mem _ z) (fun c j =>
      (freq_on S (shift L) (subset S H v) c).trans (m c j))
  refine ⟨b,a,?_⟩
  rw [pow_two]
  apply (mul_le_mul_of_nonneg_left t (num_zero C)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (capacity H S v L g h) (num_zero _)

end QIso.Energy

