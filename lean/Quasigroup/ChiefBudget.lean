import Quasigroup.ChiefPrice

/-! Grow an abelian normal subgroup and decrease its centralizer.
The two order estimates telescope along any legal choices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u v w
variable {G : Type u} [Group G] {A B C J Z : Subgroup G}
    {β : ℕ}

theorem order_product [Finite G] (h : Disjoint A B) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊔ B : Subgroup G) := by
  let f : A × B → ↥(A ⊔ B) := fun x =>
    ⟨x.1.val*x.2.val,(A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) x.1.property)
      ((le_sup_right : B ≤ A ⊔ B) x.2.property)⟩
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have e : a.val*b.val = c.val*d.val := congrArg Subtype.val eq
    have g : c.val⁻¹*a.val = d.val*b.val⁻¹ :=
      inv_mul_eq_iff_eq_mul.mpr (by rw [←mul_assoc,←e,mul_inv_cancel_right])
    have k : c.val⁻¹*a.val ∈ A ⊓ B :=
      ⟨A.mul_mem (A.inv_mem c.property) a.property,
        by rw [g]; exact B.mul_mem d.property (B.inv_mem b.property)⟩
    rw [disjoint_iff.mp h,mem_bot,inv_mul_eq_one] at k
    obtain rfl : c = a := Subtype.ext k
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f inj

structure Paid (A : Subgroup G) (β : ℕ) : Prop where
  normal : A.Normal
  comm : A ≤ cent A
  charged : Nat.card G ≤ Nat.card (cent A) * Nat.card A ^ β

theorem Paid.empty (G : Type u) [Group G] (β : ℕ) : Paid (⊥ : Subgroup G) β := by
  have h : cent (⊥ : Subgroup G) = ⊤ := by
    apply top_unique
    intro g _
    exact mem_centralizer_iff.mpr fun y m => by rw [mem_bot.mp m,one_mul,mul_one]
  exact ⟨inferInstance,bot_le,by rw [h,card_top,card_bot,one_pow,mul_one]⟩

theorem Paid.add [Finite G] [IsSolvable G] (cost : Price G β) (p : Paid A β)
    (b : Socle.Atom B) (new : ¬ B ≤ A) (comm : B ≤ cent A) : Paid (A ⊔ B) β := by
  letI := p.normal
  letI := b.normal
  haveI : IsSolvable B := solvable_of_solvable_injective B.subtype_injective
  have self : B ≤ cent B := fun y m =>
    mem_centralizer_iff.mpr fun x a => (b.abelian x a y m).eq
  refine ⟨inferInstance,?_,?_⟩
  · rw [cent_sup]
    exact sup_le (le_inf p.comm (cent_flip comm)) (le_inf comm self)
  have d := order_product (b.disjoint p.normal new)
  calc
    _ ≤ _ := p.charged
    _ ≤ (Nat.card (cent A ⊓ cent B : Subgroup G) * Nat.card B ^ β) * Nat.card A ^ β :=
      Nat.mul_le_mul_right _ (cut_size _ b cost)
    _ = Nat.card (cent (A ⊔ B)) * (Nat.card B * Nat.card A) ^ β := by
      rw [cent_sup,mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [sup_comm]; exact d) _)

end QIso.Soluble.Linear
