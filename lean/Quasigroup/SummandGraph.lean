import Quasigroup.EnergyDependence
import Quasigroup.EnergyPopular

/-! A direct injection from parallelograms to a first-coordinate energy quadruple and three unrestricted remainders. This avoids a product identity for energy. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Summands
open Finset Energy Fourier
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A B : Finset X) (f : X → X) (P : X → Prop)
  (v : ∀ x, P x → f x ∈ A ∧ x-f x ∈ B)

include v
theorem triples :
    (univ.filter (para f P)).card ≤ addEnergy A A * B.card^3 := by
  let quad := ((A ×ˢ A) ×ˢ A ×ˢ A).filter (fun z => z.1.1 + z.2.1 = z.1.2 + z.2.2)
  let rest := B ×ˢ B ×ˢ B
  let send (z : X × X × X) :=
    (((f z.1, f z.2.1), (f (z.2.1+z.2.2-z.1), f z.2.2)),
      (z.1-f z.1,z.2.1-f z.2.1,z.2.2-f z.2.2))
  let read (u : ((X × X) × X × X) × X × X × X) :=
    (u.2.1+u.1.1.1, u.2.2.1+u.1.1.2, u.2.2.2+u.1.2.2)
  have y : Function.LeftInverse read send := by
    rintro ⟨x,z,b⟩
    simp [send,read]
  have w : (univ.filter (para f P)).card ≤ (quad ×ˢ rest).card := by
    apply card_le_card_of_injOn send _ y.injective.injOn
    rintro ⟨x,z,b⟩ u
    obtain ⟨j,k,m,n,q⟩ := (mem_filter.mp u).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨(v _ j).1,(v _ k).1⟩,mem_product.mpr ⟨(v _ n).1,(v _ m).1⟩⟩,q⟩,
      mem_product.mpr ⟨(v _ j).2,mem_product.mpr ⟨(v _ k).2,(v _ m).2⟩⟩⟩
  rw [card_product,show quad.card = addEnergy A A by rfl,show rest.card = B.card^3 by
    unfold rest; rw [card_product,card_product]; ring] at w
  exact w

theorem density_le :
    density (para f P)*(Fintype.card X:ℝ)^3 ≤ power A*num B^3 := by
  rw [density_card,Fintype.card_prod,Fintype.card_prod,← mul_assoc,← pow_two,← pow_succ,
    Nat.cast_pow,div_mul_cancel₀ _ (by exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  unfold power num
  exact_mod_cast triples A B f P v

end QIso.Summands

