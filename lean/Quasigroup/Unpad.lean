import Quasigroup.Padding
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A one-coordinate cancellation argument. Restrict to a graph missing
the sole nonzero preimage of the last-coordinate axis. -/
namespace QIso.Binary
open Function
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem avoid {z : V × K} (h : z ≠ 0) : ∃ L : V →ₗ[K] K, L z.1 ≠ z.2 := by
  by_cases hz : z.2 = 0
  · by_contra he
    push_neg at he
    exact h (Prod.ext ((Module.forall_dual_apply_eq_zero_iff K z.1).mp
      (fun L => (he L).trans hz)) hz)
  · exact ⟨0, Ne.symm hz⟩

theorem cancel_bit [Finite V] (f g : V → K) (A : (V × K) ≃ₗ[K] (V × K))
    (h : ∀ z, f z.1 = g (A z).1) : ∃ B, Carries f g B := by
  let z := A.symm (0,1)
  have hz : z ≠ 0 := by
    intro he
    have hw : (0,1) = (0:V × K) := (A.apply_symm_apply (0,1)).symm.trans
      ((congrArg A he).trans (map_zero A))
    exact one_ne_zero (congrArg Prod.snd hw)
  obtain ⟨L,hL⟩ := avoid hz
  let P := (LinearMap.fst K V K).comp (A.toLinearMap.comp ((LinearMap.id (M := V)).prod L))
  have hp : Injective P := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change (A (x,L x)).1 = 0 at hx
    rcases two (A (x,L x)).2 with h0 | h1
    · have he : A (x,L x) = 0 := Prod.ext hx h0
      exact congrArg Prod.fst ((map_eq_zero_iff A A.injective).mp he)
    · have he : A (x,L x) = (0,1) := Prod.ext hx h1
      have hx0 : (x,L x) = z := (A.eq_symm_apply).mpr he
      exact (hL (by rw [← hx0])).elim
  let B := LinearEquiv.ofBijective P ⟨hp, Finite.injective_iff_surjective.mp hp⟩
  exact ⟨B, fun x => h (x,L x)⟩

theorem unpad [Finite V] (f g : V → K) (A : Pad V ≃ₗ[K] Pad V)
    (h : ∀ z, f z.1.1 = g (A z).1.1) : ∃ B, Carries f g B := by
  obtain ⟨L,hL⟩ := cancel_bit (fun v : V × K => f v.1) (fun v => g v.1) A h
  exact cancel_bit f g L hL

def padLift (A : V ≃ₗ[K] V) : Pad V ≃ₗ[K] Pad V :=
  (A.prodCongr (LinearEquiv.refl K K)).prodCongr (LinearEquiv.refl K K)

variable [DecidableEq V]

theorem lift_carries {f g : V → K} {A : V ≃ₗ[K] V} (h : Carries f g A) :
    Carries (padded f) (padded g) (padLift A) := by
  intro z
  have he : padLift A z = 0 ↔ z = 0 := map_eq_zero_iff _ (padLift A).injective
  simp only [padded, he]
  exact congrArg (fun a => a + if z = 0 then 1 else 0) (h z.1.1)

theorem depuncture {f g : V → K} (h0 : f 0 = g 0) (A : Pad V ≃ₗ[K] Pad V)
    (h : ∀ x y, padded f x = padded f y ↔ padded g (A x) = padded g (A y)) :
    ∀ z, f z.1.1 = g (A z).1.1 := by
  intro z
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact h0
  have hφ := h z 0
  have hn : A z ≠ 0 := by simpa using hz
  rw [padded_off _ hz, padded_off _ hn, map_zero, padded_zero, padded_zero, h0] at hφ
  generalize f z.1.1 = a at *
  generalize g (A z).1.1 = b at *
  generalize g 0 + 1 = c at *
  exact (show ∀ a b c : K, (a = c ↔ b = c) → a = b by decide) a b c hφ

end QIso.Binary
