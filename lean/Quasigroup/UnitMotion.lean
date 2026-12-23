import Quasigroup.InvariantRetraction
import Quasigroup.MoveEntry

/-! Left and right multiplication by field units. In particular
orders used to divide in the two means are always prime to p. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

variable {p : ℕ} [Fact p.Prime]

theorem good_units (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Finite K] [CharP K p] :
    ¬ p ∣ Nat.card Kˣ := by
  have a : (Nat.card K : K) = 0 := by
    letI := CharP.addOrderOf_one K
    exact (CharP.cast_eq_zero_iff K (addOrderOf (1:K)) _).mpr (addOrderOf_dvd_natCard _)
  have b := (CharP.cast_eq_zero_iff K p _).mp a
  rw [Nat.card_units]
  intro h
  have t := (Nat.dvd_add_iff_right h).mpr
    (show p ∣ (Nat.card K-1)+1 by rwa [Nat.sub_add_cancel Nat.card_pos])
  exact (Fact.out : p.Prime).not_dvd_one t

theorem good_pair (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Finite K] [CharP K p] :
    ¬ p ∣ Nat.card (Kˣ × Kˣ) := by
  rw [Nat.card_prod,(Fact.out : p.Prime).dvd_mul]
  exact not_or.mpr ⟨good_units p K,good_units p K⟩

variable (ρ)
def both : Motion (Kˣ × Kˣ) E where
  move g := (AddMonoidHom.mulRight (ρ (↑g.2⁻¹ : K))).comp (AddMonoidHom.mulLeft (ρ g.1))
  one x := by
    change ρ (↑(1:Kˣ)) * x * ρ (↑(1:Kˣ)⁻¹) = x
    rw [inv_one,Units.val_one,map_one,one_mul,mul_one]
  mul g h x := by
    change ρ (↑(g.1*h.1)) * x * ρ (↑(g.2*h.2)⁻¹) =
      ρ g.1 * (ρ h.1 * x * ρ (↑h.2⁻¹)) * ρ (↑g.2⁻¹)
    simp only [mul_inv_rev,Units.val_mul,map_mul,mul_assoc]

def conjugate : Motion Kˣ E where
  move g := (both ρ).move (g,g)
  one := (both ρ).one
  mul g h := (both ρ).mul (g,g) (h,h)

theorem conjugate_eq (g : Kˣ) (x : E) :
    (conjugate ρ).move g x = ρ g * x * ρ (↑g⁻¹) := rfl

theorem both_left (g : Kˣ) (x : E) :
    (both ρ).move (g,1) x = ρ g * x := by
  change ρ g * x * ρ (↑(1:Kˣ)⁻¹) = _
  rw [inv_one,Units.val_one,map_one,mul_one]

theorem both_right (g : Kˣ) (x : E) :
    (both ρ).move (1,g⁻¹) x = x * ρ g := by
  change ρ (↑(1:Kˣ)) * x * ρ (↑(g⁻¹)⁻¹) = _
  rw [inv_inv,Units.val_one,map_one,one_mul]

end QIso.Coefficient
