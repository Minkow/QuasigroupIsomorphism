import Quasigroup.AxisScreenLift
import Quasigroup.SlotProduct

/-! The answer group acts on the names by inverse pullback. No multiplicative choice of representatives is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Glue Glue.Active Gluing Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [DecidableEq I] [DecidableEq J] (d₀ : ℕ) {d a h : ℕ}

def action : MulAction (U.answer S d₀) I where
  smul g := S.back (U.choose S d₀ g⁻¹)
  one_smul i := by
    change S.back (U.choose S d₀ (1 : U.answer S d₀)⁻¹) i = i
    rw [Slots.back_eq (h := 1) (by rw [U.chosen,inv_one,map_one]; rfl),S.id]; rfl
  mul_smul g f i := by
    change S.back (U.choose S d₀ (g*f)⁻¹) i =
      S.back (U.choose S d₀ g⁻¹) (S.back (U.choose S d₀ f⁻¹) i)
    have e : π (U.choose S d₀ (g*f)⁻¹) = π (U.choose S d₀ f⁻¹ * U.choose S d₀ g⁻¹) := by
      rw [map_mul,U.chosen,U.chosen,U.chosen,mul_inv_rev]; rfl
    rw [Slots.back_eq e,S.mul]; rfl

def site (i : I) : Subgroup (U.answer S d₀) := by
  letI := action U S d₀
  exact MulAction.stabilizer _ i

theorem degree [Finite I] (i : I) : (site U S d₀ i).index ≤ Nat.card I := by
  letI := action U S d₀
  rw [site,Subgroup.index_eq_card,← Nat.card_congr
    (MulAction.orbitEquivQuotientStabilizer (U.answer S d₀) i)]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem stays (i : I) : S.Stays i ((U.answer S d₀).subtype.comp (site U S d₀ i).subtype) := by
  letI := action U S d₀
  intro g
  refine ⟨U.choose S d₀ g.val,U.chosen S d₀ g.val,?_⟩
  have m : g.val⁻¹ ∈ site U S d₀ i := (site U S d₀ i).inv_mem g.property
  change S.back (U.choose S d₀ g.val⁻¹⁻¹) i = i at m
  rwa [inv_inv] at m

end QIso.AxisScreen

