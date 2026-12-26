import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Supplement.PolarModel.Center
import Supplement.LinearModel.Transport

/-!
# The order of a projective element

All scalar multiples of powers of a linear operator are evaluations
of polynomials of degree below the dimension. The powers of a lift
up to its projective order remain distinct even after multiplying by
each nonzero scalar. No coprimality condition is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Polynomial
variable {G D V : Type v} [Group G] [Field D] [AddCommGroup V] [Module D V] [Finite V]
  [Finite D] {ρ : G →* AddAut V}

namespace Orders

theorem multiples {I : Type*} (A : Module.End D V) (j : I → Module.End D V)
    (inj : Function.Injective j) (shape : ∀ i, ∃ (c : D) (n : ℕ), j i = c • A^n) :
    Nat.card I ≤ Nat.card V := by
  letI : FiniteDimensional D V := Module.Finite.of_finite
  let d := finrank D V
  let P := degreeLT D d
  let E (p : P) := aeval A p.val
  have key (i : I) : ∃ p : P, E p = j i := by
    obtain ⟨c,n,r⟩ := shape i
    have a : (X ^ n %ₘ A.charpoly) ∈ P := by
      have t := degree_modByMonic_lt (X ^ n) A.charpoly_monic
      rw [degree_eq_natDegree A.charpoly_monic.ne_zero,A.charpoly_natDegree] at t
      exact mem_degreeLT.mpr t
    refine ⟨c • (⟨_,a⟩ : P),?_⟩
    change aeval A (c • (X ^ n %ₘ A.charpoly)) = j i
    rw [map_smul,r,←A.pow_eq_aeval_mod_charpoly]
  choose f hf using key
  let e := degreeLTEquiv D d
  have m : Function.Injective f :=
    fun i k s => inj ((hf i).symm.trans ((congrArg E s).trans (hf k)))
  have t := Nat.card_le_card_of_injective _ (e.injective.comp m)
  rw [Nat.card_fun,Nat.card_fin] at t
  rwa [Module.natCard_eq_pow_finrank (K := D) (V := V)]

variable [Nontrivial V] (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
include faith

omit [Finite V] in
include d in
theorem center_units : Nat.card (center G) ≤ Nat.card Dˣ := by
  choose c h using fun z : center G => PolarModel.central_scalar d z.property
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have u (z : center G) : c z ≠ 0 := by
    intro e
    have t := h z x
    rw [e,zero_smul] at t
    exact n ((ρ z.val).injective (t.trans (map_zero _).symm))
  apply Nat.card_le_card_of_injective (fun z => Units.mk0 (c z) (u z))
  intro z w e
  have eq : c z = c w := congrArg Units.val e
  exact Subtype.ext (faith (AddEquiv.ext fun y => by rw [h,h,eq]))

include lin

omit [Finite V] [Finite D] [Nontrivial V] in
theorem central {g : G} {c : D} (s : ∀ x, ρ g x = c • x) : g ∈ center G := by
  apply mem_center_iff.mpr
  intro a
  apply faith
  rw [map_mul,map_mul]
  exact AddEquiv.ext fun x => (congrArg (ρ a) (s x)).trans ((lin a c x).trans (s _).symm)

omit [Finite V] [Finite D] [Nontrivial V] in
theorem proportional {a b : G} {c e : Dˣ} (s : ∀ x, c.val • ρ a x = e.val • ρ b x) :
    QuotientGroup.mk' (center G) a = QuotientGroup.mk' (center G) b := by
  apply QuotientGroup.eq.mpr
  apply central faith lin (c := e.val⁻¹ * c.val)
  intro x
  change ρ (a⁻¹ * b) x = _
  apply (ρ a).injective
  change (ρ a * ρ (a⁻¹ * b)) x = _
  rw [←map_mul,mul_inv_cancel_left,lin,mul_smul,s,inv_smul_smul₀ e.ne_zero]

theorem scalar_powers (t : G ⧸ center G) :
    orderOf t * Nat.card Dˣ ≤ Nat.card V := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) t
  let π := QuotientGroup.mk' (center G)
  let I := Fin (orderOf (π g)) × Dˣ
  let A := (LinearModel.linear ρ lin g).toLinearMap
  let j (i : I) : End D V := i.2.val • A^i.1.val
  have pow (n : ℕ) (x : V) : ρ (g^n) x = (A^n) x := by
    induction n with
    | zero => rw [pow_zero,map_one,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',map_mul,pow_succ']
      exact congrArg (ρ g) ih
  have inj : Function.Injective j := by
    intro i k h
    have s (x : V) : i.2.val • ρ (g^i.1.val) x = k.2.val • ρ (g^k.1.val) x := by
      rw [pow,pow]
      exact DFunLike.congr_fun h x
    have a : π (g^i.1.val) = π (g^k.1.val) := proportional faith lin s
    rw [map_pow,map_pow] at a
    have e : i.1 = k.1 := Fin.ext (pow_injOn_Iio_orderOf (x := π g) i.1.isLt k.1.isLt a)
    obtain ⟨x,n⟩ := exists_ne (0 : V)
    have m : ρ (g^k.1.val) x ≠ 0 := fun t => n ((ρ _).injective (t.trans (map_zero _).symm))
    refine Prod.ext e (Units.ext (smul_left_injective D m ?_))
    have p := s x
    rwa [e] at p
  have b := multiples A j inj (fun i => ⟨i.2.val,i.1.val,rfl⟩)
  unfold I at b
  rwa [Nat.card_prod,Nat.card_fin] at b

include d in
theorem projective_element (t : G ⧸ center G) :
    orderOf t * Nat.card (center G) ≤ Nat.card V :=
  (Nat.mul_le_mul_left _ (center_units faith d)).trans (scalar_powers faith lin t)

end Orders
end QIso.Supplement
