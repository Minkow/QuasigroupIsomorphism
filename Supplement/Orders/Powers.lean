import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Supplement.PolarModel.Center
import Supplement.LinearModel.Transport

/-!
# The order of a projective element

All scalar multiples of powers of a linear operator are evaluations
of polynomials of degree below the dimension. The powers of a lift
up to its projective order remain distinct even after multiplying by
each element of the center. No coprimality condition is required.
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
include faith lin d

theorem projective_element (t : G ⧸ center G) :
    orderOf t * Nat.card (center G) ≤ Nat.card V := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) t
  let π := QuotientGroup.mk' (center G)
  let I := Fin (orderOf (π g)) × center G
  let h (i : I) := i.2.val * g^i.1.val
  have proj (i : I) : π (h i) = (π g)^i.1.val := by
    have z : π i.2.val = 1 := (QuotientGroup.eq_one_iff _).mpr i.2.property
    rw [show h i = i.2.val * g^i.1.val from rfl,map_mul,z,one_mul,map_pow]
  have mono : Function.Injective h := by
    intro i j e
    have r := congrArg π e
    rw [proj,proj] at r
    have u : i.1 = j.1 := Fin.ext (pow_injOn_Iio_orderOf (x := π g) i.1.isLt j.1.isLt r)
    unfold h at e
    rw [u] at e
    exact Prod.ext u (Subtype.ext (mul_right_cancel e))
  let A := (LinearModel.linear ρ lin g).toLinearMap
  let j (i : I) := (LinearModel.linear ρ lin (h i)).toLinearMap
  have inj : Function.Injective j := fun _ _ e =>
    mono (faith (AddEquiv.ext (fun x => DFunLike.congr_fun e x)))
  have pow (n : ℕ) (x : V) : ρ (g^n) x = (A^n) x := by
    induction n with
    | zero => rw [pow_zero,map_one,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',map_mul,pow_succ']
      exact congrArg (ρ g) ih
  have b : Nat.card I ≤ Nat.card V := by
    apply multiples A j inj
    intro i
    obtain ⟨c,k⟩ := PolarModel.central_scalar d i.2.property
    refine ⟨c,i.1.val,LinearMap.ext fun x => ?_⟩
    change ρ (i.2.val * g^i.1.val) x = c • (A^i.1.val) x
    rw [map_mul,←pow]
    exact k _
  unfold I at b
  rwa [Nat.card_prod,Nat.card_fin] at b

end Orders
end QIso.Supplement
