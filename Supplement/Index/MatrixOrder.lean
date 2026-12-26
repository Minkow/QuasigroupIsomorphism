import Supplement.Index.Implementations

/-!
# Order bounds for automorphisms of classical quotients

Linear transformations implementing a quotient automorphism are
counted with all their nonzero scalar multiples. This absorbs the
cost of the field twist. In the polar case they are similitudes. Equality
of the multipliers forces the ratio to preserve the original pairing,
also for a marked form in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup Isometry Sesqui Outer
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
open Polar

variable [Finite V] [Finite K] {J : Subgroup (V ≃ₗ[K] V)}

theorem all_realized (r : Classical K V J) (hi : 11 ≤ finrank K V) :
    ∀ a, Realizes (⁅J,J⁆ : Subgroup _).subtype a := by
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  exact realizations r hi p

theorem matrix_order [Nontrivial V] (T : Subgroup (V ≃ₗ[K] V)) :
    Nat.card Kˣ * Nat.card (Matrices T) ≤ Nat.card K ^ (finrank K V ^ 2) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Finite (V →ₗ[K] V) := Module.finite_of_finite K
  choose f _ s using fun a : Matrices T => a.property
  have d := Nat.card_le_card_of_injective _
    (projective_matrices T f s)
  rwa [Nat.card_prod,Module.natCard_eq_pow_finrank (K := K) (V := V →ₗ[K] V),finrank_linearMap K K,←sq] at d

theorem linear_order [Nontrivial V] (T : Subgroup (V ≃ₗ[K] V)) (h : ∀ a, Realizes T.subtype a) :
    Nat.card (MulAut (T ⧸ center T)) ≤ 2 * Nat.card K ^ (finrank K V ^ 2) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := Implementer.finiteLinear K V
  exact (graph_cost _ h).trans (Nat.mul_le_mul_left _ ((field_units T).trans (matrix_order T)))

variable (O : Model K V) (hi : 11 ≤ finrank K V)
include hi

theorem similitudes :
    Nat.card (Matrices (Recognition.Derived O)) ≤ Nat.card K * Nat.card O.B.iso := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  letI := Implementer.finiteLinear K V
  let T := Recognition.Derived O
  choose f _ s using fun a : Matrices T => a.property
  choose c t using fun a => Implements.multiplier (s a) O.B
    ((Recognition.inside O).trans inf_le_left) (separated O hi)
  apply label_count O.B.iso f (matrices_inj _ _ s) c
  intro a b e
  have m : c b ≠ 0 := by
    obtain ⟨u,n⟩ := exists_ne (0 : V)
    obtain ⟨v,l⟩ := O.unit n
    intro z
    have k := t b ((f b).symm v) ((f b).symm u)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,l,z,zero_mul] at k
    exact one_ne_zero k
  intro v w
  apply mul_left_cancel₀ m
  rw [←t b,LinearEquiv.mul_apply,LinearEquiv.mul_apply]
  change O.B (f b ((f b).symm _)) (f b ((f b).symm _)) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,t,e]

theorem polar_order (r : Classical K V (fullGroup O)) :
    Nat.card (MulAut (Projectivization (fullGroup O))) ^ 2 ≤
      Nat.card K ^ (finrank K V * (finrank K V+1)+4) := by
  letI := Implementer.finiteLinear K V
  let T := Recognition.Derived O
  have d (a : MulAut (Projectivization (fullGroup O))) : Direct T.subtype a := by
    rcases all_realized r hi a with m|m
    · exact m
    have u := m.comp (dual_by_form O.B ((Recognition.inside O).trans inf_le_left))
    rwa [mul_one] at u
  have b := Nat.card_le_card_of_injective (fun a => (⟨a,d a⟩ : Straight T))
    (fun _ _ h => congrArg Subtype.val h)
  have h := Nat.pow_le_pow_left (b.trans ((field_cost T).trans
    (Nat.mul_le_mul_left _ (similitudes O hi)))) 2
  rw [mul_pow,mul_pow,←mul_assoc,←pow_add] at h
  rw [pow_add, mul_comm]
  exact h.trans (Nat.mul_le_mul_left _ (form_order O.B))

end QIso.Supplement.Index
