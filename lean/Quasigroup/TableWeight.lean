import Quasigroup.AboveSocle

/-!
# The weight bound for an arbitrary faithful group of table automorphisms

There are two explicit external inputs, the elementary abelian action
estimate and Schreier's theorem. The former already controls the factor
permutation by its action on a binary coordinate space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Coordinate Equiv
universe u
variable {I G α : Type u} [Group G] {c : ℝ}

abbrev BitSpace (I : Type u) := I → Multiplicative (ZMod 2)

def binaryAction (I : Type u) : Perm I →* MulAut (BitSpace I) where
  toFun e := MulEquiv.arrowCongr e (MulEquiv.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem binary_faithful : Function.Injective (binaryAction I) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (eq_bot_iff_forall _).mpr
  intro σ h
  apply Equiv.ext
  intro i
  obtain ⟨a,ha⟩ := exists_ne (1 : Multiplicative (ZMod 2))
  let x : BitSpace I := fun j => if i = j then a else 1
  have e := congrFun (DFunLike.congr_fun (MonoidHom.mem_ker.mp h) x) (σ i)
  change x (σ⁻¹ (σ i)) = x (σ i) at e
  rw [Perm.inv_apply_self] at e
  change σ i = i
  by_contra ne
  exact ha (by simpa [x,Ne.symm ne] using e)

theorem ElementaryBound.permutation (linear : ElementaryBound.{u} c) :
    PermutationBound.{u} c := by
  intro I f J
  let ρ := (binaryAction I).comp J.subtype
  have hi : Function.Injective ρ := binary_faithful.comp J.subtype_injective
  have sq : ∀ x : BitSpace I, x^2 = 1 := by
    intro x
    funext i
    rw [Pi.pow_apply]
    exact (by decide : ∀ y : Multiplicative (ZMod 2), y^2 = 1) (x i)
  have h := linear (BitSpace I) 2 Nat.prime_two mul_comm sq ρ.range
  have hc : Nat.card (BitSpace I) = 2^Fintype.card I := by
    rw [BitSpace,Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_multiplicative,
      ZMod.card,Nat.card_eq_fintype_card]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),mul_one] at h
  exact (le_of_eq (omegaWeight.congr (MonoidHom.ofInjective hi))).trans h

theorem pullback_weight [Finite G] [Fintype α] [Nonempty α] (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g))
    {H : Type u} [Group H] [Finite H] (π : G →* H) (onto : Function.Surjective π)
    [IsSolvable π.ker] (h : Reduced H) (linear : IndexBound.{u} c) (hc : 0 ≤ c) :
    omegaSum (socle H) ≤ (8*c+16)*Real.logb 2 (Fintype.card α) := by
  obtain ⟨K,q,hq,sol⟩ := preimage_product π onto (socle H).subtype (socle H).subtype_injective
  let f := h.product.toMonoidHom.comp q
  have onto' : Function.Surjective f := h.product.surjective.comp hq
  have eq : f.ker = q.ker := by
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact h.product.map_eq_one_iff
  haveI : IsSolvable f.ker := eq.symm ▸ sol
  have b := product_weight P (ρ.comp K.subtype) (faithful.comp K.subtype_injective)
    (fun x => acts x.val) f onto' nonab linear hc
  rwa [omega_extension q hq,omega_soluble q.ker,zero_add] at b

/-- §8 for all finite acting groups. The constant is uniform over the
table, its order and the presenting subgroup. -/
theorem weight_of_index {k : ℝ} (perm : PermutationBound.{u} k) (hk : 0 ≤ k)
    [Finite G] [Fintype α] [Nonempty α] (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g))
    (linear : IndexBound.{u} c) (hc : 0 ≤ c) (schreier : Schreier.{u}) :
    omegaSum G ≤ (1+k)*(8*c+16)*Real.logb 2 (Fintype.card α) := by
  obtain ⟨H,g,fin,π,onto,sol,h⟩ := reduced_quotient G
  have b := pullback_weight P ρ faithful acts π onto h linear hc
  rw [omega_extension π onto,omega_soluble π.ker,zero_add,mul_assoc]
  exact (h.mass hk schreier perm).trans
    (mul_le_mul_of_nonneg_left b (by positivity))

theorem table_weight [Finite G] [Fintype α] [Nonempty α] (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g))
    (linear : ElementaryBound.{u} c) (hc : 0 ≤ c) (schreier : Schreier.{u}) :
    omegaSum G ≤ (1+c)*(8*c+16)*Real.logb 2 (Fintype.card α) :=
  weight_of_index linear.permutation hc P ρ faithful acts linear.index hc schreier

/-- The full alternating degree estimate for linear groups is a consequence
of the table estimate. The latter needs only the weaker log-index estimate. -/
theorem elementary_of_index {k : ℝ} (perm : PermutationBound.{u} k) (hk : 0 ≤ k)
    (linear : IndexBound.{u} c) (hc : 0 ≤ c) (schreier : Schreier.{u}) :
    ElementaryBound.{u} ((1+k)*(8*c+16)) := by
  intro E g fin p _ _ _ H
  letI := Fintype.ofFinite E
  let P : Table E := ⟨(·*·),fun x => (Equiv.mulLeft x).bijective,
    fun y => (Equiv.mulRight y).bijective⟩
  let ρ : H →* Perm E := {
    toFun x := x.val.toEquiv
    map_one' := rfl
    map_mul' _ _ := rfl
  }
  have inj : Function.Injective ρ := fun _ _ e => Subtype.ext
    (MulEquiv.ext fun y => DFunLike.congr_fun e y)
  rw [Nat.card_eq_fintype_card]
  exact weight_of_index perm hk P ρ inj (fun f => map_mul f.val) linear hc schreier

end QIso.Factors
