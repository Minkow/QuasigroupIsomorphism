import Quasigroup.ThreeCoordinates

/-! Integer formulation of the special linear support theorem.
The number of retained coordinates is at least n - 24*r. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Module LinearMap
open Matrix (SpecialLinearGroup)
universe u v w t
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P : Subgroup (SpecialLinearGroup N K)}

open BlockTest.Standard

def backLinear {M : Type t} (K : Type u) [Field K] (e : M ≃ N) :
    (M → K) ≃ₗ[K] (N → K) where
  __ := back K e
  map_smul' _ _ := rfl

theorem relabel_act {M : Type t} [Fintype M] [DecidableEq M] (e : M ≃ N)
    (g : SpecialLinearGroup N K) (x : M → K) :
    g.val *ᵥ backLinear K e x = backLinear K e ((reindex K e g).val *ᵥ x) := by
  change g.val *ᵥ (x ∘ e.symm) = (g.val.submatrix e e *ᵥ x) ∘ e.symm
  rw [Matrix.submatrix_mulVec_equiv]
  funext i
  simp

theorem same_index {M : Type t} [Fintype M] [DecidableEq M] (e : M ≃ N) :
    (P.map (reindex K e).toMonoidHom).index = P.index :=
  P.index_map_equiv (reindex K e)

def Block.relabel {M : Type t} [Fintype M] [DecidableEq M] (e : M ≃ N)
    (B : Block (P.map (reindex K e).toMonoidHom)) : Block P where
  M := B.M
  s := B.s
  e := B.e.trans (backLinear K e)
  full := by
    intro g
    obtain ⟨a,⟨h,mem,rfl⟩,k⟩ := B.full g
    refine ⟨h,mem,fun v w => ?_⟩
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,relabel_act]
    exact congrArg (backLinear K e) (k v w)

local instance : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a = b)

abbrev parts (n : ℕ) (i : Fin 3) := Fin (n/3 + if i.val = 0 then n%3 else 0)

theorem triple_count (n : ℕ) : Fintype.card (Sigma (parts n)) = n := by
  rw [Fintype.card_sigma,Fin.sum_univ_three]
  simp [parts]
  omega

theorem small_index (p : ℕ) [Fact p.Prime] [CharP K p] [Finite K]
    (P : Subgroup (SpecialLinearGroup N K)) (r : ℕ)
    (big : 8*r < Fintype.card N / 3)
    (cost : P.index^2 < Nat.card K ^ (Fintype.card N / 3 * (r+1))) :
    ∃ B : Block P, B.s ≤ 24*r := by
  let m := Fintype.card N
  let e : Sigma (parts m) ≃ N := Fintype.equivOfCardEq (triple_count m)
  have size (i : Fin 3) : m / 3 ≤ Fintype.card (parts m i) := by
    unfold parts
    rw [Fintype.card_fin]
    exact Nat.le_add_right _ _
  obtain ⟨B,h⟩ := three_coordinates p (P.map (reindex K e).toMonoidHom)
    (r := r) (fun i => big.trans_le (size i)) (fun i => by
      rw [same_index]
      exact cost.trans_le (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul_right _ (size i))))
  exact ⟨B.relabel e,h⟩

end QIso.SmallIndex
