import Supplement.Recognition.PointAction

/-!
# An upper bound for the number of frames in translates of a subspace

A frame in a translate is specified by a left coset and a frame in
the original space. The stabilizing subgroup may be nonnormal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

theorem index_rigid {G : Type u} [Group G] [Finite G] {A B : Subgroup G}
    (l : A ≤ B) (d : A.index ≤ B.index) : A = B := by
  apply Subgroup.eq_of_le_of_card_ge l
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A.index by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos)
  exact (Nat.mul_le_mul_right _ d).trans (by rw [B.index_mul_card,A.index_mul_card])

variable {T : Subgroup (V ≃ₗ[K] V)} {A : Subgroup T} {U : Submodule K V}
  [Finite V]

theorem orbit_bound {I : Type u} {k : ℕ} (s : Preserves A U) (f : I → T)
    (x : Fin k → V) (m : ∀ j, x j ∈ U)
    (i : ∀ a b, (∀ j, (f a).val (x j) = (f b).val (x j)) → a = b) :
    Nat.card I ≤ A.index * Nat.card K ^ (finrank K U * k) := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K U := Module.Finite.of_finite
  let c (a : I) : T ⧸ A := f a
  let h (a : I) : T := (c a).out⁻¹ * f a
  have t (a : I) : h a ∈ A := QuotientGroup.eq.mp (QuotientGroup.out_eq' (c a))
  let label (a : I) : (T ⧸ A) × (Fin k → U) :=
    (c a,fun j => ⟨(h a).val (x j),s _ (t a) _ (m j)⟩)
  have inj : Function.Injective label := by
    intro a b e
    have q : c a = c b := congrArg Prod.fst e
    apply i
    intro j
    have z : (c a).out.val.symm ((f a).val (x j)) =
        (c b).out.val.symm ((f b).val (x j)) :=
      congrArg (fun l => (l.2 j).val) e
    rw [q] at z
    exact (c b).out.val.symm.injective z
  have b := Nat.card_le_card_of_injective label inj
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K := K) (V := U),
    ←pow_mul,←Subgroup.index_eq_card] at b
  exact b

omit [Finite V] in
theorem larger {L : Submodule K V} (e : L ≤ U) (d : finrank K L < finrank K U) :
    ∃ x ∈ U, x ∉ L := by
  have t : L < U := lt_of_le_of_ne e (fun h => d.ne (congrArg (fun A : Submodule K V => finrank K A) h))
  exact SetLike.exists_of_lt t

theorem too_many [Finite K] {a b r n e : ℕ} (p : 0 < a) (d : r*n < e)
    (h : a * Nat.card K ^ e ≤ b * Nat.card K ^ (r*n)) : a < b := by
  by_contra! k
  have t := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (Finite.one_lt_card (α := K)) d) p
  exact t.not_ge (h.trans (Nat.mul_le_mul_right _ k))

end QIso.Supplement.Recognition
