import Supplement.Recognition.ExtensionOrbit
import Supplement.Recognition.OrbitBound
import Supplement.FullDegree.Levels

/-!
# The cost of adjoining one singular direction

If W lies in the totally singular U, correcting a vector in the
perpendicular of W along U gives a lower bound on the larger orbit.
The factor counting choices inside U cancels exactly.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Isometry Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W : Submodule K V} {x y : V}

theorem cancel_sizes {q r j n a b : ℕ} (p : 0 < q) (small : 2*r ≤ n) (d : j < r)
    (upper : a + q^j ≤ q^r) (lower : q^(n-j) ≤ q^(n-r) + b*q) :
    a * q^(n-r-j-1) ≤ b := by
  let k := n-r-j-1
  rw [show n-j = r+(k+1) by unfold k; omega,show n-r = j+(k+1) by unfold k; omega,
    pow_add q r,pow_add q j] at lower
  have h := (Nat.mul_le_mul_right (q^(k+1)) upper).trans lower
  rw [Nat.add_mul,Nat.add_comm (a*_)] at h
  have e := Nat.le_of_add_le_add_left h
  rw [pow_succ,←mul_assoc] at e
  exact Nat.le_of_mul_le_mul_right e p

variable [Finite V] [Finite K] (hi : 9 ≤ finrank K V)
  {A : Subgroup (Derived O)}

omit [Finite K] in
theorem dimension_lt (l : W ≤ U) (m : x ∈ U) (n : x ∉ W) : finrank K W < finrank K U := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge l (fun e => n (e m)))

include hi

theorem big_orbit (s : Totally O U) (l : W ≤ U) (d : finrank K W ≤ 2)
    (m : x ∈ U) (n : x ∉ W) :
    Nat.card (perp O.B W) ≤ Nat.card (perp O.B U) +
      Nat.card (images (fixing (Derived O) W) x) * Nat.card K := by
  have orth : U ≤ perp O.B W := fun v h y e => s.1 v h _ (l e)
  apply FullDegree.slice s x orth
  intro y hy o b q
  have k : y ∉ W := fun e => o (s.1 _ (l e))
  have p : Extends O W x := ⟨n,s.singular m,orth m⟩
  have r : Extends O W y := ⟨k,⟨b.trans p.good.1,q.trans p.good.2⟩,hy⟩
  obtain ⟨g,h,e⟩ := move_extension hi d p r
  exact ⟨⟨g,h⟩,e⟩

theorem index_step (a : Preserves A U) (s : Totally O U) (l : W ≤ U)
    (d : finrank K W ≤ 2) (m : x ∈ U) (n : x ∉ W) :
    A.relIndex (fixing (Derived O) (W ⊔ K ∙ x)) *
      Nat.card K ^ (finrank K V - finrank K U - finrank K W - 1) ≤
        A.relIndex (fixing (Derived O) W) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have p := restricted a l m n
  have q := big_orbit hi s l d m n
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W),
    Module.natCard_eq_pow_finrank (K := K) (V := U)] at p
  have dim (D : Submodule K V) : Nat.card (perp O.B D) =
      Nat.card K ^ (finrank K V - finrank K D) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := perp O.B D),
      codimension O.B D |>.symm,Nat.add_sub_cancel_left]
  rw [dim,dim] at q
  have b := cancel_sizes Nat.card_pos s.small (dimension_lt l m n) p q
  let B := A ⊓ fixing (Derived O) W
  haveI : Nonempty (images B x) := ⟨⟨x,⟨1,rfl⟩⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card (images B x) from Nat.card_pos)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ b).trans_eq (fixing_index A W x)

end QIso.Supplement.Recognition
