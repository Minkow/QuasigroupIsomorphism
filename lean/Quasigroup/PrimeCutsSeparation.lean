import Quasigroup.PrimeCutsAssembly
import Quasigroup.PrimeCutsSeries

/-! A small-index restriction with an explicit normal series, its compatible direct-product quotient and a prime set for the discarded kernel. Original vector and group sizes have separate parameters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

def length (b : ℕ) := Cover.Local.lengthCap (Fintype.card (rows D B) * Corners.classCap b)

variable [Finite G] {D}

theorem separate (facts : ClassicalFacts.{u,u,u} c) (law : Multipliers.{u})
    (vol : volume D ≤ 2^a) (e : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (size : Nat.card G ≤ 2^q) (v : a ≤ q)
    (r : 43 ≤ l) (k : cutoff c a ≤ l^2)
    (w : q^8 < 2^((l-14)/2)) (ratio : q*10 ≤ ((l-10)/8)^2*b) :
    ∃ B : ∀ i, (D i).Answer l,
      (joint (board D B)).index ≤ 2^((costLog a + (l+6))*a) ∧
      Function.Surjective (map D B) ∧ IsSolvable (map D B).ker ∧
      (map D B).ker.map (joint (board D B)).subtype = kernel D ∧
      l * Fintype.card (rows D B) ≤ a ∧
      (∏ i, (D i).p ^ (∑ j, ((B i).A.T j).degree)) ^ l ≤ 2^a ∧
      (∏ i, (D i).p ^ (∑ j, ((B i).A.T j).degree * ((B i).U j).A.width)) ≤ 2^a ∧
      Nonempty (Series (map D B) q (length D B b) (primes D)) := by
  have u := lt_of_le_of_lt (Nat.pow_le_pow_left v 8) w
  obtain ⟨B,h,m,core_eq,_,_,n,z,t⟩ := together facts vol e r k u old
  have s := endpoint B vol e old size v law r w ratio
  refine ⟨B,m,?_,?_,flat_exact _ _ core_eq,?_,z,t,⟨of_endpoint s⟩⟩
  · exact flat_sur (J := row D B) (C := component D B) (board D B) h.onto
  · exact flat_soluble (J := row D B) (C := component D B) (board D B) h
  rw [flat_order]
  exact n

omit [Finite G] in
theorem work :
    9^length D B b ≤ 81*(Fintype.card (rows D B) * Corners.classCap b + 1)^4 :=
  Cover.Local.ceiling _

end QIso.PrimeCuts

