import Quasigroup.LinearSupport

/-! A supported special linear block of dimension at least three survives
restriction to any subgroup containing all the ambient commutators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open BlockTest Finset
open Matrix (SpecialLinearGroup)
universe u v w
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P Q : Subgroup (SpecialLinearGroup N K)}

theorem another (big : 3 ≤ Fintype.card N) {i j : N} (h : i ≠ j) :
    ∃ k : N, i ≠ k ∧ k ≠ j := by
  have c : ({i,j} : Finset N).card < (univ : Finset N).card := by
    rw [card_pair h,card_univ]
    exact big
  obtain ⟨k,_,n⟩ := exists_mem_notMem_of_card_lt_card c
  exact ⟨k,fun e => n (e ▸ mem_insert_self _ _),fun e => n (by rw [e]; simp)⟩

theorem all_commutators (big : 3 ≤ Fintype.card N)
    (comm : ∀ a b : SpecialLinearGroup N K, ⁅a,b⁆ ∈ P) : P = ⊤ := by
  apply generated
  intro i j ne x
  obtain ⟨k,ik,kj⟩ := another big ne
  have e := comm (move K ik x) (move K kj 1)
  rw [across ne ik kj, mul_one] at e
  exact e

namespace Block
variable (B : Block Q)

def includeOne (g : SpecialLinearGroup B.M K) := (B.full g).choose

theorem include_mem (g : SpecialLinearGroup B.M K) : B.includeOne g ∈ Q :=
  (B.full g).choose_spec.1

theorem include_act (g : SpecialLinearGroup B.M K) (x y) :
    (B.includeOne g).val *ᵥ B.e (x,y) = B.e (g.val *ᵥ x,y) :=
  (B.full g).choose_spec.2 _ _

theorem same {a b : SpecialLinearGroup N K}
    (h : ∀ x y, a.val *ᵥ B.e (x,y) = b.val *ᵥ B.e (x,y)) : a = b := by
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := B.e.surjective v
  exact h x y

def inclusion : SpecialLinearGroup B.M K →* SpecialLinearGroup N K where
  toFun := B.includeOne
  map_one' := by
    apply B.same
    intro x y
    rw [B.include_act,SpecialLinearGroup.coe_one,SpecialLinearGroup.coe_one,
      Matrix.one_mulVec,Matrix.one_mulVec]
  map_mul' g h := by
    apply B.same
    intro x y
    rw [B.include_act,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,
      ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,B.include_act,B.include_act]

def descend (big : 3 ≤ Fintype.card B.M)
    (comm : ∀ a ∈ Q, ∀ b ∈ Q, ⁅a,b⁆ ∈ P) : Block P where
  M := B.M
  s := B.s
  e := B.e
  full := by
    have e : P.comap B.inclusion = ⊤ := by
      apply all_commutators big
      intro a b
      change B.inclusion ⁅a,b⁆ ∈ P
      rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
      exact comm _ (B.include_mem a) _ (B.include_mem b)
    intro g
    refine ⟨_,show g ∈ P.comap B.inclusion from ?_,B.include_act g⟩
    rw [e]
    exact Subgroup.mem_top _

end Block

theorem smaller [Finite K] {b : ℝ} (nonneg : 0 ≤ b) (large : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) Q.index ≤ b*Fintype.card N)
    (comm : ∀ a ∈ Q, ∀ c ∈ Q, ⁅a,c⁆ ∈ P) :
    ∃ B : Block P, (B.s : ℝ) ≤ 168*b := by
  obtain ⟨B,h⟩ := linear_support Q nonneg large idx
  have d : (3:ℝ) ≤ Fintype.card B.M := by
    have eq := congrArg Nat.cast (α := ℕ) (β := ℝ) B.dimension
    push_cast at eq
    linarith
  exact ⟨B.descend (by exact_mod_cast d) comm,h⟩

end QIso.SmallIndex
