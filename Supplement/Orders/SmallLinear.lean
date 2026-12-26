import Supplement.Orders.Criterion
import Supplement.LinearPair.Quotients

/-!
# Small special linear sources in the representation bound

A projective element of order at least (q−1)/2 suffices for any
quotient of order at most q^18. This accounts for all remaining
special linear sources without identifying a cover in low rank.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open _root_.Matrix (SpecialLinearGroup)

theorem OrderTest.long {T : Type v} [Group T] [Finite T] {q : ℕ}
    (cost : Nat.card T ≤ q^18) (large : ∃ t : T, q-1 ≤ 2 * orderOf t) :
    OrderTest T := by
  by_cases h : q ≤ 2^37
  · left
    have a := Nat.pow_le_pow_left h 18
    have test {r s k : ℕ} (v : Nat.card T ≤ (2^r)^s) (l : r*s ≤ k) : Nat.card T ≤ 2^k := by
      rw [←pow_mul] at v
      exact v.trans (Nat.pow_le_pow_right (by decide) l)
    exact test (cost.trans a) (by decide)
  obtain ⟨t,b⟩ := large
  have big : 4^18 ≤ orderOf t := by omega
  have up : q ≤ 4 * orderOf t := by omega
  refine Or.inr ⟨t,cost.trans ((Nat.pow_le_pow_left up _).trans ?_)⟩
  rw [mul_pow,pow_succ' (orderOf t) 18]
  exact Nat.mul_le_mul_right _ big

theorem OrderTest.linear {T K : Type v} [Group T] [Finite T] [Nontrivial T]
    [Field K] [Finite K] {n : ℕ} (d : n ≤ 4)
    (π : SpecialLinearGroup (Fin n) K →* T) (onto : Function.Surjective π) :
    OrderTest T := by
  have p : π.ker ≠ ⊤ := by
    obtain ⟨t,m⟩ := exists_ne (1 : T)
    obtain ⟨g,rfl⟩ := onto t
    exact fun h => m (MonoidHom.mem_ker.mp (h.symm ▸ mem_top g))
  refine OrderTest.long ((SL.image_order onto).trans ?_) (SL.long_element p)
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_right Nat.card_pos
    ((Nat.pow_le_pow_left d 2).trans (by decide))

theorem SLImage.split {T : Type v} [Group T] [Finite T] [Nontrivial T] (a : SLImage T) :
    LinearImage T ∨ OrderTest T := by
  obtain ⟨K,_,_,n,m,s⟩ := a
  by_cases h : 5 ≤ n
  · exact Or.inl ⟨K,inferInstance,inferInstance,n,h,m,s⟩
  exact Or.inr (OrderTest.linear (by omega) m s)

end QIso.Supplement
