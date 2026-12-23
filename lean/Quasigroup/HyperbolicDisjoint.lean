import Quasigroup.HyperbolicFlip
import Quasigroup.HyperbolicOpposite

/-! Vanishing coordinate blocks. Two vectors vanishing on complementary blocks are perpendicular. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable {B : Set I}

def Zeros (B : Set I) (x : V I K) := ∀ i ∈ B, x.1 i = 0 ∧ x.2 i = 0

theorem apart (s : Shape K) (m : Zeros B x) (n : Zeros Bᶜ y) : s.form x y = 0 := by
  rw [expand]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i ∈ B
  · simp [term,(m i h).1,(m i h).2]
  simp [term,(n i h).1,(n i h).2]

omit [Fintype I] in
theorem Zeros.stationary (m : Zeros B x) (s : Shape K) : (twist s B)⁻¹ x = x := by
  change unturn s B x = x
  ext i <;> by_cases h : i ∈ B
  · simp [unturn,h,(m i h).1,(m i h).2]
  · simp [unturn,h]
  · simp [unturn,h,(m i h).1,(m i h).2]
  simp [unturn,h]

omit [Fintype I] in
theorem Zeros.inverse_high {x : I → K} (m : Zeros Bᶜ (high x)) (s : Shape K) :
    (twist s B)⁻¹ (high x) = low x := by
  change unturn s B (high x) = low x
  have t (i : I) (e : i ∉ B) : x i = 0 := (m i e).1
  ext i <;> by_cases h : i ∈ B <;> simp [unturn,h,low,high,t]

omit [Fintype I] in
theorem Zeros.inverse_low {x : I → K} (m : Zeros Bᶜ (low x)) (s : Shape K) :
    (twist s B)⁻¹ (low x) = high ((-s.η) • x) := by
  change unturn s B (low x) = high ((-s.η) • x)
  have t (i : I) (e : i ∉ B) : x i = 0 := (m i e).2
  ext i <;> by_cases h : i ∈ B <;> simp [unturn,h,low,high,t]

omit [Fintype I] in
theorem alternate (s : Shape K) (m : Zeros Bᶜ x) (n : Zeros B y)
    (px : Pure x) (py : Pure y) :
    Opp x y ∨ Opp ((twist s B)⁻¹ x) ((twist s B)⁻¹ y) := by
  rw [n.stationary]
  rcases px with a|a <;> rcases py with b|b
  · right
    rw [a,Zeros.inverse_high (x := x.1) (B := B) (by rw [←a]; exact m) s]
    exact Or.inr ⟨rfl,b⟩
  · exact Or.inl (Or.inl ⟨a,b⟩)
  · exact Or.inl (Or.inr ⟨a,b⟩)
  right
  rw [a,Zeros.inverse_low (x := x.2) (B := B) (by rw [←a]; exact m) s]
  exact Or.inl ⟨rfl,b⟩

end QIso.Hyperbolic

