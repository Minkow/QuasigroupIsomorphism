import Quasigroup.HyperbolicGroup

/-! A signed interchange on an arbitrary subset of the hyperbolic pairs. Its determinant is immaterial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable (s : Shape K) (B : Set I)

def turn (z : V I K) : V I K :=
  (fun i => if i ∈ B then z.2 i else z.1 i,
   fun i => if i ∈ B then -s.σ s.η * z.1 i else z.2 i)

def unturn (z : V I K) : V I K :=
  (fun i => if i ∈ B then -s.η * z.2 i else z.1 i,
   fun i => if i ∈ B then z.1 i else z.2 i)

def twist : Aut I K where
  toFun := turn s B
  invFun := unturn s B
  left_inv z := by
    ext i <;> by_cases h : i ∈ B <;> simp [turn,unturn,h,← mul_assoc,s.norm]
  right_inv z := by
    have t : s.σ s.η * s.η = 1 := by rw [mul_comm,s.norm]
    ext i <;> by_cases h : i ∈ B <;> simp [turn,unturn,h,← mul_assoc,t]
  map_add' a b := by ext i <;> by_cases h : i ∈ B <;> simp [turn,h,mul_add]
  map_smul' c a := by ext i <;> by_cases h : i ∈ B <;> simp [turn,h,mul_left_comm]

omit [Fintype I] in
theorem upper (z : V I K) (i : I) :
    (twist s B z).1 i = if i ∈ B then z.2 i else z.1 i := rfl

omit [Fintype I] in
theorem lower (z : V I K) (i : I) :
    (twist s B z).2 i = if i ∈ B then -s.σ s.η * z.1 i else z.2 i := rfl

def term (z w : V I K) (i : I) := z.1 i * s.σ (w.2 i) - s.η * (z.2 i * s.σ (w.1 i))

theorem expand (z w : V I K) : s.form z w = ∑ i, term s z w i := by
  simp only [term,Finset.sum_sub_distrib,← Finset.mul_sum]
  rfl

omit [Fintype I] in
theorem turn_term (z w : V I K) (i : I) :
    term s (twist s B z) (twist s B w) i = term s z w i := by
  by_cases h : i ∈ B
  · simp only [term,upper,lower,if_pos h,map_mul,map_neg,s.invol]
    rw [←mul_assoc s.η,←mul_assoc s.η,mul_neg,s.norm]
    ring
  simp only [term,upper,lower,if_neg h]

theorem twist_safe : Safe s (twist s B) := by
  constructor
  · intro z w
    rw [expand,expand]
    exact Finset.sum_congr rfl (fun i _ => turn_term _ _ _ _ i)
  intro sk z
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ B <;> simp [upper,lower,h,sk.identity,sk.eta,mul_comm]

end QIso.Hyperbolic

