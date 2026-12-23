import Quasigroup.HyperbolicDual

/-! Restriction to an arbitrary block of coordinates, without renumbering the ambient axes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix Module Submodule LinearMap
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {J : Type w} [Fintype J] {L : Type z} [Fintype L]

theorem fit (p q : L → J → K) (n : 2*Fintype.card L < Fintype.card J) :
    ∃ x y : J → K, x ⬝ᵥ y = 1 ∧ (∀ i, p i ⬝ᵥ x = 0) ∧ ∀ i, q i ⬝ᵥ y = 0 := by
  obtain ⟨x,a,y,b,t⟩ := witness (ker (tests p)) (ker (tests q)) (by
    have := dimension p
    have := dimension q
    omega)
  refine ⟨(x ⬝ᵥ y)⁻¹ • x,y,?_,fun i => ?_,fun i => congrFun (mem_ker.mp b) i⟩
  · rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ t]
  have e : p i ⬝ᵥ x = 0 := congrFun (mem_ker.mp a) i
  rw [dotProduct_smul,e,smul_zero]

def put (e : J ↪ I) (x : J → K) : I → K := ∑ j, Pi.single (e j) (x j)

omit [Fintype I] in
theorem put_at (e : J ↪ I) (x : J → K) (j : J) : put e x (e j) = x j := by
  rw [put,Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro k _ ne
    exact Pi.single_eq_of_ne (e.injective.ne ne.symm) _
  simp

omit [Fintype I] in
theorem put_away (e : J ↪ I) (x : J → K) {i : I} (h : i ∉ Set.range e) : put e x i = 0 := by
  rw [put,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (fun t => h ⟨j,t.symm⟩) _

theorem put_dot (e : J ↪ I) (x : J → K) (y : I → K) :
    put e x ⬝ᵥ y = x ⬝ᵥ (y ∘ e) := by
  rw [put,sum_dotProduct]
  simp only [single_dotProduct]
  rfl

end QIso.Hyperbolic

