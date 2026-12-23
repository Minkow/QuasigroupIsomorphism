import Quasigroup.ParaPotential

/-! Use a split sesquilinear pairing on the two halves. Every nonzero
second argument can be read at any prescribed field value. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

namespace Shape
variable (s : Shape K)

def half (x y : I → K) := x ⬝ᵥ (s.σ ∘ y)

def form (v w : V I K) := s.half v.1 w.2 - s.η * s.half v.2 w.1

omit [DecidableEq I] in
theorem half_add (x y z : I → K) : s.half (x+y) z = s.half x z + s.half y z :=
  add_dotProduct ..

omit [DecidableEq I] in
theorem add_half (x y z : I → K) : s.half x (y+z) = s.half x y + s.half x z := by
  have a : s.σ ∘ (y+z) = s.σ ∘ y + s.σ ∘ z := by ext; simp
  rw [half,half,half,a,dotProduct_add]

omit [DecidableEq I] in
theorem half_zero (x : I → K) : s.half 0 x = 0 := zero_dotProduct _

omit [DecidableEq I] in
theorem form_add (x y z : V I K) : s.form (x+y) z = s.form x z + s.form y z := by
  simp only [form,Prod.fst_add,Prod.snd_add,half_add,mul_add]
  abel

omit [DecidableEq I] in
theorem add_form (x y z : V I K) : s.form x (y+z) = s.form x y + s.form x z := by
  simp only [form,Prod.fst_add,Prod.snd_add,add_half,mul_add]
  abel

theorem onto_half {y : I → K} (m : y ≠ 0) (t : K) : ∃ x, s.half x y = t := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp m
  refine ⟨Pi.single i (t/s.σ (y i)),?_⟩
  rw [half,single_dotProduct,Function.comp_apply,div_mul_cancel₀ _ ((map_ne_zero s.σ).mpr e)]

theorem nondegenerate {y : I → K} (m : ∀ x, s.half x y = 0) : y = 0 := by
  by_contra h
  obtain ⟨x,e⟩ := s.onto_half h 1
  exact one_ne_zero (e.symm.trans (m x))

theorem eta_ne : s.η ≠ 0 := left_ne_zero_of_mul_eq_one s.norm

theorem onto_form {y : V I K} (m : y ≠ 0) (t : K) : ∃ x, s.form x y = t := by
  by_cases e : y.2 = 0
  · obtain ⟨x,h⟩ := s.onto_half (y := y.1) (fun a => m (Prod.ext a e)) (-t/s.η)
    refine ⟨(0,x),?_⟩
    change s.half 0 y.2 - s.η * s.half x y.1 = t
    rw [half_zero,h,mul_div_cancel₀ _ s.eta_ne,zero_sub,neg_neg]
  obtain ⟨x,h⟩ := s.onto_half e t
  exact ⟨(x,0),by change s.half x y.2 - s.η * s.half 0 y.1 = t
                  rw [h,half_zero,mul_zero,sub_zero]⟩

end Shape
end QIso.Parabolic
