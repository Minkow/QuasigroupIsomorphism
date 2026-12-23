import Quasigroup.ParaQuadratic

/-! The first slot is linear. The second slot is twisted. The singularity test keeps the quadratic form in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}

theorem half_flip (s : Shape K) (x y : I → K) : s.σ (s.half x y) = s.half y x := by
  simp only [Shape.half,dotProduct,Function.comp_apply,map_sum,map_mul,s.invol]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem flip (s : Shape K) (x y : V I K) : s.form y x = -s.η * s.σ (s.form x y) := by
  rw [Shape.form,Shape.form,map_sub,map_mul,half_flip,half_flip,mul_sub,
    ←mul_assoc (-s.η),neg_mul s.η (s.σ s.η),s.norm]
  ring

theorem symm (h : s.form x y = 0) : s.form y x = 0 := by
  rw [flip s x y,h,map_zero,mul_zero]

theorem scale (s : Shape K) (c : K) (x y : V I K) :
    s.form (c • x) y = c * s.form x y := by
  simp only [Shape.form,Prod.smul_fst,Prod.smul_snd,Shape.half,smul_dotProduct,smul_eq_mul]
  ring

theorem scale' (s : Shape K) (c : K) (x y : V I K) :
    s.form x (c • y) = s.σ c * s.form x y :=
  Frame.form_scale _ _ _ _

theorem sub (s : Shape K) (x y z : V I K) :
    s.form (x-y) z = s.form x z - s.form y z := by
  apply eq_sub_of_add_eq
  rw [← s.form_add,sub_add_cancel]

theorem sub' (s : Shape K) (x y z : V I K) :
    s.form z (x-y) = s.form z x - s.form z y := by
  apply eq_sub_of_add_eq
  rw [← s.add_form,sub_add_cancel]

theorem zero (s : Shape K) (x : V I K) : s.form 0 x = 0 := by
  simpa only [zero_smul,zero_mul] using scale s 0 x x

theorem polar (sk : s.Skew) (x y : V I K) :
    singular (x+y) = singular x + singular y + s.form x y := by
  have f (y : I → K) : s.σ ∘ y = y := funext fun i => sk.identity _
  rw [Shape.form,Shape.half,Shape.half,f,f,sk.eta,neg_one_mul,sub_neg_eq_add,
    dotProduct_comm x.2]
  simp only [singular,Prod.fst_add,Prod.snd_add,add_dotProduct,dotProduct_add]
  abel

theorem square (c : K) (x : V I K) :
    singular (c • x) = c^2 * singular x := by
  simp only [singular,Prod.smul_fst,Prod.smul_snd,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

end QIso.Hyperbolic

