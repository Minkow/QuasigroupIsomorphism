import Quasigroup.ParaIndex
import Quasigroup.ParityTriangle

/-! The split quadratic form gives the required nonsingular polar map.
The formula uses no division by two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

open Module Parity

omit [DecidableEq I] in
theorem skew_cross (sk : s.Skew) (x y : V I K) :
    s.form x y = x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1 := by
  have f (y : I → K) : s.σ ∘ y = y := funext (fun i => sk.identity _)
  rw [Shape.form,Shape.half,Shape.half,f,f,sk.eta,neg_one_mul,sub_neg_eq_add]

def polarMap (sk : s.Skew) : V I K →ₗ[K] Dual K (V I K) where
  toFun y := {
    toFun x := s.form x y
    map_add' x z := s.form_add x z y
    map_smul' c x := by
      simp only [skew_cross sk,Prod.smul_fst,Prod.smul_snd,smul_dotProduct,smul_add,
        RingHom.id_apply] }
  map_add' y z := LinearMap.ext fun x => s.add_form x y z
  map_smul' c y := by
    apply LinearMap.ext
    intro x
    change s.form x (c • y) = c * s.form x y
    rw [form_scale,sk.identity]

theorem hyperbolic (sk : s.Skew) :
    Polar (Fintype.card I) singular (polarMap (I := I) sk) where
  size := by
    change finrank K ((I → K) × (I → K)) = _
    rw [finrank_prod,finrank_pi]
  inj := by
    intro y z e
    exact ext_form (s := s) (fun x => LinearMap.congr_fun e x)
  pol x y := by
    change singular _ = _ + s.form y x
    simp only [singular,skew_cross sk,Prod.fst_add,Prod.snd_add,add_dotProduct,
      dotProduct_add]
    rw [dotProduct_comm y.2 x.1]
    ring

end Frame
end QIso.Parabolic
