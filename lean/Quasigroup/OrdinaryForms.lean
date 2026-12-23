import Quasigroup.OrdinarySums
import Quasigroup.FormReduction

/-! Use the ambient preserved pairing in both slots, with its first
argument on the left. Form transport uses the inverse in both arguments. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch Tensor Congruence Congruence.Pairing Module
attribute [local instance] Tensor.diagonal
universe u v w t r i s h d a
variable {G : Type u} [Group G] {H : Type w} [Group H]
    {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {ι : Type i} {σ : Type s} {δ : Type d}
    (J : Pairing (ZMod p) V)

variable [FiniteDimensional (ZMod p) V]

def bilinear : (V ⊗[ZMod p] V) ≃ₗ[ZMod p] LinearMap.BilinForm (ZMod p) V :=
  (TensorProduct.congr (J.form.toDual J.reg) (J.form.toDual J.reg)).trans
    (dualTensorHomEquiv (ZMod p) V (Dual (ZMod p) V))

theorem bilinear_pure (x y u v : V) :
    bilinear J (x ⊗ₜ[ZMod p] y) u v = J.form x u * J.form y v := rfl

def forms (ι : Type i) :
    (ι → V ⊗[ZMod p] V) ≃+ Forms (ZMod p) V ι where
  toFun z i := bilinear J (z i)
  invFun A i := (bilinear J).symm (A i)
  left_inv z := funext fun i => (bilinear J).symm_apply_apply (z i)
  right_inv A := funext fun i => (bilinear J).apply_symm_apply (A i)
  map_add' x y := funext (fun i => map_add (bilinear J) (x i) (y i))

variable [DistribMulAction G V] (keep : ∀ (g : G) x y, J.form (g • x) (g • y) = J.form x y)
include keep

theorem bilinear_eval (g : G) (z : V ⊗[ZMod p] V) (x y : V) :
    bilinear J (g • z) (g • x) (g • y) = bilinear J z x y := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b e f => simp only [smul_add,map_add,LinearMap.add_apply,e,f]
  | tmul a b => rw [Tensor.pure,bilinear_pure,bilinear_pure,keep,keep]

variable (ρ : H →* (End (ZMod p) V)ˣ) (φ : G →* H)
    (act : ∀ (g : G) (x : V), g • x = (ρ (φ g)).val x)
include act

theorem forms_act (g : G) (z : ι → V ⊗[ZMod p] V) :
    letI := Frame.act ρ ι
    forms J ι (g • z) = φ g • forms J ι z := by
  letI := Frame.act ρ ι
  symm
  apply (Frame.transport ρ _ _ _).mpr
  intro i x y
  change bilinear J (z i) x y =
    bilinear J (g • z i) ((ρ (φ g)).val x) ((ρ (φ g)).val y)
  rw [←act,←act,bilinear_eval J keep]

theorem forms_vanish (onto : Function.Surjective φ)
    (h : HOneZero G (V ⊗[ZMod p] V)) :
    letI := Frame.act ρ ι
    HOneZero H (Forms (ZMod p) V ι) := by
  letI := Frame.act ρ ι
  intro P
  obtain ⟨z,c⟩ := Parabolic.normalize φ (forms J ι) (forms_act J keep ρ φ act)
    (HOneZero.product (fun _ => h)) P
  refine ⟨z,fun x => ?_⟩
  obtain ⟨g,rfl⟩ := onto x
  exact c g

end QIso.Ordinary
