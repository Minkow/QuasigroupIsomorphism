import Supplement.Rotation.Generation

/-!
# Normalizing the first two weights of a signed permutation

One spare coordinate absorbs the correction. Only equality of
the weights is used to transport the two-dimensional rotation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}
variable {g : SpecialLinearGroup N K} {σ : Equiv.Perm N} {f : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)} {a : Kˣ}
open Steinberg

theorem align (K : Type v) [Field K] (room : 5 ≤ Fintype.card N)
    (σ : Equiv.Perm N) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ (g : SpecialLinearGroup N K) (f : N → Kˣ), SL.Signed g σ f ∧ f i = f j := by
  obtain ⟨b,c,h⟩ := SL.signed K σ
  let x := (c i)⁻¹ * c j
  refine ⟨b * (LinearPair.std K room).torus ik x, fun l => c l * scalars i k x l,?_,?_⟩
  · intro v r
    have t : (((LinearPair.std K room).torus ik x) • v) r = (scalars i k x r : K) * v r :=
      (LinearPair.std K room).torus_weight ik x v r
    rw [MulAction.mul_smul,h,t,Units.val_mul,mul_assoc]
  simp [scalars,ij.symm,jk,x]

theorem transport (w : SL.Signed g σ f) (m : g ∈ H)
    (e : i ≠ j) (z : f i = f j) (x : K) (u : rot e x ∈ H) :
    rot (σ.injective.ne e) x ∈ H := by
  have t := H.mul_mem (H.mul_mem m u) (H.inv_mem m)
  rw [←MulAut.conj_apply,rot,map_mul,map_mul,w.move,w.move,w.move,z,
    mul_div_cancel_left₀ _ (f j).ne_zero,mul_div_cancel_left₀ _ (f j).ne_zero,
    mul_div_cancel_left₀ _ (f j).ne_zero] at t
  exact t

theorem cycle (c : σ.IsCycleOn ↑(Finset.univ : Finset N)) (d : ∀ i, i ≠ σ i)
    (w : SL.Signed g σ f) (m : g ∈ H)
    (p : σ i = j) (q : σ j = k) (ik : i ≠ k) (eq : f i = f j)
    (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a) (sq : (a : K)^2 ≠ 4)
    (ij : i ≠ j) (r : rot ij.symm (a : K) ∈ H) : H = ⊤ := by
  subst j k
  have t := transport w m (d i).symm eq.symm (a : K) r
  exact SL.finish c d w m (σ i)
    (rotations (d (σ i)).symm (d i).symm ik.symm gen sq t r)

end QIso.Supplement.Rotation
