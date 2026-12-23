import Quasigroup.ExtendReflection

/-! A nonisotropic line and its projection. The model can be
shared between forms with the same field automorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

variable {U : Type l} [AddCommGroup U] [Module K U]
    {B : Form K V} {C : Form K W} {H : U → U → K}

def lineModel (σ : K ≃+* K) (β : K) (a b : K) := σ a * (b * β)

namespace Form
variable (B : Form K V) {σ : K ≃+* K} {β : K}

def linePart (field : B.σ = σ) (x : V) (nb : β ≠ 0) (xx : B x x = β) :
    Part B (lineModel σ β) where
  put := (LinearMap.id (R := K) (M := K)).smulRight x
  read := β⁻¹ • B.right x
  back a := by
    change β⁻¹* B x (a • x) = _
    rw [B.scale,xx,mul_left_comm,inv_mul_cancel₀ nb,mul_one]
  equation a v := by
    change B (a • x) v = σ a * ((β⁻¹*B x v) * β)
    rw [B.scale_left,field,mul_comm β⁻¹,mul_assoc (B x v),inv_mul_cancel₀ nb,mul_one]
  regular b hb := by
    have h := hb 1
    rw [lineModel,map_one,one_mul] at h
    exact (mul_eq_zero.mp h).resolve_right nb

theorem line_apply (field : B.σ = σ) (x : V) (nb : β ≠ 0) (xx : B x x = β) (a : K) :
    (B.linePart field x nb xx).put a = a • x := rfl

theorem tag {f : V ≃ₗ[K] W} (iso : B.isometry C f) (x : V) :
    B.outside x ↔ C.outside (f x) := by
  constructor
  · rintro ⟨z,t,k⟩
    exact ⟨f z,by rw [iso,t],by rw [iso]; exact k⟩
  rintro ⟨w,t,k⟩
  obtain ⟨z,rfl⟩ := f.surjective w
  rw [iso] at t k
  exact ⟨z,t,k⟩

theorem line_transitive [Finite V] [Finite K] {x : V} (nx : B x x ≠ 0)
    (f : V ≃ₗ[K] V) (hf : f ∈ B.iso) :
    ∃ g ∈ B.generated, ∀ a, g ((B.linePart rfl x nx rfl).put a) =
      f ((B.linePart rfl x nx rfl).put a) := by
  obtain ⟨g,hg,_,e⟩ := B.line nx (hf x x).symm (B.tag (C := B) hf x)
  exact ⟨g,hg,fun a => by rw [line_apply,map_smul,map_smul,e]⟩

end Form
end QIso.Sesqui
