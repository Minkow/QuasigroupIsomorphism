import Quasigroup.LinePart

/-! A hyperbolic summand of an alternating form. In characteristic
two the negative sign in the first coordinate is harmless. -/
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

def planeModel (σ : K ≃+* K) (a b : K × K) := σ a.1 * b.2 - σ a.2 * b.1

namespace Form
variable (B : Form K V) {σ : K ≃+* K}

def planePart (field : B.σ = σ) (alt : B.Alternating) (x y : V) (xy : B x y = 1) :
    Part B (planeModel σ) where
  put := (LinearMap.fst K K K).smulRight x + (LinearMap.snd K K K).smulRight y
  read := (-B.right y).prod (B.right x)
  back a := by
    change (-B y (a.1 • x + a.2 • y),B x (a.1 • x + a.2 • y)) = _
    simp only [B.add,B.scale,B.skew alt x y,xy,alt x,alt y,mul_zero,mul_one,mul_neg,
      add_zero,zero_add,neg_neg]
  equation a v := by
    change B (a.1 • x + a.2 • y) v = σ a.1 * B x v - σ a.2 * (-B y v)
    rw [B.add_left,B.scale_left,B.scale_left,field,mul_neg,sub_neg_eq_add]
  regular b hb := by
    have h := hb (1,0)
    have k := hb (0,1)
    simp only [planeModel,map_one,map_zero,one_mul,zero_mul,sub_zero,zero_sub,
      neg_eq_zero] at h k
    exact Prod.ext k h

theorem plane_apply (field : B.σ = σ) (alt : B.Alternating) (x y : V) (xy : B x y = 1)
    (a : K × K) : (B.planePart field alt x y xy).put a = a.1 • x + a.2 • y := rfl

theorem is_alt {f : V ≃ₗ[K] W} (iso : B.isometry C f) (alt : B.Alternating) : C.Alternating := by
  intro z
  obtain ⟨u,rfl⟩ := f.surjective z
  rw [iso,alt]

theorem plane_transitive [Finite V] (alt : B.Alternating) {x y : V} (xy : B x y = 1)
    (f : V ≃ₗ[K] V) (hf : f ∈ B.iso) :
    ∃ g ∈ B.generated, ∀ a, g ((B.planePart rfl alt x y xy).put a) =
      f ((B.planePart rfl alt x y xy).put a) := by
  obtain ⟨g,hg,ex,ey⟩ := B.hyperbolic alt xy ((hf x y).trans xy)
  refine ⟨g,hg,fun a => ?_⟩
  simp only [plane_apply,map_add,map_smul,ex,ey]

end Form
end QIso.Sesqui
