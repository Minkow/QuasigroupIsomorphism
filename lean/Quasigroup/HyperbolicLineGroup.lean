import Quasigroup.HyperbolicLineAction

/-! The line group is a subgroup and has trivial intersection with determinant one for a nonsingular line. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def line (s : Shape K) (w : V I K) : Subgroup (Aut I K) where
  carrier := {g | Along s w g ∧ g w = (LinearEquiv.det g : K) • w}
  one_mem' := ⟨fun _ _ => rfl,by rw [map_one,Units.val_one,one_smul]; rfl⟩
  mul_mem' := by
    intro f g a b
    refine ⟨fun x m => (congrArg f (b.1 x m)).trans (a.1 x m),?_⟩
    change f (g w) = _
    rw [b.2,map_smul,a.2,map_mul,Units.val_mul,smul_smul,mul_comm]
  inv_mem' := by
    intro g a
    refine ⟨fun x m => (congrArg (fun y => g⁻¹ y) (a.1 x m).symm).trans (cancel' g x),?_⟩
    apply g.injective
    rw [cancel,map_smul,a.2,map_inv,smul_smul,←Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem line_mem (m : s.form w w ≠ 0) (f : Along s w g)
    {c : K} (u : g w = c • w) : g ∈ line s w := ⟨f,by rw [line_det m f u,u]⟩

theorem line_kernel (m : s.form w w ≠ 0) (f : g ∈ line s w) (h : LinearEquiv.det g = 1) :
    g = 1 := by
  have a : g w = (LinearEquiv.det g : K) • w := f.2
  rw [h,Units.val_one,one_smul] at a
  apply LinearEquiv.ext
  intro z
  let c := s.form z w / s.form w w
  have t : s.form (z-c • w) w = 0 := by
    unfold c
    rw [sub,scale,div_mul_cancel₀ _ m,sub_self]
  have e := f.1 _ t
  rw [map_sub,map_smul,a,sub_left_inj] at e
  exact e

end QIso.Hyperbolic

