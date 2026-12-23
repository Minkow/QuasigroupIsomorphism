import Quasigroup.AdjointChanges

/-! Express the smallness test on the actual lower central quotient.
Only one of the two coordinates has to fix each generator modulo the next term. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

open Corners
variable {I : Type w} [Fintype I]

def PairFixed (H : Subgroup G) (g : I → G) (i : ℕ) :=
  ∀ a b, a ≠ b → level H i ≤ closure {x | x ∈ level H i ∧
    (⁅g a,x⁆ ∈ level H (i+1) ∨ ⁅g b,x⁆ ∈ level H (i+1))}

namespace Segment
variable (V : Segment H s n M) {B : Frame (AddMonoid.End M) I}

structure Turns (V : Segment H s n M) (B : Frame (AddMonoid.End M) I) (g : I → G) where
  z : I → ℤ
  valid : ∀ a, Rotation B a (V.rho (g a)) (V.rho (g a)⁻¹) (z a)

namespace Turns
variable {V} {g : I → G} (t : V.Turns B g)

def axes : Axes B V.L where
  t a := V.rho (g a)
  u a := V.rho (g a)⁻¹
  z := t.z
  valid := t.valid
  plus a _ _ m := V.preserved (g a) m
  minus a _ _ m := by simpa only [inv_inv] using V.preserved (g a)⁻¹ m

theorem fixed (p : 0 < i) (m : x ∈ level H i) {a : I}
    (d : ⁅g a,x⁆ ∈ level H (i+1)) : t.axes.fixed a (V.ad i x) := by
  have e : V.rho (g a)*V.ad i x*V.rho (g a)⁻¹ = V.ad i x :=
    (V.conjugate _ m).trans ((V.ad_read p).compatible (stable _ m) m (by
      rw [div_eq_mul_inv]; exact d))
  refine ⟨e,?_⟩
  have z := congrArg (fun v => V.rho (g a)⁻¹*v*V.rho (g a)) e.symm
  dsimp only at z
  rw [←mul_assoc,←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul,
    mul_assoc (V.ad i x),←map_mul,inv_mul_cancel,map_one,mul_one] at z
  exact z

theorem split (p : 0 < i) (h : PairFixed H g i) : t.axes.Split i := by
  intro a b c r m
  obtain ⟨x,d,rfl⟩ := V.rep p m
  refine (V.ad_read p).on_closure (fun _ z => z.1) _ ?_ (h a b c d)
  rintro y ⟨f,q⟩
  exact AddSubgroup.subset_closure (q.imp (t.fixed p f) (t.fixed p f))

end Turns

end Segment
end QIso.Weighted
