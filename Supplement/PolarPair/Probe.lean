import Supplement.PolarPair.Roots

/-!
# Recovering a pure root from one visible component

Conjugate by a mixed root and subtract the original root.
The untouched auxiliary coordinate makes the two parameters
perpendicular, so no central term survives.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

theorem Roots.probe (a : Roots H O x z) (b : Roots H O y w)
    (s : Singular O x) (l : Singular O z)
    (xz : O.B x z = 0) (xy : O.B x y = 0) (xw : O.B x w = 0)
    (zw : O.B z w = 0) (yz : O.B y z ≠ 0)
    (p : H ≤ fullGroup O) : Roots H O x w := by
  have k := b 1
  rw [one_smul] at k
  obtain ⟨g,m,r⟩ := k
  have f := a.conj m (p m)
  rw [r.slide.fixes (O.B.flip_zero xy) (O.B.flip_zero xw),
    r z,step,O.B.flip_zero zw,mul_zero,zero_smul,add_zero] at f
  exact f.remove a yz s l xz xw zw

end QIso.Supplement.PolarPair
