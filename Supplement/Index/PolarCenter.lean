import Supplement.Index.PolarAxes

/-!
# Commutators on one singular line

The two products have the same translation parameter. Their
difference is a long root, hence centralized by every generator.
The argument uses no division by the characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Isometric
open Module Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe u w
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z : V} {I : Type} {b c d : Bool} {i j k : I}
namespace Axes
variable (D : Axes O I) [Finite K] [Finite V] (hi : 35 < finrank K V)

omit [Finite K] [Finite V] in
theorem perp (b : Bool) (i : I) (t : K) : O.B D.x (t • D.v b i) = 0 := by
  rw [O.B.scale,D.orth,mul_zero]

theorem central : Root.Central (D.root hi) := by
  intro b i t c j s d k u
  have h := D.short hi b i t
  have l := D.short hi c j s
  have r := D.short hi d k u
  have a := h.slide.mul l.slide D.sing (D.perp _ _ _) (D.perp _ _ _)
  have f := l.slide.mul h.slide D.sing (D.perp _ _ _) (D.perp _ _ _)
  rw [add_comm (s • D.v c j) (t • D.v b i)] at f
  have e := a.difference f D.sing (by rw [O.B.add,D.perp,D.perp,zero_add])
  rw [mul_inv_rev,←mul_assoc] at e
  have q := e.slide.commutes (Recognition.inside O (D.root hi d k u).property)
    (r.slide.fixes D.sing.1 (O.B.flip_zero (D.perp _ _ _))) (map_zero _)
  exact Subtype.ext q.eq

theorem nonidentity (b : Bool) (i : I) : D.root hi b i 1 ≠ 1 := by
  intro e
  have h := D.short hi b i 1
  rw [e,one_smul] at h
  have r : O.B (D.v b i) (D.v (!b) i) ≠ 0 := mt O.B.flip_zero (D.dual b i)
  have t : D.v (!b) i = D.v (!b) i + (twist O * O.B (D.v b i) (D.v (!b) i)) • D.x :=
    h.slide.perp (D.orth _ _)
  have k := add_left_cancel (t.symm.trans (add_zero _).symm)
  exact (smul_ne_zero (mul_ne_zero ((map_ne_zero O.s.σ).mpr (eta_ne _)) r) D.nz) k

end Axes
end QIso.Supplement.Index.Isometric
