import Supplement.Index.PolarCenter

/-!
# Action on the root parameters

The order of a product of short roots is specified only for
perpendicular directions in distinct hyperbolic pairs.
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
variable {g : Recognition.Derived O}

theorem fixed (a : g.val D.x = D.x) (p : g.val (D.v b i) = D.v b i) (t : K) :
    g * D.root hi b i t * g⁻¹ = D.root hi b i t := by
  have h := (D.short hi b i t).commutes (Recognition.inside O g.property) a (by rw [map_smul,p])
  exact mul_inv_eq_of_eq_mul (Subtype.ext h.eq)

theorem shifted (a : g.val D.x = D.x) (n : i ≠ j) {s : K}
    (p : g.val (D.v b i) = D.v b i + s • D.v c j) (t : K) :
    g * D.root hi b i t * g⁻¹ = D.root hi b i t * D.root hi c j (s*t) := by
  have h := (D.short hi b i t).conj (Recognition.inside O g.property)
  rw [a,map_smul,p,smul_add,smul_smul,mul_comm t s] at h
  have q := (D.short hi b i t).mul (D.short hi c j (s*t)) D.sing
    (D.perp _ _ _) (D.perp _ _ _) (by
      rw [O.B.scale_left,O.B.scale,D.zero _ _ _ _ (Or.inr n.symm),mul_zero,mul_zero])
  exact Subtype.ext (LinearEquiv.ext (fun w => (h w).trans (q w).symm))

theorem normal (a : g.val D.x = D.x) (n : i ≠ j) {s r : K}
    (p : g.val (D.v c j) = D.v c j + s • D.v b i)
    (q : g.val (D.v (!b) i) = D.v (!b) i + r • D.v (!c) j)
    (f : ∀ d k, (d ≠ c ∨ k ≠ j) → (d ≠ !b ∨ k ≠ i) → g.val (D.v d k) = D.v d k) :
    Root.Normalizes (D.root hi) g := by
  have h (d : Bool) (k : I) (t : K) : D.root hi d k t ∈ Root.group (D.root hi) :=
    (Root.entry (D.root hi) d k t).property
  intro d k t
  by_cases y : d = c ∧ k = j
  · rw [y.1,y.2,D.shifted hi a n.symm p]
    exact Subgroup.mul_mem _ (h _ _ _) (h _ _ _)
  by_cases z : d = !b ∧ k = i
  · rw [z.1,z.2,D.shifted hi a n q]
    exact Subgroup.mul_mem _ (h _ _ _) (h _ _ _)
  rw [D.fixed hi a (f _ _ (not_and_or.mp y) (not_and_or.mp z))]
  exact h _ _ _

end Axes
end QIso.Supplement.Index.Isometric
