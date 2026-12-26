import Supplement.PolarPair.LongSplit

/-!
# Full short-root groups on a pair of singular directions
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

def Roots (H : Subgroup (V ≃ₗ[K] V)) (O : Model K V) (x y : V) :=
  ∀ a : K, HasShort H O x (a • y)

theorem Roots.conj (a : Roots H O x y) (m : g ∈ H) (u : g ∈ fullGroup O) :
    Roots H O (g x) (g y) := by
  intro c
  rw [←map_smul]
  exact (a c).conj m u

theorem Roots.scale (a : Roots H O x y) (b : K) : Roots H O x (b • y) := by
  intro c
  rw [smul_smul]
  exact a _

theorem Roots.unscale {b : K} (a : Roots H O x (b • y)) (n : b ≠ 0) : Roots H O x y := by
  have z := a.scale b⁻¹
  rwa [inv_smul_smul₀ n] at z

theorem Roots.symm (a : Roots H O x y) : Roots H O y x := by
  intro c
  have v := (a (O.s.σ (c * O.s.η))).swap.scale
  rwa [O.s.invol,smul_smul,mul_assoc,show O.s.η * twist O = 1 from O.s.norm,mul_one] at v

theorem Roots.remove (a : Roots H O x (z + t • w)) (b : Roots H O x z)
    (n : t ≠ 0) (s : Singular O x) (l : Singular O z)
    (m : O.B x z = 0) (p : O.B x w = 0) (q : O.B z w = 0) : Roots H O x w := by
  apply Roots.unscale (b := t) _ n
  intro c
  have u : O.B x (c • (z+t • w)) = 0 := by rw [O.B.scale,O.B.add,m,O.B.scale,p]; simp
  have v : O.B x (-c • z) = 0 := by rw [O.B.scale,m,mul_zero]
  have e : O.B (c • (z+t • w)) (-c • z) = 0 := by
    rw [O.B.scale,O.B.scale_left,O.B.add_left,l.1,O.B.scale_left,O.B.flip_zero q]; simp
  have r := (a c).add (b (-c)) s u v e
  rwa [smul_add,neg_smul,add_comm (c • z),add_assoc,add_neg_cancel,add_zero] at r

theorem Roots.remove_one (a : Roots H O x (z + w)) (b : Roots H O x z)
    (s : Singular O x) (l : Singular O z)
    (m : O.B x z = 0) (p : O.B x w = 0) (q : O.B z w = 0) : Roots H O x w :=
  Roots.remove (by rwa [one_smul]) b one_ne_zero s l m p q

end QIso.Supplement.PolarPair
