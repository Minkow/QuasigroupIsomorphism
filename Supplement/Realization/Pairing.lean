import Supplement.Realization.Level
import Supplement.Realization.Spanning

/-!
# Recovering a linear functional on each singular direction

Fix the first vector. Additivity on perpendicular pairs and connectivity
of the level one set show that the transformed pairing depends only on
the original value. Homogeneity determines this dependence everywhere.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  [Finite V] [Finite K] {O : Model K V} {hi : 17 ≤ finrank K V}
  {f : JoinMap (polar O hi) (polar O hi)} {x y : V}

theorem polar_join {e : PolarPoint O ≃ PolarPoint O} (hi : 17 ≤ finrank K V)
    (h : Collineation e) (X Y Z : PolarPoint O) : Joined X Y Z ↔ Joined (e X) (e Y) (e Z) :=
  Joined.vector.trans ((h.between hi hi X Y Z).trans Joined.vector.symm)

variable (l : Lifted f) (h : Collineation (O := O) (D := O) f.e)
  (τ : K ≃+* K) (scale : ∀ c : K, ∀ v, Singular O v → l.F (c • v) = τ c • l.F v)

include h in
theorem transformed_zero (s : Singular O x) (t : Singular O y) :
    O.B (l.F x) (l.F y) = 0 ↔ O.B x y = 0 := by
  by_cases a : x = 0
  · simp [a,l.zero]
  by_cases b : y = 0
  · simp [b,l.zero]
  have v := l.lifts (x := x) ⟨s,a⟩
  have w := l.lifts (x := y) ⟨t,b⟩
  obtain ⟨X,m,u⟩ := v.data
  obtain ⟨Y,n,k⟩ := w.data
  exact (orth_rep v.na w.na u k).symm.trans ((h X Y).symm.trans (orth_rep a b m n))

include h scale

theorem constant_on_level (s : Singular O x) (y z : V) (a : Level O x y)
    (b : Level O x z) (d : O.B y z = 0) : O.B (l.F x) (l.F y) = O.B (l.F x) (l.F z) := by
  have m : O.B y ((-1 : K) • z) = 0 := by rw [O.B.scale,d,mul_zero]
  have u := b.1.scale (-1)
  have t := a.1.add u m
  have e : O.B x (y+(-1 : K) • z) = 0 := by
    rw [O.B.add,O.B.scale,a.2,b.2,mul_one,add_neg_cancel]
  have k := (transformed_zero l h s t).mpr e
  rw [l.on_line a.1 u m,scale _ _ b.1,map_neg,map_one,O.B.add,O.B.scale,neg_one_mul,
    ←sub_eq_add_neg,sub_eq_zero] at k
  exact k

theorem pairing_rule (v : Vertex (polar O hi) x) :
    ∃ c : K, c ≠ 0 ∧ ∀ y, Singular O y →
      O.B (l.F x) (l.F y) = c * τ (O.B x y) := by
  have s : Singular O x := v.good
  obtain ⟨z,b⟩ := Level.nonempty s v.nz
  have n : O.B (l.F x) (l.F z) ≠ 0 := fun m => one_ne_zero
    (b.2.symm.trans ((transformed_zero l h s b.1).mp m))
  refine ⟨_,n,fun y t => ?_⟩
  by_cases d : O.B x y = 0
  · rw [(transformed_zero l h s t).mpr d,d,map_zero,mul_zero]
  have a : Level O x ((O.B x y)⁻¹ • y) :=
    ⟨t.scale _,by rw [O.B.scale,inv_mul_cancel₀ d]⟩
  have r := level_connected hi (fun w => O.B (l.F x) (l.F w))
    (constant_on_level l h τ scale s) s v.nz a b
  change O.B (l.F x) (l.F ((O.B x y)⁻¹ • y)) = O.B (l.F x) (l.F z) at r
  have k : τ (O.B x y) ≠ 0 := fun u => d (τ.injective (u.trans (map_zero _).symm))
  rw [scale _ _ t,O.B.scale,map_inv₀] at r
  rw [←r,mul_right_comm,inv_mul_cancel₀ k,one_mul]

end QIso.Supplement.Realization
