import Supplement.PolarPair.Packet

/-!
# Reading the two short roots and the residual terms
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
open Trim
variable {n : ℕ} {C : Chart O n} {m : 8 ≤ n} {i j : Fin n}
namespace Packet
variable (B : Packet C m)

theorem fix_E {i : Fin n} (u : site m 2 ≠ i) (v : site m 3 ≠ i) : B.matrix (E C i) = E C i := by
  rw [B.eval,B.plus.slide.fixes (EE _ _ _) (EE _ _ _),B.long,EE,mul_zero,zero_smul,add_zero,
    B.minus.slide.fixes (by rw [FE,if_neg u]) (by rw [FE,if_neg v]),fixed_E B.slides]

theorem act_F {i : Fin n} (u : site m 4 ≠ i) (v : site m 5 ≠ i) :
    B.matrix (F C i) = bundle B.a (F C i) := by
  rw [B.eval,B.plus.slide.fixes (by rw [EF,if_neg u]) (by rw [EF,if_neg v]),B.long,
    EF,if_neg u,mul_zero,zero_smul,add_zero,B.minus.slide.fixes (FF _ _ _) (FF _ _ _)]

theorem fix_F {i : Fin n} (u : site m 4 ≠ i) (v : site m 5 ≠ i) (l : ∀ j, last m j ≠ i) :
    B.matrix (F C i) = F C i := by
  rw [B.act_F u v,fixed_F B.slides i l]

theorem hit_E : B.matrix (E C (site m 2)) = E C (site m 2) + F C (site m 3) := by
  rw [B.eval,B.plus.slide.fixes (EE _ _ _) (EE _ _ _),B.long,EE,mul_zero,zero_smul,add_zero,
    B.minus,step,FE,FE,if_pos rfl,if_neg (apart m (by decide : (3 : Fin 8) ≠ 2)),
    mul_zero,zero_smul,one_smul,add_zero,map_add,fixed_E B.slides,
    fixed_F B.slides _ (before m (by decide))]

theorem hit_F : B.matrix (F C (site m 5)) = F C (site m 5) + (-1 : K) • E C (site m 4) := by
  have u := apart m (by decide : (4 : Fin 8) ≠ 5)
  have r : B.central (F C (site m 5)) = F C (site m 5) := by
    rw [B.long,EF,if_neg u,mul_zero,zero_smul,add_zero]
  have t : B.central (E C (site m 4)) = E C (site m 4) := by
    rw [B.long,EE,mul_zero,zero_smul,add_zero]
  rw [B.eval,B.plus,step,EF,EF,if_neg u,if_pos rfl,zero_smul,zero_add,mul_neg,
    show O.s.σ O.s.η * O.s.η = 1 from cancel O,
    map_add,map_smul,r,t,map_add,map_smul,B.minus.slide.fixes (FF _ _ _) (FF _ _ _),
    B.minus.slide.fixes (by rw [FE,if_neg (apart m (by decide))])
      (by rw [FE,if_neg (apart m (by decide))]),map_add,map_smul,
    fixed_F B.slides _ (before m (by decide)),fixed_E B.slides]

theorem mixed_action (j : Fin 2) :
    B.matrix (F C (last m j)) = bundle B.a (F C (last m j)) :=
  B.act_F (before m (by decide) j).symm (before m (by decide) j).symm

end Packet

end QIso.Supplement.PolarPair
