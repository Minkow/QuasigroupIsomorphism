import Supplement.PolarPair.Packet

/-!
# Reading the two short roots from a common hyperbolic pair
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
variable {n : ℕ} {C : Chart O n} {m : 5 ≤ n} {i j : Fin n}
namespace Packet
variable (B : Packet C m)

theorem right_E (i : Fin n) :
    B.r (B.central (B.pos (E C i))) = E C i := by
  rw [B.plus.slide.fixes (EE _ _ _) (EE _ _ _),B.long,EE,mul_zero,zero_smul,add_zero,
    B.snd.fixes (EE _ _ _) (O.B.flip_zero (E_tail C i _))]

theorem left_F (i : Fin n) : B.a (B.neg (F C i)) = F C i := by
  rw [B.minus.slide.fixes (FF _ _ _) (FF _ _ _),
    B.fst.fixes (FF _ _ _) (O.B.flip_zero (F_tail C i _))]

theorem fix_E {i : Fin n} (u : site m 2 ≠ i) (v : site m 3 ≠ i) :
    B.matrix (E C i) = E C i := by
  rw [B.eval,B.right_E,B.minus.slide.fixes (by rw [FE,if_neg u]) (by rw [FE,if_neg v]),
    B.fst.fixes (by rw [FE,if_neg u]) (O.B.flip_zero (E_tail C i _))]

theorem fix_F {i : Fin n} (u : site m 4 ≠ i) (v : site m 3 ≠ i) :
    B.matrix (F C i) = F C i := by
  rw [B.eval,B.plus.slide.fixes (by rw [EF,if_neg u]) (by rw [EF,if_neg v]),
    B.long,EF,if_neg u,mul_zero,zero_smul,add_zero,
    B.snd.fixes (by rw [EF,if_neg u]) (O.B.flip_zero (F_tail C i _)),B.left_F]

theorem hit_E : B.matrix (E C (site m 3)) = E C (site m 3) + twist O • F C (site m 2) := by
  have d := apart m (by decide : (2 : Fin 5) ≠ 3)
  rw [B.eval,B.right_E,B.minus,step,FE,FE,if_neg d,if_pos rfl,
    zero_smul,zero_add,mul_one,map_add,map_smul,
    B.fst.fixes (by rw [FE,if_neg d]) (O.B.flip_zero (E_tail C _ _)),
    B.fst.fixes (FF _ _ _) (O.B.flip_zero (F_tail C _ _))]

theorem hit_F : B.matrix (F C (site m 3)) = F C (site m 3) + (-1 : K) • E C (site m 4) := by
  have d := apart m (by decide : (4 : Fin 5) ≠ 3)
  have e := apart m (by decide : (2 : Fin 5) ≠ 4)
  have k : B.a (B.neg (B.r (B.central (E C (site m 4))))) = E C (site m 4) := by
    have t := B.fix_E e d.symm
    rwa [B.eval,B.plus.slide.fixes (EE _ _ _) (EE _ _ _)] at t
  rw [B.eval,B.plus,step,EF,EF,if_neg d,if_pos rfl,zero_smul,zero_add,
    mul_neg,show O.s.σ O.s.η * O.s.η = 1 from cancel O,
    map_add,map_smul,map_add,map_smul,map_add,map_smul,map_add,map_smul,k,
    B.long,EF,if_neg d,mul_zero,zero_smul,add_zero,
    B.snd.fixes (by rw [EF,if_neg d]) (O.B.flip_zero (F_tail C _ _)),B.left_F]

end Packet
end QIso.Supplement.PolarPair
