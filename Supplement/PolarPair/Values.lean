import Supplement.PolarPair.Packet

/-!
# Detecting both signs of the packet

Read the component on a pivot with the opposite endpoint.
The opposite site of a fifth pair gives a visible parameter.
With four pairs the pivot itself gives the test.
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
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
variable {m : 4 ≤ n}

theorem low_away {j : Fin n} (a : Fin 4) (h : 4 ≤ j.val) : site m a ≠ j :=
  fun e => a.isLt.not_ge (h.trans_eq (congrArg Fin.val e).symm)

theorem Slide.detect (s : Slide O x w t g) (h : O.B y x ≠ 0) (p : O.B y w = 0)
    (l : O.B y z = 0) (r : (O.B x z = 0 ∧ O.B w z ≠ 0) ∨
      (O.B w z = 0 ∧ O.B x z ≠ 0 ∧ t ≠ 0)) : O.B y (g z) ≠ 0 := by
  rw [s,step,O.B.add,O.B.add,O.B.add,O.B.scale,O.B.scale,O.B.scale,l,p,
    mul_zero,zero_add,zero_add]
  rcases r with ⟨a,b⟩|⟨a,b,c⟩
  · rw [a,mul_zero,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (eta_ne O)) b) h
  rw [a,mul_zero,zero_mul,zero_add]
  exact mul_ne_zero (mul_ne_zero c b) h

namespace Packet
variable (B : Packet C m)

theorem Fu (i : Fin n) : O.B (F C i) (tail C (B.b 0) + B.u) = 0 := by
  rw [O.B.add,F_tail,zero_add]
  rcases B.branch with ⟨_,_,a,_⟩|⟨a,_⟩
  · rw [a,FF]
  rw [a,O.B.zero_right]

theorem Ev (i : Fin n) : O.B (E C i) (tail C (B.b 1) + B.v) = 0 := by
  rw [O.B.add,E_tail,zero_add]
  rcases B.branch with ⟨_,_,_,a⟩|⟨_,a,_⟩
  · rw [a,EE]
  rw [a,O.B.zero_right]

theorem Eu (k : Fin 4) : O.B (E C (site m k)) (tail C (B.b 0) + B.u) = 0 := by
  rw [O.B.add,E_tail,zero_add]
  rcases B.branch with ⟨_,l,a,_⟩|⟨a,_⟩
  · rw [a,EF,if_neg (low_away k l)]
  rw [a,O.B.zero_right]

theorem Fv (k : Fin 4) : O.B (F C (site m k)) (tail C (B.b 1) + B.v) = 0 := by
  rw [O.B.add,F_tail,zero_add]
  rcases B.branch with ⟨_,l,_,a⟩|⟨_,a,_⟩
  · rw [a,FE,if_neg (low_away k l)]
  rw [a,O.B.zero_right]

theorem right_E (i : Fin n) : B.r (E C i) = E C i :=
  B.snd.fixes (EE _ _ _) (O.B.flip_zero (B.Ev i))

theorem left_F (i : Fin n) : B.a (F C i) = F C i :=
  B.fst.fixes (FF _ _ _) (O.B.flip_zero (B.Fu i))

theorem fix_E {k : Fin 4} (h : 2 ≠ k) : B.matrix (E C (site m k)) = E C (site m k) := by
  rw [B.eval,B.right_E,B.fst.fixes (by rw [FE,if_neg (apart m h)]) (O.B.flip_zero (B.Eu k))]

theorem fix_F {k : Fin 4} (h : 3 ≠ k) : B.matrix (F C (site m k)) = F C (site m k) := by
  rw [B.eval,B.snd.fixes (by rw [EF,if_neg (apart m h)]) (O.B.flip_zero (B.Fv k)),B.left_F]

theorem hit_E : ∃ j : Fin n, 2 ≤ j.val ∧ O.B (E C (site m 2)) (B.matrix (E C j)) ≠ 0 := by
  have k : O.B (E C (site m 2)) (F C (site m 2)) ≠ 0 := by
    rw [EF,if_pos rfl]
    exact neg_ne_zero.mpr (eta_ne _)
  rcases B.branch with ⟨j,l,u,_⟩|⟨_,_,p,_⟩
  · refine ⟨j,by omega,?_⟩
    rw [B.eval,B.right_E]
    apply B.fst.detect k (B.Eu 2) (EE _ _ _) (Or.inl ⟨?_,?_⟩)
    · rw [FE,if_neg (low_away 2 l)]
    rw [u,O.B.add_left,O.B.flip_zero (E_tail C j _),FE,if_pos rfl,zero_add]
    exact one_ne_zero
  refine ⟨site m 2,le_rfl,?_⟩
  rw [B.eval,B.right_E]
  exact B.fst.detect k (B.Eu 2) (EE _ _ _) (Or.inr
    ⟨O.B.flip_zero (B.Eu 2),by rw [FE,if_pos rfl]; exact one_ne_zero,p⟩)

theorem hit_F : ∃ j : Fin n, 2 ≤ j.val ∧ O.B (F C (site m 3)) (B.matrix (F C j)) ≠ 0 := by
  have k : O.B (F C (site m 3)) (E C (site m 3)) ≠ 0 := by rw [FE,if_pos rfl]; exact one_ne_zero
  have l (j : Fin n) : O.B (F C (site m 3)) (B.matrix (F C j)) =
      O.B (F C (site m 3)) (B.r (F C j)) := by
    have a := (inside O B.a_mem).1 (F C (site m 3)) (B.r (F C j))
    rw [B.left_F] at a
    exact a
  rcases B.branch with ⟨j,d,_,v⟩|⟨_,_,_,p⟩
  · refine ⟨j,by omega,?_⟩
    rw [l]
    apply B.snd.detect k (B.Fv 3) (FF _ _ _) (Or.inl ⟨?_,?_⟩)
    · rw [EF,if_neg (low_away 3 d)]
    rw [v,O.B.add_left,O.B.flip_zero (F_tail C j _),EF,if_pos rfl,zero_add]
    exact neg_ne_zero.mpr (eta_ne _)
  refine ⟨site m 3,by exact (by decide : 2 ≤ 3),?_⟩
  rw [l]
  exact B.snd.detect k (B.Fv 3) (FF _ _ _) (Or.inr
    ⟨O.B.flip_zero (B.Fv 3),by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne _),p⟩)

end Packet

end QIso.Supplement.PolarPair
