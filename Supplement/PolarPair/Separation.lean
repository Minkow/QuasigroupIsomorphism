import Supplement.PolarPair.Translate

/-!
# Removing the diagonal from the second generator

The torus is supported at 2 and 3, away from the elementary matrix
and every factor of the packet. Raising to the square of the field
order recovers the torus, including when it is trivial.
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
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 16 ≤ n} {s : ℕ}

theorem first_edge (m : 16 ≤ n) : site m 0 ≠ site m 1 := apart m (by decide)
theorem diagonal_edge (m : 16 ≤ n) : site m 2 ≠ site m 3 := apart m (by decide)

def diagonal (m : 16 ≤ n) (room : 5 ≤ Fintype.card (Fin n)) (u : Kˣ) :=
  (LinearPair.std K room).torus (diagonal_edge m) u

namespace Packet
variable (B : Packet C m)

def joined := linear C (BlockTest.move K (first_edge m) 1) * B.matrix

def second (room : 5 ≤ Fintype.card (Fin n)) (u : Kˣ) :=
  linear C (diagonal m room u) * B.joined

theorem second_mem (room : 5 ≤ Fintype.card (Fin n)) (u : Kˣ) :
    B.second room u ∈ Recognition.Derived O := by
  have k : 4 < n := by omega
  exact (Recognition.Derived O).mul_mem (linear_mem C k _)
    ((Recognition.Derived O).mul_mem (linear_mem C k _) B.mem)

theorem away (room : 5 ≤ Fintype.card (Fin n)) (u : Kˣ) :
    Commute (linear C (diagonal m room u)) B.matrix := by
  have k := linear_iso C (by omega) (diagonal m room u)
  have w := (LinearPair.std K room).torus_weight (diagonal_edge m) u
  have p (i : Fin n) (h : 4 ≤ i.val) : scalars (site m 2) (site m 3) u i = 1 := by
    have t : (site m 2).val = 2 := rfl
    have v : (site m 3).val = 3 := rfl
    rw [scalars,if_neg (by omega),if_neg (by omega)]
  have e (i : Fin n) (h : 4 ≤ i.val) :
      linear C (diagonal m room u) (E C i) = E C i := by
    rw [diagonal,on_E C w,p i h,Units.val_one,one_smul,Equiv.refl_apply]
  have l (i : Fin n) (h : 4 ≤ i.val) :
      linear C (diagonal m room u) (F C i) = F C i := by
    rw [diagonal,on_F C w,p i h,Units.val_one,map_one,inv_one,one_smul,Equiv.refl_apply]
  have v := e (site m 8) (by change 4 ≤ 8; decide)
  refine Commute.mul_right (Commute.mul_right (Commute.mul_right ?_ ?_) ?_) ?_
  · apply Commute.list_prod_right
    intro f h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (B.slides i).commutes k (e _ (by change 4 ≤ 10+i.val; omega)) (tail_fixed C _ _)
  · exact B.minus.commutes k (l _ (by change 4 ≤ 4; decide)) (l _ (by change 4 ≤ 5; decide))
  · exact B.long.slide.commutes k v (map_zero _)
  exact B.plus.commutes k v (e _ (by change 4 ≤ 9; decide))

theorem separate [Fintype K] (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (u : Kˣ) (q : B.second room u ∈ H) : linear C (diagonal m room u) ∈ H ∧ B.joined ∈ H := by
  have b := B.clear w (by decide : 0 ≤ 3) (by change 0 ≤ 3; decide : (site m 0).val ≤ 3)
    (by change 1 ≤ 3; decide : (site m 1).val ≤ 3) (Or.inl (by decide)) (first_edge m) 1
  rw [shift_zero] at b
  have t := (LinearPair.disjoint room (first_edge m) (diagonal_edge m)
    (apart m (by decide)) (apart m (by decide)) (apart m (by decide)) (apart m (by decide)) u).map
    (linear C)
  have e : u ^ Fintype.card K = u :=
    Units.ext (by rw [Units.val_pow_eq_pow_val,FiniteField.pow_card])
  have x := H.pow_mem q (Fintype.card K ^ 2)
  rw [second,joined,diagonal,(t.mul_right (B.away room u)).mul_pow,b.symm.mul_pow,B.power w,mul_one,
    ←map_pow,←map_pow,sq,pow_mul,pow_mul ((BlockTest.move K (first_edge m) 1)),
    ←LinearPair.torus_pow,←LinearPair.torus_pow,e,e,LinearPair.power,
    FiniteField.cast_card_eq_zero,LinearPair.zero,one_pow,map_one,mul_one] at x
  exact ⟨x,(H.mul_mem_cancel_left x).mp q⟩

end Packet

end QIso.Supplement.PolarPair
