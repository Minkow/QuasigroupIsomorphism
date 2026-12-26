import Supplement.PolarPair.Support

/-!
# The diagonal signs and the three factors of the packet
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

variable {m : 8 ≤ n}

def changeSigns (C : Chart O n) (p : 5 ≤ Fintype.card (Fin n)) (e : i ≠ j) :=
  linear C (Rotation.signs K p e)

variable (p : 5 ≤ Fintype.card (Fin n))

theorem sign_E (C : Chart O n) (e : i ≠ j) {k : Fin n} (a : k ≠ i) (b : k ≠ j) :
    changeSigns C p e (E C k) = E C k := by
  have l := (LinearPair.std K p).torus_weight e (-1)
  rw [changeSigns,Rotation.signs,on_E C l,scalars,if_neg a,if_neg b,Units.val_one,
    one_smul,Equiv.refl_apply]

theorem sign_F (C : Chart O n) (e : i ≠ j) {k : Fin n} (a : k ≠ i) (b : k ≠ j) :
    changeSigns C p e (F C k) = F C k := by
  have l := (LinearPair.std K p).torus_weight e (-1)
  rw [changeSigns,Rotation.signs,on_F C l,scalars,if_neg a,if_neg b,Units.val_one,map_one,
    inv_one,one_smul,Equiv.refl_apply]

namespace Packet
variable (B : Packet C m)

theorem tail_sign {i j : Fin 8} (e : site m i ≠ site m j) (lo : i.val < 6) (hi : j.val < 6) :
    Commute (changeSigns C p e) (bundle B.a) := by
  apply Commute.list_prod_right
  intro g l
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp l
  exact (B.slides k).commutes (linear_iso C (by omega) _)
    (sign_E p C e (before m lo k) (before m hi k)) (tail_fixed C _ _)

theorem neg_sign (e : i ≠ j) (x : site m 2 ≠ i) (y : site m 2 ≠ j)
    (z : site m 3 ≠ i) (w : site m 3 ≠ j) : Commute (changeSigns C p e) B.neg :=
  B.minus.commutes (linear_iso C (by omega) _) (sign_F p C e x y) (sign_F p C e z w)

theorem pos_sign (e : i ≠ j) (x : site m 4 ≠ i) (y : site m 4 ≠ j)
    (z : site m 5 ≠ i) (w : site m 5 ≠ j) :
    Commute (changeSigns C p e) (B.central * B.pos) := by
  have k := linear_iso C (by omega) (Rotation.signs K p e)
  have a := sign_E p C e x y
  exact (B.long.slide.commutes k a (map_zero _)).mul_right
    (B.plus.commutes k a (sign_E p C e z w))

theorem packet_sign : Commute (changeSigns C p (first_edge m)) B.matrix := by
  rw [matrix,mul_assoc (bundle B.a * B.neg)]
  refine ((B.tail_sign p _ (by decide) (by decide)).mul_right
    (B.neg_sign p _ ?_ ?_ ?_ ?_)).mul_right (B.pos_sign p _ ?_ ?_ ?_ ?_)
  all_goals exact apart m (by decide)

theorem residual_sign (r : site m 1 ≠ site m 2) (s : site m 1 ≠ site m 4) :
    Commute (changeSigns C p s) (MulAut.conj (changeSigns C p r) B.matrix * B.matrix⁻¹) := by
  rw [matrix,mul_assoc (bundle B.a * B.neg)]
  refine Rotation.inner ((Rotation.commute p s r).map (linear C))
    (B.tail_sign p _ (by decide) (by decide)) (B.pos_sign p _ ?_ ?_ ?_ ?_)
    (B.tail_sign p _ (by decide) (by decide)) (B.neg_sign p _ ?_ ?_ ?_ ?_)
  all_goals exact apart m (by decide)

end Packet

end QIso.Supplement.PolarPair
