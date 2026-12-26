import Supplement.PolarPair.Support

/-!
# The diagonal signs and the two factors of the packet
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

variable {m : 4 ≤ n}

def changeSigns (C : Chart O n) (e : i ≠ j) :=
  linear C (Rotation.signs K e)

theorem sign_E (C : Chart O n) (e : i ≠ j) {k : Fin n} (a : k ≠ i) (b : k ≠ j) :
    changeSigns C e (E C k) = E C k := by
  have l := SL.weights e (-1 : Kˣ)
  rw [changeSigns,Rotation.signs,on_E C l,scalars,if_neg a,if_neg b,Units.val_one,
    one_smul,Equiv.refl_apply]

theorem sign_F (C : Chart O n) (e : i ≠ j) {k : Fin n} (a : k ≠ i) (b : k ≠ j) :
    changeSigns C e (F C k) = F C k := by
  have l := SL.weights e (-1 : Kˣ)
  rw [changeSigns,Rotation.signs,on_F C l,scalars,if_neg a,if_neg b,Units.val_one,map_one,
    inv_one,one_smul,Equiv.refl_apply]

namespace Packet
variable (B : Packet C m)

theorem neg_sign {k l : Fin 4} (e : site m k ≠ site m l) (x : 2 ≠ k) (y : 2 ≠ l) :
    Commute (changeSigns C e) B.a := by
  apply B.fst.commutes (linear_iso C _) (sign_F C e (apart m x) (apart m y))
  rw [map_add,tail_fixed]
  congr 1
  rcases B.branch with ⟨j,s,a,_⟩|⟨a,_⟩
  · rw [a]
    exact sign_F C e (low_away _ s).symm (low_away _ s).symm
  rw [a,map_zero]

theorem pos_sign {k l : Fin 4} (e : site m k ≠ site m l) (x : 3 ≠ k) (y : 3 ≠ l) :
    Commute (changeSigns C e) B.r := by
  apply B.snd.commutes (linear_iso C _) (sign_E C e (apart m x) (apart m y))
  rw [map_add,tail_fixed]
  congr 1
  rcases B.branch with ⟨j,s,_,a⟩|⟨_,a,_⟩
  · rw [a]
    exact sign_E C e (low_away _ s).symm (low_away _ s).symm
  rw [a,map_zero]

theorem packet_sign : Commute (changeSigns C (first_edge m)) B.matrix := by
  exact (B.neg_sign _ (by decide) (by decide)).mul_right (B.pos_sign _ (by decide) (by decide))

theorem residual_sign (r : site m 1 ≠ site m 2) (s : site m 1 ≠ site m 3) :
    Commute (changeSigns C s) (MulAut.conj (changeSigns C r) B.matrix * B.matrix⁻¹) :=
  Rotation.inner ((Rotation.commute s r).map (linear C))
    (B.pos_sign _ (by decide) (by decide)) (B.neg_sign _ (by decide) (by decide))

end Packet
end QIso.Supplement.PolarPair
