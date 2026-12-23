import Quasigroup.DiagonalActionFilter
import Quasigroup.StateUnion

/-! A target pullback by the action of u represents the right operand of u times g. Filter the returned coset before restoring u on the left. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
variable [Fintype I]
open Numbering.Paper
open Glue Schreier
variable {Z : Type z} [MulAction (Changes A) X] (c e : X → Z)

def moved (r : Delta A) (x : X) := e (representative A r • x)

def target (a : ℕ) (r : Delta A) := color A a (moved A e r)

def Plan (T d n a k : ℕ) (U : Delta A → Program A a) :=
  Shared A (classes A) (color A a c) (target A e a) T d n k U

def restore (n : ℕ) (U : Delta A → Program A a) (r : Delta A) :=
  Records.shift (representative A r) (retain (determinant A) (compute A n (U r)))

variable [Finite X] {b : ℝ} (h : Space A (Nat.card X) a b)
  {k : ℕ} {U : Delta A → Program A a} (p : Plan A c e T d n a k U)
include h

theorem local_test (r : Delta A) (g : Changes A) (hg : determinant A g = 1) :
    test A (color A a c) g (target A e a r) ↔
      ScalarOrbit.Matches c e (representative A r*g) := by
  rw [target,pull A h _ _ _ hg]
  exact forall_congr' fun x => by rw [moved,MulAction.mul_smul,eq_comm]

omit [Fintype I] [MulAction (Changes A) X] [Finite X] in
theorem det_iff (r : Delta A) (g : Changes A) :
    determinant A ((representative A r)⁻¹*g) = 1 ↔ determinant A g = r := by
  rw [map_mul,map_inv,det_rep A h,inv_mul_eq_one,eq_comm]

include p
theorem restored (r : Delta A) (g : Changes A) :
    (reply (restore A n U r)).denotes g ↔
      ScalarOrbit.Matches c e g ∧ determinant A g = r := by
  have u := Shared.correct (show Shared A (classes A) (color A a c) (target A e a) T d n k U
    from p) (show r ∈ classes A from mem_univ r)
  rw [restore,Records.shift_eq,retained,← u,det_iff A h]
  refine and_congr_left fun m => ?_
  dsimp only
  rw [local_test A c e h _ _ ((det_iff A h r g).mpr m),mul_inv_cancel_left]

end QIso.DiagonalAction

