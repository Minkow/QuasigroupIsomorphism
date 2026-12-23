import Quasigroup.CorrectDecode
import Quasigroup.CorrectRoot
import Quasigroup.DistanceRigid

/-! A deterministic correction for every table in the accuracy window. The decoder takes the input function and three integers. It receives no list of phases. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

variable {X : Type u} [AddCommGroup X] [Fintype X] [Module (ZMod n) X]
  {Z : Type w} [DecidableEq Z] {F P : X → Z} {z : Z}
open Forecast

def predict (n T d : ℕ) [NeZero n] [Module (ZMod n) X] (F : X → Z) :=
  decode n (rows T (slots d)) (slots d) F

def mistake (n T d : ℕ) [NeZero n] [Module (ZMod n) X] (F : X → Z) (x : X) :=
  predict n T d F x ≠ F x

variable (sq : Squarefree n) (base : n ≤ 2^T)
include sq base

theorem restore (b : Enough T d) (h : Near F P n d) :
    predict n T d F = P := by
  rw [predict,slots_eq]
  refine decode_exact sq (primitive_gap base _) h.1 ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.2 (by positivity)) (by norm_num)) (frame_gap b base)

theorem rare (b : Enough T d) (h : Near F P n d) :
    Fourier.density (mistake n T d F) ≤ dyadic (finalBits d) := by
  unfold mistake
  rw [restore sq base b h]
  exact h.2

variable {Y : Type v} [AddCommGroup Y] [Fintype Y] [Module (ZMod n) Y]
    {G : Y → Z} (e : X ≃+ Y) (same : ∀ x, G (e x) = F x)
include same

theorem align (x : X) : predict n T d G (e x) = predict n T d F x :=
  decode_natural sq (primitive_gap base _) e same x

theorem align_mistake (x : X) : mistake n T d G (e x) ↔ mistake n T d F x := by
  rw [mistake,mistake,align sq base e same,same]

end QIso.Correct

