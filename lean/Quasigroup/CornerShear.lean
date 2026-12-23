import Quasigroup.CornerBridge

/-! Use the equations Yg = gX and a single spare coordinate to
control diagonal changes by attainable off-diagonal blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

variable {s : R}

def Renames (L : ℕ → AddSubgroup R) (s : R) : Prop :=
  ∀ x ∈ L 1, ∃ y ∈ L 1, y*s = s*x

def Reversible (L : ℕ → AddSubgroup R) (s : R) : Prop :=
  ∀ y ∈ L 1, ∃ x ∈ L 1, y*s = s*x

def Off (B : Frame R I) (L : ℕ → AddSubgroup R) : Prop :=
  ∀ x ∈ L 1, ∀ i j, i ≠ j → B.entry x i j ∈ block B L 1

def Still (B : Frame R I) (s : R) (k : I) :=
  B.g k*s = B.g k ∧ s*B.f k = B.f k

structure Local (B : Frame R I) (s : R) (i j : I) (a b : R) : Prop where
  diff : i ≠ j
  row : B.g i*s = B.g i + a*B.g j
  col : s*B.f i = B.f i + B.f j*b
  others : ∀ k, i ≠ k → j ≠ k → Still B s k

namespace Local
variable (p : Local B s i j a b)
include p

theorem apply_left (e : y*s = s*x) (k : I) (still : Still B s k) :
    B.entry y i k = B.entry x i k + a*B.entry x j k := by
  have t := congrArg (fun r => B.g i*r*B.f k) e
  dsimp only at t
  rw [mul_assoc,mul_assoc,still.2,←mul_assoc (B.g i) s,p.row,add_mul,add_mul] at t
  simpa only [Frame.entry,mul_assoc] using t

theorem apply_right (e : y*s = s*x) (k : I) (still : Still B s k) :
    B.entry y k i + B.entry y k j*b = B.entry x k i := by
  have t := congrArg (fun r => B.g k*r*B.f i) e
  dsimp only at t
  rw [mul_assoc,mul_assoc,p.col,mul_add,mul_add,←mul_assoc (B.g k) s,still.1] at t
  simpa only [Frame.entry,mul_assoc] using t

theorem diagonal (e : y*s = s*x) :
    B.entry y i i + B.entry y i j*b = B.entry x i i + a*B.entry x j i := by
  have t := congrArg (fun r => B.g i*r*B.f i) e
  dsimp only at t
  rw [mul_assoc,mul_assoc,p.col,mul_add,mul_add,←mul_assoc (B.g i) s,p.row,add_mul,add_mul] at t
  simpa only [Frame.entry,mul_assoc] using t

end Local

end QIso.Corners
