import Quasigroup.ShearDiagonal

/-! An admissible upper parameter is a sum of paired entries, including
trace diagonals. This convention excludes unrestricted symmetric diagonals in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

structure Shape (K : Type u) [Field K] where
  σ : K ≃+* K
  invol : ∀ t, σ (σ t) = t
  η : K
  norm : η * σ η = 1

namespace Shape
variable (s : Shape K)

def star : K →+ K where
  toFun z := s.η * s.σ z
  map_zero' := by rw [map_zero,mul_zero]
  map_add' _ _ := by rw [map_add,mul_add]

theorem star_star (z : K) : s.star (s.star z) = z := by
  change s.η * s.σ (s.η * s.σ z) = _
  rw [map_mul,s.invol,← mul_assoc,s.norm,one_mul]

theorem star_mul (x y : K) : s.star (x*y) = s.star y * s.σ x := by
  change s.η * s.σ (x*y) = (s.η * s.σ y) * s.σ x
  rw [map_mul]
  ac_rfl

def pair (i j : I) (z : K) : Matrix I I K := single i j z + single j i (s.star z)

theorem exchange (i j : I) (z : K) : s.pair i j z = s.pair j i (s.star z) := by
  rw [pair,pair,s.star_star,add_comm]

theorem diagonal (i : I) (z : K) : s.pair i i z = single i i (z+s.star z) := by
  rw [pair,single_add]

inductive Good : Matrix I I K → Prop
  | zero : Good 0
  | entry (i j : I) (z : K) : Good (s.pair i j z)
  | add {X Y : Matrix I I K} : Good X → Good Y → Good (X+Y)

variable {s}

theorem Good.neg {X : Matrix I I K} (h : s.Good X) : s.Good (-X) := by
  induction h with
  | zero => rw [neg_zero]; exact .zero
  | entry i j z =>
    have e : -s.pair i j z = s.pair i j (-z) := by
      rw [pair,pair,map_neg,neg_add]
      congr 1 <;> ext a b <;> simp [single] <;> split <;> simp
    rw [e]
    exact .entry _ _ _
  | add _ _ a b => rw [neg_add]; exact .add a b

def parameters (s : Shape K) : AddSubgroup (Matrix I I K) where
  carrier := {X | s.Good X}
  zero_mem' := .zero
  add_mem' := Good.add
  neg_mem' := Good.neg

end Shape

end QIso.Parabolic
