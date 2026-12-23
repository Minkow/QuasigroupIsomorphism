import Quasigroup.DetectorPair

/-! A simple section in degree at most two has a single short word witness. No sum of isotypic copies or field extension is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} {N : I → Space.{u,i} p H} {n : ℕ}

open scoped TensorProduct
open Module BlockTest
attribute [local instance] contra diagonal
variable {m : ℕ}
set_option maxHeartbeats 1040000

def Fits (N : I → Space.{u,i} p H) (m : ℕ) :=
  0 < m ∧ ∀ a, finrank (ZMod p) (N a).U ≤ m

variable {Y : Type i} [AddCommGroup Y] [DistribMulAction H Y] [Finite Y]

theorem letters (size : Fits N m) (h : Degree N 2 Y) : Nonempty (Mixed.Word p m H Y) := by
  obtain ⟨l,k,⟨R⟩⟩ := h
  match l with
  | [] => exact ⟨.short (small (line p H) R (rank_line.le.trans size.1))⟩
  | [a] => exact ⟨.short (small (word N [a]) R ((rank_one N a).le.trans (size.2 a)))⟩
  | [a,b] => exact ⟨pair (N a) (word N [b]) (size.2 a) ((rank_one N b).le.trans (size.2 b)) R⟩
  | _ :: _ :: _ :: _ => simp at k

def letter (size : Fits N m) (h : Degree N 2 Y) : Mixed.Word p m H Y :=
  Classical.choice (letters size h)

def one (a : Mixed.Word p m H Y) : Mixed.WordSum p m H Y where
  count := 1
  space := fun _ => Y
  word := fun _ => a
  relation := {
    rel := fun f y => f 0 = y
    zero := rfl
    sub := by rintro _ _ _ _ rfl rfl; rfl
    equiv := by rintro _ _ _ rfl; rfl
    unique := fun h k => h.symm.trans k
    onto := fun y => ⟨fun _ => y,rfl⟩ }

end QIso.Detector

