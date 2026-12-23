import Quasigroup.QuotientScanBlock

/-! The disjoint union has a base of at most the original dimension and degree at most the original number of vectors. A zero-dimensional input contributes no points. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Finest
open FlagScan RowScan
variable {p d l c : ℕ} [Fact p.Prime] 
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
    (π : G →* W) (A : ∀ i, Deck (F.Q i).X)
include vol room law

structure Fits {R : Type u} [Group R] (p d : ℕ) (D : Data R) : Prop where
  length : D.points.length ≤ d
  degree : Nat.card D.X ≤ p^d
  zero : d = 0 → Nat.card D.X = 0

theorem weight (J : List I) (n : J.Nodup) :
    Fits p d (Data.pack (block F π A vol room law) J) := by
  have a := Data.packed_len_le (block F π A vol room law) J n
  have b := Data.packed_deg_le (block F π A vol room law) J n
  simp only [array_len] at a
  simp only [array_deg] at b
  refine ⟨a.trans vol,b.trans ?_,?_⟩
  · exact (sum_powers p _ F.pos _).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos vol)
  · intro z
    haveI : IsEmpty I := ⟨fun i => (F.pos i).not_ge ((F.dimension vol i).trans_eq z)⟩
    exact Nat.eq_zero_of_le_zero (b.trans (by simp))

end QIso.QuotientScan

