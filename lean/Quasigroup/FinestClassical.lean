import Quasigroup.FinestRetain

/-! A single-statement large-rank restriction for faithful finite prime-field actions. It uses no lower order formulas and does not assert a splitting of any central cover. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing Tensor.Problem.NaturalAction

variable {d l c : ℕ}
open Cut

structure MatrixCut (G : Type u) [Group G] (p d l : ℕ) [Fact p.Prime] where
  I : Type u
  [indices : Fintype I]
  Q : I → Problem.{u,u,u} p
  live : ∀ i, Live (Q i) (p^(l^2))
  T : ∀ i, Realization (retained (Q i) (p^(l^2)))
  rank : ∀ i, l ≤ (T i).rank
  size : ∑ i, (Q i).a ≤ d
  cut : Cut.Section G (∀ i, retained (Q i) (p^(l^2)))
  reserve : ∀ b : ℕ, cut.domain.index * p^((l+b)*∑ i, (Q i).a) ≤ p^((costLog d+(l+6+b))*d)

attribute [instance] MatrixCut.indices

variable [Finite G]

def QuasiCut.toMatrix (A : QuasiCut G p d l) (room : needed c d ≤ l^2) :
    MatrixCut G p d l where
  I := A.tall room
  Q j := A.Q j.val
  live j := A.live j.val
  T j := A.model room j.val
  rank := A.height room
  size := A.tall_volume room
  cut := A.large room
  reserve := A.credit room

theorem classical_restriction [FiniteDimensional (ZMod p) V]
    (law : PrimitiveLaw.{u,u,u} p c) (f : Function.Injective (SmallSlot.action G V))
    (cap : finrank (ZMod p) V ≤ d) (budget : needed c d ≤ l^2) :
    Nonempty (MatrixCut G p d l) :=
  ⟨(exact_restriction law f cap budget).some.toMatrix budget⟩

namespace MatrixCut
variable (A : MatrixCut G p d l)
omit [Finite G]

theorem total : ∑ i, (A.T i).degree * (A.T i).rank ≤ d :=
  (Finset.sum_le_sum (fun i _ => (A.T i).small)).trans A.size

theorem degree_mass : l * ∑ i, (A.T i).degree ≤ d := by
  rw [mul_comm,Finset.sum_mul]
  exact (Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (A.T i).degree (A.rank i))).trans A.total

theorem few : l * Fintype.card A.I ≤ d :=
  (Nat.mul_le_mul_left l (show Fintype.card A.I ≤ ∑ i, (A.T i).degree by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : A.I => 1)
      (g := fun i => (A.T i).degree) (fun i _ => (A.T i).positive))).trans A.degree_mass

theorem cost : A.cut.domain.index ≤ p^((costLog d+(l+6))*d) :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Fact.out : p.Prime).pos)).trans (A.reserve 0)

end MatrixCut

end QIso.Finest

