import Quasigroup.SimpleTrace

/-! A block flag for a representation over the prime field. The
regular representation is the intended input. The component map and
adapted basis witness correctness, but need not be known to compute
the successive kernels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v w t
variable {p : ℕ} [Fact p.Prime]
    {R : Type u} [Ring R] {ν : Type v} [Fintype ν] [DecidableEq ν]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {K : ι → Type t} [∀ j, Field (K j)] [∀ j, Algebra (ZMod p) (K j)]
    {m : ι → ℕ} {n : ℕ}

abbrev Blocks (K : ι → Type t) (m : ι → ℕ) :=
  ∀ j, Matrix (Fin (m j)) (Fin (m j)) (K j)

structure Diagram (p : ℕ) [Fact p.Prime] (R : Type u) [Ring R]
    (ν : Type v) [Fintype ν] [DecidableEq ν]
    {ι : Type w} [Fintype ι] [DecidableEq ι] (K : ι → Type t)
    [∀ j, Field (K j)] [∀ j, Algebra (ZMod p) (K j)]
    (m : ι → ℕ) (n : ℕ) where
  act : R →+* Matrix ν ν (ZMod p)
  π : R →+* Blocks K m
  onto : Function.Surjective π
  index : ν → Fin n
  triangular : ∀ x, (act x).BlockTriangular index
  typ : Fin n → ι
  hits : Function.Surjective typ
  degree : ι → ℕ
  b : ∀ j, Module.Basis (Fin (degree j)) (ZMod p) (K j)
  simple : ∀ x a, ((act x).toSquareBlock index a).charpolyRev =
      factor (b (typ a)) (π x (typ a))

namespace Diagram
variable (D : Diagram p R ν K m n)

def mult := copies D.typ

def stage (i : ℕ) := {x : R | ∀ j, ¬p^i ∣ D.mult j → D.π x j = 0}

theorem positive (j : ι) : 0 < D.mult j := by
  obtain ⟨a,rfl⟩ := D.hits j
  unfold mult copies
  apply Finset.card_pos.mpr
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem bounded (j : ι) : D.mult j ≤ n := by
  unfold mult copies
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

theorem start : D.stage 0 = Set.univ :=
  Set.eq_univ_of_forall (fun _ _ t => (t (by rw [pow_zero]; exact one_dvd _)).elim)

theorem last {i : ℕ} (hi : n < p^i) : D.stage i = {x | D.π x = 0} := by
  ext x
  refine ⟨fun h => ?_,fun h j _ => congrFun (show D.π x = 0 from h) j⟩
  change D.π x = 0
  apply _root_.funext
  intro j
  exact h _ (fun d => hi.not_ge ((Nat.le_of_dvd (D.positive j) d).trans (D.bounded j)))

def test (i : ℕ) (x y : R) : ZMod p := (D.act (x*y)).charpolyRev.coeff (p^i)

theorem formula (i : ℕ) (x : R) (hx : x ∈ D.stage i) (y : R) :
    D.test i x y = ∑ j ∈ live p i D.mult, ((D.mult j / p^i : ℕ) : ZMod p) *
      (-Algebra.trace (ZMod p) (K j) (D.π x j * D.π y j).trace) := by
  have off (j : ι) (inactive : ¬p^i ∣ copies D.typ j) :
      factor (D.b j) (D.π (x*y) j) = 1 := by
    rw [map_mul,Pi.mul_apply,hx j inactive,zero_mul,factor_zero]
  unfold test
  rw [visible D.typ (D.triangular _) (fun j => factor (D.b j) (D.π (x*y) j))
    (D.simple _) (fun _ => factor_one _ _) i off]
  apply sum_congr rfl
  intro j _
  rw [factor_linear,map_mul,Pi.mul_apply]
  rfl

end Diagram
end QIso.Multiplicity
