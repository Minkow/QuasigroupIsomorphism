import Quasigroup.JointPrimeForm

/-! The normalizer pulls an invariant form back to another invariant form. On the kernel of the field action the resulting ratios multiply as field elements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace PrimeForm
open commuting
variable {B : LinearMap.BilinForm (ZMod p) Q.X}

variable (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
  (fix : Fixed R B) (nz : B ≠ 0)

include n fix

theorem pullback (g r : Q.Marginal) (hr : r ∈ R) (x y : Q.X) :
    B (g.val (r.val x)) (g.val (r.val y)) = B (g.val x) (g.val y) := by
  have e := fix _ (n.conj_mem _ hr g) (g.val x) (g.val y)
  simp only [comp,commuting.inv] at e
  exact e

include irr nz

theorem scalar (g : Q.Marginal) : ratio irr fix nz g ∈ commuting R := by
  intro r x
  apply (bijective irr fix nz).1
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := r.val.val.surjective y
  rw [identity,pullback n fix g _ r.property,fix _ r.property,identity]

def weight (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
    (fix : Fixed R B) (nz : B ≠ 0) (g : Q.Marginal) : commuting R :=
  ⟨ratio irr fix nz g,scalar n irr fix nz g⟩

theorem read (g : Q.Marginal) (x y : Q.X) :
    B ((weight n irr fix nz g).val x) y = B (g.val x) (g.val y) :=
  identity irr fix nz g x y

theorem one : weight n irr fix nz 1 = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply (bijective irr fix nz).1
  apply LinearMap.ext
  intro y
  exact read n irr fix nz 1 x y

theorem product (lin : H ≤ (fieldAction n).ker)
    (g h : Q.Marginal) (hh : h ∈ H) :
    weight n irr fix nz (g*h) = weight n irr fix nz h * weight n irr fix nz g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply (bijective irr fix nz).1
  apply LinearMap.ext
  intro y
  let u := weight n irr fix nz g
  change B ((weight n irr fix nz (g*h)).val x) y = B ((weight n irr fix nz h).val (u.val x)) y
  rw [read,read,comp,comp,←(kernel_iff n h).mp (lin hh) u]
  exact (read n irr fix nz g (h.val x) (h.val y)).symm

end PrimeForm

end QIso.Tensor.Problem
