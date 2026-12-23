import Quasigroup.KernelMatrix

/-! Iterate just the numerical matrices. The definition never
refers to survivors, nilpotence or the unknown radical. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial Multiplicity
universe u w
variable {R : Type u} [Ring R] {ν : Type w} [Fintype ν] [DecidableEq ν]
    {p : ℕ} [Fact p.Prime] (ρ : R →+* Matrix ν ν (ZMod p)) [Module (ZMod p) R]

open Module
variable [FiniteDimensional (ZMod p) R]

def update (i : ℕ) (S : Submodule (ZMod p) R) : Submodule (ZMod p) R :=
  let b := finBasis (ZMod p) S
  let m := Matrix.toLin' (coefficients ρ i b)
  (LinearMap.ker m).map (S.subtype.comp b.equivFun.symm.toLinearMap)

def run : ℕ → Submodule (ZMod p) R
  | 0 => ⊤
  | i+1 => update ρ i (run i)

theorem update_eq (i : ℕ) : update ρ i (survivors ρ i) = survivors ρ (i+1) := by
  let S := survivors ρ i
  let b := finBasis (ZMod p) S
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (numerical ρ i b u).mp hu
  intro hx
  let a : S := ⟨x,((batch ρ p i x).mp hx).1⟩
  refine ⟨b.equivFun a,(numerical ρ i b _).mpr ?_,?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    exact hx
  change (b.equivFun.symm (b.equivFun a)).val = _
  rw [LinearEquiv.symm_apply_apply]

theorem invariant (i : ℕ) : run ρ i = survivors ρ i := by
  induction i with
  | zero =>
    ext x
    rw [run,mem,pow_zero]
    exact iff_of_true Submodule.mem_top (start _ _)
  | succ i ih => rw [run,ih,update_eq]

theorem numerical_radical [Finite R] (faithful : Function.Injective ρ) (x : R) :
    x ∈ run ρ (Nat.log p (Fintype.card ν) + 1) ↔ x ∈ Ring.jacobson R := by
  rw [invariant,restricted_eq ρ faithful]

def count (n : ℕ) := ∑ i ∈ Finset.range n, (finrank (ZMod p) (run ρ i))^2

theorem pairs (n : ℕ) : count ρ n ≤ n * (finrank (ZMod p) R)^2 := by
  have t (i : ℕ) := Nat.pow_le_pow_left (run ρ i).finrank_le 2
  exact (Finset.sum_le_sum (s := Finset.range n) (fun i _ => t i)).trans (by simp)

end QIso.DirectRadical
