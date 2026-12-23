import Quasigroup.NaturalParameters
import Quasigroup.LeviWitness

/-! One row and the corresponding column suffice. The other positions follow from commutators through their common coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

open Module
variable {i j o : I}

theorem via (n : i ≠ j) (u : i ≠ o) (v : o ≠ j) (x : K)
    {g h : G} (a : ρ g = transvection i o x) (b : ρ h = transvection o j 1) :
    ρ ⁅g,h⁆ = transvection i j x := by
  have e := BlockTest.across n u v x 1
  rw [mul_one,commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul] at e
  have d := congrArg Subtype.val e
  apply ((Group.isUnit (h*g)).map ρ).mul_left_inj.mp
  rw [←map_mul,show ⁅g,h⁆ * (h*g) = g*h by rw [commutatorElement_def]; group,
    map_mul,map_mul,a,b,←Matrix.mul_assoc]
  exact d

variable [Module (ZMod p) K] [FiniteDimensional (ZMod p) K]

theorem from_star (o : I)
    (tests : ∀ i, i ≠ o → ∀ x ∈ Problem.linearBase p K,
      (∃ g, ρ g = transvection i o x) ∧ (∃ g, ρ g = transvection o i x)) :
    Full ρ := by
  have column (i : I) (n : i ≠ o) :=
    parameters_full ρ n (p := p) (fun x m => (tests i n x m).1)
  have row (i : I) (n : i ≠ o) :=
    parameters_full ρ n.symm (p := p) (fun x m => (tests i n x m).2)
  intro i j h x
  by_cases u : i = o
  · subst i; exact row _ h.symm x
  by_cases v : j = o
  · subst j; exact column _ h x
  obtain ⟨g,a⟩ := column i u x
  obtain ⟨t,b⟩ := row j v 1
  exact ⟨⁅g,t⁆,via ρ h u (Ne.symm v) x a b⟩

end QIso.Twins.Natural
