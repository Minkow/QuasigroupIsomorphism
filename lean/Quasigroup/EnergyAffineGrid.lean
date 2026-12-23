import Quasigroup.EnergyAgreement

/-! Grid dependence yields affine agreement on an explicit fraction. The input density is only a lower bound and the function need only be defined correctly on its domain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]
  [Fintype A] [Fintype B] {m : ℕ}
  (D : Scale (A × B)) (S : Finset (A × B))

open Fourier
variable {K : Type w} [Field K] [Fintype K] [Module K B]
  {I : Type t} [Fintype I] [DecidableEq I]
  (f : A → B) (P : A → Prop) {γ : ℝ}

def gridValue (K I : Type*) [Fintype K] [Fintype I] (γ : ℝ) :=
  (γ/Fintype.card K)^(4*Fintype.card I^2)

theorem value_pos (K I : Type*) [Fintype K] [Nonempty K] [Fintype I] (p : 0 < γ) :
    0 < gridValue K I γ :=
  pow_pos (div_pos p (Nat.cast_pos.mpr Fintype.card_pos)) _

theorem power_irrel {G : Type*} [AddCommGroup G] (T : Finset G) [d : DecidableEq G] :
    power T = (addEnergy T T:ℝ) := by
  unfold power
  have e : d = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  rw [e]

omit [Fintype B] in
theorem smaller (h : γ ≤ density P) (p : 0 < γ)
    (v : Dependent f P K I) :
    gridValue K I γ * num (graph f P)^3 ≤ power (graph f P) := by
  have q : density P ≤ 1 := mean_bound fun _ => cap _
  have n : num (graph f P) ≤ Fintype.card A := by
    rw [population]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) q
  rw [power_irrel]
  unfold gridValue
  refine le_trans ?_ (grid_lower f P v)
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg p.le (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) _)
      (pow_le_pow_left₀ (num_zero _) n 3) (pow_nonneg (num_zero _) _)
        (value_pos K I (p.trans_le h)).le

theorem partial_agreement (sq : Squarefree D.m) (p : 0 < γ) (h : γ ≤ density P)
    (v : Dependent f P K I) :
    ∃ (L : A →+ B) (b : B),
      γ ≤ lossFactor D (gridValue K I γ) * density (agrees f P L b) := by
  have r : 0 < (Fintype.card A:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ne : (graph f P).Nonempty := by
    rw [← num_pos,population]
    exact mul_pos (p.trans_le h) r
  obtain ⟨L,b,e⟩ := graph_agreement D _ sq (partial_unique f P)
    ne (value_pos _ _ p) (smaller f P h p v)
  rw [hits_eq,population,← mul_assoc] at e
  exact ⟨L,b,h.trans (le_of_mul_le_mul_right e r)⟩

end QIso.Energy

