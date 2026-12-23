import Quasigroup.EnergyRectangle

/-! The grid-energy lemma for finite fields. Only a dependence on each fully occupied grid is required. All quantifiers range over arrays with repetitions allowed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Energy
open Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B]
  {I : Type w} [Fintype I] [DecidableEq I]
variable {K : Type t} [Field K] [Module K B]
  (f : A → B) (P : A → Prop)

variable [Fintype K]

def Dependent (K I : Type*) [Field K] [Module K B] :=
  ∀ W : Board I A, full P W → ¬LinearIndependent K (fun i : I × I => f (atCell W i))

theorem choose (v : Dependent f P K I) :
    ∃ a : I × I → K, (density P/Fintype.card K)^(Fintype.card I^2) ≤ density (holdsAt f P a) := by
  have h (W : Board I A) (u : full P W) : ∃ a : I × I → K, holdsAt f P a W := by
    obtain ⟨a,z,i,w⟩ := Fintype.not_linearIndependent_iff.mp (v W u)
    exact ⟨a,(fun b => w (congrFun b i)),u,z⟩
  obtain ⟨a,g⟩ := pigeon (p := full P) (q := holdsAt f P) h
  refine ⟨a, ?_⟩
  rw [div_pow]
  rw [Fintype.card_fun,Fintype.card_prod,← pow_two,Nat.cast_pow] at g
  exact (div_le_div_of_nonneg_right (all_cells (I := I) P) (by positivity)).trans g

theorem grid_lower (v : Dependent f P K I) :
    (density P/Fintype.card K)^(4*Fintype.card I^2) * (Fintype.card A:ℝ)^3 ≤
      addEnergy (graph f P) (graph f P) := by
  obtain ⟨a,e⟩ := choose f P v
  rw [mul_comm 4,pow_mul]
  have h := (pow_le_pow_left₀
    (pow_nonneg (div_nonneg (mass P) (Nat.cast_nonneg _)) _) e 4).trans (prob f P a)
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (direct f P)

omit [Fintype A] [Fintype K] [DecidableEq I] in
theorem rank [Finite B]
    (h : ∀ W : Board I A, full P W →
      ∃ V : Submodule K B, Module.finrank K V < Fintype.card I^2 ∧
        ∀ i : I × I, f (atCell W i) ∈ V) :
    Dependent f P K I := by
  intro W p lin
  obtain ⟨V,c,l⟩ := h W p
  let v (i : I × I) : V := ⟨f (atCell W i),l i⟩
  have good : LinearIndependent K v := LinearIndependent.of_comp V.subtype lin
  have e := good.fintype_card_le_finrank
  rw [Fintype.card_prod,← pow_two] at e
  exact c.not_ge e

end QIso.Energy

