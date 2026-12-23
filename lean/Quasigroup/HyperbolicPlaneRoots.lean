import Quasigroup.HyperbolicRotation
import Quasigroup.HyperbolicPlaneCycle

/-! Two roots centralizing every plane test simultaneously. Their actions on the test plane and its dual are checked separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}
open Matrix Planes Planes.PlanarSL
variable [DecidableEq I] {D : Type w} [Fintype D] [DecidableEq D]
    (s : Shape K) (e : I ≃ Fin 2 × D) (j a : D)
local notation "i₀" => e.symm (0,j)
local notation "i₁" => e.symm (1,j)
variable {p : ℕ} 

def upRoot := (show Faces true (pos K i₀) from rfl).flat
  (show Faces true (pos K i₁) from rfl) s |>.aut

def downRoot := (show Faces false (neg K i₀) from rfl).flat
  (show Faces false (neg K i₁) from rfl) s |>.aut

theorem comm_up (sign : p = 2 → s.η = -1) :
    Commute (upRoot s e j) (actOn s e a (PlanarSL.turn K p)) := by
  symm
  by_cases u : j = a
  · subst a
    by_cases n : p = 2
    · rw [PlanarSL.turn,if_pos n]
      exact (actOn_safe s e j _).comm_rotation _ (sign n)
        (cycle_pos_zero s e j) (cycle_pos_one s e j)
    rw [PlanarSL.turn,if_neg n]
    exact (actOn_safe s e j _).comm_neg _ (minus_pos s e j 0) (minus_pos s e j 1)
  exact (actOn_safe s e a _).comm _ (fixed_pos s e a j _ u 0) (fixed_pos s e a j _ u 1)

theorem comm_down (sign : p = 2 → s.η = -1) :
    Commute (downRoot s e j) (actOn s e a (PlanarSL.turn K p)) := by
  symm
  by_cases u : j = a
  · subst a
    by_cases n : p = 2
    · rw [PlanarSL.turn,if_pos n]
      exact (actOn_safe s e j _).comm_dual _ (sign n)
        (cycle_neg_zero s e j) (cycle_neg_one s e j)
    rw [PlanarSL.turn,if_neg n]
    exact (actOn_safe s e j _).comm_neg _ (minus_neg s e j 0) (minus_neg s e j 1)
  exact (actOn_safe s e a _).comm _ (fixed_neg s e a j _ u 0) (fixed_neg s e a j _ u 1)

omit [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem distinct : i₀ ≠ i₁ := by
  intro h
  exact zero_ne_one (congrArg Prod.fst (e.symm.injective h))

end QIso.Hyperbolic

