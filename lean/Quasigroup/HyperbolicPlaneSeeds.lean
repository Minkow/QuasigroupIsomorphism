import Quasigroup.HyperbolicPlaneRoots

/-! Obtain the two initial normalizing roots on any one test plane. The rank bound comes solely from the four-bracket argument. -/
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

omit [Fintype D] [DecidableEq D] in
theorem two_seeds (top : Carries s P (upRoot s e j))
    (bottom : Carries s P (downRoot s e j)) : ∀ d, Seed s P d := by
  have m := distinct e j
  intro d
  cases d
  · refine ⟨neg K i₀,(-s.η) • pos K i₀,neg K i₁,(-s.η) • pos K i₁,
      rfl,(show Faces true (pos K i₀) from rfl).scale _,rfl,
      (show Faces true (pos K i₁) from rfl).scale _,(standard s _).reorient,
      (standard s _).reorient,?_,bottom⟩
    rw [scale',show s.form (neg K i₁) (pos K i₀) = 0 from symm
      (by rw [neg_read]; exact Pi.single_eq_of_ne m.symm _),mul_zero]
  exact ⟨pos K i₀,neg K i₀,pos K i₁,neg K i₁,rfl,rfl,rfl,rfl,
    standard s _,standard s _,by rw [neg_read]; exact Pi.single_eq_of_ne m _,top⟩

theorem from_planes (p : ℕ) (sign : p = 2 → s.η = -1) (r : 12 < Fintype.card I)
    (base : Carries s P 1)
    (give : ∀ g ∈ elementaryGroup s I,
      (∀ i : D, Commute g (actOn s e i (PlanarSL.turn K p))) → Carries s P g)
    (j : D) :
    elementaryGroup s I ≤ P := by
  apply spanning base _ r
  apply two_seeds s e j
  · exact give _ (Flat.basic _) (fun i => comm_up s e j i sign)
  exact give _ (Flat.basic _) (fun i => comm_down s e j i sign)

end QIso.Hyperbolic

