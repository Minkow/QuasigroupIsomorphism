import Quasigroup.PlaneScanPair

/-! If the null filter contains all true null vectors, a pair is found. If it accepts only true null vectors, every result yields a valid normalized pair. These directions are used separately. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Z)
    (j : Z →+ D.V) (L : List D.V) {n : ℕ}
namespace View
variable {D B U M c O j L} (h : View D B M c O j L)
include h

theorem fits (x y : Z) :
    canUse D B U (j x,j y) = true ↔ O.B x x = 0 ∧ O.B y y = 0 ∧ O.B y x ≠ 0 ∧
      U (j x) = 0 ∧ U (j y) = 0 := by
  simp only [canUse,decide_eq_true_eq,ne_eq,h.perp]

theorem can_pick [Finite K] [Finite Z] (e : Enough D U O j) (r : 5 ≤ finrank K Z) :
    ∃ z, pick D B U L = some z := by
  letI : FiniteDimensional K Z := Module.Finite.of_finite
  obtain ⟨P⟩ := O.pair r
  refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨(j P.u,j P.v),List.mem_product.mpr ⟨h.contains _,h.contains _⟩,?_⟩)
  exact (h.fits _ _).mpr ⟨P.uu,P.vv,by rw [P.vu]; exact one_ne_zero,e _ P.qu,e _ P.qv⟩

theorem picked (s : Sound D U O j) {z : D.V × D.V} (t : pick D B U L = some z) :
    ∃ x y, Good O x y ∧ z = (j x,j y) := by
  obtain ⟨u,v⟩ := z
  unfold pick at t
  obtain ⟨m,n⟩ := List.mem_product.mp (List.mem_of_find?_eq_some t)
  obtain ⟨x,rfl⟩ := (h.full _).mp m
  obtain ⟨y,rfl⟩ := (h.full _).mp n
  obtain ⟨a,b,d,p,q⟩ := (h.fits x y).mp (List.find?_some t)
  exact ⟨x,y,⟨a,b,d,s _ p,s _ q⟩,rfl⟩

end View

end QIso.PlaneScan

