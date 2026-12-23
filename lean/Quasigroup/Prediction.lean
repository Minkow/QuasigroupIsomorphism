import Quasigroup.Graphs
import Quasigroup.Correlation
import Quasigroup.QuadIntegrate

/-! Complete Fourier estimate from a graph family, a spectral cutoff and
an orthogonal predictor. Existence of the family is a separate combinatorial question. -/
namespace QIso.Fourier
open Finset
noncomputable section
variable {G I J : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [Fintype J]

/-- The exact error, without asymptotic notation or an inverse-theorem hypothesis. -/
theorem prediction (B : J → Form G) (bad : G → Prop)
    (f : G → ℂ) (q : I → Phase G) (c : I → ℂ) (r ρ : ℝ)
    (hsub : ∀ A ∈ Set.range B, ∀ T ∈ Set.range B, A - T ∈ Set.range B)
    (htrans : ∀ j, transpose (B j) ∈ Set.range B)
    (hrank : ∀ A ∈ Set.range B, A ≠ 0 → density (fun h => A h = 0) ≤ r^2)
    (hr : 0 ≤ r) (hρ : Fintype.card I * r ≤ ρ) (h4 : r^2 ≤ (4*ρ^2)^4)
    (hgraph : ∀ h, ¬ bad h → ∀ ξ, (∀ j, B j h ≠ ξ) → ‖hat (diff f h) ξ‖ ≤ ρ)
    (hq : ∀ i, (q i).B ∈ Set.range B) (hi : Function.Injective fun i => (q i).B)
    (hcut : ∀ t : Phase G, t.B ∈ Set.range B → (∀ i, (q i).q ≠ t.q) →
      ‖mean (t.remove f)‖ ≤ ρ)
    (hc : ∀ i, ‖c i‖ ≤ 1)
    (hproj : ∀ i, mean ((q i).remove (f - predict q c)) = 0)
    (hu : Small (f - predict q c)) :
    cube (f - predict q c) ≤ density bad +
      ((1 + 3 * Fintype.card I) * ρ)^2 + Fintype.card J * (4 * ρ^2) := by
  let u := f - predict q c
  have hs (p : Phase G) (hp : p.B ∈ Set.range B) (χ : Dual G) :
      ‖hat (p.remove u) χ‖ ≤ 2 * ρ := by
    rw [p.shift_hat]
    refine (p.shift χ).residual hc hr hρ f hproj (hcut _ hp) ?_
    exact fun i hn => hrank _ (hsub _ (hq i) _ hp) (sub_ne_zero.mpr hn)
  have hb (j : J) : beta u (B j) ≤ 4 * ρ^2 := by
    refine graph_bound hu (B j) ?_ ?_
    · intro he
      obtain ⟨p, hp⟩ := (integrable _).mpr he
      exact ⟨p, hp, hs p ⟨j, hp.symm⟩⟩
    · exact fun hn => (hrank _ (hsub _ ⟨j, rfl⟩ _ (htrans j)) (sub_ne_zero.mpr hn)).trans h4
  have ho (h : G) (hh : ¬ bad h) (ξ : Dual G) (hξ : ∀ j, B j h ≠ ξ) :
      ‖hat (diff u h) ξ‖ ≤ (1 + 3 * Fintype.card I) * ρ := by
    refine off_graph hc f h ξ ρ (hgraph h hh ξ hξ) ?_ (fun i => hs (q i) (hq i) _)
    intro i
    have hn : (q i).B h - ξ ≠ 0 := by
      obtain ⟨j, hj⟩ := hq i
      rw [← hj]
      exact sub_ne_zero.mpr (hξ j)
    rw [Phase.shift_hat]
    exact hcut _ (hq i) (Phase.shift_outside hi i hn)
  refine (graph_union hu B bad _ ho).trans (add_le_add le_rfl ?_)
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (g := fun _ => 4*ρ^2) (fun j _ => hb j)

end
end QIso.Fourier
