import Quasigroup.CentralOrbitUpper

/-! The orbit subgroup projects onto the downstairs orbit subgroup. Commutation with another marker is an equality in the cover, proved first on the uniquely corrected seeds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralOrbit
open Moving Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W]
    {π : G →* W} {x y s t : G} {H P : Subgroup W}
    {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 770000

variable (z : Central π.ker) (sur : Function.Surjective π)

include z sur in
theorem compare : (orbitPart s (P.comap π)).map π = orbitPart (π s) P := by
  apply le_antisymm
  · refine map_le_iff_le_comap.mpr ((closure_le _).mpr ?_)
    rintro x ⟨m,e⟩
    apply orbitPart_mem (s := π s) (show π x ∈ P from m)
    rw [exact_word,←projects]
    exact congrArg π (exact_word.mp e)
  apply (closure_le _).mpr
  rintro u ⟨m,e⟩
  obtain ⟨x,rfl⟩ := sur u
  obtain ⟨a,b⟩ := lift z e
  refine ⟨rectify s x,orbitPart_mem ?_ b,a⟩
  exact show π (rectify s x) ∈ P from a.symm ▸ m

include z in
theorem between (same : s*t = t*s) (h : ∀ u ∈ P, π t*u = u*π t)
    (x : orbitPart s (P.comap π)) : t*x.val = x.val*t := by
  let c := (MulAut.conj t).toMonoidHom
  have k : orbitPart s (P.comap π) ≤ c.eqLocus (MonoidHom.id G) := by
    apply (closure_le _).mpr
    rintro u ⟨m,e⟩
    refine unique_seed z ?_ (e.move same) e
    change π (t*u*t⁻¹) = π u
    rw [map_mul,map_mul,map_inv,h _ m,mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp (show t*x.val*t⁻¹ = x.val from k x.property)

end QIso.CentralOrbit

