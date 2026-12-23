import Quasigroup.LinearScanSplit

/-! Fix the small summand pointwise and preserve its projection. Both conditions are needed, even over the binary field. -/
set_option autoImplicit false
namespace QIso.LinearScan
open Module Trim CyclicField KeySpace FlagScan
universe u v w
variable {G : Type u} [Group G] {Y : Type v} [AddCommGroup Y] {K : Type v} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} {Z W : Y → Y → K}
set_option maxHeartbeats 650000

theorem inside {G N H : Type*} [Group G] [Group N] [Group H]
    {f : G →* H} (hi : Function.Injective f) (a : N →* H) (S : Cut.Section G N)
    (t : ∀ x : S.domain, a (S.map x) = f x.val) (g : G) :
    g ∈ S.domain ↔ f g ∈ a.range := by
  constructor
  · intro h
    exact ⟨_,t ⟨g,h⟩⟩
  · rintro ⟨y,e⟩
    obtain ⟨x,rfl⟩ := S.onto y
    have v := hi ((t x).symm.trans e)
    exact v ▸ x.property

variable {k b : ℕ} (e : Y ≃ₗ[K] (Fin k → K) × (Fin b → K)) (g : Y ≃ₗ[K] Y)

def Aligned := ∀ x, ((e x).1 = 0 → g x = x) ∧ (e (g x)).2 = (e x).2

theorem in_image [Finite K] (h : g ∈ LinearEquiv.det.ker) :
    Aligned e g ↔ g ∈ (diag e).range := by
  constructor
  · intro a
    exact fixed e h (fun y => (a _).1 (by rw [e.apply_symm_apply])) (fun x => (a x).2)
  · rintro ⟨z,rfl⟩ x
    rw [diag,MonoidHom.comp_apply]
    refine ⟨fun m => e.injective ?_,by rw [extend_apply]⟩
    rw [extend_apply,m,map_zero]
    exact Prod.ext m.symm rfl

end QIso.LinearScan

