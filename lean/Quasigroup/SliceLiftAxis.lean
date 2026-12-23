import Quasigroup.SliceLiftKernel

/-! A simultaneous lift of order coprime to the kernel prime belongs to its designated slice whenever its projection is supported on that coordinate. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)]
    {π : G →* ∀ i, W i} {P : ι → Subgroup G} (c : Slices π P)
    {s : Finset ι} {p q : ℕ} (pg : ∀ i ∈ s, IsPGroup p (P i ⊓ π.ker : Subgroup G))
set_option maxHeartbeats 760000

include c in
theorem image {g : ∀ i, W i} (h : ∀ j ∉ s, g j = 1) : g ∈ (view π P s).range := by
  obtain ⟨x,m,e⟩ := c.project s g
  refine ⟨⟨x,m⟩,funext fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact e i hi
  exact (c.outside s hi m).trans (h i hi).symm

theorem quiet {N : Subgroup G} (h : IsPGroup p N) {x : G} (m : x ∈ N)
    (per : x^q = 1) (cop : p.Coprime q) : x = 1 := by
  have e : h.powEquiv cop ⟨x,m⟩ = h.powEquiv cop 1 := by
    rw [IsPGroup.powEquiv_apply,IsPGroup.powEquiv_apply,one_pow]
    exact Subtype.ext per
  exact congrArg (fun g : N => g.val) ((h.powEquiv cop).injective e)

include c pg in
theorem axis {i : ι} (hi : i ∈ s) (x : ↥(s.sup P : Subgroup G)) (hx : ∀ j, i ≠ j → π x.val j = 1)
    (per : x^q = 1) (cop : p.Coprime q) : x.val ∈ P i := by
  haveI := c.normal i
  let f := QuotientGroup.mk' (P i)
  obtain ⟨a,m,e⟩ := c.covers i (π x.val i)
  have he : π a = π x.val := by
    ext j
    by_cases u : i = j
    · subst j; exact e
    exact (c.off i a m j u).trans (hx j u).symm
  have d : x.val*a⁻¹ ∈ (s.sup P ⊓ π.ker : Subgroup G) :=
    ⟨(s.sup P : Subgroup G).mul_mem x.property ((s.sup P : Subgroup G).inv_mem
      ((Finset.le_sup hi : P i ≤ s.sup P) m)),
      MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel])⟩
  have t : f x.val ∈ (s.sup P ⊓ π.ker : Subgroup G).map f := by
    have zero : f a = 1 := QuotientGroup.eq_one_iff _ |>.mpr m
    exact ⟨_,d,by rw [map_mul,map_inv,zero,inv_one,mul_one]⟩
  have y := quiet ((joint c pg).map f) t
    (by rw [←map_pow,←Subgroup.coe_pow,per,Subgroup.coe_one,map_one]) cop
  exact (QuotientGroup.eq_one_iff _).mp y

end QIso.SliceLift

