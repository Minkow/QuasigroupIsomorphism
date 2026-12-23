import Quasigroup.FormScanEncode

/-! Every accepted table is a regular invariant pairing with values in the interpreted field. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField KeySpace
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)

theorem regular (gen : groupOf S = ⊤) (Z : Y → Y → K) (h : Valid S D (encode D M Z)) :
    Regular ρ Z := by
  constructor
  · intro x m
    obtain ⟨u,rfl⟩ := M.e.surjective x
    by_contra n
    obtain ⟨v,k⟩ := h.1 u ((map_ne_zero_iff M.e M.e.injective).mp n)
    exact k (by rw [encode,m,map_zero])
  · intro g x y
    obtain ⟨u,rfl⟩ := M.e.surjective x
    obtain ⟨v,rfl⟩ := M.e.surjective y
    apply M.injective
    rw [←M.equivariant,←M.equivariant]
    exact h.fixed gen g u v
  · intro x z y
    obtain ⟨u,rfl⟩ := M.e.surjective x
    obtain ⟨v,rfl⟩ := M.e.surjective y
    obtain ⟨w,rfl⟩ := M.e.surjective z
    apply M.injective
    rw [map_add M.code,←map_add M.e]
    exact h.2.2.2.1 u w v
  · intro x y z
    obtain ⟨u,rfl⟩ := M.e.surjective x
    obtain ⟨v,rfl⟩ := M.e.surjective y
    obtain ⟨w,rfl⟩ := M.e.surjective z
    apply M.injective
    rw [map_add M.code,←map_add M.e]
    exact h.2.2.2.2.1 u v w
  · intro c x y
    obtain ⟨u,rfl⟩ := M.e.surjective x
    obtain ⟨v,rfl⟩ := M.e.surjective y
    apply M.injective
    rw [←M.acts,←M.product]
    exact h.2.2.2.2.2 _ (M.mem c) u v

theorem decode (gen : groupOf S = ⊤) {B : Table D.V} (h : Valid S D B) :
    ∃ Z : Y → Y → K, Regular ρ Z ∧ B = encode D M Z := by
  choose f a using fun x y => (M.all _).mp (h.2.1 x y)
  let Z := fun x y => f (M.e.symm x) (M.e.symm y)
  have e : B = encode D M Z := by
    funext x y
    simp only [encode,Z,M.e.symm_apply_apply,a]
  exact ⟨Z,regular S D M gen Z (e ▸ h),e⟩

end QIso.FormScan

