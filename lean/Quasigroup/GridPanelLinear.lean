import Quasigroup.GridPanelPrepare

/-! An aligned plan for the linear axis of any perfect finite central cover. The linear case uses the proved central closure of the special linear group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GridPanel
open Matrix Planes Planes.PlanarSL SliceLift Hyperbolic SignedPanel Parabolic
open Signed CentralOrbit Separation InnerLayer Extension
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {p m r a b k : ℕ} [Fact p.Prime] [CharP K p]
    {G : Type u} [Group G] {W : Type u} [Group W] {π : W →* G}
attribute [local instance] Test.field Test.char
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 12100

open Corners
variable [Finite K] [Finite W] {n : ℕ} (large : 256*(b+1)^3 < a)
    (rank : Nat.card K ^ n ≤ k)
    (dim : n = 4*m) (big : 18 ≤ n)
    (threshold : a^8 < 2^(n-2)) (ratio : a*10 ≤ m^2*b)
include rank dim big threshold ratio

theorem linear {π : W →* SpecialLinearGroup (Fin n) K}
    (sur : Function.Surjective π) (pf : Perfect (⊤ : Subgroup W)) (z : Central π.ker) :
    Nonempty (Plan π p a b k large) := by
  let M := MulEquiv.ofBijective π
    ⟨(MonoidHom.ker_eq_bot_iff π).mp (special_closed K n (by omega) π sur pf z),sur⟩
  let e : Fin n ≃ Fin 2 × PairIndex (Fin m) := Fintype.equivOfCardEq (by
    simp [PairIndex]; omega)
  let L := M.symm.toMonoidHom
  letI := copied (standard K) (Fin n)
  refine ⟨prepare large (by rwa [Fintype.card_fin]) ((Fintype.card_fin n).trans dim)
    (by rwa [Fintype.card_fin]) (by rwa [←dim]) ratio e (roots (standard K) (Fin n))
    rfl (full (standard K) (Fin n)) _ (simple_plays (standard K) (Fin n)) L
    M.apply_symm_apply ?_⟩
  exact (enough K (Fin m) p (by rw [Fintype.card_fin]; omega)).map
    (L.comp (planeOrder e K).toMonoidHom) (M.symm.surjective.comp (planeOrder e K).surjective)

end QIso.GridPanel

