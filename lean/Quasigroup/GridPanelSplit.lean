import Quasigroup.GridPanelLinear

/-! The split case needs a lift of the Levi copy alone. The chosen lift supplies both the four-coordinate tests and the three disjoint lanes. -/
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

theorem split_plan {s : Shape K} (sign : p = 2 → s.η = -1)
    {π : W →* elementaryGroup s (Fin n)}
    (sur : Function.Surjective π) (pf : Perfect (⊤ : Subgroup W)) (z : Central π.ker) :
    Nonempty (Plan π p a b k large) := by
  obtain ⟨L,hit⟩ := Closed.lifts (special_closed K n (by omega))
    (Ordinary.perfect_sl (by rw [Fintype.card_fin]; omega) K) π z (natural s (Fin n))
    (by rw [MonoidHom.range_eq_top.mpr sur]; exact le_top)
  let e : Fin n ≃ Fin 2 × PairIndex (Fin m) := Fintype.equivOfCardEq (by
    simp [PairIndex]; omega)
  have r : 12 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ⟨prepare large (by rwa [Fintype.card_fin]) ((Fintype.card_fin n).trans dim)
    (by rwa [Fintype.card_fin]) (by rwa [←dim]) ratio e (has_roots s (Fin n))
    rfl (region_full s r) _ (natural_plays s (Fin n)) L hit ?_⟩
  let E := elementaryGroup s (Fin n)
  let g := E.subtype.comp π
  have h : Central g.ker := by
    have a : g.ker = π.ker := by
      ext x
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,
        map_eq_one_iff E.subtype E.subtype_injective]
    rwa [a]
  have im : g.range = E := by
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr sur,← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  exact levi_coverage e (by rw [Fintype.card_fin]; omega) r sign h im pf L
    (fun x => congrArg Subtype.val (hit x))

end QIso.GridPanel

