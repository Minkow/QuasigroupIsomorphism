import Quasigroup.CentralOrbitLift

/-! Take the derived group of the inverse image. It is in every subgroup projecting over the retained group, and it commutes with every lift of a centralizing element. -/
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

def upper (π : G →* W) (H : Subgroup W) := ⁅H.comap π,H.comap π⁆

theorem inside : upper π H ≤ H.comap π := commutator_le_self _

include sur in
theorem onto (pf : Perfect H) : (upper π H).map π = H := by
  rw [upper,map_commutator,map_comap_eq_self_of_surjective sur,pf]

include z in
theorem least {R : Subgroup G} (m : H ≤ R.map π) : upper π H ≤ R := by
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨u,a,e⟩ := m (show π x ∈ H from hx)
  obtain ⟨v,b,f⟩ := m (show π y ∈ H from hy)
  rw [same_left z e.symm,same_right z f.symm,commutatorElement_def]
  exact R.mul_mem (R.mul_mem (R.mul_mem a b) (R.inv_mem a)) (R.inv_mem b)

include z in
theorem centralizes (e : ∀ h ∈ H, π s*h = h*π s) (b : upper π H) :
    s*b.val = b.val*s := by
  let c := (MulAut.conj s).toMonoidHom
  have a (x : G) (m : x ∈ H.comap π) : π (c x) = π x := by
    change π (s*x*s⁻¹) = π x
    rw [map_mul,map_mul,map_inv,e _ m,mul_inv_cancel_right]
  have k : upper π H ≤ c.eqLocus (MonoidHom.id G) := by
    apply commutator_le.mpr
    intro x hx y hy
    change c ⁅x,y⁆ = ⁅x,y⁆
    rw [map_commutatorElement,same_left z (a x hx),same_right z (a y hy)]
  exact mul_inv_eq_iff_eq_mul.mp (show s*b.val*s⁻¹ = b.val from k b.property)

end QIso.CentralOrbit

