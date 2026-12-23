import Quasigroup.StripAction

/-! Independent point maps on actual batches induce the required
coordinate motion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Active Equiv Finset
universe u v w t s r
variable {α : Type u} {P : Table α} {V : Family P} {a : ℕ}
    {G : Type v} [Group G] {H : Type w} [Group H] {π : H →* G}
    {K : V.Names → Type t} [∀ i, Group (K i)] {D : Extension K π}

structure PointAction (D : Extension K π) where
  names : NameAction V G
  perm : H →* Perm α
  transport : ∀ h x, V.label (perm h x) = names.ρ (π h) (V.label x)
  onBatch : ∀ i, K i →* Perm (Batch V.label i)
  faithful : ∀ i, Function.Injective (onBatch i)
  shifts : ∀ t i (x : Batch V.label i),
    perm (D.shift t) x.val = (onBatch i (t i) x).val

namespace PointAction
variable (W : PointAction D)

theorem shift_label (t : ∀ i, K i) (x : α) : V.label (W.perm (D.shift t) x) = V.label x := by
  rw [W.transport,D.projected,map_one,Perm.one_apply]

theorem at_one (t : ∀ i, K i) (i : V.Names) :
    t i = 1 ↔ ∀ x, V.label x = i → W.perm (D.shift t) x = x := by
  constructor
  · intro e x hx
    have h := W.shifts t i ⟨x,hx⟩
    rw [e,map_one] at h
    exact h
  intro h
  apply W.faithful
  rw [map_one]
  apply Equiv.ext
  intro x
  exact Subtype.ext ((W.shifts t i x).symm.trans (h _ x.property))

include W in
theorem respects : D.Respects := by
  intro g i
  let k := (W.names.ρ (π g)).symm i
  have moved (x : α) : V.label (W.perm g x) = i ↔ V.label x = k := by
    rw [W.transport]
    exact (W.names.ρ (π g)).apply_eq_iff_eq_symm_apply
  refine ⟨k,fun t => ?_⟩
  rw [W.at_one,W.at_one,D.conjugate,map_mul,map_mul,map_inv]
  have e (x : α) :
      (W.perm g * W.perm (D.shift t) * (W.perm g)⁻¹) (W.perm g x) = W.perm g x ↔
        W.perm (D.shift t) x = x := by
    rw [Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply,(W.perm g).injective.eq_iff]
  constructor
  · exact fun h x hx => (e x).mp (h _ ((moved x).mpr hx))
  intro h y hy
  obtain ⟨x,rfl⟩ := (W.perm g).surjective y
  exact (e x).mpr (h _ ((moved x).mp hy))

variable [Subsingleton (K V.zero)]

theorem old (t : ∀ i, K i) : Set.EqOn (W.perm (D.shift t)) id ↑V.H.S :=
  fun x hx => (W.at_one _ V.zero).mp (Subsingleton.elim _ _) _ ((V.at_zero x).mpr hx)

theorem same_row {J : Finset V.Names} {t u : ∀ i, K i} (e : Active.read K J t = Active.read K J u) :
    Set.EqOn (W.perm (D.shift t)) (W.perm (D.shift u)) (V.row J) := by
  intro x hx
  rcases in_scope.mp hx with hx | hx
  · exact (W.old t hx).trans (W.old u hx).symm
  have eq : t (V.label x) = u (V.label x) := congrFun e ⟨V.label x,hx⟩
  exact (W.shifts t _ ⟨x,rfl⟩).trans (by rw [eq]; exact (W.shifts u _ ⟨x,rfl⟩).symm)

end PointAction
end QIso.Glue.Family
