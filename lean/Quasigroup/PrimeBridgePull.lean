import Quasigroup.PrimeBridgeAction

/-! A perfect group has a nonabelian simple central quotient whenever that quotient is simple. Pull the normal subgroup across the faithful representation and keep the exact index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.PrimeBridge
open Subgroup Tensor Tensor.Problem NaturalAction CyclicScan Gluing Clifford Moving
universe u v w
open Separation Diagonal
variable {J G : Type u} [Group J] [Group G]
set_option maxHeartbeats 400000

theorem nonabelian (q : Quasi G) : Nonabelian (centralQuotient G) := by
  let f := QuotientGroup.mk' (center G)
  have e : Function.Surjective f := QuotientGroup.mk'_surjective _
  have p : Perfect (⊤ : Subgroup G) := q.perfect
  have h := p.image f
  rw [map_top_of_surjective _ e] at h
  letI := q.simple
  by_contra a
  have z : (⊤ : Subgroup (centralQuotient G)) ≤ ⊥ := by
    rw [←h]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    apply Subgroup.mem_bot.mpr
    exact commutatorElement_eq_one_iff_mul_comm.mpr (by
      by_contra n
      exact a ⟨x,y,n⟩)
  exact top_ne_bot (bot_unique z)

theorem transfer (e : J ≃* G) (R : Subgroup J) (normal : R.Normal) (q : Quasi R) :
    ∃ (D : Subgroup G) (_ : D.Normal), D.index = R.index ∧
      IsSimpleGroup (centralQuotient D) ∧ Nonabelian (centralQuotient D) := by
  let f := e.toMonoidHom
  let d := R.equivMapOfInjective f e.injective
  have s : Quasi (R.map f) := Cut.descends (f := d.toMonoidHom) d.surjective q
    (by rw [(MonoidHom.ker_eq_bot_iff _).mpr d.injective]; exact bot_le)
  exact ⟨R.map f,normal.map f e.surjective,R.index_map_equiv e,s.simple,nonabelian s⟩

end QIso.Factors.PrimeBridge

