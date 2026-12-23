import Quasigroup.AxisOrbitQuotient

/-! Conjugation on the orbit layer descends through the projection of the stabilizer. This assertion concerns every lift in that stabilizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

open Cross
variable (H : Subgroup G) [L.Normal] [R.Normal]

namespace Layer
variable (s : Layer N L R)

def byConj (g : H) : AddMonoid.End (s.space H) := by
  letI := s.normal H
  exact MonoidHom.toAdditive (QuotientGroup.map _ _
    (MulAut.conjNormal g.val : MulAut L).toMonoidHom (fun x h => stable H g h))

abbrev put (x : L) := (s.read H x).toAdd

theorem eqn (g : H) (x : L) :
    s.byConj H g (s.put H x) = s.put H (MulAut.conjNormal g.val x) := rfl

def action : Rep H (s.space H) :=
  MonoidHom.toHomUnits {
    toFun := s.byConj H
    map_one' := by
      refine AddMonoidHom.ext fun a => ?_
      obtain ⟨x,e⟩ : ∃ x, s.put H x = a := s.onto H (Multiplicative.ofAdd a)
      rw [←e,s.eqn,Subgroup.coe_one,map_one]
      rfl
    map_mul' := by
      intro g h
      refine AddMonoidHom.ext fun a => ?_
      obtain ⟨x,e⟩ : ∃ x, s.put H x = a := s.onto H (Multiplicative.ofAdd a)
      rw [←e]
      change _ = s.byConj H g (s.byConj H h (s.put H x))
      rw [s.eqn,s.eqn,s.eqn,Subgroup.coe_mul,map_mul]
      rfl }

theorem acts (g : H) (x : L) :
    act (s.action H) g (s.put H x) = s.put H (MulAut.conjNormal g.val x) := rfl

theorem quiet : N.subgroupOf H ≤ (s.action H).ker := by
  intro g hg
  apply (act_iff _ _).mp
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨x,e⟩ : ∃ x, s.put H x = a := s.onto H (Multiplicative.ofAdd a)
  rw [←e,s.acts,AddMonoid.End.one_apply]
  apply congrArg Multiplicative.toAdd
  apply div_eq_one.mp
  rw [←map_div,←MonoidHom.mem_ker,s.kernel,div_eq_mul_inv]
  exact mem_sup_left (s.cent (commutator_mem_commutator (show g.val ∈ N from hg) x.property))

end Layer

end QIso.AxisOrbit

