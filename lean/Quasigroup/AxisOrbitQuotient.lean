import Quasigroup.AxisOrbitSlice

/-! Record the order and joint fixed classes in the actual abelian quotient. The denominator uses the local point stabilizer and need not be normal in the ambient group. -/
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

instance additive : AddCommGroup (s.space H) := by
  letI := s.normal H
  letI : CommGroup (L ⧸ (mid H L R).subgroupOf L) := {
    __ := inferInstanceAs (Group (L ⧸ (mid H L R).subgroupOf L))
    mul_comm := by
      intro x y
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective ((mid H L R).subgroupOf L) x
      obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((mid H L R).subgroupOf L) y
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [←map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (show ⁅u.val,v.val⁆ ∈ mid H L R from
        mem_sup_left (s.cent (commutator_mem_commutator (s.low u.property) v.property))) }
  exact inferInstanceAs (AddCommGroup (Additive (L ⧸ (mid H L R).subgroupOf L)))

def read : L →* Multiplicative (s.space H) := by
  letI := s.normal H
  exact QuotientGroup.mk' ((mid H L R).subgroupOf L)

omit [L.Normal] [R.Normal] in
theorem onto : Function.Surjective (s.read H) := by
  letI := s.normal H
  exact QuotientGroup.mk'_surjective _

omit [L.Normal] [R.Normal] in
theorem kernel : (s.read H).ker = (mid H L R).subgroupOf L := by
  letI := s.normal H
  exact QuotientGroup.ker_mk' _

instance finite [Finite G] : Finite (s.space H) :=
  Finite.of_surjective (fun x => (s.read H x).toAdd) (s.onto H)

omit [L.Normal] [R.Normal] in
theorem card : Nat.card (s.space H) = (mid H L R).relIndex L := by
  change Nat.card (Multiplicative (s.space H)) = ((mid H L R).subgroupOf L).index
  rw [←s.kernel H,index_ker,MonoidHom.range_eq_top.mpr (s.onto H),card_top]

end Layer

end QIso.AxisOrbit

