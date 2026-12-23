import Quasigroup.DerivedHalt
import Quasigroup.PrimeCutsDepth

/-! Testing solvability needs only a bounded derived calculation. The ambient base supplies the bound for every intermediate normal subgroup. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

theorem end_iff (H : Subgroup G) :
    IsSolvable H ↔ ∃ j, derived H j = ⊥ := by
  simp_rw [← PrimeCuts.intrinsic,Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective]
  exact ⟨fun h => h.solvable,fun h => ⟨h⟩⟩

theorem soluble_of_commutator (h : ⁅N,N⁆ ≤ A) (sol : IsSolvable A) :
    IsSolvable N := by
  obtain ⟨i,u⟩ := (end_iff A).mp sol
  refine (end_iff _).mpr ⟨i+1,?_⟩
  rw [shift]
  exact bot_unique ((derived_mono h i).trans_eq u)

theorem lower (H : Subgroup G) (b : ℕ) : derived H b ≤ H := by
  induction b with
  | zero => exact le_rfl
  | succ b ih => exact (commutator_le_self _).trans ih

theorem ends [Finite G] (room : Nat.card G < 2^(b+1)) (H : Subgroup G) :
    derived H b = ⊥ ↔ IsSolvable H := by
  refine ⟨fun h => (end_iff _).mpr ⟨b,h⟩,fun h => ?_⟩
  have final := stable H ((Nat.card_le_card_of_injective _ H.subtype_injective).trans_lt room)
  obtain ⟨j,z⟩ := (end_iff _).mp h
  exact bot_unique ((final.contained (lower H b) j).trans_eq z)

end QIso.NormalGate

