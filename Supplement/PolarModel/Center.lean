import Supplement.Normalizer.Implementers

/-!
# Central scalars in a faithful dense action

A central element is determined by its value at any nonzero vector,
and raising it to the cardinality of the scalar field fixes it. We
use the first observation for the order test and the second for lifts.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}

variable [Nontrivial V] (faith : Function.Injective ρ) (d : Dense ρ D)
include d

theorem central_scalar {z : G} (h : z ∈ center G) : ∃ a : D, ∀ v, ρ z v = a • v := by
  apply Implementer.scalar d (ρ z).toAddMonoidHom
  intro g v
  change (ρ z * ρ g) v = (ρ g * ρ z) v
  rw [←map_mul,←map_mul,mem_center_iff.mp h g]

include faith

theorem center_size [Finite V] : Nat.card (center G) ≤ Nat.card V := by
  obtain ⟨v,n⟩ := exists_ne (0 : V)
  apply Nat.card_le_card_of_injective (fun z : center G => ρ z.val v)
  intro g h e
  obtain ⟨a,t⟩ := central_scalar d g.property
  obtain ⟨b,u⟩ := central_scalar d h.property
  have z : a = b := smul_left_injective D n ((t v).symm.trans (e.trans (u v)))
  exact Subtype.ext (faith (AddEquiv.ext fun x => by rw [t,u,z]))

theorem center_power [Finite D] {z : G} (h : z ∈ center G) : z ^ Nat.card D = z := by
  letI := Fintype.ofFinite D
  obtain ⟨a,t⟩ := central_scalar d h
  apply faith
  apply AddEquiv.ext
  intro x
  have pow (m : ℕ) : ρ (z^m) x = (a^m) • x := by
    induction m with
    | zero => rw [pow_zero,map_one,pow_zero,one_smul]; rfl
    | succ m ih =>
      rw [pow_succ',map_mul]
      change ρ z (ρ (z^m) x) = _
      rw [t,ih,smul_smul,pow_succ']
  rw [pow,Nat.card_eq_fintype_card,FiniteField.pow_card,t]

end QIso.Supplement.PolarModel
