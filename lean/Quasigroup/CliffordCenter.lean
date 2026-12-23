import Quasigroup.CliffordDetect
import Quasigroup.CliffordScalars

/-! The center embeds as a set into the nonzero vectors of a single simple copy. The proof also gives faithfulness on every simple submodule. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

variable (ρ : G →* AddAut V) (N : Subgroup G)
local notation "End" => AddMonoid.End

variable {ρ N} [N.Normal] [Finite V] [Nontrivial V]
  (irr : (motion ρ N).Irreducible) (prim : (motion ρ N).Primitive)
  (mono : Function.Injective ρ)

variable {S : Submodule (algebra ρ N) V}
include irr prim mono

theorem one_copy (s : IsSimpleModule (algebra ρ N) S) {a b : N}
    (same : ∀ y : S, ρ a.val y.val = ρ b.val y.val) : a = b := by
  apply Subtype.ext
  apply mono
  apply AddEquiv.ext
  intro x
  exact (motion ρ N).detect irr prim s (r := coefficient ρ N a)
    (t := coefficient ρ N b) same x

theorem center_code (s : IsSimpleModule (algebra ρ N) S) {x : S} (z : x ≠ 0) :
    Function.Injective (fun a : Subgroup.center N => ρ a.val.val x.val) := by
  intro a b e
  exact Subtype.ext (one_copy irr prim mono s (one_vector s a b x z e))

theorem center_bound [Finite G] : Nat.card (Subgroup.center N) < Nat.card V := by
  obtain ⟨S,t⟩ := IsAtomic.exists_atom (Submodule (algebra ρ N) V)
  haveI := S.nontrivial_iff_ne_bot.mpr t.ne_bot
  obtain ⟨x,z⟩ := exists_ne (0:S)
  have u := center_code irr prim mono (isSimpleModule_iff_isAtom.mpr t) z
  have miss : ¬Function.Surjective (fun a : Subgroup.center N => ρ a.val.val x.val) := by
    intro all
    obtain ⟨a,e⟩ := all 0
    exact z (Subtype.ext ((ρ a.val.val).injective (e.trans (map_zero _).symm)))
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (Subgroup.center N)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective _ u miss

end QIso.Clifford

