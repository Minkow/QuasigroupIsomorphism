import Quasigroup.JointTheorem
import Quasigroup.ShortAnswer

/-! The complete coset on points can be shortened after projection.
All retained generators belong to the returned set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

namespace Base
variable (U : Base V G)

variable (c : Paint α arity τ)

variable [Fintype α] {k n : ℕ}

variable {l a : ℕ} (small : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x)

variable [Finite G] (Q : Table β) (d : Paint β arity τ) (e : α ≃ β)
    (limit : Fintype.card α ≤ 2^l) (enough : 3 ≤ a)

variable {U c Q d e small limit enough} {m : ℕ} {r : Perm α} {S : Set (Perm α)}

theorem Derive.shorten (short : ∀ i, arity i ≤ a)
    (sub : U.Derive c Q d e small limit enough m (.yes r S)) :
    U.allowed c Q d e r ∧ ∃ L : List (Perm α),
      (∀ g ∈ L, g ∈ S) ∧ L.length ≤ l*(l+1) ∧
      Short.groupOf L = U.original c ∧
      ∀ p, U.allowed c Q d e p ↔ p ∈ coset r (Short.groupOf L) := by
  haveI : Nonempty α := ⟨V.H.present.choose⟩
  obtain ⟨L,keep,gen,size⟩ := Short.subset S
  have bound := P.size_of_subgroup limit (U.original c) (fun p hp => hp.2.1)
  have eq : Subgroup.closure S = U.original c := sub.source short
  rw [← eq] at bound
  refine ⟨Reply.contains (sub.correct short),L,keep,?_,gen.trans eq,?_⟩
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (size.trans bound)
  rw [gen]
  exact sub.correct short

end Base
end QIso.Glue.Family
