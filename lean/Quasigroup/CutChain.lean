import Quasigroup.NormalChain
import Quasigroup.PerfectResidue
import Quasigroup.NormalWitness

/-! Normal steps paid for individually by the order of the quotient. Abelian steps are free. This is a bound on each step, not on the product of their indices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

inductive Peel (m : ℕ) : Subgroup G → Subgroup G → Prop where
  | link {H U : Subgroup G} (le : U ≤ H) (norm : NormalBelow H U)
      (test : ⁅H,H⁆ ≤ U ∨ U.relIndex H ≤ m) : Peel m H U
  | join {H U V : Subgroup G} : Peel m H U → Peel m U V → Peel m H V

namespace Peel

theorem refl (m : ℕ) (H : Subgroup G) : Peel m H H :=
  .link le_rfl (fun _ a _ b => H.mul_mem (H.mul_mem a b) (H.inv_mem a))
    (.inl (commutator_le_self H))

theorem le (h : Peel m H U) : U ≤ H := by
  induction h with
  | link le _ _ => exact le
  | join _ _ h k => exact k.trans h

theorem weaken (h : Peel m H U) (e : m ≤ n) : Peel n H U := by
  induction h with
  | link le a b => exact .link le a (b.imp_right (le_trans · e))
  | join _ _ h k => exact h.join k

variable [Finite G]

theorem meet (h : Peel m H U) (V : Subgroup G) : Peel m (H ⊓ V) (U ⊓ V) := by
  induction h with
  | @link H U le a b =>
    refine .link (inf_le_inf_right _ le) ?_ ?_
    · exact fun _ hx _ hy => ⟨a _ hx.1 _ hy.1,V.mul_mem (V.mul_mem hx.2 hy.2) (V.inv_mem hx.2)⟩
    rcases b with b|b
    · exact .inl (le_inf ((commutator_mono inf_le_left inf_le_left).trans b)
        ((commutator_le_self _).trans inf_le_right))
    right
    rw [show U ⊓ V = U ⊓ (H ⊓ V) by rw [←inf_assoc,inf_of_le_left le],inf_relIndex_right]
    exact (relIndex_le_of_le_right inf_le_left (index_ne _ _)).trans b
  | join _ _ h k => exact h.join k

theorem restrict (h : Peel m H U) (hV : V ≤ H) : Peel m V (U ⊓ V) := by
  simpa only [inf_of_le_right hV] using h.meet V

theorem inf (h : Peel m H U) (r : Peel m H V) : Peel m H (U ⊓ V) :=
  r.join (h.restrict r.le)

end Peel

end QIso.Cut

