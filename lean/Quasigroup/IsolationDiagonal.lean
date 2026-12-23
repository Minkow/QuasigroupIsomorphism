import Quasigroup.IsolationResult
import Quasigroup.IsolationVisible
import Quasigroup.PrimitivePerm

/-! Individually surjective projections onto the same perfect group. The joint image can still be diagonal, even with trivial local and global kernels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

namespace Example

def duplicate (G : Type u) [Group G] (_ : Bool) : Projection G G where
  X := G
  view := MonoidHom.id _
  onto := Function.surjective_id
  cut := ⊤
  q := (⊤ : Subgroup G).subtype
  full x := ⟨⟨x,Subgroup.mem_top x⟩,rfl⟩

theorem lost [Nontrivial G] : ¬ Function.Surjective (combined (duplicate G)) := by
  intro yes
  obtain ⟨x,h⟩ := exists_ne (1 : G)
  obtain ⟨g,e⟩ := yes (fun i => if i then x else 1)
  have m : g.val = x := congrFun e true
  have n : g.val = 1 := congrFun e false
  exact h (m.symm.trans n)

theorem kernel (G : Type u) [Group G] :
    original (duplicate G) = ⊥ ∧ ∀ i, (duplicate G i).q.ker = ⊥ := by
  refine ⟨bot_unique (fun x h => Subgroup.mem_iInf.mp h true),fun i => ?_⟩
  exact (MonoidHom.ker_eq_bot_iff _).mpr (⊤ : Subgroup G).subtype_injective

abbrev Five := alternatingGroup (Fin 5)

theorem perfect : Perfect (⊤ : Subgroup Five) :=
  Diagonal.perfect (Factors.alt_nonab (by simp))

end Example

end QIso.Isolation

