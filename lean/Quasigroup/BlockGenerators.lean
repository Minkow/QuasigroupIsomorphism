import Mathlib.Data.Set.Card.Arithmetic
import Quasigroup.BlockInput

/-! Use one copy of the fixed-block answer or a copy of GL at each
index. A two-element orbit may be covered twice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [DecidableEq I] (E : I → Type v) [∀ i, Ring (E i)]
    [StarRing (∀ i, E i)]

namespace Matching
variable {E} (D : Matching E)

variable {h : ∀ i, E i} (r : D.Solved h) (L : ∀ i, Set (E i)ˣ)

theorem complete [Fintype I] (full : ∀ i, Subgroup.closure (L i) = ⊤) :
    Subgroup.closure (D.union r L) = Layer.exactGroup (∀ i, E i) := by
  apply D.generate _ (D.contained r L)
  intro x hx i
  have step := D.sub r L i
  unfold atBlock at step
  split at step
  · rename_i t
    letI := D.fixed i t
    refine ⟨put E i (get E i x),step ?_,put_self E i _,fun j p _ => put_off E _ p⟩
    rw [← MonoidHom.map_closure,(r i t).gen]
    exact ⟨get E i x,D.projection_iso t hx,rfl⟩
  rename_i ne
  refine ⟨D.pairHom i ne (get E i x),step ?_,D.pair_self ne _,fun j => D.pair_off ne _⟩
  rw [← MonoidHom.map_closure,full]
  exact ⟨get E i x,Subgroup.mem_top _,rfl⟩

theorem count [Fintype I] [∀ i, Finite (E i)] (b : I → ℕ)
    (c : ∀ i (t : D.mate i = i), letI := D.fixed i t; (r i t).S.ncard ≤ b i)
    (d : ∀ i, (L i).ncard ≤ b i) : (D.union r L).ncard ≤ ∑ i, b i := by
  unfold union
  apply (Set.ncard_iUnion_le_of_fintype _).trans
  apply Finset.sum_le_sum
  intro i _
  unfold atBlock
  split
  · rename_i t
    exact (Set.ncard_image_le (Set.toFinite _)).trans (c i t)
  exact (Set.ncard_image_le (Set.toFinite _)).trans (d i)

end Matching
end QIso.StarBlocks
