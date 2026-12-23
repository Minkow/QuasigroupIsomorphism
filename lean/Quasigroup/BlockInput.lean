import Quasigroup.BlockGeneration
import Quasigroup.NormSuccess

/-! Only fixed coordinates require recursive norm answers. -/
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

abbrev Ready (h : ∀ i, E i) :=
  ∀ i (t : D.mate i = i), letI := D.fixed i t; Answer (h i)

abbrev Solved (h : ∀ i, E i) :=
  ∀ i (t : D.mate i = i), letI := D.fixed i t; Success (h i)

variable {h : ∀ i, E i}

def good (a : D.Ready h) : Prop :=
  ∀ i (t : D.mate i = i), letI := D.fixed i t; Answer.hit (a i t)

theorem needed (a : D.Ready h) (ex : ∃ x, norm x = h) : D.good a := by
  obtain ⟨x,hx⟩ := ex
  intro i t
  letI := D.fixed i t
  exact (Answer.hit_iff (a i t)).mpr ⟨get E i x,(D.projection_norm t x).trans (congrFun hx i)⟩

def extract (a : D.Ready h) (ok : D.good a) : D.Solved h :=
  fun i t => letI := D.fixed i t; Answer.require (a i t) (ok i t)

variable (r : D.Solved h) (L : ∀ i, Set (E i)ˣ)

def atBlock (i : I) : Set (ProductUnits E) :=
  if t : D.mate i = i then
    letI := D.fixed i t
    put E i '' (r i t).S
  else D.pairHom i t '' L i

def union : Set (ProductUnits E) := ⋃ i, D.atBlock r L i

theorem contained : Subgroup.closure (D.union r L) ≤ Layer.exactGroup (∀ i, E i) := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  unfold atBlock at hi
  split at hi
  · rename_i t
    letI := D.fixed i t
    obtain ⟨a,ha,rfl⟩ := hi
    apply D.fixed_mem t a
    rw [← (r i t).gen]
    exact Subgroup.subset_closure ha
  rename_i ne
  obtain ⟨a,_,rfl⟩ := hi
  exact D.pair_mem ne a

theorem sub (i : I) : Subgroup.closure (D.atBlock r L i) ≤ Subgroup.closure (D.union r L) :=
  Subgroup.closure_mono (Set.subset_iUnion _ i)

end Matching
end QIso.StarBlocks
