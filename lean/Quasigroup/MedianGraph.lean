import Quasigroup.MedianRadius
import Quasigroup.ClusterDistance

/-! For two graphs the multiplicative distance is the square of the size of the image of the difference. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Median
open Finset
universe u v w t s i j
open Cluster
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]

theorem point {f : X →+ Y} {z : X × Y} (h : z ∈ f.graph) :
    (z.1, f z.1) = z := Prod.ext rfl (AddMonoidHom.mem_graph.mp h)

theorem graph_size (f : X →+ Y) : Nat.card f.graph = Nat.card X := by
  apply Nat.card_congr
  exact ⟨fun z => z.val.1,fun x => ⟨(x,f x),AddMonoidHom.mem_graph.mpr rfl⟩,
    fun z => Subtype.ext (point z.property),fun _ => rfl⟩

theorem shared (f g : X →+ Y) : Nat.card ↥(f.graph ⊓ g.graph) = Nat.card (f-g).ker := by
  apply Nat.card_congr
  refine ⟨fun z => ⟨z.val.1,?_⟩,fun x => ⟨(x,f x),?_⟩,
    fun z => Subtype.ext (point z.property.1),fun _ => rfl⟩
  · rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,sub_eq_zero]
    exact (AddMonoidHom.mem_graph.mp z.property.1).trans
      (AddMonoidHom.mem_graph.mp z.property.2).symm
  refine ⟨AddMonoidHom.mem_graph.mpr rfl,AddMonoidHom.mem_graph.mpr ?_⟩
  exact (sub_eq_zero.mp (AddMonoidHom.mem_ker.mp x.property : f x-g x = 0)).symm

variable [Fintype X]

theorem graph_ratio (f g : X →+ Y) : ratio f.graph g.graph = volume (f-g) := by
  rw [ratio,graph_size,shared,volume,← AddSubgroup.index_ker]
  exact (Nat.div_eq_of_eq_mul_left Nat.card_pos (AddSubgroup.index_mul_card _).symm)

theorem graph_gap (f g : X →+ Y) : gap f.graph g.graph = volume (f-g)^2 := by
  rw [gap,graph_ratio,graph_ratio,Cluster.symm g f,sq]

theorem rank_bound {f g : X →+ Y} {R : ℕ} (h : gap f.graph g.graph ≤ R^2) :
    volume (f-g) ≤ R := by
  rw [graph_gap] at h
  by_contra! e
  exact (Nat.pow_lt_pow_left e (by decide : (2:ℕ) ≠ 0)).not_ge h

end QIso.Median

