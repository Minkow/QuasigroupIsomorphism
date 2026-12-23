import Quasigroup.BlockScanModule

/-! The coordinates used by the algorithm give a linear equivalence with a dependent product. Summing the entries is its two-sided inverse. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

variable {G : Type u} [Group G] [DistribMulAction G V]
    {L : List V} {C : Finset V}

open Short CyclicScan
variable [Fintype V]

namespace Frame
variable (F : Frame p G L)
include F

theorem pick (i : Label L) (v : ∀ j : Label L, space p j) :
    component i (∑ j, (v j).val) = (v i).val := by
  rw [←F.axis_value,map_sum,Finset.sum_eq_single i]
  · exact F.on_self i ((space_eq p i).le (v i).property)
  · exact fun j _ ne => F.vanishes _ _ ne ((space_eq p j).le (v j).property)
  · simp

def chart : V ≃ₗ[ZMod p] (∀ j : Label L, space p j) where
  toFun x i := ⟨component i x,(space_eq p i).ge (F.read i x).1⟩
  invFun v := ∑ j, (v j).val
  left_inv x := F.reassemble x
  right_inv v := funext (fun i => Subtype.ext (F.pick i v))
  map_add' x y := funext (fun i => Subtype.ext (map_add (F.axis i) x y))
  map_smul' k x := funext (fun i => Subtype.ext (map_smul (F.axis i) k x))

theorem supported (i : Label L) (x : V) :
    (∀ j, j ≠ i → F.chart x j = 0) ↔ x ∈ block p i := by
  refine ⟨fun h => ?_,fun k j ne => Subtype.ext (F.vanishes _ _ ne.symm k)⟩
  have y := F.chart.symm_apply_apply x
  change ∑ j, (F.chart x j).val = x at y
  rw [Finset.sum_eq_single i] at y
  · exact y ▸ (show (F.chart x i).val ∈ block p i from (space_eq p i).le (F.chart x i).property)
  · intro j _ ne
    rw [h j ne]
    rfl
  · simp

end Frame

end QIso.BlockScan

