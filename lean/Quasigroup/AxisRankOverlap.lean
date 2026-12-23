import Quasigroup.CrossPower
import Quasigroup.Subgroups

/-! Two subgroup sums suffice to count the moved parts of a commuting family. A direction already in the sum of earlier images is fixed by every remaining operator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisRank
open Finset
universe u v w
variable {M : Type v} [AddCommGroup M] {I : Type u}
local notation "End" => AddMonoid.End
variable (D : I → End M)
set_option maxHeartbeats 870000

structure Cubic : Prop where
  comm : ∀ i j, Commute (D i) (D j)
  clear : ∀ i, ∀ x ∈ (D i).range, D i x = 0 → x = 0
  three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D i * D j * D k = 0

def total (s : Finset I) : AddSubgroup M := ⨆ i ∈ s, (D i).range

def safe (s : Finset I) : AddSubgroup M := ⨅ i ∉ s, (D i).ker

variable {D} (h : Cubic D) {i : I} {s : Finset I} (fresh : i ∉ s)
include h fresh

theorem disjoint : (D i).range ⊓ safe D s = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact h.clear i x hx.1 ((iInf₂_le i fresh :
    safe D s ≤ (D i).ker) (show x ∈ safe D s from hx.2))

theorem overlap : (D i).range ⊓ total D s ≤ safe D (insert i s) := by
  refine le_iInf₂ fun j hj => ?_
  obtain ⟨ne,out⟩ := not_or.mp (mt mem_insert.mpr hj)
  have u : total D s ≤ (D i * D j).ker := by
    refine iSup₂_le fun k hk => ?_
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun (h.three i j k (Ne.symm ne) (ne_of_mem_of_not_mem hk fresh).symm
      (ne_of_mem_of_not_mem hk out).symm) x
  intro x hx
  apply h.clear i (D j x) _ (u hx.2)
  obtain ⟨y,rfl⟩ := hx.1
  exact ⟨D j y,DFunLike.congr_fun (h.comm i j).eq y⟩

end QIso.AxisRank

