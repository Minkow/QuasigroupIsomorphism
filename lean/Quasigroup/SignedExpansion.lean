import Quasigroup.SignedPivot

/-! Every signed vector is an additive sum of single signed entries.
Only addition, including the empty sum, is needed for this induction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

def entry (z : V I K) (i : I) := atom pos i (row pos i z) + atom neg i (row neg i z)

omit [Fintype I] in
theorem entry_row (d : Side) (z : V I K) (i : I) : row d i (entry z i) = row d i z := by
  unfold entry
  rw [map_add]
  cases d
  · rw [row_self,show row pos i (atom neg i (row neg i z)) = 0 from rfl,add_zero]
  rw [row_self,show row neg i (atom pos i (row pos i z)) = 0 from rfl,zero_add]

theorem sum_entries (z : V I K) : ∑ i, entry z i = z := by
  apply rows
  intro d i
  rw [map_sum,Finset.sum_eq_single i,entry_row]
  · intro j _ ne
    rw [entry,map_add,row_away _ _ ne.symm,row_away _ _ ne.symm,zero_add]
  exact fun m => (m (Finset.mem_univ i)).elim

theorem by_atoms (P : V I K → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (axis : ∀ d i x, P (atom d i x)) (z : V I K) : P z := by
  rw [←sum_entries z]
  exact Finset.sum_induction _ _ add zero (fun _ _ => add _ _ (axis ..) (axis ..))

end QIso.Signed
