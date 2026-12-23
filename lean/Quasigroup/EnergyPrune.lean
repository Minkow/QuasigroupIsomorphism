import Quasigroup.EnergyShared

/-! Discard a vertex if it has more than a fixed number of bad partners. An averaged deficit gives one good neighborhood without conditioning on its size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A]
  (S T : Finset A) (τ : ℝ)

variable (c : ℝ)
def core (y : A) := (nextTo S T y).filter fun u => num (partners S T τ y u) ≤ c

theorem kept (y u : A) : u ∈ core S T τ c y ↔
    u ∈ nextTo S T y ∧ num (partners S T τ y u) ≤ c := mem_filter

theorem core_le (y : A) : core S T τ c y ⊆ S :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem charge (y : A) :
    num (nextTo S T y)*c ≤ num (core S T τ c y)*c + loss S T τ y := by
  rw [← num_const,← num_const,core,sum_filter,loss,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  split
  · exact le_add_of_nonneg_right (num_zero _)
  next h => exact (le_of_not_ge h).trans_eq (zero_add _).symm

theorem threshold {r : ℝ} (p : S.Nonempty) (hr : 0 < r)
    (e : r*num S^2 ≤ ∑ y ∈ S, num (nextTo S T y)) :
    ∃ y ∈ S, 3*r*num S/4 ≤ num (core S T (r^2*num S/32) (r*num S/8) y) := by
  let τ := r^2*num S/32
  let c := r*num S/8
  have v := num_pos.mpr p
  have n : 0 < c := by unfold c; positivity
  have w : 0 ≤ τ := by unfold τ; positivity
  have h := sum_le_sum (s := S) (fun y _ => charge S T τ c y)
  rw [sum_add_distrib,← sum_mul,← sum_mul] at h
  have a := (mul_le_mul_of_nonneg_right e n.le).trans h
  have b := a.trans (add_le_add le_rfl (loss_total S T τ w))
  apply select p
  apply le_of_mul_le_mul_right _ n
  dsimp only [τ,c] at *
  linarith

def joining (y u v : A) := (nextTo S T y).filter (fun z =>
  ¬bad S T τ u z ∧ ¬bad S T τ v z)

theorem middle {y u v : A} (h : u ∈ core S T τ c y) (k : v ∈ core S T τ c y) :
    num (core S T τ c y) - 2*c ≤ num (joining S T τ y u v) := by
  have j : core S T τ c y ⊆ joining S T τ y u v ∪
      (partners S T τ y u ∪ partners S T τ y v) := by
    intro z a
    have e := ((kept S T τ c y z).mp a).1
    by_cases r : bad S T τ u z
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨e,r⟩))
    by_cases s : bad S T τ v z
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨e,s⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨e,r,s⟩)
  have l := ((num_mono j).trans (num_union _ _)).trans
    (add_le_add le_rfl (num_union _ _))
  linarith [((kept S T τ c y u).mp h).2, ((kept S T τ c y v).mp k).2]

end QIso.Energy

