import Quasigroup.Stage
import Quasigroup.ZScale

/-! Absence of a rapid one- or two-orbit extension supplies all four
upper bounds for the incidence theorem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {α : Type u} {β : Type v} {P : Table α} {Q : Table β}
namespace Stage
open ZScale
variable [Fintype α] [Fintype β] (H : Stage P) {z : ℕ}

def Rapid (z : ℕ) (T : Finset H.Orbits) :=
  H.root ∉ T ∧ 0 < T.card ∧ T.card ≤ 2 ∧
    2^(z*(T.card+1))*H.S.card < (H.spanned T).card

def Slow (z : ℕ) := ∀ T, ¬H.Rapid z T

theorem count_names {D T : Finset H.Orbits}
    (hit : ∀ i ∈ D, ∃ x ∈ H.spanned T, H.index x = i) :
    D.card * H.S.card ≤ (H.spanned T).card := by
  have disj : (↑D : Set H.Orbits).PairwiseDisjoint (fibre H.index) := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun a ha hb =>
      ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have sub : D.biUnion (fibre H.index) ⊆ H.spanned T := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    obtain ⟨x,hx,e⟩ := hit i hi
    exact H.whole hx (e.trans (mem_filter.mp hy).2.symm)
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion disj,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => H.low _

variable {H} (slow : H.Slow z)
include slow

theorem Slow.small {T : Finset H.Orbits} (tiny : T.card ≤ 2) :
    (H.spanned T).card ≤ bound z * H.S.card := by
  let D := T.erase H.root
  have size : D.card ≤ 2 := card_erase_le.trans tiny
  rw [← H.erase T]
  rcases D.eq_empty_or_nonempty with e|ne
  · change (H.spanned D).card ≤ _
    rw [e,H.empty]
    exact Nat.le_mul_of_pos_left _ (by unfold bound; positivity)
  have le : (H.spanned D).card ≤ 2^(z*(D.card+1))*H.S.card :=
    le_of_not_gt fun h => slow D ⟨notMem_erase _ _,card_pos.mpr ne,size,h⟩
  refine le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ?_))
  rw [mul_comm z]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Slow.high (i : H.Orbits) : (fibre H.index i).card ≤ bound z * H.S.card := by
  have h : fibre H.index i ⊆ H.spanned {i} := fun x hx =>
    H.contains_name (mem_singleton.mpr (mem_filter.mp hx).2)
  exact (card_le_card h).trans (slow.small (by simp))

theorem Slow.width (D : Finset H.Orbits) (i j : H.Orbits)
    (hit : ∀ t ∈ D, ∃ x ∈ H.spanned {i,j}, H.index x = t) :
    D.card ≤ bound z :=
  Nat.le_of_mul_le_mul_right ((H.count_names hit).trans
    (slow.small ((card_insert_le _ _).trans (by simp)))) H.positive

def data (slow : H.Slow z) : OrbitData P H.Orbits (bound z) H.S.card where
  index := H.index
  root := H.root
  positive := H.positive
  low := H.low
  high := slow.high
  prod i j := by
    apply slow.width _ i j
    intro t ht
    obtain ⟨x,y,a,b,e⟩ := (mem_filter.mp ht).2
    exact ⟨_,H.saturated _ (H.contains_name (by simp [a])) (H.contains_name (by simp [b])),e⟩
  left j t := by
    apply slow.width _ j t
    intro i hi
    obtain ⟨x,y,a,b,e⟩ := (mem_filter.mp hi).2
    have g := (P.div_closed (H.saturated {j,t}) (finite_toSet _)
      (H.contains_name (by simp [b]) : y ∈ H.spanned {j,t})
      (H.contains_name (by simp [e]) : P.mul x y ∈ H.spanned {j,t})).2
    exact ⟨x,by simpa using g,a⟩
  right i t := by
    apply slow.width _ i t
    intro j hj
    obtain ⟨x,y,a,b,e⟩ := (mem_filter.mp hj).2
    have g := (P.div_closed (H.saturated {i,t}) (finite_toSet _)
      (H.contains_name (by simp [a]) : x ∈ H.spanned {i,t})
      (H.contains_name (by simp [e]) : P.mul x y ∈ H.spanned {i,t})).1
    exact ⟨y,by simpa using g,b⟩

theorem exact_span (T : Finset H.Orbits) : (data slow).span T = H.spanned T := rfl

end Stage
end QIso.Geometry
