import Quasigroup.InterpolateFrequencies

/-! Rank measured by image size works on an arbitrary abelian domain. A small union of kernels cannot cover the domain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]

def volume (f : X →+ Y) := Nat.card f.range

variable [Fintype X]

theorem count (f : X →+ Y) :
    (univ.image f).card = volume f := by
  letI : Fintype ↥(f.range : Set Y) := (Set.finite_range f).fintype
  change _ = Nat.card ↥(f.range : Set Y)
  rw [Nat.card_eq_card_toFinset]
  congr 1
  ext y
  simp

theorem as_real (f g : X →+ Y) : Sparse.rangeSize f g = (volume (f-g):ℝ) := by
  rw [Sparse.rangeSize,Energy.num,count]

theorem kernel (f : X →+ Y) :
    volume f * (univ.filter fun x => f x = 0).card = Fintype.card X := by
  have e : (univ.filter fun x => f x = 0).card = Nat.card f.ker := by
    change _ = Nat.card ↥(f.ker : Set X)
    rw [Nat.card_eq_card_toFinset]
    congr 1
    ext x
    simp
  rw [e,volume,← AddSubgroup.index_ker,AddSubgroup.index_mul_card,Nat.card_eq_fintype_card]

theorem avoids {C : Type w} [Fintype C] [Zero C] (f : C → X →+ Y)
    (large : ∀ c, c ≠ 0 → Fintype.card C ≤ volume (f c)) :
    ∃ x, ∀ c, f c x = 0 → c = 0 := by
  let Z := univ.erase (0:C)
  let U := fun c => univ.filter fun x => f c x = 0
  have h : Fintype.card C * (Z.biUnion U).card ≤ Z.card*Fintype.card X := calc
    _ ≤ Fintype.card C * ∑ c ∈ Z, (U c).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ c ∈ Z, Fintype.card C*(U c).card := mul_sum _ _ _
    _ ≤ ∑ _ ∈ Z, Fintype.card X := sum_le_sum fun c hc =>
      (Nat.mul_le_mul_right _ (large _ (mem_erase.mp hc).1)).trans_eq (kernel _)
    _ = _ := by rw [sum_const,smul_eq_mul]
  have j : Z.card < Fintype.card C := (card_erase_lt_of_mem (mem_univ _)).trans_eq card_univ
  have k := Nat.lt_of_mul_lt_mul_left (h.trans_lt (Nat.mul_lt_mul_of_pos_right j Fintype.card_pos))
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card (k.trans_eq card_univ.symm)
  exact ⟨x,fun c hc => by
    by_contra e
    exact hx (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨e,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,hc⟩⟩)⟩

end QIso.Cluster

