import Quasigroup.Extensions

/-! Exact list of extensions of log index at most k. The comparison
itself is done over the natural numbers. The list has at most |G|^k
entries before duplicate removal and filtering. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy

variable {G : Type*} [AddCommGroup G]

def grow : (k : ℕ) → AddSubgroup G → (Fin k → G) → AddSubgroup G
  | 0, U, _ => U
  | k+1, U, v => grow k (adjoin U (v 0)) (fun i => v i.succ)

theorem grow_above (k : ℕ) (U : AddSubgroup G) (v : Fin k → G) : U ≤ grow k U v := by
  induction k generalizing U with
  | zero => exact le_rfl
  | succ k ih =>
    rw [grow]
    exact (show U ≤ adjoin U (v 0) from le_sup_left).trans (ih _ _)

theorem grow_zero (k : ℕ) (U : AddSubgroup G) : grow k U (fun _ => 0) = U := by
  have h : adjoin U 0 = U := le_antisymm (adjoin_le le_rfl U.zero_mem) le_sup_left
  induction k with
  | zero => rfl
  | succ k ih => rw [grow,h,ih]

variable [Fintype G]

theorem grow_surj (U W : AddSubgroup G) (k : ℕ) (hu : U ≤ W)
    (hg : bits W - bits U ≤ k) : ∃ v, grow k U v = W := by
  induction k generalizing U with
  | zero =>
    have h : U = W := hu.eq_or_lt.resolve_right fun he => by
      norm_num at hg; linarith [bits_strict he]
    exact ⟨fun _ => 0, h⟩
  | succ k ih =>
    rcases hu.eq_or_lt with e|e
    · exact ⟨fun _ => 0,(grow_zero _ _).trans e⟩
    obtain ⟨x,hx,hw⟩ := next_element e
    push_cast at hg
    obtain ⟨v,hv⟩ := ih _ hw (by linarith [bits_strict hx])
    exact ⟨Fin.cons x v,by simpa [grow] using hv⟩

def bounded (U : AddSubgroup G) (k : ℕ) : Finset (AddSubgroup G) :=
  (univ.image (grow k U)).filter fun W => Nat.card W ≤ 2^k * Nat.card U

theorem mem_bounded (U W : AddSubgroup G) (k : ℕ) :
    W ∈ bounded U k ↔ U ≤ W ∧ bits W - bits U ≤ k := by
  rw [bounded,mem_filter,← index_test]
  constructor
  · rintro ⟨hw,hc⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact ⟨grow_above _ _ _,hc⟩
  · rintro ⟨hu,hc⟩
    obtain ⟨v,hv⟩ := grow_surj U W k hu hc
    exact ⟨mem_image.mpr ⟨v,mem_univ _,hv⟩,hc⟩

theorem bounded_contains (U : AddSubgroup G) (k : ℕ) : U ∈ bounded U k :=
  (mem_bounded U U k).mpr ⟨le_rfl,by simp⟩

theorem bounded_card (U : AddSubgroup G) (k : ℕ) :
    (bounded U k).card ≤ (Fintype.card G)^k := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  simp

end QIso.Entropy
