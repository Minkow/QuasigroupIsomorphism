import Quasigroup.FibreArchiveImage
import Quasigroup.FibreLinkRoute

/-! To forget all but one coordinate, use the single-axis generators away from that coordinate. The list includes identity elements and also works for a trivial coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
variable [Fintype I] [∀ i, Finite (K i)] (i : I)

def allowed (j : I) : Subgroup (K j) := if j = i then ⊥ else ⊤

def omitAt (j : I) : List (K j) :=
  (BatchSlice.list (K j)).filter fun z => decide (Pi.mulSingle j z i = 1)

omit [Fintype I] in
theorem allowed_iff (j : I) (z : K j) : z ∈ omitAt i j ↔ z ∈ allowed (K := K) i j := by
  rw [omitAt,List.mem_filter,and_iff_right (BatchSlice.present _),decide_eq_true_eq,allowed]
  by_cases e : i = j
  · subst j
    simp
  rw [if_neg (Ne.symm e),Pi.mulSingle_eq_of_ne e]
  simp

def off := FibreLift.singles D (omitAt (K := K) i)

omit [Fintype I] [∀ i, Finite (K i)] in
theorem vanishes (x : ∀ j, K j) :
    x ∈ Subgroup.pi Set.univ (allowed (K := K) i) ↔ x i = 1 := by
  rw [Subgroup.mem_pi]
  constructor
  · intro h
    simpa only [allowed,if_pos rfl,Subgroup.mem_bot] using h i trivial
  intro h j _
  by_cases e : j = i
  · subst j
    simp [allowed,h]
  rw [allowed,if_neg e]
  exact Subgroup.mem_top _

theorem off_iff (g : H) :
    g ∈ groupOf (off D i) ↔ ∃ x, D.shift x = g ∧ x i = 1 := by
  rw [off,FibreLift.product D _ (allowed_iff i),Subgroup.mem_map]
  exact exists_congr fun x => (and_congr_left' (vanishes i x)).trans and_comm

theorem cost {m : ℕ} (h : ∀ j, Nat.card (K j) ≤ m) :
    (off D i).length ≤ Nat.card I * m :=
  FibreLift.length D _ fun j => (List.length_filter_le _ _).trans
    ((BatchSlice.size _).trans_le (h j))

end QIso.FibrePin

