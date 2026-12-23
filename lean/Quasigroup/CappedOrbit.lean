import Quasigroup.PositionTour
import Quasigroup.RecordGoals
import Quasigroup.OrderCutoff

/-! A bounded search detects a large orbit without a group order
algorithm. Stop as soon as the list has L+1 distinct points. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

variable [DecidableEq X] (S : List G) (L : ℕ) (x : X)

def capped := tour (Position.fixes x) S L
def points := (capped S L x).map (fun a => a • x)
def large := decide (L < (points S L x).length)

theorem facts :
    Frame S (stabilizes x) (capped S L x) ∧ (points S L x).length ≤ L+1 ∧
    ((points S L x).length ≤ L → next (Position.fixes x) S (capped S L x) = none) := by
  rw [points,List.length_map]
  refine ⟨prefix_frame (Position.fixes_ok x) S L,grow_bound _ S [1] L,fun le => ?_⟩
  rcases grow_end (Position.fixes x) S [1] L with h|h
  · change (capped S L x).length = L+1 at h
    omega
  exact h

theorem distinct : (points S L x).Nodup := by
  rw [points,List.nodup_iff_pairwise_ne,List.pairwise_map]
  refine (facts S L x).1.unique.imp (fun {a b} h e => h ?_)
  change a • x = b • x at e
  change (b⁻¹*a) • x = x
  rw [mul_smul,e,inv_smul_smul]

theorem reached {y : X} (m : y ∈ points S L x) : y ∈ MulAction.orbit (groupOf S) x := by
  obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
  exact ⟨⟨g,(facts S L x).1.inside _ mg⟩,rfl⟩

theorem all_reached (h : large S L x = false) {y : X} (m : y ∈ MulAction.orbit (groupOf S) x) :
    y ∈ points S L x := by
  simp only [large,decide_eq_false_iff_not,not_lt] at h
  obtain ⟨⟨a,ha⟩,rfl⟩ := m
  obtain ⟨f,_,c⟩ := facts S L x
  obtain ⟨t,mt,k⟩ := factor (Position.fixes_ok x) f (c h) ha
  have e : (t⁻¹*a) • x = x := raw_le (Position.fixes_ok x) (c h) k
  rw [mul_smul,inv_smul_eq_iff] at e
  exact List.mem_map.mpr ⟨_,mt,e.symm⟩

theorem large_iff [Finite G] :
    large S L x = true ↔ L < Nat.card (MulAction.orbit (groupOf S) x) := by
  have eq : (points S L x).length = Set.ncard (↑(points S L x).toFinset : Set X) := by
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup (distinct S L x)]
  constructor
  · intro h
    have e : (↑(points S L x).toFinset : Set X) ⊆ MulAction.orbit (groupOf S) x :=
      fun _ m => reached S L x (List.mem_toFinset.mp m)
    rw [large,decide_eq_true_iff,eq] at h
    exact h.trans_le (Set.ncard_le_ncard e (Set.finite_range _))
  intro huge
  by_contra h
  have no : large S L x = false := Bool.eq_false_iff.mpr h
  have e : MulAction.orbit (groupOf S) x ⊆ (↑(points S L x).toFinset : Set X) :=
    fun _ m => List.mem_toFinset.mpr (all_reached S L x no m)
  apply h
  rw [large,decide_eq_true_iff,eq]
  exact huge.trans_le (Set.ncard_le_ncard e)

end QIso.Records
