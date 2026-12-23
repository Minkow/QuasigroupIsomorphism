import Quasigroup.Compress
import Quasigroup.RowPlan

/-! The entire generated row is determined by the old table and
the images of at most c times the list length many points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

namespace Family
variable [Fintype α] [DecidableEq α] (V : Family P) {c : ℕ}

def Bounded (c : ℕ) := ∀ x, Small P ↑V.H.S V.E (V.H.S.card*2^c) x

def part (i : V.Names) := {x | V.label x = i}

omit [Fintype α] [DecidableEq α] in
theorem part_eq (x : α) : V.part (V.label x) = block V.E x := by
  ext y
  exact eq_comm.trans (V.eq_name x y)

theorem pick (cap : V.Bounded c) (i : V.Names) :
    ∃ R : Finset α, (↑R : Set α) ⊆ V.part i ∧ R.card ≤ c ∧
      P.gen (↑V.H.S ∪ ↑R) = P.gen (↑V.H.S ∪ V.part i) := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  exact P.compress _ _ _ V.H.positive (by
    change (P.gen (↑V.H.S ∪ V.part (V.label x))).ncard ≤ _
    rw [V.part_eq]
    exact cap x)

theorem generators (cap : V.Bounded c) (J : Finset V.Names) :
    ∃ R : Finset α, (↑R : Set α) ⊆ V.row J ∧ R.card ≤ J.card*c ∧
      P.gen (↑V.H.S ∪ ↑R) = P.gen (V.row J) := by
  choose W sub size gen using V.pick cap
  let R := J.biUnion W
  have r : (↑R : Set α) ⊆ V.row J := by
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
    exact Or.inr ((show V.label x = i from sub i e).symm ▸ hi)
  refine ⟨R,r,card_biUnion_le_card_mul _ _ _ (fun i _ => size i),
    Set.Subset.antisymm (P.gen_mono (Set.union_subset (V.old J) r)) ?_⟩
  apply P.gen_le (P.gen_closed _)
  intro x hx
  rcases hx with old|live
  · exact P.seed _ (Or.inl old)
  have t : x ∈ P.gen (↑V.H.S ∪ ↑(W (V.label x))) := by
    rw [gen]
    exact P.seed _ (Or.inr rfl)
  exact P.gen_mono (Set.union_subset_union (Set.Subset.refl _)
    (fun a ha => mem_biUnion.mpr ⟨V.label x,live,ha⟩)) t

theorem count [Fintype β] {U : Type*} [Fintype U] [Nonempty β]
    (cap : V.Bounded c) (J : Finset V.Names) (T : Set β) (f : U → α → β)
    (legal : ∀ u, RowMap P Q (V.row J) T (f u))
    (fixed : ∀ u v, Set.EqOn (f u) (f v) ↑V.H.S)
    (sep : ∀ u v, Set.EqOn (f u) (f v) (V.row J) → u = v) :
    Fintype.card U ≤ Fintype.card β^(J.card*c) := by
  obtain ⟨R,sub,size,gen⟩ := V.generators cap J
  let idx (u : U) (x : ↥R) := f u x.val
  have inj : Function.Injective idx := by
    intro u v e
    have agree : Set.EqOn (f u) (f v) (↑V.H.S ∪ ↑R) := by
      intro x hx
      exact hx.elim (fun a => fixed u v a) (fun a => congrFun e ⟨x,a⟩)
    have full := forced (legal u) (legal v) (Set.union_subset (V.old J) sub) agree
    rw [gen] at full
    exact sep u v (fun _ hx => full (P.seed _ hx))
  exact (Fintype.card_le_of_injective _ inj).trans (by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact Nat.pow_le_pow_right Fintype.card_pos size)

end Family
end QIso.Glue
