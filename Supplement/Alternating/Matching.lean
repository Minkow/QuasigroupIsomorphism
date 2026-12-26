import Supplement.Alternating.Size

/-!
# Matching small ordered sets by even permutations

The support bound is needed to compare two lifts on a common proper
subset of the letter set.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Perm Finset
universe u v w
variable {G : Type u} [Group G] {I : Type v} [Fintype I]
  {J : Type w} {σ : G →* Perm I}

theorem spare_pair {S : Finset I} (h : S.card + 2 ≤ Fintype.card I) :
    ∃ i j, i ≠ j ∧ i ∉ S ∧ j ∉ S := by
  obtain ⟨T,l,e⟩ := exists_subset_card_eq (show 2 ≤ (Sᶜ).card by rw [card_compl]; omega)
  obtain ⟨i,j,r,rfl⟩ := card_eq_two.mp e
  exact ⟨i,j,r,mem_compl.mp (l (by simp)),mem_compl.mp (l (by simp))⟩

theorem match_inside (f g : J → I) (a : Function.Injective f) (b : Function.Injective g)
    (s : Finset J) :
    ∃ τ : Perm I, (∀ j ∈ s, τ (f j) = g j) ∧ τ.support ⊆ s.image f ∪ s.image g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨τ,h,u⟩ := ih
    have dis (j : J) (hj : j ∈ s) : j ≠ i := fun e => fresh (e ▸ hj)
    refine ⟨swap (τ (f i)) (g i) * τ,?_,?_⟩
    · intro j hj
      rw [Perm.mul_apply]
      rcases mem_insert.mp hj with rfl|m
      · exact swap_apply_left _ _
      rw [swap_apply_of_ne_of_ne (τ.injective.ne (a.ne (dis j m)))
        (by rw [h j m]; exact b.ne (dis j m)),h j m]
    intro z hz
    by_contra n
    rw [image_insert,image_insert,mem_union,mem_insert,mem_insert,not_or,not_or,not_or] at n
    have miss : z ∉ τ.support := fun m => (not_or.mpr ⟨n.1.2,n.2.2⟩) (mem_union.mp (u m))
    have e := notMem_support.mp miss
    have ne : z ≠ τ (f i) := by
      intro eq
      exact n.1.1 (τ.injective (e.trans eq))
    exact mem_support.mp hz (by rw [Perm.mul_apply,e,swap_apply_of_ne_of_ne ne n.2.1])

theorem adjust (τ : Perm I) (i j : I) (ne : i ≠ j) :
    ∃ π : Perm I, π.sign = 1 ∧ (∀ a, a ≠ i → a ≠ j → π a = τ a) ∧
      π.support ⊆ τ.support ∪ {i,j} := by
  rcases Int.units_eq_one_or τ.sign with h|h
  · exact ⟨τ,h,fun _ _ _ => rfl,subset_union_left⟩
  refine ⟨τ * swap i j,?_,fun a b c => ?_,?_⟩
  · rw [Perm.sign_mul,h,sign_swap ne,Int.units_mul_self]
  · rw [Perm.mul_apply,swap_apply_of_ne_of_ne b c]
  have e := support_mul_le τ (swap i j)
  rw [support_swap ne] at e
  exact e

theorem Cover.lift (h : Cover σ) {π : Perm I} (e : π.sign = 1) : ∃ g, σ g = π := by
  have m : π ∈ σ.range := h.onto.symm ▸ Perm.mem_alternatingGroup.mpr e
  exact m

theorem Cover.matching (h : Cover σ) [Fintype J]
    (f g : J → I) (a : Function.Injective f) (b : Function.Injective g)
    (room : 2 * Fintype.card J + 2 ≤ Fintype.card I) :
    ∃ t : G, (∀ j, σ t (f j) = g j) ∧ (σ t).support.card ≤ 2 * Fintype.card J + 2 := by
  obtain ⟨τ,m,u⟩ := match_inside f g a b univ
  have low : (univ.image f ∪ univ.image g).card ≤ 2 * Fintype.card J := by
    apply (card_union_le _ _).trans
    rw [two_mul,←card_univ]
    exact Nat.add_le_add card_image_le card_image_le
  obtain ⟨i,j,ne,x,y⟩ := spare_pair (show (univ.image f ∪ univ.image g).card + 2 ≤ Fintype.card I by omega)
  obtain ⟨π,e,t,p⟩ := adjust τ i j ne
  obtain ⟨s,rfl⟩ := h.lift e
  refine ⟨s,fun l => ?_,?_⟩
  · have mem : f l ∈ (univ.image f ∪ univ.image g) :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    exact (t _ (fun q => x (q ▸ mem)) (fun q => y (q ▸ mem))).trans (m _ (mem_univ _))
  have two : ({i,j} : Finset I).card = 2 := card_eq_two.mpr ⟨_,_,ne,rfl⟩
  exact (card_le_card p).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_le_card u).trans low) two.le))

end QIso.Supplement.Alternating
