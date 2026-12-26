import Supplement.AlternatingGroup.Family

/-!
# Recovering a common directed edge

There are n-3 letters outside the base cycle and n-3 remaining
generators. Counting forces every remaining generator to move one
outside letter. The involution relation applied at a second such
letter forces agreement on the same directed edge.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

universe v
namespace Family
variable {A : Type v} {F : A → Perm I} {o i j : A} {z y : I} (s : Family F)
include s

theorem reaches [Fintype A] (n : Fintype.card A = Fintype.card I - 2)
    (k : I → A) (m : ∀ z, F (k z) z ≠ z) (ne : i ≠ o) :
    ∃ z ∈ outside (F o), k z = i := by
  classical
  let S := outside (F o)
  let T := (Finset.univ : Finset A).erase o
  have neq (u : ↥S) : k u ≠ o := different u.property (m u)
  let g : ↥S → ↥T := fun u => ⟨k u,mem_erase.mpr ⟨neq u,mem_univ _⟩⟩
  have inj : Function.Injective g := by
    intro u v e
    have l : k u = k v := congrArg Subtype.val e
    exact Subtype.ext (s.unique_outside v.property (m v) u.property (l ▸ m u))
  have c : Fintype.card ↥S = Fintype.card ↥T := by
    unfold S T outside
    rw [Fintype.card_coe,Fintype.card_coe,card_compl,(s.cycles o).card_support,
      card_erase_of_mem (mem_univ _),card_univ,n]
    omega
  obtain ⟨u,e⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,c⟩).2
    ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  have t : k u = i := congrArg Subtype.val e
  exact ⟨u,u.property,t⟩

theorem same_edge (w : z ∈ outside (F o)) (t : F i z ≠ z) (h : y ∈ outside (F o))
    (m : F j y ≠ y) (ne : z ≠ y) : F j z = z ∧ F j (F i z) = F i (F i z) := by
  have e : F j z = z := by
    by_contra u
    exact ne (s.unique_outside h m w u)
  have ji : j ≠ i := fun u => t (u ▸ e)
  exact ⟨e,(triangle (s.cycles i) t).shared (s.products j i ji) e⟩

theorem common [Fintype A] (h : 5 ≤ Fintype.card I) (n : Fintype.card A = Fintype.card I - 2)
    (o : A) : ∃ p q, p ≠ q ∧ ∀ i, F i p = q := by
  have u : (outside (F o)).Nonempty := by
    rw [←card_pos,outside,card_compl,(s.cycles o).card_support]
    omega
  obtain ⟨z,w⟩ := u
  choose k m using s.moves
  refine ⟨F (k z) z,F (k z) (F (k z) z),(triangle (s.cycles _) (m z)).pq,fun j => ?_⟩
  by_cases same : j = o
  · subst j
    exact s.connects w (m z)
  obtain ⟨y,v,rfl⟩ := s.reaches n k m same
  by_cases d : z = y
  · subst y
    rfl
  exact (s.same_edge w (m z) v (m y) d).2

end Family

end QIso.Supplement.AltAction
