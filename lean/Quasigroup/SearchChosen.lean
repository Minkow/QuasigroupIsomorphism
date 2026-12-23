import Quasigroup.SearchAtom
import Quasigroup.SearchCandidate

/-! Lift the computed minimal subgroup by adjoining the old kernel.
Its preimage is bounded before the centralizer update is performed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

variable {s : Source J G b}

structure Chosen (s : Source J G b) (π : G →* Q) (R : Subgroup Q) (W : List J)
    (N a : ℕ) : Prop where
  atom : Socle.Atom ((s.image W).map π)
  base : π.ker ≤ s.image W
  inside : s.image W ≤ cent (R.comap π)
  short : W.length ≤ b
  limit : Nat.card (s.image W) ≤ N*(a*a)

def Source.chooseList (s : Source J G b) (test : G → Bool) (a : ℕ) (V S : List J) :=
  select s.member (s.minimalList (test ∘ s.proj) (a*a) S ++ V)

theorem Candidate.chosen [Finite J] [Finite G] [Finite Q] [Finite M] [Nontrivial M]
    (c : Candidate s π R S) (rep : s.image V = π.ker)
    (sur : Function.Surjective π) (size : Cross.Small M p a)
    (free : FreeOn ρ π.ker) (bound : Nat.card π.ker ≤ N)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ π.ker)
    (small : middle (s.image S) ≤ π.ker) :
    Chosen s π R (s.chooseList test a V S) N a := by
  let μ := π.comp s.proj
  let D := s.image S
  let W := s.minimalList (test ∘ s.proj) (a*a) S
  let Y := s.chooseList test a V S
  have eq : s.image Y = s.image W ⊔ π.ker := by
    unfold Y
    rw [Source.chooseList,Source.image,Short.generates s.test]
    exact (s.join W V).trans (by rw [rep])
  have h : D.map π = (groupOf S).map μ := Subgroup.map_map ..
  haveI : ((groupOf S).map μ).Normal := h ▸ c.norm.map π sur
  have live : (groupOf S).map μ ≠ ⊥ :=
    fun t => c.larger.not_ge ((Subgroup.map_eq_bot_iff _).mp (h.trans t))
  have lim : Nat.card ((groupOf S).map μ) ≤ a*a := by
    rw [←h]
    exact before_enum sur free c.central small c.ab size
  have dec (x : J) : (test ∘ s.proj) x = true ↔ x ∈ μ.ker := ok _
  obtain ⟨atom,le⟩ := s.minimalList_ok (sur.comp s.onto) dec lim live
  have t : (s.image Y).map π = (groupOf W).map μ := by
    rw [eq,Subgroup.map_sup,(Subgroup.map_eq_bot_iff π.ker).mpr le_rfl,sup_bot_eq]
    exact Subgroup.map_map ..
  have sub : s.image Y ≤ s.image S := by
    have p : (s.image Y).map π ≤ D.map π := t.le.trans (le.trans_eq h.symm)
    exact (Subgroup.map_le_iff_le_comap.mp p).trans_eq (comap_map_eq_self c.larger.le)
  refine ⟨?_,?_,sub.trans c.inside,s.selected _,?_⟩
  · rw [t]; exact atom
  · rw [eq]; exact le_sup_right
  refine (map_size π _).trans (Nat.mul_le_mul bound ?_)
  rw [t]
  exact (Subgroup.card_le_of_le le).trans lim

end QIso.Soluble.Search
