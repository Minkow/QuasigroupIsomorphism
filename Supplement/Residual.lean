import Supplement.AlternatingGroup.Pair
import Supplement.AlternatingGroup.Outer
import Supplement.Outer.Linear
import Supplement.PolarPair.Generators

/-!
# The remaining two-generation and outer-group assumptions

The frozen arguments take the unrestricted statements. Here we
separate the groups already covered by direct proofs. Group
isomorphisms can change universes, so the alternating groups on
`Fin n` apply to simple groups in any universe.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Module
universe u v

def ClassicalFrom (r : ℕ) (G : Type v) [Group G] : Prop :=
  ∃ (K V : Type v) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : Finite V) (J : Subgroup (V ≃ₗ[K] V)),
    Classical K V J ∧ r ≤ finrank K V ∧ Nonempty (G ≃* Projectivization J)

def LargeClassical (G : Type v) [Group G] : Prop := ClassicalFrom 36 G

theorem ClassicalFrom.weaken {G : Type v} [Group G] {r s : ℕ}
    (c : ClassicalFrom r G) (h : s ≤ r) : ClassicalFrom s G := by
  obtain ⟨K,V,_,_,_,_,_,J,k,t,e⟩ := c
  exact ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,J,k,h.trans t,e⟩

def PairInput : Prop :=
  ∀ (G : Type v) [Group G] [Finite G] [IsSimpleGroup G], Diagonal.Nonabelian G →
    (∀ n, ¬ Factors.Alternating G n) → ¬ SLImage G → ¬ ClassicalFrom 17 G →
      ∃ x y : G, Subgroup.closure {x,y} = ⊤

def SchreierInput : Prop :=
  ∀ (G : Type v) [Group G] [Finite G] [IsSimpleGroup G], Diagonal.Nonabelian G →
    (∀ n, ¬ Factors.Alternating G n) → ¬ SLImage G → ¬ ClassicalFrom 11 G →
      IsSolvable (Factors.Out G)

theorem pair_transport {G : Type u} [Group G] {H : Type v} [Group H] (e : G ≃* H)
    (t : ∃ x y : G, Subgroup.closure {x,y} = ⊤) : ∃ x y : H, Subgroup.closure {x,y} = ⊤ :=
  pair_image e.toMonoidHom e.surjective t

theorem ClassicalFrom.pair {G : Type v} [Group G] [IsSimpleGroup G] (c : ClassicalFrom 17 G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨K,V,_,_,_,_,_,J,r,hi,⟨e⟩⟩ := c
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  apply pair_transport e.symm
  rcases r.presentation with h|⟨O,h⟩
  · subst J
    exact (LinearImage.model (by omega : 5 ≤ finrank K V)).pair
  subst J
  letI := e.symm.isSimpleGroup
  exact PolarPair.pair hi

theorem LargeClassical.pair {G : Type v} [Group G] [IsSimpleGroup G] (c : LargeClassical G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ :=
  ClassicalFrom.pair (ClassicalFrom.weaken c (by decide))

theorem PairInput.full (a : PairInput.{v}) : Factors.PairGeneration.{v} := by
  intro G _ _ _ na
  by_cases h : ∃ n, Factors.Alternating G n
  · obtain ⟨n,k,⟨e⟩⟩ := h
    exact pair_transport e.symm (AltAction.pair (I := Fin n) (by rwa [Fintype.card_fin]))
  by_cases c : SLImage G
  · exact c.pair
  by_cases r : ClassicalFrom 17 G
  · exact r.pair
  exact a G na (fun n w => h ⟨n,w⟩) c r

theorem ClassicalFrom.solvable {G : Type v} [Group G] (c : ClassicalFrom 11 G) :
    IsSolvable (Factors.Out G) := by
  obtain ⟨K,V,_,_,_,_,_,J,r,hi,⟨e⟩⟩ := c
  exact Outer.transport e.symm (Outer.classical_solvable r hi)

theorem SchreierInput.full (a : SchreierInput.{v}) : Factors.Schreier.{v} := by
  intro G _ _ _ na
  by_cases h : ∃ n, Factors.Alternating G n
  · obtain ⟨n,k,⟨e⟩⟩ := h
    exact Outer.transport e.symm (AltAction.solvable (I := Fin n) (by rwa [Fintype.card_fin]))
  by_cases sl : SLImage G
  · exact sl.solvable na
  by_cases c : ClassicalFrom 11 G
  · exact c.solvable
  exact a G na (fun n w => h ⟨n,w⟩) sl c

theorem PairInput.of_full (a : Factors.PairGeneration.{v}) : PairInput.{v} :=
  fun G _ _ _ na _ _ _ => a G na

theorem SchreierInput.of_full (a : Factors.Schreier.{v}) : SchreierInput.{v} :=
  fun G _ _ _ na _ _ _ => a G na

end QIso.Supplement
