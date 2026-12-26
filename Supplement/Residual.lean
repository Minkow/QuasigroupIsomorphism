import Supplement.AlternatingGroup.Pair
import Supplement.AlternatingGroup.Outer
import Supplement.Outer.Classical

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

def LargeClassical (G : Type v) [Group G] : Prop :=
  ∃ (K V : Type v) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : Finite V) (J : Subgroup (V ≃ₗ[K] V)),
    Classical K V J ∧ 35 < finrank K V ∧ Nonempty (G ≃* Projectivization J)

def PairInput : Prop :=
  ∀ (G : Type v) [Group G] [Finite G] [IsSimpleGroup G], Diagonal.Nonabelian G →
    (∀ n, ¬ Factors.Alternating G n) → ∃ x y : G, Subgroup.closure {x,y} = ⊤

def SchreierInput : Prop :=
  ∀ (G : Type v) [Group G] [Finite G] [IsSimpleGroup G], Diagonal.Nonabelian G →
    (∀ n, ¬ Factors.Alternating G n) → ¬ LargeClassical G → IsSolvable (Factors.Out G)

theorem pair_transport {G : Type u} [Group G] {H : Type v} [Group H] (e : G ≃* H)
    (t : ∃ x y : G, Subgroup.closure {x,y} = ⊤) : ∃ x y : H, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨x,y,w⟩ := t
  have m := MonoidHom.map_closure e.toMonoidHom {x,y}
  rw [w,Subgroup.map_top_of_surjective _ e.surjective,Set.image_pair] at m
  exact ⟨e x,e y,m.symm⟩

theorem PairInput.full (a : PairInput.{v}) : Factors.PairGeneration.{v} := by
  intro G _ _ _ na
  by_cases h : ∃ n, Factors.Alternating G n
  · obtain ⟨n,k,⟨e⟩⟩ := h
    exact pair_transport e.symm (AltAction.pair (I := Fin n) (by rwa [Fintype.card_fin]))
  exact a G na (fun n w => h ⟨n,w⟩)

theorem SchreierInput.full (a : SchreierInput.{v}) : Factors.Schreier.{v} := by
  intro G _ _ _ na
  by_cases h : ∃ n, Factors.Alternating G n
  · obtain ⟨n,k,⟨e⟩⟩ := h
    exact Outer.transport e.symm (AltAction.solvable (I := Fin n) (by rwa [Fintype.card_fin]))
  by_cases c : LargeClassical G
  · obtain ⟨K,V,_,_,_,_,_,J,r,hi,⟨e⟩⟩ := c
    exact Outer.transport e.symm (Outer.classical_solvable r hi)
  exact a G na (fun n w => h ⟨n,w⟩) c

theorem PairInput.of_full (a : Factors.PairGeneration.{v}) : PairInput.{v} :=
  fun G _ _ _ na _ => a G na

theorem SchreierInput.of_full (a : Factors.Schreier.{v}) : SchreierInput.{v} :=
  fun G _ _ _ na _ _ => a G na

end QIso.Supplement
