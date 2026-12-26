import Supplement.ProjectiveLine.Match
import Supplement.ProjectiveLine.Coordinates
import Supplement.Outer.Duality

/-!
# Every automorphism of the projective quotient in dimension two

The equivariant point bijection is induced by a semilinear map.
Faithfulness of the point action identifies the given automorphism
itself on the quotient. No graph or central-lift parameter is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

variable [Finite K] [Finite V] (dim : finrank K V = 2) (large : 3 < Nat.card K)

include dim large in
theorem coordinates {G : Type v} [Group G] {A B : Cover (Special K V) G}
    {e : OrdinaryPoint K V ≃ OrdinaryPoint K V} (m : Matches (ordinaryAction A) (ordinaryAction B) e) :
    ∃ H : Coordinates K V K V, ∀ X : OrdinaryPoint K V, ∀ x ∈ X.line, H.e x ∈ (e X).line := by
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  obtain ⟨y,l⟩ := outside (U := K ∙ x) (by rw [finrank_span_singleton n,dim]; decide)
  let C : Chart K V := ⟨x,y,n,l⟩
  obtain ⟨D,f,top,act,z,o⟩ := C.normalized dim e
  obtain ⟨σ,r⟩ := field dim large m top act z o
  exact C.covers D dim σ top (fun t => by rw [r,act])

include dim large in
theorem direct (β : LinearAut K V) : Outer.Direct (Special K V).subtype β := by
  letI := Implementer.finiteLinear K V
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  have sep : Separates (Special K V) := separate large
  let A := centralCover sep β
  let B := centralCover sep (MulEquiv.refl (LinearQuotient K V))
  obtain ⟨e,m⟩ := match_points dim large p A B
  obtain ⟨H,h⟩ := coordinates dim large m
  refine ⟨H,fun g => ?_⟩
  let r := transportSpecial H g
  have u (v : V) : r.val (H.e v) = H.e (g.val v) := H.move_apply _ v
  refine ⟨r,?_,fun v => (u v).symm⟩
  have k : Function.Injective (ordinaryAction B) := faithful_lines sep (MulEquiv.refl _)
  apply k
  apply Equiv.ext
  intro X
  obtain ⟨X,rfl⟩ := e.surjective X
  change ordinaryAction B (A.π g) (e X) = ordinaryAction B (B.π r) (e X)
  rw [←m]
  symm
  apply B.hit _ r (H.e.map_ne_zero_iff.mpr X.nz) (h X X.vec X.mem)
  rw [u]
  exact h _ _ (A.act_mem _ g X.mem)

end QIso.Supplement.ProjectiveLine
