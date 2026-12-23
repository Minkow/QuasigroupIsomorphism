import Quasigroup.ReplySize
import Quasigroup.SimpleProduct
import Quasigroup.StarEquivalence

/-! Number of generators actually carried in a norm reply, before
any compression, with zero charged for a rejection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso

namespace Congruence
variable {R S : Type*} [Ring R] [StarRing R] [Ring S] {h : R}

theorem Answer.required (a : Answer h) (ok : Answer.hit a) :
    (Answer.require a ok).S.ncard = a.val.number := by
  rcases a with ⟨_|⟨x,S⟩,ha⟩
  · exact (ok rfl).elim
  rfl

theorem Transport.number (e : R ≃+* S) (a : letI := move e; Answer (e h)) :
    (back e h a).val.number = a.val.number := by
  letI := move e
  rcases a with ⟨_|⟨x,T⟩,ha⟩
  · rfl
  exact Set.ncard_image_of_injective T (forward e).symm.injective

end Congruence

namespace Sesqui
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [StarRing (End K V)]
    [Finite V] [Finite K]

theorem WithAdjoint.number (D : WithAdjoint K V) (h : End K V) (hs : star h = h) (hu : IsUnit h) :
    (D.solve h hs hu).val.number ≤ Nat.card V * Nat.card K := by
  unfold solve
  cases (D.compare h hs hu).result
  · exact Nat.zero_le _
  exact D.generator_count

theorem simple_count [Nontrivial V] (h : End K V) (hs : star h = h) (hu : IsUnit h) :
    (simple h hs hu).val.number ≤ Nat.card V * Nat.card K := (equipped K V).number h hs hu

end Sesqui
end QIso
