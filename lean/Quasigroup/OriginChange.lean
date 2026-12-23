import Quasigroup.SelectionChange

/-! We can keep the target optimizer table exactly as computed,
moving its origin to the image of the designated source letter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words.Selection
open Entropy Window Finset
universe u v w t
variable {A B : Type u} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {P : Type v} {Q : Type w} {s p : ℕ} {R : Rules A s} {S : Rules B s}
    {I J : Type t} [DecidableEq J] {m C m' C' : ℕ}
    {π : A → Option P} {σ : B → Option Q} {D : Finset I} {E : Finset J}
    {d : I → P} {b : J → Q} {F : Alphabet R p} {L : Alphabet S p}
    (H : Selection F π D d m C) (K : Selection L σ E b m' C')

def recenter (a : A) (best : ∀ w, (H.T.taken π D d w).card ≤ (H.T.taken π D d a).card) :
    Selection F π D d m C :=
  { H with
    origin := a
    maximum := best
    covers := H.covers.trans (Nat.mul_le_mul_left _ (best H.origin))
    large := by
      rw [← le_antisymm (best H.origin) (H.maximum a)]
      exact H.large }

include K in
theorem sync (q : Iso R S) (i : I ≃ J) (e : P ≃ Q)
    (active : D.image i = E) (directions : ∀ x, e (d x) = b (i x))
    (labels : ∀ a, (π a).map e = σ (q.e a)) :
    ∃ Z : Selection L σ E b m' C', Z.origin = q.e H.origin ∧
      ∃ f : H.V ≃+ Z.V, q.Carries H.T Z.T f ∧ H.selected.image i = Z.selected ∧
        H.labels.Preserves Z.labels f.toEquiv ∧
        ∀ a x, H.labels.atName a x ↔ Z.labels.atName (e a) (f x) := by
  obtain ⟨f,g,_⟩ := H.maps K q
  have h := q.taken H.capacity K.capacity g π σ e labels active directions
  have best (w : B) : (K.T.taken σ E b w).card ≤ (K.T.taken σ E b (q.e H.origin)).card := by
    obtain ⟨x,rfl⟩ := q.e.surjective w
    rw [← h,← h,card_image_of_injective _ i.injective,card_image_of_injective _ i.injective]
    exact H.maximum x
  exact ⟨K.recenter _ best,rfl,f,g,h H.origin,
    q.marking H.capacity K.capacity g π σ e labels F L H.origin,
    q.atName H.capacity K.capacity g π σ e labels H.origin⟩

end QIso.Words.Selection
