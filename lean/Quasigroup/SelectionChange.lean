import Quasigroup.OrbitSelection
import Quasigroup.LabelChange

/-! Output transport is a single linear map for each successful
choice of the source parameters and of their images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words
open Entropy Window Finset
universe u v w t
variable {A B V U : Type u} [AddCommGroup V] [AddCommGroup U]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {P : Type v} {Q : Type w} {s r k p : ℕ} {R : Rules A s} {S : Rules B s}

theorem Iso.table [Finite V] [Finite U] (q : Iso R S) (T : Table R V r) (Z : Table S U k)
    (ht : T.Greatest) (hz : Z.Greatest) (eq : r = k) (room : 2*r ≤ s) (cap : 1+r ≤ s) :
    ∃! f : V ≃+ U, q.Carries T Z f := by
  subst k
  exact Table.natural q Z ht hz room cap

namespace Selection
variable {I J : Type t} [DecidableEq J] {m C m' C' : ℕ}
    {π : A → Option P} {σ : B → Option Q} {D : Finset I} {E : Finset J}
    {d : I → P} {b : J → Q} {F : Alphabet R p} {L : Alphabet S p}
    (H : Selection F π D d m C) (K : Selection L σ E b m' C')

include H in
theorem capacity : 1 + limit p R.gap ≤ s := by
  have := H.span
  have := H.room
  omega

omit [DecidableEq J] in
theorem maps (q : Iso R S) :
    ∃! f : H.V ≃+ K.V, q.Carries H.T K.T f := by
  have a := H.room
  have h := H.span
  exact q.table H.T K.T H.greatest K.greatest (congrArg (limit p) (q.gap (by omega)))
    (by omega) H.capacity

theorem carry (q : Iso R S) (i : I ≃ J) (e : P ≃ Q)
    (active : D.image i = E) (directions : ∀ x, e (d x) = b (i x))
    (labels : ∀ a, (π a).map e = σ (q.e a)) :
    ∃ f : H.V ≃+ K.V, q.Carries H.T K.T f ∧
      H.selected.image i = K.T.taken σ E b (q.e H.origin) ∧
      H.labels.Preserves (K.T.marking L K.capacity σ (q.e H.origin)) f.toEquiv := by
  obtain ⟨f,h,_⟩ := H.maps K q
  exact ⟨f,h,q.taken H.capacity K.capacity h π σ e labels active directions _,
    q.marking H.capacity K.capacity h π σ e labels F L _⟩

end Selection
end QIso.Words
