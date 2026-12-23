import Quasigroup.DistanceSquarefree

/-! A prediction is the evaluation table. Only the number of phases and their common modulus occur in its representation predicate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {Z : Type w} {l r d T : ℕ} {P Q : X → Z}

def Rep (n k : ℕ) (P : X → Z) : Prop :=
  ∃ q : Fin k → X → ZMod n, (∀ i, Degree 2 (q i)) ∧
    ∀ x y, (∀ i, q i x = q i y) → P x = P y

namespace Rep

theorem of_lookup (q : Fin k → X → ZMod n) (v : ∀ i, Degree 2 (q i))
    (c : (Fin k → ZMod n) → Z) :
    Rep n k (fun x => c (fun i => q i x)) :=
  ⟨q,v,fun _ _ h => congrArg c (funext h)⟩

theorem affine {A : Type t} [AddCommGroup A] (b : Rep n k P) (e : A →+ X) (x : X) :
    Rep n k (fun u => P (x+e u)) := by
  obtain ⟨q,v,c⟩ := b
  exact ⟨fun i y => q i (x+e y),fun i => (v i).affine e x, fun _ _ h => c _ _ h⟩

theorem small (b : Rep n k P) (v : k ≤ l) : Rep n l P := by
  obtain ⟨q,a,c⟩ := b
  let r (i : Fin l) := if t : i.val < k then q ⟨i,t⟩ else fun _ => 0
  refine ⟨r,?_,fun x y h => c _ _ (fun i => ?_)⟩
  · intro i
    unfold r
    split
    · exact a _
    exact Degree.const _ _
  simpa [r,i.isLt] using h (Fin.castLE v i)

end Rep

variable [Fintype X]

theorem count (sq : Squarefree n) (w : ∀ x : X, n • x = 0)
    (c : Rep n k P) (b : Rep n l Q) {x : X} (e : P x ≠ Q x) :
    Fintype.card X ≤ n^(2*(k+l)) * (univ.filter fun y => P y ≠ Q y).card := by
  obtain ⟨q,v,h⟩ := c
  obtain ⟨s,u,z⟩ := b
  have a : ∀ i, Degree 2 (Sum.elim q s i) := by
    rintro (i|i)
    · exact v i
    exact u i
  have d := squarefree sq w _ x a
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at d
  refine d.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y t
  have g := mem_fibre.mp t
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [h y x (fun i => g (.inl i)),z y x (fun i => g (.inr i))]
  exact e

end QIso.Distance

