import Quasigroup.Rectangular

/-! Integrate the rectangular Leibniz equation. A single reference
block suffices, with one split embedding into each other block.
No comparison of two partial potentials is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Tensor
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {B : I → Type w} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]

structure Rectangles (K : Type u) [Field K] {I : Type v} (B : I → Type w)
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] where
  D : ∀ i j, (B j →ₗ[K] B i) →+ (B j →+ B i)
  law : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ∀ (X : B j →ₗ[K] B i) (Y : B k →ₗ[K] B j) (w : B k),
    D i k (X.comp Y) w = X (D j k Y w) + D i j X (Y w)

namespace Rectangles
variable (D : Rectangles K B) {k : I} (e : B k) (φ : B k →ₗ[K] K) (he : φ e = 1)

def partialValue (i : I) := potential e φ (D.D i k)

include he in
theorem away {i j : I} (hi : i ≠ k) (hj : j ≠ k) (h : i ≠ j)
    (X : B j →ₗ[K] B i) (v : B j) :
    D.D i j X v = D.partialValue e φ i (X v) - X (D.partialValue e φ j v) :=
  reference e φ he _ _ X _ (D.law i j k h hj hi X) v

variable (L : ∀ i, B k →ₗ[K] B i) (R : ∀ i, B i →ₗ[K] B k)
    (split : ∀ i v, R i (L i v) = v)

def last (i : I) : B k →+ B k :=
  (R i).toAddMonoidHom.comp
    ((D.partialValue e φ i).comp (L i).toAddMonoidHom - D.D i k (L i))

theorem through {i j : I} (hi : i ≠ k) (hj : j ≠ k) (h : i ≠ j)
    (Y : B k →ₗ[K] B j) (w : B k) (W : B k →+ B k)
    (at_i : ∀ v, R i (D.partialValue e φ i (L i v) - D.D i k (L i) v) = W v)
    (he : φ e = 1) (split : ∀ i v, R i (L i v) = v) :
    D.D j k Y w = D.partialValue e φ j (Y w) - Y (W w) := by
  have hy : (Y.comp (R i)).comp (L i) = Y := by
    ext x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,split]
  have law := D.law j i k h.symm hi hj (Y.comp (R i)) (L i) w
  rw [hy,D.away e φ he hj hi h.symm,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,split] at law
  rw [law,← at_i,map_sub,map_sub]
  abel

include he split in
theorem column {i : I} (hi : i ≠ k) (room : ∀ r, ∃ l, l ≠ k ∧ l ≠ r)
    {j : I} (hj : j ≠ k) (Y : B k →ₗ[K] B j) (w : B k) :
    D.D j k Y w = D.partialValue e φ j (Y w) - Y (D.last e φ L R i w) := by
  have except (r : I) (hr : r ≠ k) (h : i ≠ r)
      (X : B k →ₗ[K] B r) (v : B k) :
      D.D r k X v = D.partialValue e φ r (X v) - X (D.last e φ L R i v) :=
    D.through e φ L R hi hr h X v _ (fun _ => rfl) he split
  by_cases h : i ≠ j
  · exact except _ hj h Y w
  obtain rfl := not_ne_iff.mp h
  obtain ⟨l,hl,li⟩ := room i
  refine D.through e φ L R hl hi li Y w _ ?_ he split
  intro v
  rw [except l hl li.symm,sub_sub_cancel,split]

end Rectangles
end QIso.Tensor
