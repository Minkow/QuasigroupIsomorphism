import Quasigroup.OneReference

/-! Recover the missing row by testing after an injection into
a third block. Outputs are allowed to be prime-field linear only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Tensor
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {B : I → Type w} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]

namespace Rectangles
variable (D : Rectangles K B) {k : I} (e : B k) (φ : B k →ₗ[K] K) (he : φ e = 1)
    (L : ∀ i, B k →ₗ[K] B i) (R : ∀ i, B i →ₗ[K] B k)
    (split : ∀ i v, R i (L i v) = v)
    {i : I} (hi : i ≠ k) (room : ∀ r, ∃ l, l ≠ k ∧ l ≠ r)

include he split hi room

theorem row {j : I} (hj : j ≠ k) (Y : B j →ₗ[K] B k) (w : B j) :
    D.D k j Y w = D.last e φ L R i (Y w) - Y (D.partialValue e φ j w) := by
  obtain ⟨l,hl,h⟩ := room j
  have law := D.law l k j hl hj.symm h (L l) Y w
  rw [D.away e φ he hl hj h,LinearMap.comp_apply,LinearMap.comp_apply,
    D.column e φ he L R split hi room hl] at law
  apply Function.LeftInverse.injective (show Function.LeftInverse (R l) (L l) from split l)
  rw [map_sub]
  calc
    _ = L l (D.D k j Y w) + (D.partialValue e φ l (L l (Y w)) -
          L l (D.last e φ L R i (Y w))) - (D.partialValue e φ l (L l (Y w)) -
          L l (D.last e φ L R i (Y w))) := (add_sub_cancel_right _ _).symm
    _ = _ := by rw [← law]; abel

omit he split hi room in
def value (k i : I) (e : B k) (φ : B k →ₗ[K] K)
    (L : ∀ j, B k →ₗ[K] B j) (R : ∀ j, B j →ₗ[K] B k)
    (j : I) : B j →+ B j :=
  if h : j = k then h.symm ▸ D.last e φ L R i else D.partialValue e φ j

theorem recover {r j : I} (h : r ≠ j) (Y : B j →ₗ[K] B r) (w : B j) :
    D.D r j Y w = D.value k i e φ L R r (Y w) - Y (D.value k i e φ L R j w) := by
  by_cases a : r = k
  · subst r
    simpa only [value,dif_pos rfl,dif_neg h.symm] using D.row e φ he L R split hi room h.symm Y w
  by_cases b : j = k
  · subst j
    simpa only [value,dif_pos rfl,dif_neg a] using D.column e φ he L R split hi room a Y w
  simpa only [value,dif_neg a,dif_neg b] using D.away e φ he a b h Y w

omit hi in
theorem primitive :
    ∃ Z : ∀ j, B j →+ B j, ∀ r j, r ≠ j → ∀ (Y : B j →ₗ[K] B r) (w : B j),
      D.D r j Y w = Z r (Y w) - Y (Z j w) := by
  obtain ⟨l,h,_⟩ := room k
  exact ⟨D.value k l e φ L R,fun _ _ n => D.recover e φ he L R split h room n⟩

end Rectangles
end QIso.Tensor
