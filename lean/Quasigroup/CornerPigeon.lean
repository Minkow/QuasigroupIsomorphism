import Quasigroup.CornerGap
import Mathlib.Data.Fintype.Card

/-! The first b+1 disjoint pairs of positive degrees include a
quiet pair whenever at most b degrees are large. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

theorem vacancy (A : Finset ℕ) :
    ∃ n, 0 < n ∧ n ≤ 2*A.card+1 ∧ n ∉ A ∧ n+1 ∉ A := by
  by_contra! missing
  have each (i : Fin (A.card+1)) : ∃ n ∈ A, 2*i.val+1 ≤ n ∧ n ≤ 2*i.val+2 := by
    by_cases h : 2*i.val+1 ∈ A
    · exact ⟨_,h,le_rfl,by omega⟩
    exact ⟨_,missing (2*i.val+1) (by omega) (by omega) h,by omega,le_rfl⟩
  choose n m r using each
  let f : Fin (A.card+1) → A := fun i => ⟨_,m i⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : n i = n j := congrArg Subtype.val e
    exact Fin.ext (by have := r i; have := r j; omega)
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at h
  omega

theorem Steps.short (h : Steps B L) {A : Finset ℕ}
    (small : ∀ i, 0 < i → i ∉ A → Quiet B L i) (w : Word L n x) (ne : x ≠ 0) :
    n ≤ 2*A.card+2 := by
  obtain ⟨j,p,d,a,b⟩ := vacancy A
  by_contra! e
  obtain ⟨y,v,t⟩ := trail w ne (show j+2 ≤ n by omega)
  exact t (h.gap p (small j p a) (small (j+1) (by omega) b) v)

def classCap (b : ℕ) := b + (b+1)*(2*b+3)

end QIso.Corners
