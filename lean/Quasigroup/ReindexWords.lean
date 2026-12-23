import Quasigroup.ReindexPool

/-! The short-support relation test is equivariant, with all coefficients copied literally. A failed word test therefore gives comparable nonzero functionals on both sides. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier.Reindex
open Finset Shifts Predictor Score
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n] (E : G ≃+ H)
  {M : AddSubgroup (Form G)} {N : AddSubgroup (Form H)}
variable {E} {Γ : Set (Pair n G)} {Δ : Set (Pair n H)} {k : ℕ}

def Matched (E : G ≃+ H) (Γ : Set (Pair n G)) (Δ : Set (Pair n H)) :=
  ∀ v : Pair n H, pair E v ∈ Γ ↔ v ∈ Δ

namespace Matched
variable (w : Matched E Γ Δ)
section
omit [Fintype G] [Fintype H] [NeZero n]

include w in
theorem reverse : Matched E.symm Δ Γ := by
  intro v
  rw [← w]
  have h : pair E (pair E.symm v) = v := restore E.symm _
  rw [h]

def transport (v : Δ) : Γ := ⟨pair E v.val,(w _).mpr v.property⟩

def copy (u : Fin k → Option (Δ × ZMod n)) (i : Fin k) :=
  (u i).map fun t => (w.transport t.1,t.2)

theorem copy_eq (u : Fin k → Option (Δ × ZMod n)) (x : G) :
    word (w.copy u) x = word u (E x) := by
  apply sum_congr rfl
  intro i _
  unfold copy
  cases u i <;> rfl

include w in
theorem clean (h : Clean Γ k) : Clean Δ k := by
  intro u v
  have z := h (w.copy u) (fun x y => by rw [copy_eq,copy_eq,copy_eq,map_add,v])
  funext x
  obtain ⟨x,rfl⟩ := E.surjective x
  exact (w.copy_eq _ x).symm.trans (congrFun z x)

include w in
theorem clean_iff : Clean Γ k ↔ Clean Δ k := ⟨w.clean,w.reverse.clean⟩
end

include w in
theorem functional (a : Aligned E M N) {φ : H →+ ZMod n}
    (v : (φ : H → ZMod n) ∈ combinations n N Δ) :
    (φ.comp E.toAddMonoidHom : G → ZMod n) ∈ combinations n M Γ := by
  rw [combinations,a.amount]
  obtain ⟨u,_,j⟩ := mem_image.mp v
  refine mem_image.mpr ⟨w.copy u,mem_univ _,funext fun x => ?_⟩
  exact (w.copy_eq u x).trans (congrFun j (E x))
end Matched

end QIso.Fourier.Reindex

