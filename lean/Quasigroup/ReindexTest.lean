import Quasigroup.ReindexForm

/-! Reindexing preserves the exact integer tests and compatibility of table pairs, including their membership in the allowed space of polarizations. -/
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

theorem score_eq (f : G → ℤ) (g : H → ℤ) (t : ∀ x, g (E x) = f x)
    (q : G → ZMod n) (r : H → ZMod n) (v : ∀ x, r (E x) = q x) :
    raw f q = raw g r := by
  apply Fintype.sum_equiv E.toEquiv
  intro x
  apply Fintype.sum_equiv E.toEquiv
  intro y
  change f x*f y*Score.weight (q y-q x) = g (E x)*g (E y)*Score.weight (r (E y)-r (E x))
  rw [t,t,v,v]

theorem same (f : G → ℤ) (g : H → ℤ) (t : ∀ x, g (E x) = f x)
    (q : G → ZMod n) (r : H → ZMod n) (v : ∀ x, r (E x) = q x) (a b : ℕ) :
    passes f q a b = passes g r a b := by
  have i := score_eq E f g t q r v
  have k := Fintype.card_congr E.toEquiv
  simp only [passes,k,i]

def pair (v : Pair n H) : Pair n G := (v.1 ∘ E, form E v.2)

omit [Fintype G] [Fintype H] [NeZero n] in
theorem restore (v : Pair n H) : pair E.symm (pair E v) = v := by
  refine Prod.ext (funext fun x => ?_) (invert E v.2)
  simp [pair]

omit [Fintype G] [Fintype H] in
theorem fits (v : Pair n H) (h : Fits v) : Fits (pair E v) := by
  intro x y
  simpa only [pair,defect,Function.comp_apply,map_add] using
    (show primitive n (v.1 (E x+E y) - v.1 (E x) - v.1 (E y)) = v.2 (E y) (E x)
      from h (E x) (E y))

omit [Fintype G] [Fintype H] in
theorem eligible {E : G ≃+ H} (a : Aligned E M N) (v : Pair n H) :
    pair E v ∈ valid n M ↔ v ∈ valid n N :=
  ⟨fun u => ⟨(a _).mp u.1,restore E v ▸ fits E.symm _ u.2⟩,
    fun u => ⟨(a _).mpr u.1,fits E v u.2⟩⟩

end QIso.Fourier.Reindex

