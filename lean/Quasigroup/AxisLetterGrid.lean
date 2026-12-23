import Quasigroup.AxisLetterPrime
import Quasigroup.SliceLiftPack

/-! A nonzero entry of the displacement of the packed matrix lies on one of the three prescribed blocks. Read it back in the prime field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisLetter
open Matrix AxisFrame Cross
universe u v w
variable {I N J : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Fintype J] [DecidableEq J] {K : Type v} [Field K]
    {l q p m a b r : ℕ} [Fact l.Prime] [CharP K l]
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 16800
set_option synthInstance.maxHeartbeats 220000

open SliceLift Planes.PlanarSL
variable (K) {k : ℕ} (x : Fin r) (i : Fin 3)

def plane (k : ℕ) : Fin 2 ↪ Layout r k :=
  ⟨fun j => Sum.inl ((j,x),i),fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).1).1⟩

theorem read {g : Trio l r} {a b : Layout r k} (z : off (SliceLift.grid K l r k g) a b ≠ 0) :
    ∃ j u v, a = Sum.inl (u,j) ∧ b = Sum.inl (v,j) ∧ off (g j) u v ≠ 0 := by
  cases a with
  | inr u =>
    cases b <;> simp [off,SliceLift.grid,Matrix.one_apply] at z
  | inl a =>
    obtain ⟨u,j⟩ := a
    cases b with
    | inr v => simp [off,SliceLift.grid] at z
    | inl b =>
      obtain ⟨v,t⟩ := b
      by_cases e : j = t
      · subst t
        refine ⟨j,u,v,rfl,rfl,?_⟩
        intro bad
        rw [off,sub_apply,sub_eq_zero] at bad
        apply z
        rw [off,sub_apply,SliceLift.entry,bad,Matrix.one_apply,Matrix.one_apply]
        by_cases h : u = v <;> simp [h]
      simp [off,SliceLift.grid,blockDiagonal_apply,e] at z

end QIso.AxisLetter

