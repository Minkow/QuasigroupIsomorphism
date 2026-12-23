import Quasigroup.AxisLetterPrime

/-! The selected five-coordinate cycle is literally the image of the same cycle over the prime field. The chosen coordinates and order are preserved. -/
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

open Function
variable (D : SmallCycle q) (K)

abbrev cycle (l : ℕ) [Fact l.Prime] := D.test (ZMod l) (Embedding.refl (Fin 5))

theorem cycle_eq (e : Fin 5 ↪ N) :
    extend K l e (cycle D l) = D.test K e := by
  apply identify _ _ _ (D.inside K e)
  intro i j
  let v := Embedding.refl (Fin 5)
  change (1 : Matrix N N K) (D.perm e (e i)) (e j) =
    ZMod.castHom (dvd_refl l) K ((1 : Matrix (Fin 5) (Fin 5) (ZMod l)) (D.perm v (v i)) (v j))
  rw [SmallCycle.perm,SmallCycle.perm,Equiv.Perm.viaEmbedding_apply,
    Equiv.Perm.viaEmbedding_apply,Matrix.one_apply,Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split <;> simp

theorem fit_cycle (e : Fin 5 ↪ N) (i : Fin 5 ↪ J) (room : Fintype.card J ≤ Fintype.card N) :
    ∃ f : SpecialLinearGroup J (ZMod l) →* SpecialLinearGroup N K,
      f ((coord (ZMod l) i).push (cycle D l)) = D.test K e := by
  obtain ⟨v,h⟩ := AxisFrame.enlarge e i room
  refine ⟨extend K l v,?_⟩
  rw [enlarge,show i.trans v = e from Embedding.ext h,cycle_eq]

end QIso.AxisLetter

