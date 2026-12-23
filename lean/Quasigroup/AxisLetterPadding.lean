import Quasigroup.AxisLetterPlane

/-! Enlarge the three original two-coordinate supports simultaneously, independently of the retained cube width. -/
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

open Function
def slots (k : ℕ) : Fin 3 × Fin 2 ↪ Layout r k :=
  ⟨fun z => Sum.inl ((z.2,x),z.1),by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨u,v⟩ := Prod.mk.inj (Sum.inl.inj e)
    exact Prod.ext v (Prod.mk.inj u).1⟩

theorem pad (v : Fin 2 ↪ N) (room : 3*Fintype.card N ≤ Fintype.card (Layout r k)) :
    ∃ F : Fin 3 → SpecialLinearGroup N (ZMod l) →* SpecialLinearGroup (Layout r k) K,
      (∀ i j, i ≠ j → ∀ a b, Commute (F i a) (F j b)) ∧
      ∀ j, F j ((coord (ZMod l) v).push (turn (ZMod l) l)) =
        SliceLift.grid K l r k (letters (ZMod l) l x j) := by
  obtain ⟨e,h⟩ := rows (slots x k) v room (Embedding.refl (Fin 3))
  refine ⟨fun j => extend K l (row e j),fun i j t => disjoint K (apart e t),?_⟩
  intro j
  rw [enlarge,h]
  exact plane_eq K x j

theorem panel (v : Fin 2 ↪ N) (room : 3*Fintype.card N ≤ 4*m)
    (fit : 6*r ≤ 4*m) :
    ∃ F : Fin 3 → SpecialLinearGroup N (ZMod l) →* Full K (Fin m),
      (∀ i j, i ≠ j → ∀ a b, Commute (F i a) (F j b)) ∧
      ∀ j, F j ((coord (ZMod l) v).push (turn (ZMod l) l)) =
        pack K l fit (letters (ZMod l) l x j) := by
  obtain ⟨F,t,e⟩ := pad K (l := l) x v (room.trans_eq (layout fit).symm)
  let f := (Weighted.regroupSL K (layout fit)).symm.toMonoidHom
  exact ⟨fun j => f.comp (F j),fun i j n a b => (t i j n a b).map f,
    fun j => congrArg f (e j)⟩

end QIso.AxisLetter

