import Quasigroup.AxisPlacePiece

/-! In the coefficient characteristic, the unrestricted three-row identity passes up a primary kernel by the coprime word lemma. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisPlace
open Matrix AxisFrame AxisHold AxisScreen Cross
universe u v w
variable {G W : Type u} [Group G] [Group W] {l q p d a r b : ℕ}
    [Fact l.Prime] {t : Fin 3 → W}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 200000

variable (size : Room d a r) (F : Fin 3 → Six l r →* W)
    (sep : Separate F) (each : ∀ i, Piece (F i) q (t i))

include size sep each
theorem test : Tested t [0,1,2] l a := by
  intro M _ _ e order cap ρ
  let i : Fin (3*r) := ⟨0,by have := size.copies; omega⟩
  let j : Fin (3*r) := ⟨1,by have := size.copies; omega⟩
  let k : Fin (3*r) := ⟨2,by have := size.copies; omega⟩
  obtain ⟨x,bx⟩ := (each 0).mem
  obtain ⟨y,by'⟩ := (each 1).mem
  obtain ⟨z,bz⟩ := (each 2).mem
  rw [←Planes.PlanarSL.product_word,Planes.PlanarSL.product3,←bx,←by',←bz]
  exact AxisCube.separated ρ (F 0) (F 1) (F 2) (sep 0 1 (by decide))
    (sep 0 2 (by decide)) (sep 1 2 (by decide)) order
    (by rw [Fintype.card_fin]; exact (Nat.mul_le_mul_left _ cap).trans_lt size.cube)
    (show i ≠ j from by simp [i,j]) (show k ≠ i from by simp [k,i])
    (show k ≠ j from by simp [k,j]) x y z

theorem same (cop : q.Coprime l) : Fits t l q l d a r := by
  refine ⟨thin size cop (fun i => ⟨_,each i⟩),?_⟩
  intro Y _ _ π sur pg x common pos M _ _ e order cap ρ
  have check : Tested (π ∘ x) [0,1,2] l a := by
    rw [show π ∘ x = t from funext pos]
    exact test size F sep each
  exact lift_word π sur pg common.comm cop common.exp check order
    (AxisCube.exponent (Fact.out : l.Prime).two_le order cap) ρ

end QIso.AxisPlace

