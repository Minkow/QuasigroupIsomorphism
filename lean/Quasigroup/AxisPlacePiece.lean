import Quasigroup.AxisCubeThin
import Quasigroup.AxisHoldDraw
import Quasigroup.AxisScreenLift

/-! The common retained rank is six times the copy count. Each individual letter is supported on a split frame with at most five coordinates. -/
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

abbrev Index (r : ℕ) := Fin 2 × Fin (3*r)
abbrev Six (l r : ℕ) [Fact l.Prime] := SpecialLinearGroup (Index r) (ZMod l)

theorem count (r : ℕ) : Fintype.card (Index r) = 6*r := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

def Piece (F : Six l r →* W) (q : ℕ) (v : W) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I ≤ 5 ∧
    ∃ (f : Split (ZMod l) I (Index r)) (x : SpecialLinearGroup I (ZMod l)),
      x^q = 1 ∧ F (f.push x) = v

def Separate (F : Fin 3 → Six l r →* W) :=
  ∀ i j, i ≠ j → ∀ x y, Commute (F i x) (F j y)

structure Room (d a r : ℕ) : Prop where
  copies : 3 ≤ r
  rank : 2*d < r^3
  cube : 2*a < (3*r)^3
  gap : a^8 < 2^(6*r - 2)

theorem thin (size : Room d a r) (cop : q.Coprime l)
    (pieces : ∀ i, ∃ F : Six l r →* W, Piece F q (t i)) :
    Thin t l d r := by
  intro A _ _ k order cap ρ i
  obtain ⟨F,I,fi,de,few,f,x,per,eq⟩ := pieces i
  rw [←eq]
  exact AxisCube.thin (ρ.comp F) order x f per cop cap few size.copies size.rank (count r).ge

theorem Piece.mem {v : W} {F : Six l r →* W} (h : Piece F q v) : v ∈ F.range := by
  obtain ⟨I,fi,de,few,f,x,per,eq⟩ := h
  exact ⟨_,eq⟩

end QIso.AxisPlace

