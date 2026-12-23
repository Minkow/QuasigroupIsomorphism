import Quasigroup.AxisPlaceTriple
import Quasigroup.AxisPlaceForeign

/-! One uniform exponent for the matching and the foreign test in an arbitrary primary extension. The projection need not be faithful on the stabilizers. -/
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

open Function
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

open AxisOrbit
variable [Finite G] [Finite W] [Fact q.Prime]
    {s : Fin 3 → G} (π : G →* W) (sur : Function.Surjective π) (pg : IsPGroup l π.ker)
    (cop : q.Coprime l) (tame : Common s q)
    (h : Ample (Fintype.card N) l d r b) (few : Fintype.card I ≤ 5)
    (size : Room d a r) (fit : 6*d ≤ 12*b*r)

omit [Fact l.Prime] [Finite G] [Finite W] [Fact q.Prime] in
theorem increase {h k : ℕ} (f : Covered s p d a h) (le : h ≤ k) : Covered s p d a k := by
  obtain ⟨Y,fy,ny,u,e⟩ := f
  exact ⟨Y,fy,ny,u,fun J m => (e J m).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))⟩

include sur pg cop tame h few size fit

theorem matching (D : Fin 3 → Lane N I W l q) (sep : Apart D)
    (proj : ∀ i, π (s i) = (D i).letter) :
    Covered s l d a (10812*b) := by
  have e := triple D sep h few size cop
  rw [←show π ∘ s = fun i => (D i).letter from funext proj] at e
  exact increase (AxisScreen.lift π pg cop tame (by have := size.copies; omega) fit sur e)
    (by omega)

theorem different [Fact p.Prime] (ne : p ≠ l) (D : Lane N I W l q)
    (proj : ∀ i, π (s i) = D.letter) :
    Covered s p d a (10812*b) := by
  have e := foreign D h few size cop ne
  rw [←show π ∘ s = fun _ => D.letter from funext proj] at e
  exact increase (AxisScreen.lift π pg cop tame (by have := size.copies; omega) fit sur e)
    (by omega)

end QIso.AxisPlace

