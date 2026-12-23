import Quasigroup.AxisPlaceOther
import Quasigroup.AxisPlaceSame

/-! A successful draw records a smaller homomorphism in the subgroup. Its entire image lies on the original axis, even if the original representation has a kernel. -/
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

structure Lane (N I : Type) [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
    (W : Type u) [Group W] (l q : ℕ) [Fact l.Prime] where
  F : SpecialLinearGroup N (ZMod l) →* W
  frame : Split (ZMod l) I N
  x : SpecialLinearGroup I (ZMod l)
  per : x^q = 1

namespace Lane
variable (D : Lane N I W l q)

def letter := D.F (D.frame.push D.x)

theorem on_axis : D.letter ∈ D.F.range := ⟨_,rfl⟩

def Success (r : ℕ) (J : Subgroup W) (g : W) :=
  ∃ F : Six l r →* J, (∀ x, (F x).val ∈ D.F.range) ∧
    ∃ v : J, Piece F q v ∧ v.val = g * D.letter * g⁻¹

variable (g : SpecialLinearGroup N (ZMod l)) (J : Subgroup W)

theorem success (e : I ↪ Index r) (few : Fintype.card I ≤ 5)
    (h : Hit D.frame e (J.comap D.F) g) : D.Success r J (D.F g) := by
  obtain ⟨u,inside,image⟩ := h
  let f := (D.F.comp u).codRestrict J (fun x => inside (show u x ∈ u.range from ⟨x,rfl⟩))
  let v := f ((coord (ZMod l) e).push D.x)
  refine ⟨f,fun x => ⟨u x,rfl⟩,v,⟨I,inferInstance,inferInstance,few,coord (ZMod l) e,D.x,D.per,rfl⟩,?_⟩
  change D.F (u ((coord (ZMod l) e).push D.x)) = _
  rw [image,map_mul,map_mul,map_inv]; rfl

end Lane

end QIso.AxisPlace

