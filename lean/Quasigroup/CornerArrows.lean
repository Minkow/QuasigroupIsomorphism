import Quasigroup.CornerTest
import Quasigroup.CornerClamp

/-! Root-group relations needed for the identity diagonals and
transport. A signed swap takes the second coordinate to the first. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I}

variable {z : ℤ} {ρ : C →* R} {s t g : C}
variable {d : I → C}
variable {X : I → I → C}
local notation "P" => projection ρ d z

def swapWord (X : I → I → C) (i j : I) := X i j * (X j i)⁻¹ * X i j

structure Arrows (d : I → C) (X : I → I → C) : Prop where
  axis : ∀ i, X i i = 1
  member : ∀ i j, i ≠ j → X i j ∈ twoSites d i j
  chain : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⁅X i k,X k j⁆ = X i j
  sameTarget : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (X i j) (X i k)
  sameSource : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (X i j) (X k j)
  switch : ∀ i j, d i*swapWord X i j = swapWord X i j*d j
  reverse : ∀ i j, (swapWord X i j)⁻¹ = swapWord X j i
  triangle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    swapWord X i j*swapWord X j k = swapWord X i k*swapWord X i j

def Three (I : Type*) := ∀ i j : I, ∃ k, i ≠ k ∧ j ≠ k

def Outline (ρ : C →* R) (d : I → C) (z : ℤ) (g : C) (i j : I) :=
  let f := projection ρ d z
  Supported (f i+f j) (ρ g) ∧ f i*(ρ g-1)*f i = 0 ∧ f j*(ρ g-1)*f j = 0

namespace Arrows
variable (a : Arrows d X) (h : Tests ρ d z)
include a

theorem stay (i : I) : swapWord X i i = 1 := by simp [swapWord,a.axis]

include h

theorem supported (e : i ≠ j) : Supported (P i+P j) (ρ (X i j)) :=
  h.local_at e (a.member i j e)

theorem exchange (e : i ≠ j) : Supported (P i+P j) (ρ (swapWord X i j)) := by
  have k := a.supported h e
  have v := h.local_at e.symm ((twoSites d j i).inv_mem (a.member j i e.symm))
  rw [add_comm (P j)] at v
  rw [swapWord,map_mul,map_mul]
  exact (k.mul v).mul k

theorem spare (e : i ≠ j) (f : i ≠ k) (v : j ≠ k) :
    P k*ρ (X i j) = P k ∧ ρ (X i j)*P k = P k :=
  ⟨(a.supported h e).left (by rw [mul_add,h.zero f.symm,h.zero v.symm,add_zero]),
    (a.supported h e).right (by rw [add_mul,h.zero f,h.zero v,add_zero])⟩

theorem exchange_spare (e : i ≠ j) (f : i ≠ k) (v : j ≠ k) :
    P k*ρ (swapWord X i j) = P k ∧ ρ (swapWord X i j)*P k = P k :=
  ⟨(a.exchange h e).left (by rw [mul_add,h.zero f.symm,h.zero v.symm,add_zero]),
    (a.exchange h e).right (by rw [add_mul,h.zero f,h.zero v,add_zero])⟩

end Arrows

end QIso.Corners
