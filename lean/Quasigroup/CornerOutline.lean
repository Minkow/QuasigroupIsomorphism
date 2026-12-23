import Quasigroup.CornerArrows
import Mathlib.Algebra.Group.Commute.Hom

/-! The two opposing diagonals follow by interchanging the two
commuting relations. The same theorem applies to the inverse shear. -/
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

theorem fixed_inverse (ρ : C →* R) {p : R} (a : p*ρ s = p ∧ ρ s*p = p) :
    p*ρ s⁻¹ = p ∧ ρ s⁻¹*p = p := by
  constructor
  · simpa only [mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one] using
      (congrArg (fun b => b*ρ s⁻¹) a.1).symm
  simpa only [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul] using
    (congrArg (fun b => ρ s⁻¹*b) a.2).symm

theorem commutator_outline (h : Tests ρ d z) (e : i ≠ j)
    (m : Supported (P i+P j) (ρ g)) (b : ⁅s,t⁆ = g)
    (u : Commute g s) (v : Commute g t)
    (l : P j*ρ s = P j ∧ ρ s*P j = P j)
    (r : P i*ρ t = P i ∧ ρ t*P i = P i) :
    Outline ρ d z g i j := by
  have w := fixed_inverse ρ r
  have k (x : C) : ρ x*ρ x⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel,map_one]
  refine ⟨m,m.diagonal (h.zero e.symm) l.1 l.2 (k _) (u.map ρ)
    (clamp (clamp_flip b v) ρ w.1 w.2),?_⟩
  rw [add_comm] at m
  exact m.diagonal (h.zero e) r.1 r.2 (k _) (v.map ρ) (clamp b ρ l.1 l.2)

namespace Arrows
variable (a : Arrows d X) (h : Tests ρ d z) (room : Three I)
include h a room

theorem outline (e : i ≠ j) : Outline ρ d z (X i j) i j := by
  obtain ⟨k,f,w⟩ := room i j
  exact commutator_outline h e (a.supported h e) (a.chain i j k e f w)
    (a.sameTarget i j k e f w) (a.sameSource i j k e f w)
    (a.spare h f e w.symm) (a.spare h w.symm f.symm e.symm)

theorem negative (e : i ≠ j) : Outline ρ d z (X i j)⁻¹ j i := by
  obtain ⟨k,f,w⟩ := room i j
  have b := congrArg Inv.inv (a.chain i j k e f w)
  rw [commutatorElement_inv] at b
  have m := h.local_at e ((twoSites d i j).inv_mem (a.member i j e))
  rw [add_comm] at m
  exact commutator_outline h e.symm m b
    (a.sameSource i j k e f w).inv_left (a.sameTarget i j k e f w).inv_left
    (a.spare h w.symm f.symm e.symm) (a.spare h f e w.symm)

end Arrows

end QIso.Corners
