import Quasigroup.CornerSelect

/-! The group that centralizes either simultaneous rotation preserves
the sum of the two projections. Its commutators with the first test act there. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I} {x y a b p q r : R} {m n : ℕ}

variable {z : ℤ} {ρ : C →* R} {s t g : C}
variable {d : I → C}

def supportedGroup (ρ : C →* R) (p : R) : Subgroup C where
  carrier := {x | Supported p (ρ x)}
  mul_mem' x y := by rw [Set.mem_setOf_eq,map_mul]; exact Supported.mul x y
  one_mem' := by rw [Set.mem_setOf_eq,map_one]; exact Supported.one _
  inv_mem' {x} h := Supported.inv (x := ρ x) h
    (by rw [←map_mul,mul_inv_cancel,map_one]) (by rw [←map_mul,inv_mul_cancel,map_one])

def twoSites (d : I → C) (i j : I) : Subgroup C :=
  Subgroup.closure {x | ∃ y, ⁅d i,y⁆ = x ∧
    (Commute (d i*d j) y ∨ Commute ((d i)⁻¹*d j) y)}

structure Tests (ρ : C →* R) (d : I → C) (z : ℤ) : Prop where
  commute : ∀ i j, Commute (d i) (d j)
  vanish : ∀ i j, i ≠ j → MixedZero ρ (d i) (d j)
  localize : ∀ i, Supported (mask ρ z (d i)) (ρ (d i))

abbrev projection (ρ : C →* R) (d : I → C) (z : ℤ) (i : I) := mask ρ z (d i)

namespace Tests
variable (h : Tests ρ d z)
local notation "P" => projection ρ d z
include h

theorem sq (i : I) : P i*P i = P i := mask_idem (h.localize i)

theorem zero (e : i ≠ j) : P i * P j = 0 := (h.vanish i j e).cancel z

theorem sum_comm (e : i ≠ j)
    (c : Commute (d i*d j) g ∨ Commute ((d i)⁻¹*d j) g) :
    Commute (P i+P j) (ρ g) := by
  rcases c with c|c
  · rw [projection,projection,←(h.vanish i j e).combine (h.commute i j)]
    exact mask_swap c.eq ρ z
  rw [projection,projection,←mask_inv _ _ (d i),
    ←(h.vanish i j e).flip.combine (h.commute i j).inv_left]
  exact mask_swap c.eq ρ z

theorem localized (e : i ≠ j) : twoSites d i j ≤ supportedGroup ρ (P i+P j) := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨g,rfl,c⟩
  exact Supported.commutator ρ ((h.localize i).extend
    (by rw [add_mul,h.sq,h.zero e.symm,add_zero])
    (by rw [mul_add,h.sq,h.zero e,add_zero])) (h.sum_comm e c)

theorem local_at (e : i ≠ j) (m : g ∈ twoSites d i j) :
    Supported (P i+P j) (ρ g) := h.localized e m

end Tests

end QIso.Corners
