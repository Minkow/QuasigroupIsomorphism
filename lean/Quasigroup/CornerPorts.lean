import Quasigroup.CornerCoordinates

/-! Coordinate-free support and diagonal identities imply all row
and column identities used to propagate the graded brackets. -/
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
variable [Fintype I]

namespace Coordinates
variable (c : Coordinates ρ d z X)

theorem fixed {x : R} (e : Supported (P i+P j) x) : Fix c.frame x :=
  ⟨e.left (by rw [mul_add,←c.factor,←c.factor j,←mul_assoc,←mul_assoc,c.frame.of',
    c.frame.of',zero_mul,zero_mul,add_zero]),
   e.right (by rw [add_mul,←c.factor,←c.factor j,mul_assoc,mul_assoc _ (c.frame.g j),
    c.frame.og,c.frame.og,mul_zero,mul_zero,add_zero])⟩

theorem still {x : R} (e : Supported (P i+P j) x) (f : i ≠ k) (w : j ≠ k) :
    Still c.frame x k :=
  ⟨e.left (by rw [mul_add,c.away f.symm,c.away w.symm,add_zero]),
   e.right (by rw [add_mul,c.off f,c.off w,add_zero])⟩

theorem unit {x : R} (e : Supported (P i) x) : localUnit c.frame i x :=
  ⟨⟨e.left (c.h.column _),e.right (c.h.row _)⟩,
    fun _ f => ⟨e.left (c.away f.symm),e.right (c.off f)⟩⟩

theorem turn (i : I) : Rotation c.frame i (ρ (d i)) (ρ (d i)⁻¹) z where
  fwd := c.unit (c.h.localize i)
  rev := c.unit ((c.h.localize i).inv (by rw [←map_mul,mul_inv_cancel,map_one])
    (by rw [←map_mul,inv_mul_cancel,map_one]))
  column := c.full i
  row := c.dual i

theorem along {x : R} (e : Supported (P i+P j) x) (f : P i*(x-1)*P i = 0) :
    c.frame.g i*x = c.frame.g i + c.frame.entry (x-1) i j*c.frame.g j := by
  have v : c.frame.g i*(x-1)*P i = 0 := by
    rw [←c.dual i,mul_assoc,mul_assoc (c.frame.g i),←mul_assoc (P i),f,mul_zero]
  have l : (x-1)*(1-(P i+P j)) = 0 := by rw [sub_mul,e.2,one_mul,sub_self]
  rw [mul_sub (x-1),mul_one,sub_eq_zero] at l
  have w := congrArg (fun b => c.frame.g i*b) l
  dsimp only at w
  rw [←mul_assoc,mul_add,v,zero_add,←c.factor j,←mul_assoc] at w
  rw [←sub_add_cancel (c.frame.g i*x) (c.frame.g i),add_comm]
  change _ = c.frame.g i + c.frame.g i*(x-1)*c.frame.f j*c.frame.g j
  rw [←w,mul_sub,mul_one]

theorem across {x : R} (e : Supported (P i+P j) x) (f : P i*(x-1)*P i = 0) :
    x*c.frame.f i = c.frame.f i + c.frame.f j*c.frame.entry (x-1) j i := by
  have v : P i*(x-1)*c.frame.f i = 0 := by
    rw [←c.full i,←mul_assoc,f,zero_mul]
  have l : (1-(P i+P j))*(x-1) = 0 := by rw [mul_sub,e.1,mul_one,sub_self]
  rw [sub_mul,one_mul,sub_eq_zero] at l
  have w := congrArg (fun b => b*c.frame.f i) l
  dsimp only at w
  rw [add_mul,add_mul,v,zero_add,←c.factor j,mul_assoc (c.frame.f j),
    mul_assoc (c.frame.f j)] at w
  rw [←sub_add_cancel (x*c.frame.f i) (c.frame.f i),add_comm,Frame.entry,←w,sub_mul,one_mul]

theorem at_site (n : i ≠ j) {x : R} (e : Supported (P i+P j) x) (f : P i*(x-1)*P i = 0) :
    ∃ j a b, Local c.frame x i j a b :=
  ⟨j,_,_,n,c.along e f,c.across e f,fun _ u v => c.still e u v⟩

theorem letter (n : i ≠ j) (t : Outline ρ d z g i j) (k : I) :
    Still c.frame (ρ g) k ∨ ∃ j a b, Local c.frame (ρ g) k j a b := by
  obtain ⟨e,f,w⟩ := t
  by_cases a : i = k
  · subst k; exact .inr (c.at_site n e f)
  by_cases b : j = k
  · subst k; rw [add_comm] at e; exact .inr (c.at_site n.symm e w)
  exact .inl (c.still e a b)

end Coordinates
end QIso.Corners
