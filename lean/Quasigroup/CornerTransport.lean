import Quasigroup.CornerPorts

/-! The triangle relation makes the positive coordinate transport
independent of the intermediate site, including a return to the starting site. -/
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

include c in
omit [Fintype I] in
theorem shuttle (i j : I) : P i*ρ (swapWord X i j) = ρ (swapWord X i j)*P j :=
  mask_swap (c.a.switch i j) ρ z

include c in
omit [Fintype I] in
theorem path (i j k : I) :
    ρ (swapWord X i j)*ρ (swapWord X j k)*P k = ρ (swapWord X i k)*P k := by
  by_cases a : i = j
  · subst j; rw [c.a.stay,map_one,one_mul]
  by_cases b : i = k
  · subst k
    rw [←map_mul,←c.a.reverse i j,mul_inv_cancel,c.a.stay]
  by_cases f : j = k
  · subst k; rw [c.a.stay,map_one,mul_one]
  rw [←map_mul,c.a.triangle i j k a b f,map_mul,mul_assoc,(c.a.exchange_spare c.h a b f).2]

theorem move (i j : I) : Moves c.frame (ρ (swapWord X i j)) j i := by
  constructor
  · change c.read i * _ = c.read j
    rw [read,read,mul_assoc,c.shuttle,←mul_assoc,c.path]
  change _ * c.embed j = c.embed i
  rw [embed,embed,c.shuttle,c.shuttle,←mul_assoc,c.path]

theorem quiet (e : i ≠ j) : Fix c.frame (ρ (swapWord X i j)) := c.fixed (c.a.exchange c.h e)

theorem other (e : i ≠ j) (f : i ≠ k) (u : j ≠ k) :
    Moves c.frame (ρ (swapWord X i j)) k k := c.still (c.a.exchange c.h e) f u

end Coordinates
end QIso.Corners
