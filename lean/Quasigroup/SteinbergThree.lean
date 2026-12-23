import Quasigroup.PerfectLifts

/-! A collection identity for three consecutive root subgroups. The assumptions needed for collection hold for arbitrary lifts of the three factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
universe u
variable {G : Type u} [Group G] {x y z : G}

theorem exchange (x y : G) : x*y = ⁅x,y⁆*(y*x) := by
  simp [commutatorElement_def,mul_assoc]

theorem balance (h : Commute x z) (e : Commute ⁅x,y⁆ ⁅y,z⁆)
    (a : Commute ⁅⁅x,y⁆,z⁆ ⁅y,z⁆) :
    ⁅⁅x,y⁆,z⁆ = ⁅x,⁅y,z⁆⁆ := by
  apply mul_right_cancel (b := ⁅y,z⁆ * (z*(x*y)))
  calc
    _ = ⁅y,z⁆ * (⁅⁅x,y⁆,z⁆ * (z*(x*y))) := by rw [←mul_assoc,a.eq,mul_assoc]
    _ = ⁅y,z⁆ * (⁅x,y⁆ * (z*(y*x))) := by
      rw [exchange x y,←mul_assoc z,←mul_assoc ⁅⁅x,y⁆,z⁆,←exchange,mul_assoc]
    _ = ⁅x,y⁆ * (⁅y,z⁆ * (z*(y*x))) := by rw [←mul_assoc,←e.eq,mul_assoc]
    _ = x*(y*z) := by
      rw [←mul_assoc z,←mul_assoc ⁅y,z⁆,←exchange,mul_assoc y,←h.eq,
        ←mul_assoc y,←mul_assoc ⁅x,y⁆,←exchange,mul_assoc]
    _ = _ := by rw [exchange y z,←mul_assoc x,exchange x ⁅y,z⁆,mul_assoc,mul_assoc,←mul_assoc x,h.eq,mul_assoc]

end QIso.Steinberg

