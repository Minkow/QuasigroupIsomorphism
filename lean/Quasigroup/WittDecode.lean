import Quasigroup.WittRaw

/-! At any pair where B has value one, the transpose reveals the symmetry scalar while scaling the first argument reveals the field automorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

namespace Raw

variable [Finite X]

def pivot (B : X → X → K) : X × X :=
  pick (elements (X × X)) (fun z => decide (B z.1 z.2 = 1)) (0,0)

def candidate (B : X → X → K) (q : X → K) (marked : Bool) : Raw K X :=
  let z := pivot B
  ⟨fun a => B (a • z.1) z.2,-B z.2 z.1,B,q,marked⟩

variable [Nontrivial X] (O : Model K X)

theorem one : O.B (pivot O.B.val).1 (pivot O.B.val).2 = 1 := by
  obtain ⟨u,n⟩ := exists_ne (0:X)
  obtain ⟨v,a⟩ := O.unit n
  exact of_decide_eq_true (locate (fun z : X × X => decide (O.B z.1 z.2 = 1)) (0,0)
    ⟨(v,u),decide_eq_true a⟩)

theorem restore : candidate O.B.val O.q O.marked = ofModel O := by
  let z := pivot O.B.val
  have h : O.B z.1 z.2 = 1 := one O
  have f : (fun a : K => O.B (a • z.1) z.2) = O.s.σ := by
    funext a
    rw [O.B.scale_left,O.twist,h,mul_one]
  have g : -O.B z.2 z.1 = O.s.η := by
    rw [O.B.swap,h,map_one,mul_one,O.sign,neg_neg]
  exact congrArg₂ (fun s t => Raw.mk s t O.B.val O.q O.marked) f g

theorem decode : (candidate O.B.val O.q O.marked).check = some O := by
  rw [restore,original]

end Raw

end QIso.Polar

