import Quasigroup.MatrixMeetRectangle
import Quasigroup.FibreReadGate
import Quasigroup.FibreActionBoard

/-! Intersect two cosets by one color test on the square of a faithful display. This test acts on the product of the two input cosets and keeps their common component. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Sweep BatchWalk FibreAction
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable (A : Board G)
def motion (s : State (G × G)) : Motion s (A.X × A.X) (A.X × A.X) where
  act p _ := (A.act p.1).prodCongr (A.act p.2)
  triple := by
    rintro a b c _ _ _ _ _ rfl x y e
    have h : A.act c.1 x.1 = A.act b.1 y.1 := congrArg Prod.fst e
    have k : A.act c.2 x.2 = A.act b.2 y.2 := congrArg Prod.snd e
    apply Prod.ext
    · change A.act (a.1*b.1⁻¹*c.1) x.1 = A.act a.1 y.1
      rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,h,Perm.inv_apply_self]
    · change A.act (a.2*b.2⁻¹*c.2) x.2 = A.act a.2 y.2
      rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,k,Perm.inv_apply_self]

def paintEq (z : A.X × A.X) : ULift.{u} Bool := ⟨decide (z.1 = z.2)⟩

theorem equal (faithful : A.Based) (s : State (G × G)) (g : G × G) :
    wants (motion A s) (paintEq A) (paintEq A) g ↔ Has s g ∧ g.1 = g.2 := by
  constructor
  · rintro ⟨p,v⟩
    refine ⟨p,?_⟩
    have eq : A.act g.1 = A.act g.2 := by
      apply Equiv.ext
      intro x
      have h := congrArg ULift.down (v (x,x))
      exact (decide_eq_decide.mp h).mp rfl
    exact inv_mul_eq_one.mp (faithful _ (by rw [map_mul,map_inv,eq,inv_mul_cancel]))
  · rintro ⟨p,e⟩
    refine ⟨p,fun z => congrArg ULift.up (decide_eq_decide.mpr ?_)⟩
    change z.1 = z.2 ↔ A.act g.1 z.1 = A.act g.2 z.2
    rw [e,(A.act g.2).injective.eq_iff]

end QIso.FibreMeet

