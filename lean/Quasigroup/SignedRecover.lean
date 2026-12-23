import Quasigroup.SignedFrameTests

/-! The preserved forms force the two outputs to use one and the same
isometry. In linear type they also preclude mixing of the two halves. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Module Congruence Congruence.Pairing
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Finite K]
  {ψ : K →+ ZMod p} {form : Bool}
  {X : Type r} [AddCommGroup X] [Module (ZMod p) X]

variable [CharP K p]

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
namespace CoreGroup
variable (g : CoreGroup p s I form)

def readFirst (z : V I K) := (g.run (z,0)).1

theorem at_lane (a : Lane form) (z : Block I K) :
    lane I K a (g.run z) = g.readFirst (lane I K a z) := by
  apply Parabolic.Frame.ext_form (s := s)
  intro v
  obtain ⟨y,e⟩ := g.onto (v,0)
  have eq : v = (g.run y).1 := (congrArg Prod.fst e).symm
  rw [eq,g.test]
  exact (g.test (.inl false) y (lane I K a z,0)).symm

theorem first (z : Block I K) : (g.run z).1 = g.readFirst z.1 :=
  g.at_lane (.inl false) z

theorem second (z : Block I K) : (g.run z).2 = g.readFirst z.2 :=
  g.at_lane (.inl true) z

scoped instance act : DistribMulAction (CoreGroup p s I form) (V I K) where
  smul g v := g.readFirst v
  one_smul _ := rfl
  mul_smul g h v := g.first (h.run (v,0))
  smul_zero g := by
    change (g.val.val 0).1 = 0
    rw [map_zero]
    rfl
  smul_add g x y := by
    change (g.val.val (x+y,0)).1 = (g.val.val (x,0)).1 + (g.val.val (y,0)).1
    rw [show (x+y,(0 : V I K)) = (x,0) + (y,0) from Prod.ext rfl (zero_add _).symm,
      map_add,Prod.fst_add]

theorem run_eq (z : Block I K) : g.run z = (g • z.1,g • z.2) :=
  Prod.ext (g.first z) (g.second z)

theorem iso : Isometry s I g := by
  intro v w
  exact g.test (.inl false) (v,0) (w,0)

theorem halves (linear : form = false) (d : Side) : Preserves K I d g := by
  subst form
  intro z
  have e : keep pos (g • z) = g • keep pos z :=
    g.at_lane (.inr ⟨0,by decide⟩) (z,0)
  cases d
  · exact e
  have t (z : V I K) : keep pos z + keep neg z = z :=
    Prod.ext (add_zero _) (zero_add _)
  apply add_left_cancel (a := keep pos (g • z))
  rw [t,e,←smul_add,t]

end CoreGroup

end QIso.Signed
