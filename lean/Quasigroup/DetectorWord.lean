import Quasigroup.DetectorCompress

/-! A word of length r denotes an iterated Hom from r prime-field columns into the trivial line. Its length counts tensor factors, independently of multiplicities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

structure Space (p : ℕ) (H : Type u) [Group H] where
  U : Type i
  [add : AddCommGroup U]
  [modp : Module (ZMod p) U]
  [act : DistribMulAction H U]
  [fin : Finite U]

attribute [instance] Space.add Space.modp Space.act Space.fin

def line (p : ℕ) [Fact p.Prime] (H : Type u) [Group H] : Space.{u,i} p H where
  U := ULift.{i} (ZMod p)
  act := {
    smul := fun _ x => x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl
    smul_add := fun _ _ _ => rfl
    smul_zero := fun _ => rfl }

def arrow (a b : Space.{u,i} p H) : Space.{u,i} p H where
  U := a.U →+ b.U
  act := both H a.U b.U
  fin := Finite.of_injective (fun f : a.U →+ b.U => (f : a.U → b.U)) DFunLike.coe_injective

variable {I : Type j} (N : I → Space.{u,i} p H)

def word : List I → Space.{u,i} p H
  | [] => line p H
  | m :: l => arrow (N m) (word l)

def Degree (n : ℕ) (X : Type w) [AddCommGroup X] [DistribMulAction H X] :=
  ∃ l : List I, l.length ≤ n ∧ Nonempty (Section H (word N l).U X)

theorem Degree.more {n m : ℕ} {N : I → Space.{u,i} p H} (h : Degree N n X) (le : n ≤ m) :
    Degree N m X := by
  obtain ⟨l,k,e⟩ := h
  exact ⟨l,k.trans le,e⟩

end QIso.Detector

