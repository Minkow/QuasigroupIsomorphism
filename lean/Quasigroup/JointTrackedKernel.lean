import Quasigroup.JointBaseTrack

/-! At any descendant the additional list has length at most
six times the cube of the point budget, even for a base listing all points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

variable {Q} (B : Track.{u,t} p m Q.G)

def tracked (s : Q.Input) : Q.KernelInput := Q.kernelInput B.U B.ok s

theorem tracked_size (s : Q.Input) (f : Q.Fits m) :
    (tracked B s).generators.length ≤ 6*p^(3*m) := by
  have h := (Fact.out : p.Prime).pos
  apply (Q.kernel_size B.U B.ok s).trans
  have a : Q.a+Q.b ≤ 2*m := by have := f.1; have := f.2; omega
  have b := B.points.trans (Nat.pow_le_pow_right h (show m ≤ 2*m by omega))
  have c := B.length
  have d := Track.room p m
  calc
    _ ≤ (3*p^m)*(p^(2*m)+p^(2*m)) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.pow_le_pow_right h a) b)
    _ = _ := by rw [show 3*m = m+2*m by omega, pow_add]; ring

namespace Track
variable {G : Type u} [Group G]

theorem order (B : Track.{u,t} p m G) (short : B.U.length ≤ m) : Nat.card G ≤ p^(m*m) := by
  let f : G → (Fin B.U.length → B.Ω) := fun g i => g • B.U.get i
  have hf : Function.Injective f := by
    intro g h e
    apply inv_mul_eq_one.mp
    apply B.ok _ trivial
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    rw [mul_smul,show h • B.U.get i = g • B.U.get i from congrFun e.symm i,inv_smul_smul]
  have a := Nat.card_le_card_of_injective _ hf
  rw [Nat.card_fun,Nat.card_fin] at a
  rw [pow_mul]
  exact a.trans ((Nat.pow_le_pow_left B.points _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (Fact.out : p.Prime).pos) short))
end Track

end QIso.Tensor.Problem
