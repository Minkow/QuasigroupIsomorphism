import Quasigroup.CliffordComponentsRead

/-! An additive intertwiner commutes with every element of the generated ring, including an operator described solely by its restriction to the embedded module. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {N : Subgroup Q.Marginal}

namespace Embedded
variable (E : Embedded N) {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
local notation "Alg" => algebra Q.Marginal.subtype N

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 680000

def endo (F : E.U →+ E.U) := ∀ g x, F (E.act g x) = E.act g (F x)

def onCopy (F : E.U →+ E.U) : E.inside →+ E.inside :=
  E.copy.toAddMonoidHom.comp (F.comp E.copy.symm.toAddMonoidHom)

theorem eval (F : E.U →+ E.U) (x : E.U) : E.onCopy F (E.copy x) = E.copy (F x) := by
  change E.copy (F (E.copy.symm _)) = _
  rw [E.copy.symm_apply_apply]

variable {E} {F : E.U →+ E.U} (linear : E.endo F)
include linear

theorem intertwine (r : Alg) (y : E.inside) :
    E.onCopy F (r • y) = r • E.onCopy F y := by
  obtain ⟨r,h⟩ := r
  induction h using Subring.closure_induction generalizing y with
  | mem r m =>
    obtain ⟨g,rfl⟩ := m
    obtain ⟨x,rfl⟩ := E.copy.surjective y
    change E.onCopy F (coefficient Q.Marginal.subtype N g • E.copy x) =
      coefficient Q.Marginal.subtype N g • E.onCopy F (E.copy x)
    rw [copy_coeff,eval,eval,copy_coeff,linear g]
  | zero =>
    change E.onCopy F ((0 : Alg) • y) = (0 : Alg) • E.onCopy F y
    rw [zero_smul,zero_smul,map_zero]
  | one => rfl
  | add a b u v h k =>
    let r : Alg := ⟨a,u⟩
    let s : Alg := ⟨b,v⟩
    change E.onCopy F ((r+s) • y) = (r+s) • E.onCopy F y
    rw [add_smul,add_smul,map_add,h,k]
  | neg a m h =>
    let r : Alg := ⟨a,m⟩
    change E.onCopy F ((-r) • y) = (-r) • E.onCopy F y
    rw [neg_smul,neg_smul,map_neg,h]
  | mul a b u v h k =>
    let r : Alg := ⟨a,u⟩
    let s : Alg := ⟨b,v⟩
    change E.onCopy F ((r*s) • y) = (r*s) • E.onCopy F y
    rw [mul_smul,mul_smul,h,k]

theorem commute {f : E.U → E.U} (m : E.operator f) (x : E.U) : F (f x) = f (F x) := by
  obtain ⟨r,a⟩ := m
  have u (y : E.U) : r • E.copy y = E.copy (f y) := Subtype.ext (a y)
  have e := intertwine linear r (E.copy x)
  rw [u,eval,eval,u] at e
  exact E.copy.injective e

end Embedded

end QIso.Clifford

