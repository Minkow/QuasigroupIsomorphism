import Quasigroup.SimpleProduct
import Quasigroup.StarEquivalence
import Quasigroup.FiniteForms

/-! Relate the two-sided-ideal quotient used in the norm recursion
to the Jacobson quotient used to obtain matrix factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical.Presentation
open Congruence Filtration
universe u
variable {R : Type u} [Ring R] (D : Presentation R)

theorem same (x y : R) : D.proj x = D.proj y ↔ Filtration.cut (jac R) x = Filtration.cut (jac R) y := by
  rw [← sub_eq_zero,← map_sub,D.exact,← mem_jac,← killed, map_sub,sub_eq_zero]

def down : RingAt (jac R) →+* StarBlocks.Product D.K D.size where
  toFun t := Quotient.liftOn' t D.proj (fun a b h =>
    (D.same a b).mpr ((jac R).ringCon.eq.mpr h))
  map_one' := map_one D.proj
  map_zero' := map_zero D.proj
  map_add' := by
    intro a b
    obtain ⟨x,rfl⟩ := Filtration.onto (jac R) a
    obtain ⟨y,rfl⟩ := Filtration.onto (jac R) b
    exact map_add D.proj x y
  map_mul' := by
    intro a b
    obtain ⟨x,rfl⟩ := Filtration.onto (jac R) a
    obtain ⟨y,rfl⟩ := Filtration.onto (jac R) b
    exact map_mul D.proj x y

def residue : RingAt (jac R) ≃+* StarBlocks.Product D.K D.size := by
  refine RingEquiv.ofBijective D.down ⟨?_,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := Filtration.onto (jac R) a
    obtain ⟨y,rfl⟩ := Filtration.onto (jac R) b
    exact (D.same x y).mp
  intro y
  obtain ⟨x,rfl⟩ := D.surj y
  exact ⟨Filtration.cut (jac R) x,rfl⟩

variable [StarRing R] [Finite R]

def start : FirstNorm R := by
  intro h hs hu
  letI := adjoint (jac R) jac_star
  let e := D.residue
  letI := Transport.move e
  let k := Filtration.cut (jac R) h
  have sk : star k = k := congrArg (Filtration.cut (jac R)) hs
  exact Transport.back e k (StarBlocks.semisimple D.K D.size (e k)
    ((Transport.preserves e k).trans (congrArg e sk)) ((hu.map (Filtration.cut (jac R))).map e))

end QIso.DirectRadical.Presentation
