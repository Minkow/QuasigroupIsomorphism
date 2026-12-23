import Quasigroup.QuadIntegrate
import Quasigroup.QuadPowers

/-! Necessary and sufficient diagonal test for a scalar-valued quadratic refinement, over any cyclic modulus killing the domain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Sym
variable (b : Sym n G)

def refines (q : G → ZMod n) :=
  ∀ x y, q (x+y) = q x + q y + b.form x y

namespace refines
variable {b} {q : G → ZMod n} (v : b.refines q)

omit [Fintype G] [NeZero n] in
include v in
theorem zero : q 0 = 0 := by
  have e := v 0 0
  simp at e
  exact e

def retract : b.Central →+ ZMod n where
  toFun a := q a.x + a.t
  map_zero' := by change q 0 + 0 = 0; rw [v.zero,zero_add]
  map_add' a c := by
    change q (a.x+c.x) + (a.t+c.t-b.form a.x c.x) = q a.x + a.t + (q c.x+c.t)
    rw [v a.x c.x]
    abel

omit [Fintype G] [NeZero n] in
theorem left (t : ZMod n) : v.retract (b.center t) = t := by
  change q 0 + t = t
  rw [v.zero,zero_add]

omit [Fintype G] [NeZero n] in
include v in
theorem necessary [Module (ZMod n) G] : b.regular := by
  intro x
  have h := congrArg v.retract (b.times (b.sectionAt x))
  rw [map_nsmul,zmod_zero (n := n),v.left,eq_comm,neg_eq_zero] at h
  exact h

end refines

theorem scalar_iff [Module (ZMod n) G] :
    (∃ q, b.refines q) ↔ b.regular := by
  constructor
  · exact fun ⟨_,v⟩ => v.necessary
  intro r
  letI : Module (ZMod n) b.Central := AddCommGroup.zmodModule (b.exponent_iff.mpr r)
  obtain ⟨χ,h⟩ := detect b.center b.center_injective (primitive n)
  have u (t) : row n χ (b.center t) = t := primitive_inj ((eval_row χ _).trans (h t))
  exact ⟨fun x => row n χ (b.sectionAt x),fun x y => by
    dsimp only
    rw [b.equation,map_add,map_add,u]⟩

end Sym

end QIso.Fourier

