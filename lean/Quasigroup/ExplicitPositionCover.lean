import Quasigroup.MatrixMeetFaithful
import Quasigroup.FlagRunComplete

/-! Build a joint coloring on the signed tuple table for any faithful representation. A support is needed in the original group only, even when the comparison is in the full matrix group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration

structure Model (C : Type w) [Group C] (X : Type z) [MulAction C X]
    (A : I → Axis.{u}) (a : ℕ) where
  rep : C →* Changes A
  inj : Function.Injective rep
  supports : ∀ x : X, ∃ y : Points A a, ∀ g : C, rep g • y = y → g • x = x

namespace Model
variable (M : Model C X A a) (S : List C) [Fintype I]

def encoded (c : X → Z) : Points A a → X → Option Z :=
  letI := MulAction.compHom (Points A a) M.rep
  Position.table S (DiagonalAction.tuples A a) c

theorem covered (x : X) :
    letI := MulAction.compHom (Points A a) M.rep
    ∃ y ∈ DiagonalAction.tuples A a, Position.Supports S x y := by
  letI := MulAction.compHom (Points A a) M.rep
  obtain ⟨y,h⟩ := M.supports x
  exact ⟨y,Palette.all _ _,fun g _ => h g⟩

theorem reading (c e : X → Z) {g : C} (h : g ∈ groupOf S) :
    ScalarOrbit.Matches (M.encoded S c) (M.encoded S e) (M.rep g) ↔
      ScalarOrbit.Matches c e g := by
  letI := MulAction.compHom (Points A a) M.rep
  exact Position.table_iff S _ (M.covered S) c e h

theorem read_coset (r : C) (c e : X → Z) (g : C) (h : g ∈ coset r (groupOf S)) :
    ScalarOrbit.Matches (M.encoded S c) (M.encoded S (fun x => e (r • x))) (M.rep (r⁻¹*g)) ↔
      ScalarOrbit.Matches c e g := by
  rw [M.reading S _ _ h]
  exact forall_congr' fun x => by simp only [←mul_smul,mul_inv_cancel_left]

end Model

end QIso.ExplicitPosition

