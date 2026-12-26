import Supplement.Index.Paired
import Supplement.PolarPair.Axes

/-!
# Coordinates away from one singular direction

Only the incidence of the hyperbolic pairs is used. We keep the
pairing on each ordered pair arbitrary and nonzero.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Isometric
open Module Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe u w
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z : V} {I : Type} {b c d : Bool} {i j k : I}

structure Axes (O : Model K V) (I : Type) where
  x : V
  nz : x ≠ 0
  sing : Singular O x
  v : Bool → I → V
  good : ∀ b i, Singular O (v b i)
  orth : ∀ b i, O.B x (v b i) = 0
  dual : ∀ b i, O.B (v (!b) i) (v b i) ≠ 0
  zero : ∀ b i c j, (c ≠ !b ∨ j ≠ i) → O.B (v b i) (v c j) = 0

theorem axes {n : ℕ} (C : Chart O n) (a : Fin n) : Nonempty (Axes O (ExceptAt a)) := by
  let v (b : Bool) (i : ExceptAt a) := if b then F C i.val else E C i.val
  refine ⟨⟨F C a,nzF C a,singF C a,v,?_,?_,?_,?_⟩⟩
  · intro b i
    cases b
    · exact singE _ _
    · exact singF _ _
  · intro b i
    cases b <;> simp [v,FE,FF,i.property.symm]
  · intro b i
    cases b <;> simp [v,FE,EF,eta_ne]
  · intro b i c j p
    have s : c ≠ !b ∨ i.val ≠ j.val := p.imp_right fun k e => k (Subtype.ext e.symm)
    cases b <;> cases c <;> simp [v,FE,EF,FF,EE,eta_ne] at s ⊢ <;> exact s

namespace Axes
variable (D : Axes O I) [Finite K] [Finite V] (hi : 35 < finrank K V)

include hi in
theorem exists_root (b : Bool) (i : I) (t : K) :
    ∃ g : Recognition.Derived O, Short O D.x (t • D.v b i) g.val :=
  derived_root hi D.sing ((D.good b i).scale t) (by rw [O.B.scale,D.orth,mul_zero])

def root (hi : 35 < finrank K V) (b : Bool) (i : I) (t : K) : Recognition.Derived O :=
  (D.exists_root hi b i t).choose

theorem short (b : Bool) (i : I) (t : K) :
    Short O D.x (t • D.v b i) (D.root hi b i t).val := (D.exists_root hi b i t).choose_spec

theorem laws : Root.Laws (D.root hi) := by
  intro b i s t
  have m := (D.short hi b i s).mul (D.short hi b i t) D.sing
    (by rw [O.B.scale,D.orth,mul_zero]) (by rw [O.B.scale,D.orth,mul_zero])
    (by rw [O.B.scale_left,O.B.scale,(D.good b i).1,mul_zero,mul_zero])
  rw [←add_smul] at m
  exact Subtype.ext (LinearEquiv.ext (fun w => (D.short hi b i (s+t) w).trans (m w).symm))

end Axes
end QIso.Supplement.Index.Isometric
