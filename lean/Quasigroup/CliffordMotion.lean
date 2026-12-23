import Quasigroup.FiniteQuotient

/-! An additive action normalizing a ring action permutes its submodules and its simple constituents. Coefficients may change with the acting element. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

structure Motion (G : Type u) [Group G] (R : Type w) [Ring R]
    (V : Type v) [AddCommGroup V] [Module R V] where
  act : G →* AddAut V
  moves : ∀ g (r : R), ∃ s : R, ∀ x, act g (r • x) = s • act g x

namespace Motion
variable (A : Motion G R V)

@[simp] theorem cancel (g : G) (x : V) : A.act g⁻¹ (A.act g x) = x := by
  change ((A.act g⁻¹ * A.act g) x) = x
  rw [←map_mul,inv_mul_cancel]
  exact (congrArg (fun f : AddAut V => f x) A.act.map_one)

@[simp] theorem cancel' (g : G) (x : V) : A.act g (A.act g⁻¹ x) = x := by
  simpa only [inv_inv] using A.cancel g⁻¹ x

def move (g : G) (S : Submodule R V) : Submodule R V where
  carrier := {x | A.act g⁻¹ x ∈ S}
  zero_mem' := by change A.act g⁻¹ 0 ∈ S; simp
  add_mem' := fun {x y} a b => by
    change A.act g⁻¹ (x+y) ∈ S
    rw [map_add]
    exact S.add_mem a b
  smul_mem' r x h := by
    change A.act g⁻¹ (r • x) ∈ S
    obtain ⟨s,t⟩ := A.moves g⁻¹ r
    rw [t]
    exact S.smul_mem _ h

theorem mem_move (g : G) (S : Submodule R V) (x : V) :
    x ∈ A.move g S ↔ A.act g⁻¹ x ∈ S := Iff.rfl

@[simp] theorem move_move (g : G) (S : Submodule R V) :
    A.move g⁻¹ (A.move g S) = S := by
  ext x
  simp only [mem_move,inv_inv,cancel]

def push (g : G) : Submodule R V ≃o Submodule R V where
  toFun := A.move g
  invFun := A.move g⁻¹
  left_inv := A.move_move g
  right_inv S := by simpa only [inv_inv] using A.move_move g⁻¹ S
  map_rel_iff' := by
    intro S T
    constructor
    · intro h x m
      have a : A.act g x ∈ A.move g S := (A.mem_move ..).mpr (by simpa using m)
      simpa using ((A.mem_move ..).mp (h a))
    intro h x m
    exact h m

theorem simple (g : G) (S : Submodule R V) (s : IsSimpleModule R S) :
    IsSimpleModule R (A.move g S) :=
  isSimpleModule_iff_isAtom.mpr (((A.push g).isAtom_iff S).mpr
    (isSimpleModule_iff_isAtom.mp s))

end Motion

end QIso.Clifford

