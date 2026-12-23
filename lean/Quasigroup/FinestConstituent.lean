import Quasigroup.FinestFaith

/-! A family of nonzero irreducible constituents of the same group. The family can be empty. Only joint faithfulness will be needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction Clifford
variable {I : Type u}

structure Constituent (G : Type u) [Group G] (p : ℕ) [Fact p.Prime] where
  V : Type u
  [add : AddCommGroup V]
  [field : Module (ZMod p) V]
  [fin : FiniteDimensional (ZMod p) V]
  [nz : Nontrivial V]
  [act : DistribMulAction G V]
  irr : ¬ Reducible (⊤ : Subgroup G) p V

attribute [instance] Constituent.add Constituent.field Constituent.fin Constituent.nz
  Constituent.act

namespace Constituent
variable (A : Constituent G p)

def size := finrank (ZMod p) A.V

theorem positive : 0 < A.size := finrank_pos_iff.mpr A.nz

def layout : Layout p G A.V := (Layout.maximum p G A.V).choose

theorem finest : A.layout.Finest := (Layout.maximum p G A.V).choose_spec

def view : G →* AddAut A.V := SmallSlot.action G A.V

theorem value (g : G) (x : A.V) : A.view g x = g • x := rfl

end Constituent

def Faithful (F : I → Constituent G p) :=
  ∀ x y : G, (∀ i, ∀ z : (F i).V, x • z = y • z) → x = y

end QIso.Finest

