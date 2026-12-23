import Quasigroup.FinestRefine

/-! Existence of a most refined permuted decomposition. Only a bounded maximum of integers is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

structure Layout (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] (V : Type v)
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V] where
  I : Type v
  [fin : Fintype I]
  [inh : Nonempty I]
  U : Type v
  [add : AddCommGroup U]
  [space : Module (ZMod p) U]
  [fd : FiniteDimensional (ZMod p) U]
  [pos : Nontrivial U]
  coord : V ≃ₗ[ZMod p] (I → U)
  maps : Permutes coord (⊤ : Subgroup G)

attribute [instance] Layout.fin Layout.inh Layout.add Layout.space Layout.fd Layout.pos

namespace Layout
variable (D : Layout p G V)

def width := Fintype.card D.I

theorem volume : finrank (ZMod p) V = D.width * finrank (ZMod p) D.U :=
  D.coord.finrank_eq.trans (all_rank _ _)

theorem bounded : D.width ≤ finrank (ZMod p) V := by
  rw [D.volume]
  exact Nat.le_mul_of_pos_right _ (finrank_pos_iff.mpr inferInstance)

def Finest : Prop := ∀ T : Layout p G V, T.width ≤ D.width

variable [FiniteDimensional (ZMod p) V] [Nontrivial V]

def single (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] (V : Type v)
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [FiniteDimensional (ZMod p) V] [Nontrivial V] : Layout p G V where
  I := PUnit.{v+1}
  U := V
  coord := (LinearEquiv.funUnique PUnit (ZMod p) V).symm
  maps := fun _ _ => ⟨Equiv.refl _,fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim⟩

theorem maximum (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] (V : Type v)
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [FiniteDimensional (ZMod p) V] [Nontrivial V] : ∃ D : Layout p G V, D.Finest := by
  let P (n : ℕ) := ∃ D : Layout p G V, D.width = n
  have h : P (single p G V).width := ⟨_,rfl⟩
  obtain ⟨D,e⟩ := Nat.findGreatest_spec (single p G V).bounded h
  refine ⟨D,fun T => ?_⟩
  rw [e]
  exact Nat.le_findGreatest T.bounded (show P T.width from ⟨T,rfl⟩)

end Layout

end QIso.Finest

