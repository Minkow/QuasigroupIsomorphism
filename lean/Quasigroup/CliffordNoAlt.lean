import Quasigroup.CliffordEmbedded
import Quasigroup.CliffordLetters

/-! Collapse of the deleted case at the original threshold. No permutation homomorphism or assumption of uniqueness is used. -/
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

theorem Embedded.alt_order (E : Embedded N) (f : Function.Injective E.act)
    (a : AltCopy E.act) : Nat.card N ≤ (Q.a+2).factorial := by
  letI := DistribMulAction.compHom E.U E.act
  obtain ⟨I,d,n,F,m,_⟩ := a
  have labels (g : N) : ∃ σ : Equiv.Perm I, ∀ x : Deleted.Space p I,
      ∃ y : Deleted.Space p I, (∀ j, y.val (σ j) = x.val j) ∧ F y = E.act g (F x) :=
    m.permutes g trivial
  choose tag eq using labels
  have inj : Function.Injective tag := by
    intro g h e
    apply f
    apply AddEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := m.onto z
    obtain ⟨y,hy,ey⟩ := eq g x
    obtain ⟨u,hu,eu⟩ := eq h x
    have same : y = u := by
      apply Subtype.ext
      funext j
      obtain ⟨j,rfl⟩ := (tag g).surjective j
      rw [hy,e,hu]
    exact ey.symm.trans ((congrArg F same).trans eu)
  apply (Nat.card_le_card_of_injective tag inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_perm]
  exact Nat.factorial_le ((Deleted.ambient m).1.trans (Nat.add_le_add_right E.dimension _))

theorem Live.order (h : Live Q m) : m < Nat.card (retained Q m) := by
  exact h.high.trans_le (Nat.le_of_dvd Nat.card_pos (index_dvd_card _))

theorem Live.no_alt (h : Live Q m) (pos : 0 < Q.a) (cap : Q.a ≤ d)
    (low : p^(needed c d) ≤ m) (i : Q.Irreducible) (a : Primitive Q)
    (E : Embedded (retained Q m)) : ¬ AltCopy E.act := by
  intro e
  exact h.order.not_ge ((E.alt_order (E.faithful i a) e).trans
    ((factorial_budget pos cap).trans low))

end QIso.Clifford

