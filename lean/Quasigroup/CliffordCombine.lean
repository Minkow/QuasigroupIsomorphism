import Quasigroup.CliffordGate

/-! One characteristic from an arbitrary flag quotient with soluble kernel. Every chosen large factor can be trimmed independently, with a single dimension charge. -/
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

variable {W : Type v} [Group W] {I : Type t}

namespace Family
variable [Finite W] [Fintype I] (F : Family.{u,v,t} W I p)
  (vol : ∑ i, (F.Q i).a ≤ d)
  (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,v,v} p c)

variable {J : Finset I} (e : Cut.Choice (Cut.read (F.table vol room law)) J)
  {Y : J → Type v} [∀ i, Group (Y i)]
  (A : ∀ j : J, Cut.Section (retained (F.Q j.val) (p^(l^2))) (Y j))
  (f : G →* W) (onto : Function.Surjective f) (ok : IsSolvable f.ker)

def combined : Cut.Section G (∀ j : J, Y j) :=
  Cut.through_flag _ _ (F.separates vol room law) e A f onto ok

theorem price {b : ℕ} (trim : ∀ j : J, (A j).domain.index ≤ p^((l+b)*(F.Q j.val).a)) :
    (F.combined vol room law e A f onto ok).domain.index ≤
      p^((costLog d + (l+6+b))*d) :=
  Cut.total _ _ (F.separates vol room law) e A f onto ok (Fact.out : p.Prime).pos
    vol (F.fee vol) (F.table_paid vol room law) trim

include vol room law f onto ok in
theorem untrimmed : ∃ J : Finset I, (∀ j ∈ J, Live (F.Q j) (p^(l^2))) ∧
    ∃ T : Cut.Section G (∀ j : J, retained (F.Q j.val) (p^(l^2))),
      T.domain.index ≤ p^((costLog d+(l+6))*d) := by
  obtain ⟨J,k⟩ := F.ready vol room law
  refine ⟨J,fun j h => F.selected vol room law k ⟨j,h⟩,?_⟩
  let U := (Cut.Section.reduce f onto ok).thenCut
    ((Cut.Section.restrict F.act.ker).thenCut
      (Cut.reduced _ (F.separates vol room law) k))
  refine ⟨U,?_⟩
  unfold U
  rw [Cut.Section.multiply,Cut.Section.multiply]
  change (⊤ : Subgroup G).index * (F.act.ker.index *
    (Cut.residual (p^(l^2)) (⊤ : Subgroup F.act.ker)).index) ≤ _
  rw [index_top,one_mul,add_mul,pow_add]
  apply Nat.mul_le_mul (F.fee vol)
  apply le_trans (Cut.repeated _ (F.separates vol room law)
    (b := fun i => (l+6)*(F.Q i).a) (p := p)
    (fun i => (F.table_paid vol room law i).bound (Fact.out : p.Prime).pos))
  rw [←Finset.mul_sum]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left _ vol)

end Family

end QIso.Clifford

