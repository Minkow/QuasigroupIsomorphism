import Quasigroup.FinestSigma
import Quasigroup.FinestDrop

/-! A composition series records its genuine subquotients, the exact total dimension and vanishing of all sufficiently long words in the kernel displacements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable [FiniteDimensional (ZMod p) V]

structure Series (p : ℕ) [Fact p.Prime] (G V : Type u) [Group G] [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction G V] where
  I : Type u
  [indices : Fintype I]
  A : I → Constituent G p
  source : ∀ i, Tensor.Section G V (A i).V
  dimension : ∑ i, (A i).size = finrank (ZMod p) V
  nil : ∀ l : List G, (∀ g ∈ l, ∀ i, ∀ z : (A i).V, g • z = z) →
    Fintype.card I ≤ l.length → ∀ x : V, displace l x = 0

attribute [instance] Series.indices
namespace Series

def empty (G : Type u) [Group G] (p : ℕ) [Fact p.Prime] (V : Type u)
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V] [Subsingleton V] :
    Series p G V where
  I := ULift.{u} (Fin 0)
  A i := isEmptyElim i
  source i := isEmptyElim i
  dimension := by simp [Module.finrank_zero_of_subsingleton]
  nil _ _ _ _ := Subsingleton.elim _ _

theorem at_zero (l : List G) : displace l (0 : V) = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change displace l (g • (0 : V) - 0) = _
    rw [smul_zero,sub_zero,ih]

def single [Nontrivial V] (irr : ¬ Reducible (⊤ : Subgroup G) p V) :
    Series p G V where
  I := PUnit.{u+1}
  A _ := { V := V, irr := irr }
  source _ := {
    rel := Eq
    zero := rfl
    sub := fun h k => congrArg₂ (· - ·) h k
    equiv := fun g _ _ h => congrArg (g • ·) h
    unique := fun h k => h.symm.trans k
    onto := fun x => ⟨x,rfl⟩ }
  dimension := by simp [Constituent.size]
  nil := by
    intro l h len x
    cases l with
    | nil => simp at len
    | cons g l =>
      have z : g • x = x := h g (by simp) PUnit.unit x
      change displace l (g • x - x) = 0
      rw [z,sub_self,at_zero]

omit [FiniteDimensional (ZMod p) V] in
theorem height (S : Series p G V) : Fintype.card S.I ≤ finrank (ZMod p) V := by
  rw [←S.dimension]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Nat.succ_le_of_lt (S.A i).positive)
  simpa using h

end Series

end QIso.Finest

