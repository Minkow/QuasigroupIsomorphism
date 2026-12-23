import Quasigroup.CliffordPlain

/-! Data of a faithful collection of primitive blocks. The block permutation, stabilizers and their images are distinguished from the original linear representation and from the retained groups. -/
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

structure Family (W : Type v) [Group W] (I : Type t) (p : ℕ) [Fact p.Prime] where
  act : W →* Equiv.Perm I
  Q : I → Problem.{u,v,v} p
  stab : I → Subgroup W
  inside : ∀ i, act.ker ≤ stab i
  action : ∀ i, stab i →* (Q i).Marginal
  onto : ∀ i, Function.Surjective (action i)
  separate : ∀ x y : act.ker, (∀ i, action i (inclusion (inside i) x) =
    action i (inclusion (inside i) y)) → x = y
  pos : ∀ i, 0 < (Q i).a
  irr : ∀ i, (Q i).Irreducible
  prim : ∀ i, Primitive (Q i)

def costLog (d : ℕ) := d.log2 + 1
def needed (c d : ℕ) := max (costLog d) (max 5 c) * d

omit [Fact p.Prime] in
theorem letters [Fintype I] {b : ℕ} (hp : 2 ≤ p)
    (cap : Fintype.card I ≤ b) (π : W →* Equiv.Perm I) :
    π.ker.index ≤ p^(costLog b*b) := by
  have e : π.ker.index ≤ (Fintype.card I).factorial := by
    rw [index_ker,←Fintype.card_perm]
    exact (Nat.card_le_card_of_injective _ π.range.subtype_injective).trans_eq
      Nat.card_eq_fintype_card
  have h : b ≤ p^(costLog b) := (Nat.lt_log2_self (n := b)).le.trans (Nat.pow_le_pow_left hp _)
  rw [pow_mul]
  exact e.trans ((Nat.factorial_le cap).trans
    ((Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left h _)))

namespace Family
variable (F : Family.{u,v,t} W I p)

def each (i : I) : F.act.ker →* (F.Q i).Marginal :=
  (F.action i).comp (inclusion (F.inside i))

variable [Fintype I] (vol : ∑ i, (F.Q i).a ≤ d)
include vol

theorem dimension (i : I) : (F.Q i).a ≤ d :=
  (Finset.single_le_sum (f := fun i => (F.Q i).a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans vol

theorem count : Fintype.card I ≤ d := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.succ_le_of_lt (F.pos i))
  simpa using h.trans vol

theorem fee : F.act.ker.index ≤ p^(costLog d*d) :=
  letters (Fact.out : p.Prime).two_le (F.count vol) F.act

end Family

end QIso.Clifford

