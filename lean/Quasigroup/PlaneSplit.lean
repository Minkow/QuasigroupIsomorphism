import Quasigroup.PlaneDouble

/-! The image of each difference is a complement to its kernel.
In particular two distinct four-dimensional blocks have zero mixed action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

def kernelPart (a b : End M) := (a-b).ker
def movingPart (a b : End M) := (a-b).range

theorem separate.only {a b : End M} (h : separate a b) (p : v ∈ movingPart a b)
    (q : a v = b v) : v = 0 := by
  obtain ⟨x,rfl⟩ := p
  exact h x q

theorem separate.split [Finite M] {a b : End M} (h : separate a b) (x : M) :
    ∃ w ∈ movingPart a b, a (x-w) = b (x-w) := by
  let U := movingPart a b
  let f : U → U := fun u => ⟨(a-b) u.val,⟨_,rfl⟩⟩
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h.only (U.sub_mem u.property v.property)
    apply sub_eq_zero.mp
    change (a-b) (u.val-v.val) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val e
  obtain ⟨v,k⟩ := Finite.injective_iff_surjective.mp inj (⟨(a-b) x,⟨_,rfl⟩⟩ : U)
  refine ⟨v.val,v.property,sub_eq_zero.mp ?_⟩
  change (a-b) (x-v.val) = 0
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val k.symm

structure Pairs (A : PairIndex I → End M) (p : ℕ) : Prop where
  axes : ∀ i j, Commute (A i) (A j)
  perm : Permutes A
  law : (2 ≠ p ∧ ∀ i, A i*A i = 1) ∨ (3 ≠ p ∧ ∀ i, A i*A i*A i = 1)

namespace Pairs
variable [Fintype I] [Finite M] {A : PairIndex I → End M} {p d : ℕ}
    (h : Pairs A p) (prime : p.Prime) (order : Nat.card M = p^d)
    (small : (Nat.card M)^2 < p^(Fintype.card I ^ 2))
include h prime order

omit [Fintype I] [Finite M] in
theorem pure (i : I) : separate (A (false,i)) (A (true,i)) := by
  rcases h.law with ⟨ne,t⟩|⟨ne,t⟩
  · refine pure_two ?_ (t _) (t _) (h.axes _ _)
    rw [order]
    exact ((Nat.coprime_primes Nat.prime_two prime).mpr ne).pow_right _
  refine pure_three ?_ (t _) (t _) (h.axes _ _)
  rw [order]
  exact ((Nat.coprime_primes Nat.prime_three prime).mpr ne).pow_right _

include small

theorem kill {i j : I} (ne : i ≠ j) :
    (A (false,i)-A (true,i)) * (A (false,j)-A (true,j)) = 0 := by
  rcases h.law with ⟨a,b⟩|⟨a,b⟩
  · have z : Nat.card M ≤ Nat.card M ^ 2 := by
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ Nat.card_pos
    exact odd prime order a h.axes b h.perm (z.trans_lt small) ne
  exact third prime order a h.axes b h.perm small ne

theorem split {i j : I} (ne : i ≠ j) (x : M) :
    ∃ y z : M, A (false,i) y = A (true,i) y ∧ A (false,j) z = A (true,j) z ∧ y+z = x := by
  obtain ⟨w,t,v⟩ := (h.pure prime order j).split x
  refine ⟨w,x-w,?_,v,add_sub_cancel ..⟩
  obtain ⟨a,rfl⟩ := t
  exact sub_eq_zero.mp (congrArg (fun b : End M => b a) (h.kill prime order small ne))

end Pairs

end QIso.Planes
