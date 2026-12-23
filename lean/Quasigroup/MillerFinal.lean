import Quasigroup.MillerLocal

/-! A full partial injection is already a permutation with a computed inverse. One table check suffices at its leaf, including the empty table. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
abbrev Report (α : Type u) := Outcome (Perm α)

def rejected (α : Type u) : Report α := ⟨none,1,1⟩

namespace Partial
variable (P Q : Table α) (s : Partial α)

def perm (all : ∀ x, x ∈ s.keys) : Perm α where
  toFun := s.imageAt
  invFun := s.back
  left_inv x := s.inverse _ (all x)
  right_inv := by
    have left : Function.LeftInverse s.back s.imageAt := fun x => s.inverse _ (all x)
    exact left.rightInverse_of_surjective (Finite.surjective_of_injective left.injective)

def Exact (v : Report α) := (reply v.state).Correct (s.allows P Q)

def leaf : Report α :=
  if h : ∀ x, x ∈ s.keys then
    if s.consistent P Q then ⟨some (s.perm h,[]),1,1⟩ else rejected α
  else rejected α

theorem leaf_size : (s.leaf P Q).nodes = 1 ∧ (s.leaf P Q).leaves = 1 := by
  unfold leaf
  split
  · split <;> exact ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem bad (h : ¬ s.consistent P Q) : s.Exact P Q (rejected α) :=
  fun _ => ⟨fun v => (h (s.required P Q v)).elim,False.elim⟩

theorem leaf_ok (all : ∀ x, x ∈ s.keys) : s.Exact P Q (s.leaf P Q) := by
  rw [leaf,dif_pos all]
  split
  next h =>
    intro g
    change _ ↔ g ∈ coset (s.perm all) (groupOf [])
    have e : groupOf ([] : List (Perm α)) = ⊥ := by simp [groupOf]
    rw [e,mem_coset]
    constructor
    · intro v
      exact ⟨1,Subgroup.one_mem _,(mul_one _).trans (Equiv.ext fun x => v.2 _ (all x))⟩
    rintro ⟨u,v,rfl⟩
    rw [Subgroup.mem_bot.mp v,mul_one]
    exact ⟨fun x y => h _ (all x) _ (all y) (all _),fun _ _ => rfl⟩
  next h => exact s.bad P Q h

end Partial

end QIso.Miller

