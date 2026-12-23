import Quasigroup.MedianRadius
import Quasigroup.InterpolateAugment

/-! A nearby subgroup can be described by few cuts downward and few generators upward. The cuts are ordinary fibers of characters from the listing routine. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {U V : AddSubgroup G} {P : Finset G} {k : ℕ} {xs : List G}

def Names (P : Finset G) (U : AddSubgroup G) := ∀ x, x ∈ P ↔ x ∈ U

def cuts (xs : List G) (P : Finset G) (k : ℕ) :=
  tree (maps (Fintype.card G) xs) P k

theorem cuts_bound (xs : List G) (P : Finset G) (k : ℕ) :
    (cuts xs P k).card ≤ (Fintype.card G^2+1)^k := by
  letI := AddCommGroup.zmodModule (annihilates (X := G))
  rw [sq]
  exact (cells _ _ _).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (map_count _)) _) _)

theorem descend (full : ∀ x, x ∈ xs) (rep : Names P V) (sub : U ≤ V)
    (small : Nat.card V < 2^k * Nat.card U) :
    ∃ T ∈ cuts xs P k, Names T U := by
  letI := AddCommGroup.zmodModule (annihilates (X := G))
  induction k generalizing V P with
  | zero =>
    rw [pow_zero,one_mul] at small
    exact (small.not_ge (AddSubgroup.card_le_of_le sub)).elim
  | succ k ih =>
    rcases sub.eq_or_lt with eq|lt
    · subst V
      exact ⟨P,keep _ _ _,rep⟩
    obtain ⟨f,w,h⟩ := narrow (m := Fintype.card G) lt
    let S := P.filter fun x => f x = f 0
    have e : Names S (V ⊓ f.ker) := by
      intro x
      rw [mem_filter,rep x,AddSubgroup.mem_inf,AddMonoidHom.mem_ker,map_zero]
    have t : Nat.card ↥(V ⊓ f.ker) < 2^k*Nat.card U := by
      rw [pow_succ',mul_assoc 2] at small
      exact Nat.lt_of_mul_lt_mul_left (h.trans_lt small)
    obtain ⟨T,m,a⟩ := ih e w t
    exact ⟨T,mem_biUnion.mpr ⟨S,one_child _ (all_maps full f) P 0,m⟩,a⟩

end QIso.Median

