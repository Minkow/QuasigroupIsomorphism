import Quasigroup.TripleEntry

/-! Once a single entry occurs, every off-diagonal location can
be used. The space of permitted entries is closed under the two
field actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

def entries (U : AddSubgroup (Matrix N N E)) : AddSubgroup E where
  carrier := {x | ∀ i j : N, i ≠ j → single i j x ∈ U}
  zero_mem' i j _ := by rw [single_zero]; exact U.zero_mem
  add_mem' := by
    intro x y hx hy i j h
    rw [single_add]
    exact U.add_mem (hx _ _ h) (hy _ _ h)
  neg_mem' := by
    intro x hx i j h
    rw [show single i j (-x) = -(single i j x) from
      eq_neg_of_add_eq_zero_left (by rw [← single_add,neg_add_cancel,single_zero])]
    exact U.neg_mem (hx _ _ h)

variable (big : 5 ≤ Fintype.card N)

include big in
theorem pick4 (i j k l : N) : ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  have h : ({i,j,k,l} : Finset N).card < (Finset.univ : Finset N).card := by
    have e := Finset.card_insert_le i {j,k,l}
    have f := Finset.card_insert_le j {k,l}
    have g := Finset.card_insert_le k {l}
    rw [Finset.card_singleton] at g
    rw [Finset.card_univ]
    omega
  obtain ⟨m,_,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨m,by simpa [not_or] using ne⟩

namespace Closed
variable (h : Closed ρ U)
include h

theorem left (_ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (t : single i j x ∈ U) (a : K) :
    single k j (ρ a * x) ∈ U := by
  have w := h k i ki a _ t
  rwa [diff,single_mul_single_same,single_mul_single_of_ne _ _ _ _ kj.symm,
    single_mul_single_of_ne _ _ _ _ kj.symm,sub_zero,sub_zero] at w

theorem right (_ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (t : single i j x ∈ U) (a : K) :
    single i k (x * ρ a) ∈ U := by
  have w := h j k jk a _ t
  rwa [diff,single_mul_single_of_ne _ _ _ _ ik.symm,single_mul_single_same,zero_mul,
    sub_zero,zero_sub,U.neg_mem_iff] at w

theorem row (ij : i ≠ j) (kj : k ≠ j) (t : single i j x ∈ U) :
    single k j x ∈ U := by
  by_cases e : k = i
  · exact e.symm ▸ t
  simpa using h.left ij e kj t 1

theorem column (ij : i ≠ j) (ik : i ≠ k) (t : single i j x ∈ U) :
    single i k x ∈ U := by
  by_cases e : j = k
  · exact e ▸ t
  simpa using h.right ij e ik t 1

include big

theorem anywhere (ij : i ≠ j) (t : single i j x ∈ U) : x ∈ entries U := by
  intro r s rs
  obtain ⟨m,mi,mr,_,_⟩ := pick4 big i r i r
  exact h.column mr.symm rs (h.row mi.symm mr.symm (h.column ij mi.symm t))

theorem read (ij : i ≠ j) {Z : Matrix N N E} (z : Z ∈ U) : Z i j ∈ entries U := by
  obtain ⟨k,ki,kj,_,_⟩ := pick4 big i j i j
  obtain ⟨l,_,lj,lk,_⟩ := pick4 big i j k k
  obtain ⟨m,mi,_,mk,ml⟩ := pick4 big i j k l
  exact h.anywhere big ml (extract_at h ij ki lj.symm mk kj lk ml.symm mi.symm z)

theorem left_mem (t : x ∈ entries U) (a : K) : ρ a * x ∈ entries U := by
  intro i j ij
  obtain ⟨k,ki,kj,_,_⟩ := pick4 big i j i j
  exact h.left kj ki.symm ij (t _ _ kj) a

theorem right_mem (t : x ∈ entries U) (a : K) : x * ρ a ∈ entries U := by
  intro i j ij
  obtain ⟨k,ki,kj,_,_⟩ := pick4 big i j i j
  exact h.right ki.symm kj ij (t _ _ ki.symm) a

end Closed
end QIso.Coefficient
