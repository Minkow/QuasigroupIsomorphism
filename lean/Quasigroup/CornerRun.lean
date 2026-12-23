import Quasigroup.CornerPigeon

/-! Partition the initial interval into disjoint windows. The ring
and the number of moving blocks may depend on the chosen window. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

theorem interval {A : Finset ℕ} {n : ℕ} (w : ℕ) (big : (A.card+1)*w ≤ n) :
    ∃ s, s+w ≤ n ∧ ∀ j, s < j → j ≤ s+w → j ∉ A := by
  by_contra! h
  have k (i : Fin (A.card+1)) := h (i.val*w)
    (by rw [←Nat.succ_mul]; exact (Nat.mul_le_mul_right _ i.isLt).trans big)
  choose t lo hi mem using k
  let f : Fin (A.card+1) → A := fun i => ⟨_,mem i⟩
  have order {i j : Fin (A.card+1)} (e : i.val < j.val) : t i < t j := by
    have q := Nat.mul_le_mul_right w e
    rw [Nat.succ_mul] at q
    exact ((hi i).trans q).trans_lt (lo j)
  have inj : Function.Injective f := by
    intro i j e
    have eq : t i = t j := congrArg Subtype.val e
    rcases lt_trichotomy i.val j.val with p|p|p
    · exact False.elim ((order p).ne eq)
    · exact Fin.ext p
    exact False.elim ((order p).ne eq.symm)
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at size
  omega

structure Run (R : Type u) [Ring R] (I : Type v) [Fintype I] (A : Finset ℕ) (n : ℕ) where
  B : Frame R I
  L : ℕ → AddSubgroup R
  algebra : Steps B L
  small : ∀ i, 0 < i → i ∉ A → Quiet B L i
  path : ∃ x, Word L n x ∧ x ≠ 0

theorem Run.bound {A : Finset ℕ} (r : Run R I A n) : n ≤ 2*A.card+2 := by
  obtain ⟨_,w,e⟩ := r.path
  exact r.algebra.short r.small w e

def Window (A : Finset ℕ) (n : ℕ) : Prop :=
  ∃ (R : Type u) (_ : Ring R) (I : Type v) (_ : Fintype I), Nonempty (Run R I A n)

theorem bound {A : Finset ℕ} (runs : ∀ s l, s+(l+1) ≤ n →
    (∀ j, s < j → j ≤ s+(l+1) → j ∉ A) → Window.{u,v} A l) : n ≤ classCap A.card := by
  by_contra! h
  have big : (A.card+1)*(2*A.card+3+1) ≤ n := by
    rw [Nat.mul_add _ (2*A.card+3),Nat.mul_one]
    unfold classCap at h
    omega
  obtain ⟨s,l,r⟩ := interval _ big
  obtain ⟨R',rr,I',ii,⟨u⟩⟩ := runs s (2*A.card+3) l r
  have := u.bound
  omega

end QIso.Corners
