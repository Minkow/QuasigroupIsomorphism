import Quasigroup.StableClosure
import Quasigroup.LineCount

/-! Counting the leaves of the literal prefix tree in the witness test.
Prefixes are stored in reverse order. Empty suffixes are allowed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Prefix
open Finset
universe u
variable {A : Type u} [Fintype A] {C u l k : ℕ}

def price (u k : ℕ) := u*k + k*(k+1)/2

theorem price_step (u k : ℕ) : price u (k+1) = u+1 + price (u+1) k := by
  unfold price
  rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring,
    show (u+1)*k = u*k+k by ring,show u*(k+1) = u*k+u by ring]
  omega

def tally {B : Type*} [Fintype B] (f : B → Prop) := (univ.filter f).card

theorem slice (f : (Fin (k+1) → A) → Prop) :
    tally f = ∑ a : A, tally fun t : Fin k → A => f (Fin.cons a t) := by
  let g := fun t : Fin (k+1) → A => if f t then 1 else (0:ℕ)
  let e := Fin.consEquiv (n := k) (fun _ => A)
  have h := Fintype.sum_equiv e (fun u => g (e u)) g (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  change ∑ a : A, ∑ t : Fin k → A, (if f (Fin.cons a t) then 1 else (0:ℕ)) =
    ∑ t, (if f t then 1 else 0) at h
  simpa only [sum_boole,Nat.cast_id,tally] using h.symm

def live (C u : ℕ) (f : List A → Prop) : ℕ → List A → Prop
  | 0, p => f p
  | k+1, p => Fintype.card A ≤ C^(u+p.length+1) * tally (fun a => live C u f k (a::p))

def count (f : List A → Prop) (p : List A) (k : ℕ) :=
  tally fun t : Fin k → A => f ((List.ofFn t).reverse ++ p)

theorem branch (f : List A → Prop) (p : List A) (k : ℕ) :
    count f p (k+1) = ∑ a : A, count f (a :: p) k := by
  unfold count
  rw [slice]
  simp only [List.ofFn_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem density {f : List A → Prop} {p : List A} (h : live C u f k p) :
    Fintype.card A^k ≤ C^(price (u+p.length) k) * count f p k := by
  induction k generalizing p with
  | zero =>
    change f p at h
    simp [price,count,tally,h]
  | succ k ih =>
    rw [live] at h
    let B := univ.filter (fun a : A => live C u f k (a::p))
    have he : B.card * Fintype.card A^k ≤ C^(price (u+p.length+1) k) * count f p (k+1) := by
      rw [branch, mul_sum]
      calc
        _ = ∑ _ ∈ B, Fintype.card A^k := by simp
        _ ≤ ∑ a ∈ B, C^(price (u+p.length+1) k) * count f (a::p) k := by
          apply sum_le_sum
          intro a ha
          simpa only [List.length_cons,← add_assoc] using ih (mem_filter.mp ha).2
        _ ≤ _ := sum_le_sum_of_subset (subset_univ B)
    rw [price_step,pow_add C,mul_assoc,pow_succ']
    exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he)

end QIso.Geometry.Prefix
