import Mathlib.Tactic.Group
import Quasigroup.Merge
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite collection of possibly empty cosets under simultaneous
decrease. We charge logarithms of sizes, plus one for becoming empty. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Consistency
variable {G : Type*} [Group G]

def Closed (S : Set G) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x*y⁻¹*z ∈ S

theorem Closed.coset_of_mem {S : Set G} (h : Closed S) {g : G} (hg : g ∈ S) :
    ∃ H : Subgroup G, S = coset g H := by
  let H : Subgroup G :=
    { carrier := {x | g*x ∈ S}
      one_mem' := by simpa using hg
      mul_mem' := by
        intro x y hx hy
        change g*(x*y) ∈ S
        convert h _ hx g hg _ hy using 1
        group
      inv_mem' := by
        intro x hx
        change g*x⁻¹ ∈ S
        convert h g hg _ hx g hg using 1
        group }
  refine ⟨H,?_⟩
  ext x
  change x ∈ S ↔ g*(g⁻¹*x) ∈ S
  rw [mul_inv_cancel_left]

variable [Fintype G]

theorem halve {S T : Set G} (hs : Closed S) (ht : Closed T) (h : S ⊂ T) :
    S.toFinset.card * 2 ≤ T.toFinset.card := by
  rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · simp [e]
  obtain ⟨b,hb,hb'⟩ := Set.exists_of_ssubset h
  have hij : Set.MapsTo (fun x => b*a⁻¹*x) ↑S.toFinset ↑(T.toFinset \ S.toFinset) := by
    intro x hx
    have hx' := Set.mem_toFinset.mp hx
    apply mem_sdiff.mpr
    refine ⟨Set.mem_toFinset.mpr (ht b hb a (h.1 ha) x (h.1 hx')),?_⟩
    intro he
    apply hb'
    have hm := hs _ (Set.mem_toFinset.mp he) x hx' a ha
    rw [mul_inv_cancel_right,inv_mul_cancel_right] at hm
    exact hm
  have hcard := card_le_card_of_injOn _ hij (fun _ _ _ _ e => mul_left_cancel e)
  have eq := card_sdiff_add_card_eq_card (Set.toFinset_ssubset_toFinset.mpr h).1
  omega

def rank (m : ℕ) := if m = 0 then 0 else Nat.log 2 m + 1

theorem rank_mono {a b : ℕ} (hab : a ≤ b) : rank a ≤ rank b := by
  unfold rank
  split_ifs <;> first | omega | exact Nat.succ_le_succ (Nat.log_mono_right hab)

theorem rank_lt {a b : ℕ} (h : a*2 ≤ b) (ht : 0 < b) : rank a < rank b := by
  rw [rank,rank,if_neg ht.ne']
  split
  · omega
  · rename_i ha
    have h' := Nat.log_mono_right (b := 2) h
    rw [Nat.log_mul_base (by decide) ha] at h'
    omega

variable {I : Type*} [Fintype I]

def weight (S : I → Set G) := ∑ i, rank (S i).toFinset.card

theorem weight_cap (S : I → Set G) :
    weight S ≤ Fintype.card I * (Nat.log 2 (Fintype.card G)+1) := by
  have h (i : I) (_ : i ∈ univ) := rank_mono (card_le_univ (S i).toFinset)
  simpa [weight,rank,Fintype.card_ne_zero] using sum_le_sum h

theorem weight_decrease {S T : I → Set G} (hs : ∀ i, Closed (S i)) (ht : ∀ i, Closed (T i))
    (h : ∀ i, S i ⊆ T i) (ne : S ≠ T) : weight S < weight T := by
  have ee : ∃ i, S i ≠ T i := Function.ne_iff.mp ne
  obtain ⟨i,hi⟩ := ee
  have hl : S i ⊂ T i := lt_of_le_of_ne (h i) hi
  apply sum_lt_sum
  · intro j _
    exact rank_mono (card_le_card fun x hx => Set.mem_toFinset.mpr
      (h j (Set.mem_toFinset.mp hx)))
  · refine ⟨i,mem_univ i,rank_lt (halve (hs i) (ht i) hl) ?_⟩
    exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (Set.toFinset_ssubset_toFinset.mpr hl))

theorem bounded_rounds (S : ℕ → I → Set G) (closed : ∀ t i, Closed (S t i))
    (down : ∀ t i, S (t+1) i ⊆ S t i) :
    ∃ t ≤ Fintype.card I * (Nat.log 2 (Fintype.card G)+1), S (t+1) = S t := by
  let B := Fintype.card I * (Nat.log 2 (Fintype.card G)+1)
  by_contra! hs
  have h (n : ℕ) (hn : n ≤ B+1) : weight (S n) + n ≤ B := by
    induction n with
    | zero => simpa using weight_cap (S 0)
    | succ n ih =>
      have he := weight_decrease (closed (n+1)) (closed n) (down n) (hs n (by omega))
      have := ih (by omega)
      omega
  have := h (B+1) le_rfl
  omega

end QIso.Consistency
