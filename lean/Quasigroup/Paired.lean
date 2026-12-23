import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Paired sums and short representatives (§6)

A pair selected twice has to be paid for only once. We use closure
under doubling, a consequence of scalar closure in the application.
The proof is internal to the actual space being shortened. Its ambient
short-sum universe is not used.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace QIso
universe u
structure Alphabet (G : Type u) [AddCommGroup G] where
  T : Set G
  neg : ∀ x ∈ T, -x ∈ T
  double : ∀ x ∈ T, x+x ∈ T
  gen : AddSubgroup.closure T = ⊤

namespace Alphabet
variable {G : Type u} [AddCommGroup G] (A : Alphabet G)

private theorem neg_sum (l : List G) : (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, add_comm]

def Word (x : G) (n : ℕ) : Prop :=
  ∃ l : List G, (∀ a ∈ l, a ∈ A.T) ∧ l.sum = x ∧ l.length = n

theorem represent (x : G) : ∃ n, A.Word x n := by
  have hx : x ∈ AddSubgroup.closure A.T := by rw [A.gen]; trivial
  induction hx using AddSubgroup.closure_induction with
  | mem a ha => exact ⟨1, [a], by simpa using ha, by simp, rfl⟩
  | zero => exact ⟨0, [], by simp, rfl, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, l, hl, rfl, rfl⟩ := hx
    obtain ⟨j, m, hm, rfl, rfl⟩ := hy
    refine ⟨_, l ++ m, ?_, List.sum_append, rfl⟩
    intro a h
    exact (List.mem_append.mp h).elim (hl a) (hm a)
  | neg x _ hx =>
    obtain ⟨i, l, hl, rfl, rfl⟩ := hx
    refine ⟨_, l.map Neg.neg, ?_, neg_sum _, rfl⟩
    intro a h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact A.neg b (hl b hb)

def len (x : G) := Nat.find (A.represent x)
theorem shortest (x : G) : A.Word x (A.len x) := Nat.find_spec (A.represent x)
theorem pay {x : G} {n : ℕ} (h : A.Word x n) : A.len x ≤ n :=
  Nat.find_min' (A.represent x) h

theorem atom {x : G} (hx : x ∈ A.T) : A.len x ≤ 1 :=
  A.pay ⟨[x], by simpa using hx, by simp, rfl⟩

@[simp] theorem len_zero : A.len 0 = 0 :=
  Nat.eq_zero_of_le_zero (A.pay ⟨[], by simp, rfl, rfl⟩)

theorem len_add (x y : G) : A.len (x+y) ≤ A.len x + A.len y := by
  obtain ⟨l, hl, xl, ll⟩ := A.shortest x
  obtain ⟨m, hm, ym, lm⟩ := A.shortest y
  refine A.pay ⟨l ++ m, fun a h => (List.mem_append.mp h).elim (hl a) (hm a), ?_, ?_⟩
  · rw [List.sum_append, xl, ym]
  · rw [List.length_append, ll, lm]

theorem len_sum {ι : Type*} (S : Finset ι) (f : ι → G) (c : ℕ)
    (h : ∀ i ∈ S, A.len (f i) ≤ c) : A.len (∑ i ∈ S, f i) ≤ S.card*c := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    have a := h i (mem_insert_self _ _)
    have b := ih fun j hj => h j (mem_insert_of_mem hj)
    exact (A.len_add _ _).trans (by omega)

private theorem pair_list (l : List G) (hl : ∀ x ∈ l, x ∈ A.T) :
    ∃ k t : ℕ, ∃ b : Fin k → G, ∃ r : G, t ≤ 1 ∧ A.len r ≤ t ∧
      (∀ i, A.len (b i) ≤ 2 ∧ A.len (b i + b i) ≤ 2) ∧
      l.sum = (∑ i, b i) + r ∧ l.length = 2*k + t := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨0, 0, Fin.elim0, 0, by simp⟩
  | singleton x =>
    refine ⟨0, 1, Fin.elim0, x, by decide, A.atom (hl x (by simp)), ?_, by simp, rfl⟩
    exact fun i => Fin.elim0 i
  | cons_cons x y l ih _ =>
    obtain ⟨k, t, b, r, ht, hr, hb, hs, hn⟩ := ih fun z hz => hl z (by simp [hz])
    have hx := hl x (by simp)
    have hy := hl y (by simp)
    refine ⟨k+1, t, Fin.cons (x+y) b, r, ht, hr, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        constructor
        · exact (A.len_add _ _).trans (Nat.add_le_add (A.atom hx) (A.atom hy))
        · rw [add_add_add_comm]
          exact (A.len_add _ _).trans (Nat.add_le_add
            (A.atom (A.double _ hx)) (A.atom (A.double _ hy)))
      | succ i => simpa only [Fin.cons_succ] using hb i
    · simp only [List.sum_cons, hs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      abel
    · simp only [List.length_cons]
      omega

/-- One-sided form of the collision argument. Reversing the two
inputs gives the other inclusion, without any ordering of subsets. -/
private theorem subset_of_collision {x r : G} {k t : ℕ} {b : Fin k → G}
    (hr : A.len r ≤ t) (hb : ∀ i, A.len (b i) ≤ 2 ∧ A.len (b i + b i) ≤ 2)
    (hs : x = (∑ i, b i) + r) (hn : A.len x = 2*k + t)
    {S U : Finset (Fin k)} {y z : G} (diff : z-y ∈ A.T)
    (collision : y + ∑ i ∈ S, b i = z + ∑ i ∈ U, b i) : S ⊆ U := by
  intro i hi
  by_contra miss
  let f := fun j => b j - (if j ∈ S then b j else 0) + (if j ∈ U then b j else 0)
  have hf (j : Fin k) : A.len (f j) ≤ 2 := by
    by_cases s : j ∈ S <;> by_cases u : j ∈ U <;>
      simp [f, s, u, (hb j).1, (hb j).2]
  have fi : f i = 0 := by simp [f, hi, miss]
  have hx : x = ((∑ j ∈ univ.erase i, f j) + (z-y)) + r := by
    have eq := sum_erase_add univ f (mem_univ i)
    rw [fi, add_zero] at eq
    have hd : z-y = (∑ j ∈ S, b j) - ∑ j ∈ U, b j := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact collision.symm.trans (add_comm _ _)
    rw [hs, eq, hd]
    simp only [f, sum_add_distrib, sum_sub_distrib, sum_ite_mem, univ_inter]
    abel
  have bound := A.len_sum (univ.erase i) f 2 fun j _ => hf j
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at bound
  have upper : A.len x ≤ (k-1)*2+1+t := by
    rw [hx]
    exact (A.len_add _ _).trans (Nat.add_le_add
      ((A.len_add _ _).trans (Nat.add_le_add bound (A.atom diff))) hr)
  have := i.isLt
  omega

variable [Fintype G]
/-- The packing estimate with exact integer rounding. -/
theorem packing (Y : Finset G) (diff : ∀ z ∈ Y, ∀ y ∈ Y, z-y ∈ A.T) (x : G) :
    2^(A.len x / 2) * Y.card ≤ Fintype.card G := by
  obtain ⟨l, hl, hs, hn⟩ := A.shortest x
  obtain ⟨k, t, b, r, ht, hr, hb, e, n⟩ := A.pair_list l hl
  have h1 := hs.symm.trans e
  have h2 := hn.symm.trans n
  let F : Finset (Fin k) × ↥Y → G := fun v => v.2.val + ∑ i ∈ v.1, b i
  have inj : Function.Injective F := by
    rintro ⟨S, y⟩ ⟨U, z⟩ eq
    change y.val + ∑ i ∈ S, b i = z.val + ∑ i ∈ U, b i at eq
    have le := A.subset_of_collision hr hb h1 h2 (diff _ z.property _ y.property) eq
    have ge := A.subset_of_collision hr hb h1 h2 (diff _ y.property _ z.property) eq.symm
    have same : S = U := Subset.antisymm le ge
    subst U
    exact Prod.ext rfl (Subtype.ext (add_right_cancel eq))
  rw [show A.len x / 2 = k by omega]
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective F inj

theorem short (Y : Finset G) (ne : Y.Nonempty)
    (diff : ∀ z ∈ Y, ∀ y ∈ Y, z-y ∈ A.T) (h : ℝ)
    (large : (Fintype.card G : ℝ) ≤ 2^h * Y.card) (x : G) :
    2*(A.len x : ℝ) ≤ 4*h + 2 := by
  have hp : (0 : ℝ) < Y.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have pack : (2 : ℝ)^(A.len x/2) * Y.card ≤ Fintype.card G := by
    exact_mod_cast A.packing Y diff x
  have hpow := le_of_mul_le_mul_right (pack.trans large) hp
  rw [← Real.rpow_natCast] at hpow
  have hlog : ((A.len x/2 : ℕ) : ℝ) ≤ h :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hround : (A.len x : ℝ) ≤ 2*((A.len x/2 : ℕ) : ℝ)+1 := by
    exact_mod_cast (show A.len x ≤ 2*(A.len x/2)+1 by omega)
  linarith

end Alphabet
end QIso
