import Quasigroup.InterpolateHull

/-! Extract a short generating list or complete a prescribed one. Only new entries are charged. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]

def extra (s : List X) : List X → List X
  | [] => []
  | x::l =>
    let t := extra s l
    if x ∈ hull (t++s) then t else x::t

theorem extracted (s l : List X) : (extra s l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x l ih =>
    simp only [extra]
    split
    · exact ih.cons x
    exact ih.cons₂ x

theorem spans (s l : List X) : ∀ x ∈ l, x ∈ gen (extra s l ++ s) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [extra]
    split
    · next h =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact (hull_iff _ _).mp h
      exact ih _ e
    intro y hy
    rw [List.cons_append]
    have j : gen (extra s l ++ s) ≤ gen (x::(extra s l ++ s)) := by
      rw [cons_gen]; exact le_sup_right
    rcases List.mem_cons.mp hy with rfl|e
    · exact member List.mem_cons_self
    exact j (ih _ e)

theorem grows (s l : List X) :
    2^(extra s l).length * Nat.card (gen s) ≤ Nat.card (gen (extra s l ++ s)) := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    simp only [extra]
    split
    · exact ih
    next h =>
      have fresh := mt (hull_iff _ _).mpr h
      have lt : gen (extra s l ++ s) < gen (x::(extra s l ++ s)) := by
        refine lt_of_le_not_ge (by rw [cons_gen]; exact le_sup_right) ?_
        exact fun i => fresh (i (member List.mem_cons_self))
      rw [List.length_cons,pow_succ',mul_assoc,List.cons_append]
      exact (Nat.mul_le_mul_left 2 ih).trans (Fourier.Predictor.doubles lt)

theorem capacity (s l : List X) :
    2^(extra s l).length * Nat.card (gen s) ≤ Fintype.card X := by
  have upper := AddSubgroup.card_le_of_le (show gen (extra s l ++ s) ≤ ⊤ from le_top)
  rw [AddSubgroup.card_top,Nat.card_eq_fintype_card (α := X)] at upper
  exact (grows s l).trans upper

theorem short_list (s l : List X) : (extra s l).length < bits (Fintype.card X) :=
  fit ((Nat.le_mul_of_pos_right _ Nat.card_pos).trans (capacity s l))

theorem finish {s : List X} {b : ℕ} (large : Fintype.card X < 4*b*Nat.card (gen s))
    (l : List X) : (extra s l).length < bits (4*b) :=
  fit (Nat.lt_of_mul_lt_mul_right ((capacity s l).trans_lt large)).le

end QIso.Interpolate

