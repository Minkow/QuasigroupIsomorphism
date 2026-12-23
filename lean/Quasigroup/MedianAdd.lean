import Quasigroup.MedianCut
import Quasigroup.InterpolateWords

/-! Short generating lists for all supergroups of bounded relative order. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {U V : AddSubgroup G} {P : Finset G} {k : ℕ} {xs : List G}

def portion (xs : List G) (P : Finset G) := xs.filter (fun x => decide (x ∈ P))

omit [Fintype G] [DecidableEq G] in
theorem represented {l : List G} (rep : ∀ x, x ∈ l ↔ x ∈ U) : gen l = U := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr (fun x h => (rep x).mp h)) ?_
  exact fun x h => Interpolate.member ((rep x).mpr h)

omit [Fintype G] in
theorem portion_gen (full : ∀ x, x ∈ xs) (rep : Names P U) : gen (portion xs P) = U := by
  refine represented fun x => ?_
  simp only [portion,List.mem_filter,full,true_and,decide_eq_true_eq,rep x]

theorem ascend {s : List G} (full : ∀ x, x ∈ xs)
    (sub : gen s ≤ U) (small : Nat.card U < 2^k*Nat.card (gen s)) :
    ∃ l ∈ words univ k, gen (l ++ s) = U := by
  classical
  let t := xs.filter fun x => decide (x ∈ U)
  have hr : ∀ x, x ∈ t ↔ x ∈ U := fun x => by
    simp only [t,List.mem_filter,full,true_and,decide_eq_true_eq]
  have e : gen (extra s t ++ s) = U := by
    refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_)
      (fun x h => spans s t x ((hr x).mpr h))
    intro x hx
    rcases List.mem_append.mp hx with u|v
    · exact (hr _).mp ((extracted _ _).subset u)
    exact sub (Interpolate.member v)
  have a := grows s t
  rw [e] at a
  have z : (extra s t).length < k := by
    by_contra! h
    exact small.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)).trans a)
  exact ⟨_,includes _ (fun _ _ => mem_univ _) z.le,e⟩

omit [DecidableEq G] in
theorem ratio_lt (h : ratio U V < 2^k) : Nat.card U < 2^k*Nat.card ↥(U ⊓ V) := by
  exact (reduce _ _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right h Nat.card_pos)

end QIso.Median

