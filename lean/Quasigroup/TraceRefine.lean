import Quasigroup.TraceSlice

/-! Retain the first positive-degree slice. Any such choice has a
root and preserves all previous tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FieldRoot
open Polynomial Module
universe u v w
variable {K : Type u} [Field K]
variable [Finite K] {F : Type v} [Field F] [Algebra F K]

variable (cs : List F) (cover : ∀ c, c ∈ cs)

def pick (f : K[X]) (a : K) : F :=
  (cs.find? (fun c => decide (0 < (slice f a c).natDegree))).getD 0

def step (f : K[X]) (a : K) := slice f a (pick cs f a)

def live (f : K[X]) := inside f ∧ 0 < f.natDegree

include cover in
theorem alive {f : K[X]} (h : live f) (a : K) : live (step cs f a) := by
  obtain ⟨x,hx⟩ := h.1.exists.mp h.2
  refine ⟨slice_inside h.1 a _,?_⟩
  let P := fun c : F => decide (0 < (slice f a c).natDegree)
  change 0 < (slice f a ((cs.find? P).getD 0)).natDegree
  cases found : cs.find? P with
  | none =>
    let c := Algebra.trace F K (a*x)
    have ex := (slice_inside h.1 a c).exists.mpr ⟨x,(slice_root f a x c).mpr ⟨hx,rfl⟩⟩
    exact (List.find?_eq_none.mp found c (cover _) (decide_eq_true ex)).elim
  | some c =>
    have n := List.find?_some found
    exact of_decide_eq_true n

def refineAll : List K → K[X] → K[X]
  | [], f => f
  | a::l, f => refineAll l (step cs f a)

include cover in
theorem preserved (l : List K) {f : K[X]} (h : live f) : live (refineAll cs l f) := by
  induction l generalizing f with
  | nil => exact h
  | cons a _ ih => exact ih (alive cs cover h a)

theorem previous (l : List K) (f : K[X]) {x : K} (h : (refineAll cs l f).IsRoot x) :
    f.IsRoot x := by
  induction l generalizing f with
  | nil => exact h
  | cons a _ ih => exact ((slice_root f a x (pick cs f a)).mp (ih _ h)).1

theorem agree (l : List K) (f : K[X]) {x y : K}
    (hx : (refineAll cs l f).IsRoot x) (hy : (refineAll cs l f).IsRoot y) :
    ∀ a ∈ l, Algebra.trace F K (a*x) = Algebra.trace F K (a*y) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have px := (slice_root f t x (pick cs f t)).mp (previous cs l _ hx)
      have py := (slice_root f t y (pick cs f t)).mp (previous cs l _ hy)
      exact px.2.trans py.2.symm
    exact ih _ hx hy t ht

end QIso.FieldRoot
