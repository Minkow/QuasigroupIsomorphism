import Quasigroup.FibreArcGreedy

/-! To enumerate a homogeneous solution supported on one component, prefer the identity wherever it survives. Correctness uses locality of the witness, never a graph computation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Finset Relation
universe u v
variable {I : Type u} {K : I → Type v} {R : Pairs K}
set_option maxHeartbeats 1200000
variable [Fintype I] [∀ i, Fintype (K i)]
variable [∀ i, One (K i)]

variable (T : Test K)
def check (f : ∀ i, K i) :=
  (univ : Finset I).toList.all fun i => (univ : Finset I).toList.all fun j =>
    T i j (f i) (f j)

def prefer (S : Domain K) (i : I) : K i := if Sigma.mk i (1 : K i) ∈ S then 1 else read S i

def probe (z : Σ i, K i) := prefer (trial T univ z.1 z.2)
def use (z : Σ i, K i) := decide (probe T z z.1 = z.2) && check T (probe T z)

variable {T} (t : Sound T R) (N : Network R)
omit [∀ i, One (K i)] [∀ i, Fintype (K i)] in
include t in
theorem checked (f : ∀ i, K i) : check T f = true ↔ Satisfies R f := by
  simp [check,Satisfies,t _ _ _ _]

include t in
theorem usable (z : Σ i, K i) :
    use T z = true ↔ probe T z z.1 = z.2 ∧ Satisfies R (probe T z) := by
  rw [use,Bool.and_eq_true,decide_eq_true_eq,checked t]

omit [Fintype I] in
theorem preferred {S : Domain K} {i : I} {a : K i} (ha : Sigma.mk i a ∈ S) :
    Sigma.mk i (prefer S i) ∈ S := by
  unfold prefer
  split
  · assumption
  · exact reads ha

include t in
theorem recovers (z : Σ i, K i) (f : ∀ i, K i) (h : Satisfies R f)
    (e : f z.1 = z.2) (outside : ∀ j, N.part z.1 ≠ N.part j → f j = 1) :
    probe T z = f := by
  have w : Within (trial T univ z.1 z.2) f :=
    keep t h (locked (fun _ => mem_univ _) e)
  funext j
  by_cases eq : N.part z.1 = N.part j
  · exact unique t N eq _ _ (preferred (w j)) (w j)
  have one := outside j eq
  have hj := w j
  rw [one] at hj
  rw [probe,prefer,if_pos hj,one]

include t N in
theorem decision : check T (solve T) = true ↔ ∃ f, Satisfies R f :=
  (checked t _).trans ⟨fun h => ⟨_,h⟩,solved t N⟩

end QIso.FibreArc

