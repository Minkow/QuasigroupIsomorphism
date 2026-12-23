import Quasigroup.FibreArcExtend

/-! The search makes one pass over the coordinates. Only the equality constraints already accepted are kept between trials. On an infeasible input the output is an arbitrary assignment. -/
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
def pick (S : Domain K) (i : I) :=
  first fun a => testFull (trial T S i a)

def pass : List I → Domain K → Domain K
  | [], S => S
  | i::L, S => pass L (lock S i (pick T S i))

variable {T} {S : Domain K} (t : Sound T R) (N : Network R)
include t N in
theorem next (w : Feasible R S) (i : I) : Feasible R (lock S i (pick T S i)) := by
  obtain ⟨f,hf,wf⟩ := w
  apply (extend t N ⟨f,hf,wf⟩ _ _).mp
  apply full_iff.mp
  unfold pick
  exact accepts (p := fun a => testFull (trial T S i a)) ⟨f i,full_iff.mpr (fun j => ⟨_,keep t hf (locked (i := i) wf rfl) j⟩)⟩

include t N in
theorem success (w : Feasible R S) (L : List I) : Feasible R (pass T L S) := by
  induction L generalizing S with
  | nil => exact w
  | cons i L ih => exact ih (next t N w i)

theorem pass_le (T : Test K) (S : Domain K) (L : List I) : pass T L S ⊆ S := by
  induction L generalizing S with
  | nil => exact Subset.rfl
  | cons i L ih => exact Subset.trans (ih _) (lock_le _ _ _)

theorem forced (T : Test K) (S : Domain K) (L : List I) {i : I} (hi : i ∈ L)
    {a b : K i} (ha : Sigma.mk i a ∈ pass T L S) (hb : Sigma.mk i b ∈ pass T L S) : a = b := by
  induction L generalizing S with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact (chosen (pass_le T _ L ha)).trans (chosen (pass_le T _ L hb)).symm
    exact ih _ h ha hb

def read (S : Domain K) (i : I) := first fun a : K i => decide (Sigma.mk i a ∈ S)
omit [Fintype I] in
theorem reads {i : I} {a : K i} (ha : Sigma.mk i a ∈ S) : Sigma.mk i (read S i) ∈ S := by
  apply of_decide_eq_true
  exact accepts (p := fun a : K i => decide (Sigma.mk i a ∈ S)) ⟨a,decide_eq_true ha⟩

def solve (T : Test K) := read (pass T univ.toList univ)

include t N in
theorem solved (w : ∃ f, Satisfies R f) : Satisfies R (solve T) := by
  obtain ⟨x,hx⟩ := w
  obtain ⟨f,hf,wf⟩ := success t N (S := univ) ⟨x,hx,fun _ => mem_univ _⟩ univ.toList
  have eq : solve T = f := funext fun i =>
    forced T univ univ.toList (by simp) (reads (wf i)) (wf i)
  rwa [eq]

end QIso.FibreArc

