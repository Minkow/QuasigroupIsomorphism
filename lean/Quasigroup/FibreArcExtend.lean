import Quasigroup.FibreArcPin

/-! For a feasible domain the pin test is exact. We splice the forced component with an old solution on its complement. Feasibility is a proof invariant and is never queried. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Finset Relation
universe u v
variable {I : Type u} {K : I → Type v} {R : Pairs K}
set_option maxHeartbeats 1200000
variable [Fintype I] [∀ i, Fintype (K i)]
def Feasible (R : Pairs K) (S : Domain K) := ∃ f, Satisfies R f ∧ Within S f

variable {T : Test K} {S : Domain K} (t : Sound T R) (N : Network R)
include t N in
theorem extend (w : Feasible R S) (i : I) (a : K i) :
    Full (trial T S i a) ↔ Feasible R (lock S i a) := by
  constructor
  · intro h
    obtain ⟨f,hf,wf⟩ := w
    unfold Full at h
    choose g wg using h
    let p := fun j => N.part i = N.part j
    let u := fun j => if p j then g j else f j
    refine ⟨u,?_,?_⟩
    · intro j k
      by_cases e : N.part j = N.part k
      · by_cases hj : p j
        · have hk : p k := Eq.trans hj e
          simpa only [u,if_pos hj,if_pos hk] using
            (paired t N (j := j) (k := k) hj (wg j) (wg k))
        · have hk : ¬ p k := fun hk => hj (Eq.trans hk e.symm)
          simpa only [u,if_neg hj,if_neg hk] using hf j k
      · exact apart N e _ _
    · intro j
      by_cases e : p j
      · rw [show u j = g j from if_pos e]
        exact sub _ _ (wg j)
      · rw [show u j = f j from if_neg e]
        exact mem_filter.mpr ⟨wf j,fun hj => False.elim (e (congrArg N.part (Eq.symm hj)))⟩
  · rintro ⟨f,hf,wf⟩ j
    exact ⟨_,keep t hf wf j⟩

def testFull (S : Domain K) :=
  (univ : Finset I).toList.all fun i =>
    (univ : Finset (K i)).toList.any fun a => decide (Sigma.mk i a ∈ S)
theorem full_iff : testFull S = true ↔ Full S := by
  simp [testFull,Full]

def first {X : Type*} [Fintype X] [One X] (p : X → Bool) : X :=
  ((univ : Finset X).toList.find? p).getD 1

theorem accepts {X : Type*} [Fintype X] [One X] {p : X → Bool}
    (h : ∃ a, p a = true) : p (first p) = true := by
  unfold first
  cases he : (univ : Finset X).toList.find? p with
  | some x => exact List.find?_some he
  | none =>
    obtain ⟨a,ha⟩ := h
    exact False.elim (List.find?_eq_none.mp he a (by simp) ha)

end QIso.FibreArc

