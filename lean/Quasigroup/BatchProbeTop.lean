import Quasigroup.BatchProbePlan

/-! Each coarse test is a disjunction over the removed row factors. The number of terms cancels their contribution to the old row volume. No recursion depth enters the estimate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchProbe
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
variable {X : Type u} {M : ℕ} (s : C.Split) (j : V.Strip a)
variable (p : Plan C X M)

theorem squeeze {Y : Type*} (L : List Y) (f : Y → List X) (u : ℕ)
    (h : ∀ y, (f y).length * (u*L.length) ≤ M) : (L.flatMap f).length * u ≤ M := by
  by_cases e : 0 < L.length
  · apply Nat.le_of_mul_le_mul_right _ e
    rw [Nat.mul_assoc,Nat.mul_comm M]
    exact sum_bound L f _ h
  have r := List.eq_nil_of_length_eq_zero (by omega : L.length = 0)
  simp [r]

structure Lift (s : C.Split) where
  pick : s.Q → C.H
  valid : ∀ x, s.q (pick x) = x

def chosen (s : C.Split) : Lift s :=
  ⟨fun x => (s.L.onto x).choose,fun x => (s.L.onto x).choose_spec⟩

variable (l : Lift s)

def top : Plan s.top X M where
  check := p.check
  keys y j := (BatchSlice.list (Tuple (lower C.K) j.val)).flatMap fun x =>
    p.keys (l.pick y*low j x) j
  valid y j := by
    have t := fill s j (l.pick y)
    rw [l.valid] at t
    rw [t]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨z,m,u⟩ := (p.valid _ j).mp h
      exact ⟨z,List.mem_flatMap.mpr ⟨x,BatchSlice.present _,m⟩,u⟩
    rintro ⟨z,m,u⟩
    obtain ⟨x,_,v⟩ := List.mem_flatMap.mp m
    exact ⟨x,(p.valid _ j).mpr ⟨z,v,u⟩⟩
  limit y j := by
    apply squeeze
    intro x
    rw [BatchSlice.size,←split]
    exact p.limit _ _

end QIso.BatchProbe

