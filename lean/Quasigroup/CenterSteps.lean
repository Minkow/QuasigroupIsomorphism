import Quasigroup.CenterRead

/-! Refine by one fixed vector at a time, discarding zero products.
An empty product of fields has no surviving idempotents. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open Module CommutativeScan
universe u v w t
variable (F : Type u) [Field F] [Finite F] {C : Type v} [CommRing C] [Algebra F C]

variable {I : Type w} {K : I → Type t} [∀ i, Field (K i)] (π : ∀ i, C →+* K i)

def next (x : fixed F C) (s : Finset C) : Finset C :=
  letI := Fintype.ofFinite F
  (s.biUnion fun e => Finset.univ.image (fun c : F => e * mark F x c)).erase 0

def pieces : List (fixed F C) → Finset C
  | [] => ({1} : Finset C).erase 0
  | x::l => next F x (pieces l)

theorem nil {z : C} : z ∈ pieces F ([] : List (fixed F C)) ↔ z ≠ 0 ∧ z = 1 := by
  simp [pieces]

theorem cons {z : C} (x : fixed F C) (l : List (fixed F C)) :
    z ∈ pieces F (x::l) ↔ z ≠ 0 ∧ ∃ e ∈ pieces F l, ∃ c : F, e * mark F x c = z := by
  letI := Fintype.ofFinite F
  simp [pieces,next]

theorem survives {z : C} {l : List (fixed F C)} (hz : z ∈ pieces F l) : z ≠ 0 := by
  cases l with
  | nil => exact ((nil F).mp hz).1
  | cons x l => exact ((cons F x l).mp hz).1

theorem binary {z : C} {l : List (fixed F C)} (hz : z ∈ pieces F l) (i : I)
    (hi : π i z ≠ 0) : π i z = 1 := by
  induction l generalizing z with
  | nil => rw [((nil F).mp hz).2,map_one]
  | cons x l ih =>
    obtain ⟨_,a,ha,c,rfl⟩ := (cons F x l).mp hz
    rw [map_mul,indicator] at hi ⊢
    by_cases h : label F (π i) x = c
    · rw [if_pos h,mul_one] at hi ⊢
      exact ih ha hi
    rw [if_neg h,mul_zero] at hi
    exact (hi rfl).elim

theorem covered (l : List (fixed F C)) (i : I) : ∃ z ∈ pieces F l, π i z = 1 := by
  induction l with
  | nil =>
    have ne : (1:C) ≠ 0 := fun h => one_ne_zero
      (((map_one (π i)).symm.trans (congrArg (π i) h)).trans (map_zero _))
    exact ⟨1,(nil F).mpr ⟨ne,rfl⟩,map_one _⟩
  | cons x l ih =>
    obtain ⟨a,ha,t⟩ := ih
    let c := label F (π i) x
    have w : π i (a*mark F x c) = 1 := by rw [map_mul,t,indicator,if_pos rfl,mul_one]
    have n : a*mark F x c ≠ 0 := fun h =>
      one_ne_zero (w.symm.trans ((congrArg (π i) h).trans (map_zero _)))
    exact ⟨_,(cons F x l).mpr ⟨n,a,ha,c,rfl⟩,w⟩

end QIso.CentralSplit
