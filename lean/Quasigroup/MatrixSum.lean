import Quasigroup.EmbeddedTensor

/-! Refine a sum by fixing the coordinates in order. A subquotient of a
sum need not be a direct sum. Passing the flag through it avoids that assumption. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n : ℕ}

namespace Coordinates
variable (V : Fin n → Type v) [∀ i, AddCommGroup (V i)]
    [∀ i, DistribMulAction C (V i)]

def tail (j : ℕ) : AddSubgroup (∀ i, V i) where
  carrier := {x | ∀ i : Fin n, i.val < j → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} a b i h := by rw [Pi.add_apply,a i h,b i h,zero_add]
  neg_mem' {x} a i h := by rw [Pi.neg_apply,a i h,neg_zero]

theorem invariant (C : Type w) [Group C] [∀ i, DistribMulAction C (V i)] (j : ℕ) :
    InvariantUnder C (tail V j) := by
  intro g x h i a
  change g • x i = 0
  rw [h i a,smul_zero]

theorem smaller (j : ℕ) : tail V (j+1) ≤ tail V j :=
  fun _ h i a => h i (Nat.lt_succ_of_lt a)

theorem start : tail V 0 = ⊤ := top_unique (fun _ _ _ a => (Nat.not_lt_zero _ a).elim)
theorem stop : tail V n = ⊥ :=
  bot_unique fun _ h => AddSubgroup.mem_bot.mpr (funext fun i => h i i.isLt)

def piece (i : Fin n) :
    letI := Section.layerAct (invariant V C (i.val+1)) (invariant V C i.val)
    Section C (V i) (Section.Layer (tail V (i.val+1)) (tail V i.val)) := by
  let a := invariant V C (i.val+1)
  let b := invariant V C i.val
  letI := Section.layerAct a b
  let T := Section.layer a b
  refine {
    rel := fun y z => ∃ x, x i = y ∧ T.rel x z
    zero := ⟨0,rfl,T.zero⟩
    sub := ?_
    equiv := ?_
    unique := ?_
    onto := ?_ }
  · rintro _ _ _ _ ⟨x,rfl,s⟩ ⟨y,rfl,t⟩
    exact ⟨x-y,rfl,T.sub s t⟩
  · rintro g _ _ ⟨x,rfl,s⟩
    exact ⟨g • x,rfl,T.equiv g s⟩
  · rintro _ _ _ ⟨x,rfl,s⟩ ⟨y,e,t⟩
    apply (T.congruent s t).mp
    have u : T.kernel = tail V (i.val+1) := Section.kernel_eq a b (smaller V _)
    have d : T.domain = tail V i.val := Section.domain_eq a b
    have m : x - y ∈ T.domain := ⟨_,T.sub s t⟩
    rw [u]
    rw [d] at m
    intro j h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|r
    · exact m j l
    rw [Fin.ext r,Pi.sub_apply,e,sub_self]
  · intro z
    obtain ⟨x,s⟩ := T.onto z
    exact ⟨x i,x,rfl,s⟩

def plan (solve : ∀ i, Embedded C (V i)) : Series C (∀ i, V i) n :=
  ⟨tail V,invariant V C,smaller V,start V,stop V,
    fun j m =>
      letI := Section.layerAct (invariant V C (j+1)) (invariant V C j)
      (solve ⟨j,m⟩).down (piece V ⟨j,m⟩)⟩

def sum (solve : ∀ i, Embedded C (V i)) : Embedded C (∀ i, V i) := (plan V solve).embedded
end Coordinates

end QIso.Mixed
