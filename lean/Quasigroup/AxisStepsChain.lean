import Quasigroup.AxisStepsFactors

/-! A descending invariant chain with no redundant terms. The size bound is obtained by multiplying the strict drops, including the last one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000
structure Chain (G : Type u) [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    (E : AddSubgroup V) where
  length : ℕ
  F : ℕ → AddSubgroup V
  stable : ∀ j, InvariantUnder G (F j)
  top : F 0 = E
  bot : F length = ⊥
  down : ∀ j, F (j+1) ≤ F j
  gap : ∀ j, j < length → Gap G (F (j+1)) (F j)

def prepend (k : InvariantUnder G E) (g : Gap G D E) (A : Chain G D) : Chain G E where
  length := A.length + 1
  F := fun n => match n with
    | 0 => E
    | j+1 => A.F j
  stable := by rintro (_|j); exact k; exact A.stable j
  top := rfl
  bot := A.bot
  down := by
    rintro (_|j)
    · change A.F 0 ≤ E
      rw [A.top]; exact g.1.le
    exact A.down j
  gap := by
    rintro (_|j) h
    · change Gap G (A.F 0) E
      rwa [A.top]
    exact A.gap j (Nat.lt_of_succ_lt_succ h)

variable [Finite V]

omit [DistribMulAction G V] in
theorem doubles (h : D < E) : 2*Nat.card D ≤ Nat.card E := by
  have strict := lt_of_not_ge fun c => h.ne (AddSubgroup.eq_of_le_of_card_ge h.le c)
  obtain ⟨m,hm⟩ := AddSubgroup.card_dvd_of_le h.le
  rw [hm] at strict ⊢
  have b : 2 ≤ m := by
    by_contra t
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl <;> simp at strict
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ b

theorem cut (G : Type u) [Group G] [DistribMulAction G V] (ne : E ≠ ⊥) :
    ∃ D, InvariantUnder G D ∧ Gap G D E := by
  letI : Finite (AddSubgroup V) :=
    Finite.of_injective (fun K : AddSubgroup V => (K : Set V)) SetLike.coe_injective
  let s := {D : AddSubgroup V | InvariantUnder G D ∧ D < E}
  have m : (⊥ : AddSubgroup V) ∈ s := by
    refine ⟨?_,bot_lt_iff_ne_bot.mpr ne⟩
    intro u v h
    rw [AddSubgroup.mem_bot] at *
    rw [h,smul_zero]
  obtain ⟨D,⟨inv,small⟩,maxi⟩ := s.toFinite.exists_maximal ⟨_,m⟩
  exact ⟨D,inv,small,fun _ i t => maxi ⟨i,t⟩⟩

end QIso.AxisSteps

