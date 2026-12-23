import Quasigroup.SiftCombined

/-! A single strong generating table for an entire projected
answer. Every projected generator is lifted by a prefix query. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {C : Type v} [Group C] {S : List G}
  {f : G →* C}

variable {X : Type w} {Y : Type z} [MulAction C X] [MulAction G Y]
    (π : G →* C) (U : List X) (V : List Y)

variable [DecidableEq X] [DecidableEq Y]

def lifter (b : ℕ) (S : List G) : Lifter G C :=
  letI := joined π X Y
  let A : List (X ⊕ Y) := U.map Sum.inl
  let T := table (A ++ V.map Sum.inr) b S
  ⟨trim A T,fun c => align A T (requested Y c X)⟩

theorem kernel_length (b : ℕ) (S : List G) :
    (lifter π U V b S).kernel.length ≤ (U.length+V.length)*b := by
  letI := joined π X Y
  let A : List (X ⊕ Y) := U.map Sum.inl
  let W := A ++ V.map Sum.inr
  have h := (trim_le A (table W b S)).length_le.trans (length W b S)
  have eq : W.length = U.length + V.length := by simp [W,A]
  rw [eq] at h
  exact h

variable [Finite X] [Finite Y] {b : ℕ} (size : Nat.card X + Nat.card Y ≤ b)
    (bc : Base (⊤ : Subgroup C) U) (bg : Base (⊤ : Subgroup G) V)
include size bc bg

theorem lifter_exact (S : List G) : Exact (lifter π U V b S) π S := by
  letI := joined π X Y
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  have cap : Nat.card (X ⊕ Y) ≤ b := by rw [Nat.card_sum]; exact size
  have base := joint_base π U V bg
  constructor
  · ext g
    exact (stabilizer cap base S g).trans (and_congr_right fun _ =>
      kernel_test π U Y bc g)
  intro c m
  obtain ⟨g,h,e⟩ := Subgroup.mem_map.mp m
  have a := alignment cap base S (requested Y c X) h ((reconstruct π U Y bc _ _).mpr e)
  exact ⟨a.1,(reconstruct π U Y bc _ _).mp a.2⟩

theorem lifted {s : State C} {P : C → Prop} (r : G)
    (good : (reply s).Correct (fun c => c ∈ groupOf (S.map π) ∧ P c)) :
    (reply (Records.shift r ((lifter π U V b S).pull s))).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ P (π (r⁻¹*g))) :=
  (lifter_exact π U V size bc bg S).shifted _ good

end QIso.Sims
