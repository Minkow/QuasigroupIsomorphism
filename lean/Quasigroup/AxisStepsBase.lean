import Quasigroup.AxisStepsPair

/-! Use three copies of the original point set to sift in the joint group. Both the base length and the degree increase by a factor of three. -/
set_option autoImplicit false
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup Mixed
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000

namespace Pair
variable (r : Pair H K) (S : List G) (A : Actions H K V p N)

variable {Y : Type w} [MulAction G Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 171000
set_option synthInstance.maxSize 8192
def letters (U : List Y) : List (Y ⊕ Y ⊕ Y) :=
  U.map Sum.inl ++ (U.map (Sum.inr ∘ Sum.inl) ++ U.map (Sum.inr ∘ Sum.inr))

omit [MulAction G Y] in
theorem length : (letters U).length = 3*U.length := by simp [letters];omega

def onPoint {S : List G} (g : ↥(groupOf S) × ↥H × ↥K) : Y ⊕ Y ⊕ Y → Y ⊕ Y ⊕ Y :=
  Sum.map (g.1 • ·) (Sum.map (g.2.1 • ·) (g.2.2 • ·))

def action (S : List G) (H K : Subgroup G) (Y : Type w) [MulAction G Y] :
    MulAction (↥(groupOf S) × ↥H × ↥K) (Y ⊕ Y ⊕ Y) where
  smul := onPoint
  one_smul := by
    intro x
    change onPoint (1 : ↥(groupOf S) × ↥H × ↥K) x = x
    rcases x with y|y|y <;> simp [onPoint]
  mul_smul := by
    intro a b x
    change onPoint (a*b) x = onPoint a (onPoint b x)
    rcases x with y|y|y <;> simp [onPoint,mul_smul]

include base in
theorem combined (H K : Subgroup G) :
    letI := action S H K Y
    Sims.Base (⊤ : Subgroup (↥(groupOf S) × ↥H × ↥K)) (letters U) := by
  letI := action S H K Y
  intro g _ h
  apply Prod.ext
  · apply Subtype.ext
    apply base _ (mem_top _)
    intro y m
    exact Sum.inl.inj (h (.inl y) (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)))
  apply Prod.ext
  · apply Subtype.ext
    apply base _ (mem_top _)
    intro y m
    exact Sum.inl.inj (Sum.inr.inj (h (.inr (.inl y)) (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)))))
  apply Subtype.ext
  apply base _ (mem_top _)
  intro y m
  exact Sum.inr.inj (Sum.inr.inj (h (.inr (.inr y)) (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)))))

variable [Finite Y] [DecidableEq Y]

def input : Input (r.joint S) :=
  letI := action S H K Y
  let size : Nat.card (Y ⊕ Y ⊕ Y) ≤ 3*m := by rw [Nat.card_sum,Nat.card_sum];omega
  let member := Sims.member (letters U) (3*m)
  ⟨internal (r.pack S),internal_all _,fun g L => member g.val (L.map (r.joint S).subtype),
    Sims.member_subtype (Sims.decides size (combined S base H K)) _⟩

end Pair

end QIso.AxisSteps

