import Quasigroup.CarryLinear

/-! Keep a path's actual elementary abelian groups. Log cardinality, the number of summands and the sum of the prime costs are recorded separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}

open Entropy.Window
structure Axis where
  V : Type u
  [add : AddCommGroup V]
  [finite : Finite V]
  p : ℕ
  prime : Nat.Prime p
  exponent : ∀ x : V, p • x = 0

attribute [instance] Axis.add Axis.finite

structure Bundle where
  T : Type u
  [group : Group T]
  [finite : Finite T]

attribute [instance] Bundle.group Bundle.finite

def space : List Axis.{u} → Bundle.{u}
  | [] => ⟨PUnit⟩
  | v::l => ⟨(space l).T × AddAut v.V⟩

def volume (l : List Axis.{u}) := (l.map fun v => logOrder v.V).sum
def fields (l : List Axis.{u}) := (l.map fun v => Real.logb 2 v.p).sum
def cells (l : List Axis.{u}) := (l.map fun v => Nat.card v.V).sum

theorem axis_nonneg (v : Axis.{u}) : 0 ≤ logOrder v.V :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.card_pos (α := v.V)))

theorem volume_nonneg (l : List Axis.{u}) : 0 ≤ volume l := by
  induction l with
  | nil => simp [volume]
  | cons v l ih =>
    change 0 ≤ logOrder v.V + volume l
    exact add_nonneg (axis_nonneg v) ih

theorem space_bits (l : List Axis.{u}) : bits (space l).T ≤ volume l ^ 2 := by
  induction l with
  | nil =>
    change bits PUnit.{u+1} ≤ _
    simp [bits,volume]
  | cons v l ih =>
    change bits ((space l).T × AddAut v.V) ≤ (logOrder v.V + volume l)^2
    rw [prod_bits]
    nlinarith [linear_bits v.V,mul_nonneg (axis_nonneg v) (volume_nonneg l)]

end QIso.Carry

