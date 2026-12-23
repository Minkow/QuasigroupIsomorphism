import Quasigroup.FormScanExtend
import Quasigroup.KeySpaceDual

/-! The acceptance predicate checks regularity, additivity, scalar linearity in the second argument and invariance on the given generators. Every quantifier ranges over an explicit list or the vector table. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField KeySpace
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000

abbrev Valid (B : Table D.V) : Prop :=
  (∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) ∧
  (∀ x y, B x y ∈ D.keys) ∧
  (∀ g ∈ S, ∀ x y, B (g • x) (g • y) = B x y) ∧
  (∀ x z y, B (x+z) y = B x y + B z y) ∧
  (∀ x y z, B x (y+z) = B x y + B x z) ∧
  (∀ c ∈ D.keys, ∀ x y, B x (D.mul c y) = D.mul c (B x y))

def check (B : Table D.V) : Bool :=
  letI := D.table.dec
  letI := D.table.present
  decide (Valid S D B)

theorem check_iff (B : Table D.V) : check S D B = true ↔ Valid S D B := by
  letI := D.table.dec
  letI := D.table.present
  exact decide_eq_true_iff

variable {S D} {B : Table D.V} (h : Valid S D B)

include h in
theorem Valid.fixed (gen : groupOf S = ⊤) (g : G) (x y : D.V) :
    B (g • x) (g • y) = B x y := by
  let H : Subgroup G := {
    carrier := {u | ∀ i j, B (u • i) (u • j) = B i j}
    one_mem' := by simp
    mul_mem' := fun {a b} e f i j => by
      rw [mul_smul,mul_smul,e,f]
    inv_mem' := fun {a} e i j => by
      simpa only [smul_inv_smul] using (e (a⁻¹ • i) (a⁻¹ • j)).symm }
  have le : groupOf S ≤ H := (Subgroup.closure_le _).mpr fun _ t => h.2.2.1 _ t
  exact le (gen.ge (Subgroup.mem_top g)) x y

end QIso.FormScan

