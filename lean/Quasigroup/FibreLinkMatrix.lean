import Quasigroup.FamilyRecords
import Quasigroup.LayerCall

/-! A rectangular family of transporters is closed under products along matching source and target indices. No action on the index sets is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
structure Matrix (G I J : Type u) [Group G] where
  edge : I → J → G → Prop
  merge : ∀ {i k j l x y z}, edge i j x → edge k j y → edge k l z → edge i l (z*y⁻¹*x)

namespace Matrix
variable (R : Matrix G I J)

def covers (g : G) :=
  (∀ i, ∃ j, R.edge i j g) ∧ (∀ j, ∃ i, R.edge i j g)

structure Anchors (R : Matrix G I J) where
  col : I → J
  out : I → G
  out_ok : ∀ i, R.edge i (col i) (out i)
  row : J → I
  into : J → G
  in_ok : ∀ j, R.edge (row j) j (into j)

theorem needed {g : G} (t : R.covers g) : Nonempty R.Anchors := by
  choose c hc using t.1
  choose r hr using t.2
  exact ⟨c,fun _ => g,hc,r,fun _ => g,hr⟩

namespace Anchors
variable {R} (a : R.Anchors)

def paths (i k : I) (g : G) := R.edge i (a.col k) (a.out k*g)

theorem refl (i : I) : a.paths i i 1 := by
  rw [paths,mul_one]
  exact a.out_ok i

theorem back {i k : I} {g : G} (x : a.paths i k g) : a.paths k i g⁻¹ := by
  have h := R.merge (a.out_ok k) x (a.out_ok i)
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_right] at h
  exact h

theorem join {i k l : I} {g h : G} (x : a.paths i k g) (y : a.paths k l h) :
    a.paths i l (h*g) := by
  have q := R.merge x (a.out_ok k) y
  rw [mul_assoc,inv_mul_cancel_left,mul_assoc] at q
  exact q
end Anchors
end Matrix
end QIso.FibreLink

