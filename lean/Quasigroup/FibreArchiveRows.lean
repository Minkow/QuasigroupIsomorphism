import Quasigroup.FibreArchiveImage
import Quasigroup.FibreMeterRange

/-! Expose a single common interface for base rows and for rows seen after saving one coordinate. Only the row permutation has to descend through the cover. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
open FibreDrive FibrePass
open Equiv FibreLink

structure Rows (D : Call V a b O) (Y : Type u) [Group Y] where
  B : Cover D.H Y
  r : D.H
  π : Y →* O
  base : ∀ x, π (B.proj x) = D.σ (D.proj (B.incl x))
  down : ∀ x y, B.proj x = B.proj y → D.B.perm (B.incl x) = D.B.perm (B.incl y)

namespace Rows
variable (R : Rows D Y)

def pick (g : Y) := D.B.perm (R.B.incl (R.B.up g))

theorem at_proj (x : R.B.U) : R.pick (R.B.proj x) = D.B.perm (R.B.incl x) :=
  R.down _ _ (R.B.right _)

def act : Y →* Perm (V.Strip a) where
  toFun := R.pick
  map_one' := by
    have h := R.at_proj 1
    rwa [map_one,map_one,map_one] at h
  map_mul' g h := by
    have e := R.at_proj (R.B.up g * R.B.up h)
    rw [map_mul,R.B.right,R.B.right,map_mul,map_mul] at e
    exact e

theorem apply (x : R.B.U) : R.act (R.B.proj x) = D.B.perm (R.B.incl x) :=
  R.at_proj x

def holds (i : V.Strip a) (g : Y) :=
  ∃ x, R.B.proj x = g ∧ D.B.ok (R.r * R.B.incl x) i

def table : FibreLink.Matrix Y (V.Strip a) (V.Strip a) where
  edge i j g := R.holds i g ∧ R.act g i = j
  merge := by
    rintro i k j l _ _ _ ⟨⟨x,rfl,h⟩,hx⟩ ⟨⟨y,rfl,u⟩,hy⟩ ⟨⟨z,rfl,w⟩,hz⟩
    constructor
    · refine ⟨z*y⁻¹*x,by simp only [map_mul,map_inv],?_⟩
      have m : D.B.perm (R.r*R.B.incl y) k = D.B.perm (R.r*R.B.incl x) i := by
        rw [map_mul,map_mul,←R.apply,←R.apply,Perm.mul_apply,Perm.mul_apply,hx,hy]
      have v := D.B.merge _ _ _ _ _ m w u h
      rw [map_mul,map_mul,map_inv]
      convert v using 1
      group
    rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,hx,←hy,Perm.inv_apply_self,hz]

theorem covered (g : Y) : R.table.covers g ↔ ∀ i, R.holds i g := by
  constructor
  · intro h i
    obtain ⟨_,v,_⟩ := h.1 i
    exact v
  intro h
  exact ⟨fun i => ⟨_,h i,rfl⟩, fun j => ⟨_,h _,Perm.apply_inv_self (R.act g) j⟩⟩

end Rows

end QIso.FibreArchive

