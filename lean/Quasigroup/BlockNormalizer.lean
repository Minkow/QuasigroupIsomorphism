import Quasigroup.TriangularGroup

/-! Conjugating an upper triangular radical by diagonal units.
The first and last diagonal entries of a separating element use
opposite orientations of the same block polynomial. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix
universe u v w t r
variable {K : Type u} [CommRing K] {I : Type v} {J : Type w} {L : Type t}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace Tri
variable {A A' : Matrix I I K} {B B' : Matrix J J K} {C C' : Matrix L L K}
  {X X' : Matrix I J K} {Y Y' : Matrix J L K} {Z Z' : Matrix I L K}

variable {d h g : (Big K I J L)ˣ}

theorem radical_mem : g ∈ radical K I J L ↔ ∃ X Y Z, g.val = unip X Y Z := Iff.rfl

theorem normalizes (a : Matrix I I K) (b : (Matrix J J K)ˣ) (c : (Matrix L L K)ˣ)
    (hd : d.val = diag a b.val c.val)
    (hg : g ∈ radical K I J L) : d*g*d⁻¹ ∈ radical K I J L := by
  obtain ⟨X,Y,Z,e⟩ := radical_mem.mp hg
  let t := unit (a*X*(b⁻¹).val) (b.val*Y*(c⁻¹).val) (a*Z*(c⁻¹).val)
  have k : d*g = t*d := by
    apply Units.ext
    change d.val*g.val = unip _ _ _ * d.val
    rw [hd,e,against]
    refine ⟨?_,?_,?_⟩ <;> rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  rw [k,mul_inv_cancel_right]
  exact radical_mem.mpr ⟨_,_,_,rfl⟩

theorem free (a : Shape) (ha : a.forward A = 0) (hc : a.backward C = 0)
    (hd : d.val = diag A 1 C) (hg : g ∈ radical K I J L) (e : d*g = g*d) : g = 1 := by
  obtain ⟨X,Y,Z,t⟩ := radical_mem.mp hg
  have r : d.val*g.val = g.val*d.val := congrArg Units.val e
  rw [hd,t,against,Matrix.mul_one,Matrix.one_mul] at r
  have hx := a.row ha r.1
  have hy := a.column hc r.2.1.symm
  have hz := a.rectangle ha hc r.2.2
  apply Units.ext
  rw [t,hx,hy,hz]
  exact mat_one

theorem commute (hd : d.val = diag A 1 C) (hh : h.val = diag 1 B 1) : d*h = h*d := by
  apply Units.ext
  change d.val*h.val = h.val*d.val
  rw [hd,hh,diag_mul,diag_mul]
  simp

end Tri
end QIso.BlockTest
