import Quasigroup.FibreLeafData

/-! Pass to the terminal return rule using the computed list of differences. The projected list and the shift list contribute additively to its length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLeaf
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
open FibreDrive
variable {R : C.Reduction}
variable (d : Data R) {z : C.G} {L : List C.G}
    (e : R.points = coset z (groupOf L))

theorem key_eq :
    {x | x ∈ keys d e} =
    Set.range (fun y : {x // x ∈ L} => (base d e)⁻¹*lift d e y) ∪ R.shifts := by
  ext x
  rw [Set.mem_setOf_eq,keys,List.mem_append,List.mem_map,Set.mem_union,←d.all]
  simp only [List.mem_attach,true_and,Set.mem_setOf_eq,Set.mem_range]

theorem length : (keys d e).length = L.length + d.shifts.length := by
  rw [keys,List.length_append,List.length_map,List.length_attach]

theorem yes : R.Return (reply (some (base d e,keys d e))) := by
  change R.Return (.yes _ {x | x ∈ keys d e})
  rw [key_eq]
  have b : C.proj (base d e) = z := (d.lift z (hit e)).property.1
  exact .yes (base d e) {x | x ∈ L} (lift d e)
    (by rw [b]; exact e) (d.lift z (hit e)).property.2
    (fun y => by rw [b]; exact (d.lift _ (shifted e y)).property)

structure Output (d : Data R) where
  val : State C.H
  property : R.Return (reply val)
  length : FibreLift.width val ≤ FibreLift.width d.answer.state + d.shifts.length

def finish : Output d := by
  have h := d.answer.ok
  cases k : d.answer.state with
  | none =>
    rw [k] at h
    exact ⟨none,.no (Set.eq_empty_iff_forall_notMem.mpr fun x p => (h x).mp p),Nat.zero_le _⟩
  | some b =>
    obtain ⟨y,T⟩ := b
    rw [k] at h
    have r : R.points = coset y (groupOf T) := Set.ext h
    refine ⟨_,yes d r,?_⟩
    rw [k]
    exact (length d r).le

end QIso.FibreLeaf

