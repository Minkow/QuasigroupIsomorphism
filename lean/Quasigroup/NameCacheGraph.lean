import Quasigroup.NameLiftRows

/-! A stored bijection contains just a list of pairs and proof fields. Both lookup directions read the same rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000

structure Graph (I J : Type u) where
  rows : List (I × J)
  valid : ∃ e : I ≃ J, ∀ i j, (i,j) ∈ rows ↔ e i = j

namespace Graph
variable (T : Graph I J)

theorem left (i : I) : (T.rows.find? (fun p => decide (p.1 = i))).isSome = true := by
  obtain ⟨e,h⟩ := T.valid
  exact List.find?_isSome.mpr ⟨(i,e i),(h _ _).mpr rfl,by simp⟩

theorem right (j : J) : (T.rows.find? (fun p => decide (p.2 = j))).isSome = true := by
  obtain ⟨e,h⟩ := T.valid
  exact List.find?_isSome.mpr ⟨(e.symm j,j),(h _ _).mpr (e.apply_symm_apply _),by simp⟩

def read (i : I) : J := ((T.rows.find? (fun p => decide (p.1 = i))).get (T.left i)).2
def back (j : J) : I := ((T.rows.find? (fun p => decide (p.2 = j))).get (T.right j)).1

theorem row (i : I) : (i,T.read i) ∈ T.rows := by
  let a := T.rows.find? (fun p => decide (p.1 = i))
  let p := a.get (T.left i)
  have h : T.rows.find? (fun p => decide (p.1 = i)) = some p := (Option.some_get _).symm
  have good := List.find?_some h
  have e : p.1 = i := of_decide_eq_true good
  exact (show (i,T.read i) = p from Prod.ext e.symm rfl).symm ▸ List.mem_of_find?_eq_some h

theorem column (j : J) : (T.back j,j) ∈ T.rows := by
  let a := T.rows.find? (fun p => decide (p.2 = j))
  let p := a.get (T.right j)
  have h : T.rows.find? (fun p => decide (p.2 = j)) = some p := (Option.some_get _).symm
  have good := List.find?_some h
  have e : p.2 = j := of_decide_eq_true good
  exact (show (T.back j,j) = p from Prod.ext rfl e.symm).symm ▸ List.mem_of_find?_eq_some h

def view : I ≃ J where
  toFun := T.read
  invFun := T.back
  left_inv i := by
    obtain ⟨e,h⟩ := T.valid
    exact e.injective (((h _ _).mp (T.column _)).trans ((h _ _).mp (T.row i)).symm)
  right_inv j := by
    obtain ⟨e,h⟩ := T.valid
    exact ((h _ _).mp (T.row _)).symm.trans ((h _ _).mp (T.column j))

end Graph
end QIso.NameCache

