import Quasigroup.BatchMemoTest

/-! Build one entry for every ordered pair of original records. A miss returns the empty answer, so a lookup cannot invoke the comparison procedure again. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMemo
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}
open KnownBoard Clifford PrimeCuts NameBoard
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchBook
variable [Fintype T] [DecidableEq T] (A : Relation G T)
   (p : Item G T n c ε) (h : A.Correct (erase p)) (S : List G) (all : groupOf S = ⊤)
   (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

abbrev Entry (G T : Type u) (n c : ℕ) (ε : ℝ) := (T × T) × Shot G n c ε

def row (i : T × T) : Entry G T n c ε :=
  let z := p 1 S i.1 i.2
  (i,⟨Soluble.shrink member z.state,z.weight,z.paid⟩)

def table := (Finset.univ : Finset (T × T)).toList.map (row p S member)

def fetch (L : List (Entry G T n c ε)) (x y : T) : State G :=
  ((L.find? (fun e => decide (e.1 = (x,y)))).map (fun e => e.2.state)).getD none

omit [Group G] [Fintype T] in
theorem stored (L : List (Entry G T n c ε)) (x y : T) (f : T × T → Shot G n c ε)
    (complete : ∀ i, (i,f i) ∈ L) (valid : ∀ i ∈ L, i.2 = f i.1) :
    fetch L x y = (f (x,y)).state := by
  let u := L.find? (fun e => decide (e.1 = (x,y)))
  have yes : u.isSome = true := List.find?_isSome.mpr ⟨_,complete (x,y),decide_eq_true rfl⟩
  have e : L.find? (fun r => decide (r.1 = (x,y))) = some (u.get yes) :=
    (Option.some_get _).symm
  have q : (u.get yes).1 = (x,y) := by
    have t := List.find?_some e
    exact of_decide_eq_true t
  have r := valid _ (List.mem_of_find?_eq_some e)
  rw [fetch,e,Option.map_some,Option.getD_some,r,q]

omit [DecidableEq T] in
theorem length : (table p S member).length = Fintype.card T ^ 2 := by
  rw [table,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_prod,pow_two]

theorem fetch_eq (x y : T) : fetch (table p S member) x y =
    Soluble.shrink member (p 1 S x y).state := by
  apply stored _ _ _ (fun i => (row p S member i).2)
  · exact fun i => List.mem_map.mpr ⟨i,by simp,rfl⟩
  intro i h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  rfl

include h all ok in
theorem covers : Covers A (fetch (table p S member)) := by
  intro x y g
  rw [fetch_eq,Soluble.shrink_eq ok]
  have m : g ∈ coset 1 (groupOf S) := by rw [all]; exact Subgroup.mem_top _
  exact (and_iff_right m).symm.trans (h 1 S x y g)

end QIso.BatchMemo

