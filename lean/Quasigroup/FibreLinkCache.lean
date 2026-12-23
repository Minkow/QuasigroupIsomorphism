import Quasigroup.FibreLinkBudget
import Quasigroup.BatchMemoTest

/-! Store every original cross comparison exactly once, even when an entire row fails. A missing entry returns a negative answer without calling the comparison procedure. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix
variable [Finite I] [Finite J] {R : Matrix G I J}
    (T : Query G I J) (S : List G)

abbrev Cell (G I J : Type u) := (I × J) × State G

def pairs (I J : Type u) [Finite I] [Finite J] :=
  (BatchSlice.list I).product (BatchSlice.list J)

@[noinline] def store : List (Cell G I J) :=
  (pairs I J).map fun x => (x,T 1 S x.1 x.2)

def read (U : List (Cell G I J)) (i : I) (j : J) : State G :=
  ((U.find? (fun y => decide (y.1 = (i,j)))).map Prod.snd).getD none

theorem count : (store T S).length = Nat.card I * Nat.card J := by
  rw [store,List.length_map,pairs]
  change (BatchSlice.list I ×ˢ BatchSlice.list J).length = _
  rw [List.length_product,BatchSlice.size,BatchSlice.size]

theorem stored (i : I) (j : J) : read (store T S) i j = T 1 S i j := by
  let u := (store T S).find? (fun y => decide (y.1 = (i,j)))
  have mem : (i,j) ∈ pairs I J := List.mem_product.mpr
    ⟨BatchSlice.present i,BatchSlice.present j⟩
  have some : u.isSome = true := List.find?_isSome.mpr
    ⟨_, List.mem_map.mpr ⟨(i,j),mem,rfl⟩,decide_eq_true rfl⟩
  have eq : (store T S).find? (fun y => decide (y.1 = (i,j))) = Option.some (u.get some) :=
    (Option.some_get _).symm
  have v := List.find?_some eq
  have idx : (u.get some).1 = (i,j) := of_decide_eq_true v
  obtain ⟨p,_,e⟩ := List.mem_map.mp (List.mem_of_find?_eq_some eq)
  rw [read,eq,←e]
  rw [←e] at idx
  change p = (i,j) at idx
  rw [idx]
  rfl

def Supported (R : Matrix G I J) := ∀ i j g, R.edge i j g → g ∈ groupOf S

theorem complete (h : R.Sound T) (support : R.Supported S) (i : I) (j : J) :
    (reply (read (store T S) i j)).Correct (R.edge i j) := by
  rw [stored]
  intro g
  rw [←h]
  exact ⟨fun e => ⟨by simpa [coset] using support i j g e,e⟩,And.right⟩

end Matrix

end QIso.FibreLink

