import Quasigroup.CyclicSimple
import Quasigroup.CyclicExact

/-! Choose a smallest nonzero cyclic space by a single pass over the vector list, storing sizes. Every nonzero vector in this space generates the same space. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

def sizes (U : List X) :=
  (U.filter (· != 0)).map fun z => ((cyclic S z).card,z)

def first (U : List X) :=
  ((List.argmin Prod.fst (sizes S U)).getD (0,0)).2

def Minimal (x : X) :=
  x ≠ 0 ∧ ∀ y : X, y ≠ 0 → (cyclic S x).card ≤ (cyclic S y).card

theorem entries (U : List X) (n : ℕ) (z : X) :
    (n,z) ∈ sizes S U ↔ z ∈ U ∧ z ≠ 0 ∧ (cyclic S z).card = n := by
  simp [sizes,and_assoc]

theorem minimal [Nontrivial X] {U : List X} (all : ∀ z, z ∈ U) :
    Minimal S (first S U) := by
  obtain ⟨y,k⟩ := exists_ne (0 : X)
  have key (z : X) (m : z ≠ 0) :=
    (entries S U (cyclic S z).card z).mpr ⟨all _,m,rfl⟩
  have non : sizes S U ≠ [] := List.ne_nil_of_mem (key y k)
  cases e : List.argmin Prod.fst (sizes S U) with
  | none => exact (non (List.argmin_eq_none.mp e)).elim
  | some r =>
    obtain ⟨n,x⟩ := r
    have b : (n,x) ∈ List.argmin Prod.fst (sizes S U) := e
    obtain ⟨_,nz,rfl⟩ := (entries S U _ _).mp (List.argmin_mem b)
    rw [first,e]
    exact ⟨nz,fun z t => List.le_of_mem_argmin (f := Prod.fst)
      (a := ((cyclic S z).card,z)) (m := ((cyclic S x).card,x)) (key z t) b⟩

theorem same (a : Minimal S x) (h : y ∈ cyclic S x) (n : y ≠ 0) :
    cyclic S y = cyclic S x :=
  Finset.eq_of_subset_of_card_le (smallest S (closed S x) h) (a.2 y n)
end QIso.CyclicField

