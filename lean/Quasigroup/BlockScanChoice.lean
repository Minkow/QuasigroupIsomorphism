import Quasigroup.BlockScanRefines

/-! Score each nonzero vector once. The selected orbit attains the largest number of parts among all permuted block systems of the given representation. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

variable {G : Type u} [Group G] [DistribMulAction G V]
    {L : List V} {C : Finset V}

open Short CyclicScan
variable [Fintype V]

variable (S : List G) (U : List V)

def score (x : V) := (parts (points S x)).card

def trials := (U.filter fun x => decide (x ≠ 0)).map fun x => (score S x,x)

def start : V := ((List.argmax Prod.fst (trials S U)).getD (0,0)).2

theorem work : (trials S U).length ≤ U.length := by
  simp only [trials,List.length_map]
  exact List.length_filter_le ..

theorem trial_iff (a : ℕ) (x : V) :
    (a,x) ∈ trials S U ↔ x ∈ U ∧ x ≠ 0 ∧ score S x = a := by
  simp [trials,and_assoc]

variable [Nontrivial V] (all : ∀ x, x ∈ U)
include all

theorem best : start S U ≠ 0 ∧ ∀ x : V, x ≠ 0 → score S x ≤ score S (start S U) := by
  obtain ⟨y,k⟩ := exists_ne (0 : V)
  have key (x : V) (m : x ≠ 0) := (trial_iff S U (score S x) x).mpr ⟨all _,m,rfl⟩
  have non : trials S U ≠ [] := List.ne_nil_of_mem (key y k)
  cases e : List.argmax Prod.fst (trials S U) with
  | none => exact (non (List.argmax_eq_none.mp e)).elim
  | some z =>
    obtain ⟨a,x⟩ := z
    have b : (a,x) ∈ List.argmax Prod.fst (trials S U) := e
    obtain ⟨_,n,rfl⟩ := (trial_iff S U _ _).mp (List.argmax_mem b)
    rw [start,e]
    exact ⟨n,fun z t => List.le_of_mem_argmax (f := Prod.fst)
      (a := (score S z,z)) (m := (score S x,x)) (key z t) b⟩

theorem beats [Finite G] (gen : groupOf S = ⊤) (irr : ¬ Reducible (⊤ : Subgroup G) p V)
    (D : Finest.Layout p G V) : D.width ≤ score S (start S U) := by
  obtain ⟨x,h,e⟩ := realizes D gen irr
  exact e.trans ((best S U all).2 x h)

end QIso.BlockScan

