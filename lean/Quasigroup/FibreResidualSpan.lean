import Quasigroup.FibreResidualColumns
import Quasigroup.FibreLinearSize

/-! Project the full homogeneous output, including dependent and zero directions. Only its span is used. The inclusion in the other direction follows by choosing one correction for each root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

open FibreWindow Elimination
variable [Fintype I] [Fintype J] [DecidableEq I] [∀ i, Finite (E i)]
    (L : Rows (ZMod p) E strip) (d : ℕ)

def directions := (lifts L d).map Prod.fst

theorem count : (directions L d).length = columns L d := by
  rw [directions,List.length_map,lifts_count]

theorem spans : Submodule.span (ZMod p) {x | x ∈ directions L d} = Clear L d := by
  let f : Unknown L d →ₗ[ZMod p] Space L.D := LinearMap.fst _ _ _
  have eq : {x | x ∈ directions L d} = f '' {y | y ∈ lifts L d} :=
    Set.ext fun _ => List.mem_map
  rw [eq,← Submodule.map_span]
  ext x
  rw [Submodule.mem_map,projected]
  constructor
  · rintro ⟨⟨y,z⟩,h,rfl⟩
    exact ⟨z,(lifts_iff L d _).mp h⟩
  rintro ⟨z,h⟩
  exact ⟨(x,z),(lifts_iff L d _).mpr h,rfl⟩

theorem size {n k a : ℕ} (pos : 0 < n) (cap : ∀ i, Nat.card (E i) ≤ n^k)
    (arity : ∀ j, (strip j).card ≤ a) :
    (directions L d).length ≤ Nat.card J*n^(k*a) + Nat.card (Index I d)*(Nat.card I*n^k) := by
  rw [count,columns,←FibreLinear.rows L 0]
  exact Nat.add_le_add (FibreLinear.row_bound L pos cap arity _)
    (Nat.mul_le_mul_left _ (FibreLinear.column_bound cap))

theorem test (A : End (ZMod p) (Space L.D)) :
    (∀ y ∈ directions L d, A y ∈ Image L) ↔ ∀ y ∈ Clear L d, A y ∈ Image L := by
  change ({y | y ∈ directions L d} ⊆ (Image L).comap A) ↔ Clear L d ≤ (Image L).comap A
  rw [←Submodule.span_le,spans]

end QIso.FibreResidual

